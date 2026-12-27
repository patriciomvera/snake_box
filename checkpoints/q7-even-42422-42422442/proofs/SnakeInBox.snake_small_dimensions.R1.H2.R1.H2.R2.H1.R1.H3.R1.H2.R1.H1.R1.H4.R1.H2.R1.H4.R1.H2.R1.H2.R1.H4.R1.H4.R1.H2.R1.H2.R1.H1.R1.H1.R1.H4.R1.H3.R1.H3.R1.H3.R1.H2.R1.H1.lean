import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 9371648634557661675544) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 963882476215304256) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876069) (lf 8781478923887937257494) (lf 1876069) (lf 1876069))) (node (node (lf 1188989886728962052) (lf 3482023) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 33538930286629) (lf 810733698323644444) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432137) (lf 1130533258238197772) (lf 14027432137) (lf 14027432137)) (node (lf 16980484331) (lf 7674737355146901635140) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371656237074) (lf 1008913529384468508) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953443865) (lf 810734798640676894) (lf 35737953443865) (lf 35737953443865)) (node (lf 122609976533143) (lf 1044936279022436408) (lf 122609976533143) (lf 122609976533143)) (lf 13798732086116386390070)) (node (node (lf 48932092846101) (lf 123156241842240) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 100059853537326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101305037) (lf 1130537662727225452) (lf 15101305037) (lf 15101305037)) (lf 141304291885280))) (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 963853888912687128) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921869) (lf 16912449600) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676901) (lf 9445561718239270469668) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025301) (lf 10469359644) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1130517865612050452) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040935654) (lf 8560226107782356140102) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 8265096195010743402526) (lf 417835) (lf 417835)) (node (lf 12691792317210438467608) (lf 1044942876092203076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1024123)) (node (node (lf 221195) (lf 13423370312) (lf 221195) (lf 221195)) (node (lf 125907840344261) (lf 1144024264971190318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 7674584201973245181964) (lf 1040479) (lf 1040479)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 1400971) (lf 10201071640) (lf 1400971) (lf 1400971)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257863) (lf 9076861023945032040484) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750411) (lf 878288798956634136) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 10469507100) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1130538756467507222) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657395038999347280) (lf 8707836094666878156880) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 84023517546408279848181766) (lf 109964249595950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056363) (lf 900819985864507432) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 1130533262130511942) (lf 778333) (lf 778333)) (lf 9445872513900345131196)) (node (node (lf 1302559) (lf 1008922871206674499) (lf 1302559) (lf 1302559)) (node (lf 4899528711) (lf 100067638165556) (lf 4899528711) (lf 4899528711)) (node (lf 141302345490641) (lf 8781695092272004923406) (lf 141302345490641) (lf 141302345490641)) (lf 3473695))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 9371909843336049639448) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449665551) (lf 138552827412566) (lf 7449665551) (lf 7449665551)) (node (lf 128108541542600) (lf 9445804913718660546598) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570453523) (lf 13087473688) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9371909845535072895004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 9076861061328427384936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 954863182198366262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 1144024264971190312) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 4362313753) (lf 1144037459110920259) (lf 4362313753) (lf 4362313753)) (node (lf 7047028807) (lf 1144014369366474806) (lf 7047028807) (lf 7047028807)) (node (lf 106994141370981130044981282) (lf 9445561709443177447444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 6715326495137909162008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 972891882211819716) (lf 1144026463994478656) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7047258149) (lf 9076861016248450646038) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 954848888546983964) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1130504671069667342) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 8781541999571487998020) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516071190675) (lf 1144000075715338268) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416630964) (lf 900806791725056030) (lf 12416630964) (lf 12416630964)) (node (lf 9076798002144061571222) (lf 1130537659237564472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310421687)) (node (node (lf 101715094462613) (lf 1335360) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 1144014369366392878) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 1130538762238869612) (lf 16980353237) (lf 16980353237)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1008889885857529880) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 8265060189303468556360) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892455) (lf 8560181053094384680996) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 7379508363183486566428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449976937) (lf 8560262136579375169606) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230218758660702340) (lf 98959536488483) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 123155906297886) (lf 1548467) (lf 1548467)) (node (lf 119311441764505) (lf 1098986069003108379) (lf 119311441764505) (lf 119311441764505)) (lf 2056435)) (node (node (lf 1269899) (lf 1144024269602144328) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 1008922871206674478) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114603743) (lf 8560226075896518934540) (lf 17114603743) (lf 17114603743)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 1941675) (lf 7822338305145354944536) (lf 1941675) (lf 1941675)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911015) (lf 8560118003799113007142) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671480971) (lf 83567380529176) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 109961632350236) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 828752501791981604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679251) (lf 9445777915210640457808) (lf 7852679251) (lf 7852679251))) (node (node (lf 87421443301511) (lf 139646432993326) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 112155286831144) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 1130538759688732742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 122608365592719) (lf 1135023662652096579) (lf 122608365592719) (lf 122608365592719)) (node (lf 1035945575462789314) (lf 12080119860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141302345441489) (lf 6789077440436839301140) (lf 141302345441489) (lf 141302345441489)) (lf 3244321))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 138548666662936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879407054862) (lf 9372081019704308629600) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449976939) (lf 8560181064089500958776) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 734173611149213724) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 138548935098396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1130531060959739942) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 9445831971600308535400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 13087719478) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523358271) (lf 1008922871206674472) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1130537661385048152) (lf 1810525) (lf 1810525)) (lf 70927023841377)) (node (node (lf 1297071879068287000) (lf 17046986878) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 5973286981) (lf 8265096208204882935862) (lf 5973286981) (lf 5973286981)) (node (lf 1876163) (lf 8560181044298291658772) (lf 1876163) (lf 1876163)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 7895918115857467949080) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044953874766045380) (lf 1144030862041055296) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7852564517) (lf 7969741127546529169444) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 1134992876326158364) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1044920335231418382) (lf 16309199059) (lf 16309199059)) (node (lf 1040495) (lf 8707800059272789360708) (lf 1040495) (lf 1040495))) (node (node (lf 117110136283283) (lf 86865915412510) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416614552) (lf 1008893184392560670) (lf 12416614552) (lf 12416614552)) (node (lf 48934106603593) (lf 891820488761327684) (lf 48934106603593) (lf 48934106603593)) (lf 140204310192311)) (node (node (lf 101165338640532) (lf 138546787147840) (lf 101165338640532) (lf 101165338640532)) (node (lf 1663171) (lf 117653516058670) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 1153052355081388059) (lf 16980353181) (lf 16980353181)) (lf 3293443))) (node (node (node (lf 172037) (lf 3457359) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 8264952076524132401176) (lf 7046766631) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 9298113886230101524552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274535) (lf 8781587017975575740452) (lf 7047274535) (lf 7047274535))) (node (node (lf 1286285) (lf 3408255) (lf 1286285) (lf 1286285)) (node (lf 9002857884217955877012) (lf 8264961085922410414108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 1153002877058244628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449944145) (lf 8781695123058330501190) (lf 7449944145) (lf 7449944145))) (node (node (lf 47830836387863) (lf 109964249595944) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 4295344168) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 1153029267149291588) (lf 123709622493385) (lf 123709622493385)) (lf 114852675792889672658419804)) (node (node (lf 85837127663780156267462668) (lf 1008918477656555596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172896167502018) (lf 1144031961552699438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 9445804899425009385484) (lf 17114587295) (lf 17114587295)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 1941669) (lf 9371864807339775852568) (lf 1941669) (lf 1941669)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9076870068535266164902) (lf 8560181054193896308774) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026924173) (lf 918817891968114712) (lf 14026924173) (lf 14026924173)) (node (lf 135802505339063) (lf 112160655638556) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834291348) (lf 1044925283906158628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 9076870055333542608976) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 524328) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 1044949473161969744) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 112162266251316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564909264) (lf 7305739396888977145876) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3260709))) (node (node (node (lf 891803995751956615) (lf 3211625) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 92487031301390908245950482) (lf 711654506118758428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223437) (lf 138003205521435) (lf 6510223437) (lf 6510223437)) (node (lf 16040943787) (lf 9445669815625443835960) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 89620667170844) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 900806791724859422) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 1130537658029604902) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 9076897092324469669996) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 109964249595968) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 15033172008) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 1130533264412213352) (lf 6510321693) (lf 6510321693)) (lf 70927023611969)) (node (node (lf 319523) (lf 5829873772398985314328) (lf 319523) (lf 319523)) (node (lf 7047159881) (lf 9298167919530025418806) (lf 7047159881) (lf 7047159881)) (node (lf 1892547) (lf 8560262109091584475156) (lf 1892547) (lf 1892547)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 810731499300388888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 1144031961552699456) (lf 15772262603) (lf 15772262603)) (node (lf 15638241477) (lf 9445480653445977653284) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206980094170578948) (lf 3449251) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916265447589) (lf 900805692213280796) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 8781623064364780814404) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 954870333990141982) (lf 99516071190661) (lf 99516071190661)) (node (lf 1007677) (lf 8265042151815214858270) (lf 1007677) (lf 1007677)) (node (lf 48934106505241) (lf 936856485035114564) (lf 48934106505241) (lf 48934106505241)) (lf 1112522164304265398)) (node (node (lf 118759605084308) (lf 918844288233209928) (lf 118759605084308) (lf 118759605084308)) (node (lf 97926090784102505085681668) (lf 139646432968750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338079) (lf 1153059509691744372) (lf 6510338079) (lf 6510338079)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 7046897705) (lf 918817891968090136) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798631) (lf 8560262117887677497380) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638441930791) (lf 918820090991345692) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 1130522263792844822) (lf 121510599237829) (lf 121510599237829)) (node (lf 8657936465) (lf 9445804931310846591046) (lf 8657936465) (lf 8657936465))) (node (node (lf 47832447049751) (lf 1335336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 954862082686615592) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638552) (lf 972886381565771846) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304224719085)) (node (node (lf 990878240020267148) (lf 13691805772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 16912449582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657838169) (lf 8781388847497343172622) (lf 8657838169) (lf 8657838169)) (lf 3326231))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 15906152589) (lf 9298113859841822457880) (lf 15906152589) (lf 15906152589)) (node (lf 5436399631) (lf 138552693194836) (lf 5436399631) (lf 5436399631)) (node (lf 13282128667113555558440) (lf 9003056034351061729318) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 1008895936929988632) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 116558702215196) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 828753601303609382) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 8781695132953935151192) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 1144013269854871604) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 954873077803057192) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 1130534362313244752) (lf 2056415) (lf 2056415)) (lf 141304358953151)) (node (node (lf 6509813789) (lf 15033172035) (lf 6509813789) (lf 6509813789)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 827459) (lf 8707691946493453205524) (lf 827459) (lf 827459)) (lf 3211559))) (node (node (node (lf 1188989885655072772) (lf 3285391) (lf 1188989885655072772) (lf 1188989885655072772)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 1130512367516958732) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478797) (lf 9076861034940148318264) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772715033) (lf 86865713938462) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164807) (lf 1130511270958104632) (lf 135804116164807) (lf 135804116164807)) (lf 69826975260759)) (node (node (lf 5972893719) (lf 116561319460928) (lf 5972893719) (lf 5972893719)) (node (lf 17114325151) (lf 1144052852273938472) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1130538761970434152) (lf 8389369933) (lf 8389369933)) (lf 8657838145)) (node (node (lf 1368227) (lf 7526974227183351070744) (lf 1368227) (lf 1368227)) (node (lf 119311039013063) (lf 1008916274136809536) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 9445804903823055896596) (lf 1925283) (lf 1925283)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 711652306692849688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 1008918473160097856) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726437) (lf 8781532967083465801750) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 85766202261532) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 7969885260326791331908) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840614172431630340) (lf 10940022812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 8264952079822667284510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1130531062167699512) (lf 135804116066455) (lf 135804116066455)) (lf 13798700558169410289718)) (node (node (lf 466969) (lf 123151745310784) (lf 466969) (lf 466969)) (node (lf 1597507) (lf 900819985864507438) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 1108015258624950299) (lf 16980386013) (lf 16980386013)) (lf 141304291885280))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 1008889885857480728) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928551710789) (lf 17046683712) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547845) (lf 7674728330355460833316) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 134702859460773) (lf 1134992876326207516) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 1130522263658627092) (lf 48933972254741) (lf 48933972254741)) (node (lf 17047609578) (lf 8707800060372300988486) (lf 17047609578) (lf 17047609578))) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007659) (lf 116558836432926) (lf 1007659) (lf 1007659)) (node (lf 12691792317210304249880) (lf 1130531062973005892) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1040507)) (node (node (lf 1286299) (lf 1135017065582231619) (lf 1286299) (lf 1286299)) (node (lf 112713432342661) (lf 13690830894) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 8781478918390379118604) (lf 778271) (lf 778271)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 1925291) (lf 7822320290746845429784) (lf 1925291) (lf 1925291)) (node (lf 130306960629957) (lf 116561923440716) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257831) (lf 9445804912619148918820) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080497675) (lf 89620398538776) (lf 2080497675) (lf 2080497675)) (node (lf 93694038668630720082395158) (lf 1134992876326354972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1153006726825377814) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657395038865129552) (lf 8781623070961850581072) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 87421443301523) (lf 548910) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056347) (lf 963870381587218472) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 1071965571220619334) (lf 761931) (lf 761931)) (lf 9445872513900345000124)) (node (node (lf 2080563215) (lf 1008922877850550356) (lf 2080563215) (lf 2080563215)) (node (lf 98531217821732469624815622) (lf 918833285130879028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 9076861011850404134926) (lf 123709890961617) (lf 123709890961617)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 123155503644696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879407054918) (lf 139652339056726) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15638249672) (lf 7305793459875714990136) (lf 15638249672) (lf 15638249672))) (node (node (lf 82814444134824463330082835) (lf 1134990677303123992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 123155772080156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130517866820010022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 9445795942803289505896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7895918115861830975622) (lf 1008906378532118582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592311) (lf 1008918473160097832) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054)) (node (node (lf 6509797401) (lf 16912769148) (lf 6509797401) (lf 6509797401)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 8781532965983954173972) (lf 1892581) (lf 1892581)) (lf 3457327)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 711652308303462424) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044949476249747652) (lf 963886874261880896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852630117) (lf 9445804904922567524374) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3228021) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 963856087935942684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718215763) (lf 882783600545136654) (lf 7718215763) (lf 7718215763)) (node (lf 1135037413930598604) (lf 9445624786226239815748) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 89620801191966) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717040857240) (lf 918821190502973470) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 1130538758749208632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805995245751)) (node (node (lf 119307280507029) (lf 548928) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 109955995140142) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 1153059509154873452) (lf 14832803997) (lf 14832803997)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 10200924184) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 7969930278730879074340) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657952877) (lf 8707836089169320017990) (lf 8657952877) (lf 8657952877))) (node (node (lf 7822230220957683957892) (lf 4295295011) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 9298167906335885885470) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 1130537660042870852) (lf 123709622509769) (lf 123709622509769)) (lf 2056427)) (node (node (lf 1286173) (lf 954875276826345539) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 14227767342) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321375) (lf 8560262104693537964044) (lf 15101321375) (lf 15101321375)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3211609) (lf 13221666949) (lf 13221666949)) (node (lf 11476967565) (lf 7896125281440327368728) (lf 11476967565) (lf 11476967565)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781959) (lf 8781478932684030279718) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 107212584779800) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669491) (lf 9298059818845317169180) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 891802896575283236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 9003074071839315427408) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985504407) (lf 98960543318068) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575901) (lf 116553870213160) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 1153030366660919366) (lf 1827037) (lf 1827037)) (lf 70927023792239)) (node (node (lf 855771350710796430) (lf 1144030862041055299) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 963880284776317062) (lf 1135006070465888308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 8781325800401094754324) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3277089))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 139648178307096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879407022094) (lf 139654889193596) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16040960235) (lf 8560226100085774745656) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 139648446742556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 1130533259983028262) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 9445840978799563292776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551422750854) (lf 1135007169977540662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 14227767336) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1130538760896692312) (lf 6510321749) (lf 6510321749)) (lf 70927023841345)) (node (node (lf 1297089471254331416) (lf 17046683715) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 7047028805) (lf 116560447045686) (lf 7047028805) (lf 7047028805)) (node (lf 1876131) (lf 9445624759837960749076) (lf 1876131) (lf 1876131)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 86871619387416) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1008923970718318656) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1144000075715117084) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130531059349127182) (lf 14295916691) (lf 14295916691)) (node (lf 8523735087) (lf 8781587035567761784900) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657349) (lf 107212987432990) (lf 86321931657349) (lf 86321931657349)) (node (lf 499763) (lf 10603724830) (lf 499763) (lf 499763)) (node (lf 48934106603545) (lf 891820486613844036) (lf 48934106603545) (lf 48934106603545)) (lf 1144050111280365782)) (node (node (lf 118757524684948) (lf 139646432968739) (lf 118757524684948) (lf 118757524684948)) (node (lf 1728707) (lf 123151745286190) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 1153059509289091182) (lf 6510338135) (lf 6510338135)) (lf 3350935))) (node (node (node (lf 303109) (lf 3490127) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 98966247473176) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 9371900862525073948744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 9002947946860493013028) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758603405) (lf 3441023) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424645268) (lf 100066027552796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 1153059503249293332) (lf 119311307530437) (lf 119311307530437)) (node (lf 8657952849) (lf 9445777909713082318918) (lf 8657952849) (lf 8657952849))) (node (node (lf 47832447000599) (lf 112161125400616) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 109955994992680) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 1153059506470518852) (lf 123709622493337) (lf 123709622493337)) (lf 114852675792889672658288700)) (node (node (lf 103914386137229) (lf 1008918473160097859) (lf 103914386137229) (lf 103914386137229)) (node (lf 7822338331541218279556) (lf 15033172014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 6789140487533087719438) (lf 1843297) (lf 1843297)) (lf 3277077))) (node (node (node (lf 122887) (lf 3391835) (lf 122887) (lf 122887)) (node (lf 1548429) (lf 7896161310237346398232) (lf 1548429) (lf 1548429)) (node (lf 5436432455) (lf 117661971955796) (lf 5436432455) (lf 5436432455)) (node (lf 1908841) (lf 8781587019075087368230) (lf 1908841) (lf 1908841))) (node (node (lf 1712271) (lf 954846689523949592) (lf 1712271) (lf 1712271)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1071946881670430756) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 9445804936808404729936) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 138546787123240) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1130531063778312272) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982)) (node (node (lf 8191210140077751713934) (lf 1135024762163740739) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 117659824472116) (lf 1646665) (lf 1646665)) (node (lf 1153045214430691536) (lf 7674674278363839266836) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309861))) (node (node (node (lf 2751668229) (lf 3260777) (lf 2751668229) (lf 2751668229)) (node (lf 12282405043) (lf 6641539521041959993372) (lf 12282405043) (lf 12282405043)) (node (lf 663629) (lf 138005084799003) (lf 663629) (lf 663629)) (node (lf 9224444023324234301610) (lf 9002983986652628320312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 85766403784732) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813337) (lf 918821190502776862) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1130538757541249062) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298262528114529304756) (lf 9445840980998586548332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945346069) (lf 112161125400640) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 1135030259721961512) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1071984265065775208) (lf 6241820749) (lf 6241820749)) (lf 8658067553)) (node (node (lf 352291) (lf 702645107438092312) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 138550679928886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892515) (lf 8781695095570539806740) (lf 1892515) (lf 1892515)) (lf 3211577)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 83567179005976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 15033172032) (lf 13758980235) (lf 13758980235)) (node (lf 15638241445) (lf 7674674287159932289060) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006482449645572) (lf 3187075) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103916265447573) (lf 918820090991198236) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 1130504671472320532) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735087) (lf 8781695121958818873412) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235077) (lf 1008895937332641822) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 1130517868833275972) (lf 53332287332425) (lf 53332287332425)) (lf 1144050110474928310)) (node (node (lf 237595) (lf 954873085252239432) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 963880277192015918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 1153056754939986038) (lf 778327) (lf 778327)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 954846689523925016) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 138551887888456) (lf 130305886871693) (lf 130305886871693)) (node (lf 6912794663) (lf 8781695104366632828964) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 734172511369134104) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 954848888547180572) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 1130531059885998102) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657395038999380072) (lf 9445831952908610863174) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 84022336846697872777953286) (lf 1597480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466523) (lf 963869282075574312) (lf 1466523) (lf 1466523)) (node (lf 977398781112287384) (lf 1130522267014070342) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304224653533)) (node (node (lf 990895282651873428) (lf 1144026463994478659) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 17046683694) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095537232) (lf 8781397854696597929998) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877562298508) (lf 9371900836136794882072) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 6376005647) (lf 139652204838996) (lf 6376005647) (lf 6376005647)) (node (lf 128108541542600) (lf 9445777892120896274470) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 8265105201110486532124) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 1130504672680280102) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 9445777919608686968920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 100066497396790) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548445) (lf 963880277192015912) (lf 1548445) (lf 1548445)) (node (lf 1826971) (lf 1130537660848177232) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 4362330137) (lf 15033983072) (lf 4362330137) (lf 4362330137)) (node (lf 57729796874311) (lf 138550545711156) (lf 57729796874311) (lf 57729796874311)) (node (lf 827427) (lf 8781478922788425629716) (lf 827427) (lf 827427)) (lf 3260711))) (node (node (node (lf 1188989886728814596) (lf 3375473) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 16308953267) (lf 86871887822876) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1130517865075179532) (lf 5436448841) (lf 5436448841)) (node (lf 7315693645) (lf 9445795916415010439224) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801187861) (lf 963856087936163868) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 1008893184392413214) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 1130512370469748792) (lf 118211661586583) (lf 118211661586583)) (lf 65428660084791)) (node (node (lf 204821) (lf 117653516083264) (lf 204821) (lf 204821)) (node (lf 139650796011678) (lf 98960341893166) (lf 139650796011678) (lf 139650796011678)) (node (lf 6241755165) (lf 1153049058358591592) (lf 6241755165) (lf 6241755165)) (lf 141304359002337)) (node (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 13422362688) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 7674584207470803320854) (lf 1990851) (lf 1990851)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 711652307095502872) (lf 12148056197) (lf 12148056197)) (node (lf 128107668971721) (lf 13690830912) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 8781587010278994346006) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 900805692213231644) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 1153059502712422412) (lf 15101206729) (lf 15101206729)) (node (lf 16980484325) (lf 8560181070686570725444) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840616371656237060) (lf 10469531676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511056563710617518104) (lf 98966650126366) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002144061571270) (lf 1130533261190987832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 113039213249465437307715638)) (node (node (lf 729113) (lf 123158389325888) (lf 729113) (lf 729113)) (node (lf 565315) (lf 1008906378532012078) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 1108015261108060268) (lf 15101304989) (lf 15101304989)) (lf 17249059040))) (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 10200875032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 1144052852273938496) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 8781532974780047196196) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 134702859460757) (lf 1144000075715166236) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 1130531059751780372) (lf 64327403610133) (lf 64327403610133)) (node (lf 17047609574) (lf 8781587036667273412678) (lf 17047609574) (lf 17047609574))) (node (node (lf 7822122132367603810436) (lf 13087522846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558540946620442) (lf 117658348077086) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 1130533261996294212) (lf 123709622509781) (lf 123709622509781)) (lf 2072827)) (node (node (lf 1302683) (lf 1135017070347386952) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 1144026463994478638) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523603999) (lf 7674737324360576057356) (lf 8523603999) (lf 8523603999)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 1400997) (lf 7896107267041817853976) (lf 1400997) (lf 1400997)) (node (lf 130305886822541) (lf 9298113888429124780108) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577847527) (lf 9445831934216913190948) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154370575) (lf 83567380381720) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 1144000075715313692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1153059503383511062) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 8707908152260916215888) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834835) (lf 1597486) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150015983770) (lf 12214255656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 1130534361642156102) (lf 761883) (lf 761883)) (lf 9445872513899808129212)) (node (node (lf 86441664369572064459407374) (lf 14227767363) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 127008023060679) (lf 954862082686713908) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474265) (lf 9445795893325266255886) (lf 141302345474265) (lf 141302345474265)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 9298167903037351002136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322848423588385046542) (lf 138553498501216) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15638233288) (lf 8560172056890246201400) (lf 15638233288) (lf 15638233288))) (node (node (lf 10134659219) (lf 1144003925751349272) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298167905236374257692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1130522264866586662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 9076870068527682142312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551489900690) (lf 12215148598) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592303) (lf 13690830888) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 1130533263338471512) (lf 1663131) (lf 1663131)) (lf 2105473)) (node (node (lf 6510092317) (lf 16912449603) (lf 6510092317) (lf 6510092317)) (node (lf 5436416069) (lf 109963377180726) (lf 5436416069) (lf 5436416069)) (node (lf 1925349) (lf 9445615752638705991700) (lf 1925349) (lf 1925349)) (lf 3522863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841275035655) (lf 7526983234382605828120) (lf 25841275035655) (lf 25841275035655)) (node (lf 1044953874296258756) (lf 14227767360) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 1008892084880736284) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1130511268139532302) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 7969930296323065118788) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 810734798842003486) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 954849988058808350) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777753) (lf 1153059505665212472) (lf 1777753) (lf 1777753)) (lf 140204310323415)) (node (node (lf 119309428007063) (lf 1597504) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 112155286831150) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1130537662861443182) (lf 16980353229) (lf 16980353229)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 1134990677302951960) (lf 3825541159) (lf 3825541159)) (node (lf 59928551661581) (lf 9371864833728054919240) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986815079) (lf 8560226089090658467876) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 9002857885867424759956) (lf 98966515908636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 1153002877057458196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7449976913) (lf 8781623065464292442182) (lf 7449976913) (lf 7449976913))) (node (node (lf 7822230220957885309060) (lf 10939269160) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548443) (lf 138549069316126) (lf 1548443) (lf 1548443)) (node (lf 123709622509721) (lf 1130538759554515012) (lf 123709622509721) (lf 123709622509721)) (lf 2072701)) (node (node (lf 1946329101) (lf 954875284275494988) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311429) (lf 14362001454) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587351) (lf 9445777877827245113356) (lf 17114587351) (lf 17114587351)) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 1548453) (lf 112160387203096) (lf 1548453) (lf 1548453)) (node (lf 8707854109071898132620) (lf 9371954907919625748556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781927) (lf 9445561719338782097446) (lf 16577781927) (lf 16577781927))) (node (node (lf 86871016292486) (lf 900827138058944536) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091751) (lf 9371846795140289593372) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 936838892849070116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 9076861048134287851600) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 954870335466537012) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389140541) (lf 117653516058664) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 1153059506604736582) (lf 1810643) (lf 1810643)) (lf 115457138711704186634747998)) (node (node (lf 999886538786652302) (lf 14362632278) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 109963242962996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942040) (lf 6789140490831622602772) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 9372080980121890029592) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 137998775836694) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 8707800052675719594040) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 89620666974236) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9372080982320913285148) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1071947981182058534) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 9076870070726705397868) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 109955995140131) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 14362001448) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1153040262265569368) (lf 6510321741) (lf 6510321741)) (lf 8658083937)) (node (node (lf 1297089473536032792) (lf 17047249022) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 5973352521) (lf 117659958689846) (lf 5973352521) (lf 5973352521)) (node (lf 1925351) (lf 8781587009179482718228) (lf 1925351) (lf 1925351)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 9297870665461944008728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 630859) (lf 14362001472) (lf 630859) (lf 630859)) (node (lf 15906709733) (lf 8781397866791225835556) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3309943) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573477) (lf 819740897712652316) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 1130534357884059662) (lf 14430134419) (lf 14430134419)) (node (lf 909359) (lf 9445669822222513602628) (lf 909359) (lf 909359))) (node (node (lf 99516339658901) (lf 918821190502998046) (lf 99516339658901) (lf 99516339658901)) (node (lf 499755) (lf 1134993975837982750) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (lf 1144050111280365750)) (node (node (lf 972878684850667668) (lf 139648916504640) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 524334) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 1130538762775740532) (lf 794719) (lf 794719)) (lf 3449251))) (node (node (node (lf 565253) (lf 3539279) (lf 565253) (lf 565253)) (node (lf 57728185999397) (lf 8264961083723387158552) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082885) (lf 117661166649416) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927719) (lf 9076734923155465437220) (lf 7449927719) (lf 7449927719))) (node (node (lf 1679501) (lf 3473791) (lf 1679501) (lf 1679501)) (node (lf 1499191) (lf 9297978754052024352796) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1130494776001740822) (lf 134704738771155) (lf 134704738771155)) (node (lf 8657936489) (lf 9076861042636729712710) (lf 8657936489) (lf 8657936489))) (node (node (lf 47830836371475) (lf 112163272884264) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564827) (lf 123151745138728) (lf 1564827) (lf 1564827)) (node (lf 119311307448473) (lf 936857584546742342) (lf 119311307448473) (lf 119311307448473)) (lf 114852675792889672121417788)) (node (node (lf 121506572181645) (lf 1008918479804039244) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 1135030259721961518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 7674584203072756809742) (lf 6510338137) (lf 6510338137)) (lf 3162391))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 1941693) (lf 8265096191712208519192) (lf 1941693) (lf 1941693)) (node (lf 6376005703) (lf 9298122900026426048596) (lf 6376005703) (lf 6376005703)) (node (lf 57731139051561) (lf 8560262118987189125158) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1712269) (lf 954870333587488792) (lf 1712269) (lf 1712269)) (node (lf 135802102669479) (lf 9371864809538799108124) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1153011674963247140) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 9445831958406169002064) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548469) (lf 139646432968744) (lf 1548469) (lf 1548469)) (node (lf 1827027) (lf 1130533262801600592) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718)) (node (node (lf 2080612377) (lf 1144031961552699459) (lf 2080612377) (lf 2080612377)) (node (lf 44535120453701) (lf 123157382692916) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 7969822183543728963604) (lf 843877) (lf 843877)) (lf 3326245))) (node (node (node (lf 4899282969) (lf 3309929) (lf 4899282969) (lf 4899282969)) (node (lf 12148170899) (lf 711654507326717980) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 1130484879725854732) (lf 663625) (lf 663625)) (node (lf 1941613) (lf 8781695115361749106744) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 107212853215260) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558569) (lf 1008893184392364062) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 1153012774474874918) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 9445831974898843418734) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 204823) (lf 112155286855744) (lf 204823) (lf 204823)) (node (lf 12819292319) (lf 16912449576) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (lf 8658067521)) (node (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 119310502125765) (lf 139650191573046) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 9445777882225291624468) (lf 1990891) (lf 1990891)) (lf 3277113)))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 900803493189976088) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053954476615417994) (lf 1135030259721961536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413))) (node (node (lf 1207006483456303114) (lf 3219847) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 101716973625493) (lf 963856087935991836) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 1130511268542185492) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654017663206) (lf 9445777908613570691140) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117110136316053) (lf 1008893184392585246) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 8265060166213724373022) (lf 516139) (lf 516139)) (node (lf 53332287332377) (lf 972885277557686299) (lf 53332287332377) (lf 53332287332377)) (lf 9372058511608756486326)) (node (node (lf 253979) (lf 963880284506996808) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1008916274136809518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604055) (lf 1153059509825962102) (lf 8523604055) (lf 8523604055)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 3154468875) (lf 963853888912883736) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301381) (lf 139651399532616) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927463) (lf 9003056033251550101540) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758603405) (lf 878287699444989976) (lf 13758603405) (lf 13758603405)) (node (lf 65424767508519) (lf 963856087936139292) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 1130533258909286422) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657385143260479568) (lf 9445840960107865620550) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 84023517438318590189256710) (lf 139648916504616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056371) (lf 1008905279020367912) (lf 2056371) (lf 2056371)) (node (lf 1008925627905540248) (lf 1044943975603830854) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139104664527037)) (node (node (lf 990895282651873420) (lf 1144026468625399884) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5839069255) (lf 1144052852273938478) (lf 5839069255) (lf 5839069255)) (node (lf 123710025179345) (lf 8560117990604973473806) (lf 123710025179345) (lf 123710025179345)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 117657945423896) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747471) (lf 9372081013107238862932) (lf 7449747471) (lf 7449747471)) (node (lf 15638249700) (lf 9076861025044543668262) (lf 15638249700) (lf 15638249700))) (node (node (lf 5570207763) (lf 10939990040) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 117658213859356) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1130511269750145062) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724904574675183108148) (lf 9076861052532334362712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782210711) (lf 900819991971561526) (lf 118209782210711) (lf 118209782210711)) (node (lf 2072765) (lf 13422362664) (lf 2072765) (lf 2072765)) (node (lf 1728715) (lf 1130538760359821392) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334)) (node (node (lf 6509813785) (lf 1135030259721961539) (lf 6509813785) (lf 6509813785)) (node (lf 5436416071) (lf 139650057355316) (lf 5436416071) (lf 5436416071)) (node (lf 843843) (lf 9002839851673342902292) (lf 843843) (lf 843843)) (lf 3309863))) (node (node (node (lf 9740205152083657146372) (lf 3408241) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 8929043885775664726162) (lf 9297870667660967264284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1130522263121756172) (lf 6510223437) (lf 6510223437)) (node (lf 8389501005) (lf 9445804923614265196600) (lf 8389501005) (lf 8389501005))) (node (node (lf 83417800140907063963435012) (lf 963877533110681628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 10603577374) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 1130517868027969592) (lf 135804116164759) (lf 135804116164759)) (lf 69826975031351)) (node (node (lf 3825410069) (lf 117660831105088) (lf 3825410069) (lf 3825410069)) (node (lf 4362575929) (lf 1008905279020367918) (lf 4362575929) (lf 4362575929)) (node (lf 8389369885) (lf 1153059508886437992) (lf 8389369885) (lf 8389369885)) (lf 141304291885280)) (node (node (lf 1466531) (lf 85772107743256) (lf 1466531) (lf 1466531)) (node (lf 128107668906183) (lf 1135017065582231616) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990819) (lf 8781388851895389683734) (lf 1990819) (lf 1990819)) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 6641539518842936737816) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769540) (lf 1135019264605519936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 8781695096670051434518) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 918820090991149084) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 738675560569667598) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906676941) (lf 8707755023276515573828) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107974297) (lf 100066161770526) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 1130534360702631992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204310421719)) (node (node (lf 5973155865) (lf 524323) (lf 5973155865) (lf 5973155865)) (node (lf 581699) (lf 12214255662) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 1108015258960576620) (lf 14832804045) (lf 14832804045)) (lf 17249042656))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 954846689523777560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 7674737337554715590692) (lf 15369543845) (lf 15369543845))) (node (node (lf 10537246859) (lf 3473789) (lf 10537246859) (lf 10537246859)) (node (lf 134702322458773) (lf 810733699129049116) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045589) (lf 1130533258775068692) (lf 64327672045589) (lf 64327672045589)) (node (lf 139654017663206) (lf 9445669823322025230406) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822230220957885309074) (lf 1134993975838007326) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564861) (lf 9371909846634584522782) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 1130534361507938372) (lf 119311441764553) (lf 119311441764553)) (lf 2089211)) (node (node (lf 1269907) (lf 1144024267454660680) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 963886874261880878) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321431) (lf 8560181039900245147660) (lf 15101321431) (lf 15101321431)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 1400973) (lf 109961363914776) (lf 1400973) (lf 1400973)) (node (lf 8707854109071898132676) (lf 9371900864724097204300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911047) (lf 7674674288259443916838) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 89620398735384) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107957927) (lf 8265042150715703230492) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 747687708499165220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 8781695128555888640080) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879251) (lf 138546787147822) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 109955995140136) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 1130537660177088582) (lf 778323) (lf 778323)) (lf 9335178535360133824700)) (node (node (lf 105014031999119) (lf 14228676692) (lf 105014031999119) (lf 105014031999119)) (node (lf 118210990497927) (lf 1008905279020466228) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474257) (lf 9445804900524521013262) (lf 141302345474257) (lf 141302345474257)) (lf 3211553))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 11142328842320922066958) (lf 9371954879332323426328) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920481182422974478) (lf 139653010145376) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1925227) (lf 8781532985775163473976) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 1143997876692082712) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9371954881531346681884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1044926383417786406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9445804950002544263272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592287) (lf 1144026463994478632) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 1130534362850115672) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8658083965)) (node (node (lf 6510092313) (lf 16913031292) (lf 6510092313) (lf 6510092313)) (node (lf 57730333745221) (lf 112162400469046) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990885) (lf 7674737328758622568468) (lf 1990885) (lf 1990885)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 7822131139562495524888) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874766045382) (lf 1135023662652096576) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7852564549) (lf 7674593222366639472676) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 10469310492) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1130522263255973902) (lf 14430150867) (lf 14430150867)) (node (lf 8523735147) (lf 8560226106682844512324) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670547) (lf 89620801388574) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416630936) (lf 963857187447767070) (lf 12416630936) (lf 12416630936)) (node (lf 53332287348821) (lf 891820483057057819) (lf 53332287348821) (lf 53332287348821)) (lf 140204310323383)) (node (node (lf 119309428007061) (lf 138549404860480) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 116553870213166) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1130538762373087342) (lf 14832738461) (lf 14832738461)) (lf 3260675))) (node (node (node (lf 106501) (lf 3440975) (lf 106501) (lf 106501)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 116561655005256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274567) (lf 8707800041680603316260) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 9002839869819446395028) (lf 819740898383806492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 1153006726691160084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657952873) (lf 8707908146763358076998) (lf 8657952873) (lf 8657952873))) (node (node (lf 1237015) (lf 109955994943523) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 139648580960286) (lf 2056381) (lf 2056381)) (node (lf 119311441666201) (lf 1153029265336860699) (lf 119311441666201) (lf 119311441666201)) (lf 70926889558125)) (node (node (lf 33537050976269) (lf 963882476215304259) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182341) (lf 1135024762163740718) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038111) (lf 9076861010750892507148) (lf 14967038111) (lf 14967038111)) (lf 3424531))) (node (node (node (lf 882795696851353733) (lf 3342681) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1351821) (lf 9298077831044803428376) (lf 1351821) (lf 1351821)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15503777959) (lf 8781532975879558823974) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171597) (lf 918823944382414872) (lf 1171597) (lf 1171597)) (node (lf 105015777091735) (lf 8265060165114212745244) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1130517866685792292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 9445795929609149972560) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 963869282075697204) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 123151745286184) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 1130522267685158992) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747966)) (node (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 8265060178308352278580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942032) (lf 7674584206371291693076) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 711654505716105244) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 137999849668635) (lf 5436448841) (lf 5436448841)) (node (lf 16040943819) (lf 8781587028970692018232) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 85766202220572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 86865713889310) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 1130534359494672422) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 9445804952201567518828) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1677910037) (lf 109955995164736) (lf 1677910037) (lf 1677910037)) (node (lf 4228243487) (lf 1135024762163740712) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 1153059507812696152) (lf 8389402717) (lf 8389402717)) (lf 8658083905)) (node (node (lf 303139) (lf 1144052852273938499) (lf 303139) (lf 303139)) (node (lf 7047094345) (lf 123157516910646) (lf 7047094345) (lf 7047094345)) (node (lf 1990887) (lf 9445669795834234535956) (lf 1990887) (lf 1990887)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9371657641756916432920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614411) (lf 1135024762163740736) (lf 614411) (lf 614411)) (node (lf 16443580645) (lf 9002758795676143108132) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932933) (lf 3342711) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322573461) (lf 85766202310684) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 1153059502846640142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523735147) (lf 8560262135479863541828) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525703317) (lf 954849988058832926) (lf 117108525703317) (lf 117108525703317)) (node (lf 499739) (lf 1144001175226941470) (lf 499739) (lf 499739)) (node (lf 53332287348761) (lf 936856480001851419) (lf 53332287348761) (lf 53332287348761)) (lf 1144050111280234678)) (node (node (lf 118759605084310) (lf 139646432993344) (lf 118759605084310) (lf 118759605084310)) (node (lf 46734412161093) (lf 138546787123246) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523620447) (lf 1153055655428358260) (lf 8523620447) (lf 8523620447)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 100065759117336) (lf 7046766629) (lf 7046766629)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798663) (lf 9445669804630327558180) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 9371765730346996776988) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1130504671606538262) (lf 134704470319301) (lf 134704470319301)) (node (lf 7315726417) (lf 9076870049835984470086) (lf 7315726417) (lf 7315726417))) (node (node (lf 47832446984211) (lf 123156241842216) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 900818886352863272) (lf 2056383) (lf 2056383)) (node (lf 123709622395033) (lf 1130517868967493702) (lf 123709622395033) (lf 123709622395033)) (lf 114852565098911132447113276)) (node (node (lf 846763051944411276) (lf 13690830915) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670170696942895236) (lf 1144037459110920238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510288977) (lf 8560027918612425900046) (lf 6510288977) (lf 6510288977)) (lf 3277079))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 1941645) (lf 116558433779736) (lf 1941645) (lf 1941645)) (node (lf 7449747527) (lf 9371954912317672259668) (lf 7449747527) (lf 7449747527)) (node (lf 7047028777) (lf 8781695105466144456742) (lf 7047028777) (lf 7047028777))) (node (node (lf 13959807116) (lf 963877532842246168) (lf 13959807116) (lf 13959807116)) (node (lf 135802102669463) (lf 8265096193911231774748) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1153059504323035172) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 9445840965605423759440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 918844280247222312) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 1071971067906097179) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 4362330141) (lf 15033720928) (lf 4362330141) (lf 4362330141)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 8560117993903508357140) (lf 942181) (lf 942181)) (lf 3162407))) (node (node (node (lf 1188972293469028356) (lf 3342697) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 16308936883) (lf 7526983236581629083676) (lf 16308936883) (lf 16308936883)) (node (lf 794705) (lf 882790748511567884) (lf 794705) (lf 794705)) (node (lf 7315742797) (lf 9445777902016500924472) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 918820090991370268) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 10603528222) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415255) (lf 1153059504457252902) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 9445840982098098176110) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 116553870237760) (lf 3825410071) (lf 3825410071)) (node (lf 17114325175) (lf 17046683688) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1130537662458789992) (lf 6241820701) (lf 6241820701)) (lf 70926889394241)) (node (node (lf 1351843) (lf 7379400274593406222360) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 918844280247222336) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 9076861015148939018260) (lf 1925315) (lf 1925315)) (lf 3309881)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 100066766635142) (lf 918817891967893528) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 1144037459110920256) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 8781478931584518651940) (lf 15906676933) (lf 15906676933))) (node (node (lf 1207006483456303108) (lf 3375485) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 134702591025317) (lf 1008892084880785436) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 1130512368053829652) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654017663206) (lf 9076861041537218084932) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 1008913529518686238) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 112160789856286) (lf 516123) (lf 516123)) (node (lf 12691760790363645214744) (lf 1130522266879852612) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2056315)) (node (node (lf 221203) (lf 13422362691) (lf 221203) (lf 221203)) (node (lf 117111747322053) (lf 13422362670) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 6789068428839538032652) (lf 6376054815) (lf 6376054815)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 1008889885857677336) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323589) (lf 9372081006510169096264) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577798375) (lf 9445777891021384646692) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 711652308504789016) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 1008892084880932892) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 1130534358420930582) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657395038999380048) (lf 8560262142076933308496) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 84023517546404981246148614) (lf 10939269166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1400987) (lf 12080021544) (lf 1400987) (lf 1400987)) (node (lf 1008925627771322520) (lf 1130531063107223622) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 9445872513900345131228)) (node (node (lf 8117414155484147122316) (lf 963886874261880899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912811079) (lf 8264961099116549947444) (lf 6912811079) (lf 6912811079)) (node (lf 141302345490649) (lf 8781587005880947834894) (lf 141302345490649) (lf 141302345490649)) (lf 3408159))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 9298122867041077215256) (lf 34637770711055) (lf 34637770711055)) (node (lf 5033746447) (lf 123159664394326) (lf 5033746447) (lf 5033746447)) (node (lf 128108541542600) (lf 9445795906519405789222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570224147) (lf 10201096216) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 9298122869240100470812) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1130512369261789222) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 9445831962804215513176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 918834384642531382) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091037) (lf 1135017065582231592) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 1153059507275825232) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 6510092319) (lf 1144037461594194016) (lf 6510092319) (lf 6510092319)) (node (lf 5973286983) (lf 12214337590) (lf 5973286983) (lf 5973286983)) (node (lf 843811) (lf 9076626827968315326484) (lf 843811) (lf 843811)) (lf 3326247))) (node (node (node (lf 1188989886728962054) (lf 3457393) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 1482805) (lf 85764994301980) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1130531059214909452) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 9445831945212029468728) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83418980732527781374738436) (lf 1008895937198424092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638497305) (lf 1144001175226794014) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804653068487) (lf 1130522266074546232) (lf 135804653068487) (lf 135804653068487)) (lf 13798732086116386390102)) (node (node (lf 5972893717) (lf 123151745286179) (lf 5972893717) (lf 5972893717)) (node (lf 8657575993) (lf 12080021550) (lf 8657575993) (lf 8657575993)) (node (lf 15101305045) (lf 1130534364192292972) (lf 15101305045) (lf 15101305045)) (lf 17249059068)) (node (node (lf 10773132748219717271556) (lf 9297861658262689251352) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 119311039013061) (lf 1144024264971190336) (lf 119311039013061) (lf 119311039013061)) (node (lf 8929278100447367282850) (lf 8781397859094644441110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c27a4c06b1c1e01b4713863b07be0e1c0328db502b601441bc818509e301fc3d287ff103e0f0c23084d51c6238d43228f490e3913b627884ed0acd418e25e80b11f8141860c2807ea0bf17d4375505d870a183c250839ca0b701bc78a50598a52123c28450578d9a188c2ff505589460e7278fc38d1e3d414e02a813f000a01f2828c2c12075413e1e983f50cb2181c711504d806600bc6d0504b870e0f0c09e90371035412631b84e10785411e8118059208b21d403e82e990ba1e8a173c2e706620ba202dc05b038604f27e3c1ef1f8d410e37582770ddd40ee0f8903aa08313d41e7503f801e058a81ec1f1045a085c7f7807ca07718c402f8218a0730e3c1e4503790f21eda159c06907990abe1598329055d40d62bf90338b4e172a7acc06f1eb140c60a685af0a1140be08b858b099540b627983c8a05710040b4c6190cb505960b4801b02c940a651983011791409e36d8ad88deb15fc29885ca8ddf1bd42f386ee815300840548f2ca04b172c2d4877f0ba1408e3178658a0431b3431186eca03f0cb419385ab03a140761ba82269cdb03940b14e6b9cd639bc3548e6c9e2f09a43918f16a0371ffc43b501981ca04a280bc7270e4a1e0238dc6cd0de11c5e38b85ef0e353ce60d28f390acd404608790108ba70e342bf8581077117462e9854b0ba1405645c87fd864a202c3fe42c5858a22cc3f7c8990fdd404e32287570e2940462c58efaa01f1c5438982df0a0d403616b8506837b068c0de500b8b56172a36bc4910dad222640c889d111140260fd82410055401e3ab8784a00b022c20e5003857a0862800c01d0bfd3ffe3ad869e9ffb0e341da801108393fee1c3806307851f463e8888d90f222327fcc27306893fde02581249feb07e432485fe9fe707c40ba82c100ee3fc610c8fef8d4a1e6a7f6c0ed09da125a3e7c7cf1fd722743ce4fe98d4a21ba7f3c81711361e6a7f2c4ab114a20ee44c883a9fc717fc39486d10acd3f86201865a9fbf18f432e4fdd8a621e1a7edc47714453f661b283809faf15bc3984fd5870a0e6a7e9c89b102d3f462a9856508913f3e15e8b40840307bc1004dc982f605d40c18dc88e631c843984fc98e523f227e6c3850c0e0f8c1cd4fcb84920d127e4c6cf0acd3f1e1418609007a080a7e2c60707ce19623f8c3030fae226c3f84fc38dd21d0a7e0c0e502493efe0e78fbd86f21a8a7ddc4150ada10c27dcc5b106f21d82791c3751e453ede2c3839f08913ed639385ad0e221d7a7d9c6e50dbe17fa0e7c1a5039d3ec62b5851b0b753c262bc867d1e11307e7d88c1f0ece30727d8c76f0eea31a23a2c58d0e893ebe23b876d0d223b4a096c7250e861d14366861d0bfd049e093801302593eb602583b28f1b00343c6878a9f5719bc20e4fa780da3e9a7d4cf0510bd3e9e1c785030c960f427d2c61907613e8e30482009f4307e47d04a43871e290a7d0c2d30449130627983ce896f12dc26085669f3f07e432182229f3b0b7c7be4f9b89320eda7ccc7030bae19627cbc6170cb93e562c3844c9f27012c26281288fe73dfc3f94f91913621ba7c7c0e502cd1d8e39387628feb21e43fa4f7b871e3dea7c6c38d03ee01340154f8b891e159a7c4c29505460d123f5c3f71eed110e30f84430771001e00380010fd53e1e44e87b09f0b3dfc4384f838c4e01341da4f8190ba204a3f5c1030fd6147a7bfc89d0f9d3df636687189ef713d41fc83ca9ef30fec7bbc6411ee1290e27a83f9079d1f562518a428f271e4c3ea409183520242426c87910993dd61c783ca9ee30e3c1e64f15871e3dc23e0c7970f8120c678a88309ee71c9c11386490c9a1d8a7b8c64f07993dbe32682249edb07e41134f6b88fe172a77fc5851dfd3da61ad81ba9ecf0484087802a9ecb042c08d802a8377162c0dd4f638b0e13227b0c38f07a13d7e1c7864f07a1212e0fc8f588f5322443d4482b915e20aa3d9c8790f651fae42587b08f331e643f54f5d8e4a1d127adc89d101d3d663278224908322bc42047978f2e20c27abc8a110c11e563ca88449e9f068c7a74f55902621743e94f53901e212e44e884a9e03163c7804f4f8b223d3a7a8c80f113a21c27a7c35f03791afe45686be9e9b1fa444c88a48ccb178c38a46638cc6178c3324f4b8bde3d262fa869c9e8f178c2f2869c915b22b4457887a90ff1e5c43f4f459e0a227a7a1c7230b421a443a64f4183f607f41a24f3f8e4a0d7434487469e4f1c847934f3d83260a3c0cb4f2986c63ca23ddc8a30f753cee79883809e7303b40e74f3787220e4c2b34f358912139a783c0bb040a096a361cf070d853cce1a6834b15953cc645088029e5f0d5c08a8efa9e5b06f40dc835702513cae134832105893ca613782c49e4f15f43994f25823a0662791c1a50296073a790c6170cb53c7e31183b69e3b1f34352c89b0fad1a8e35185ed0d493c6e40083809e3322e4434c38110131e6440447e58f321f923c4c78910d2178278bcf130ea53c5644088b49e2722d43f1c8810fc53c465f282ef17991f8645787e09e1f03940154f0d834a0742785c48f09953c2635f87351e0f21f4450c8a311411ef645787bc8f8721943e14f05915e22b22a1c54308d13c0e45688af10013c060d180bd1dff0d6c0de41bb8346045c0dd4efd8bea17b40d281cf029a052c38c4efb834606ea77cc6950d81) (q (ReplayFast.packedGroup 6 0x1a5410d4083810638ac0c28059214e423c707863b215e016484083870f4a1ffc40f8135210a0f0a857c185056a016483c8dfb05ae429e71a9077102e226c3cd908180f200d48408e22a0f301641c384d70786205c40d889b10f21e6c3db90a6810738bc041816d061e38bc041908d211e383c31d81f100b20e1c8578e350cba179430c86171c4638cc36390b1102621744369078a16338d471986c7056a383c31d81f1070e38bc1cd842d1b4242d42f0886b113a42c482f50b58cee38ba859c17b1b9d42c631d81f10fb2086c13080cf1b6942be16b90ad82ea37ea041d08d211e383c31d8059070e01e43ce87a50f361e7c44e87ff11362244435880f0f16207c3da87c90786134c04181350e3238d482490ab9bf642a60c6830e826b179c32e408383e20ad40418dfb05ae38d432e85e50c2e1a847198e310d8e19a42f0408389a6020c06c80db026a373c0c79093212214ec2d984031c460e6c2168da1008604940d581eaa11f01641c381f90c863e841128dfb056a0b5471a904909c2205c40d889b10f21e6c3db908f1c5605e4853c079000a04fa847c059211a05d403c4667845a423a044ce2d011241ec33350a18b7238da801c66b1c6102060f8805700ff18e4801400180fe0004040507b8c824262830c2d504491b161c280350739199e0448e2d2142383c713863b00b20e1c30a907b1c36199c0168035006241348468e231b9e38ac83f838d088a0ee424c86c5214e41841e150a789a6135c6fd908983123e3a362c059056a0b5c84b8dfb0fbe135c0bc87ff214d199e31d81f100b20e1c03d879d0f4a1e8c44e87ff10ba21ac40f87dd0786425c10b86c51c6a1bec2f086670d324222362c63b03e2085c1c386c4a0f7389c31d8059070e3fc46fd907b005a00d4018904d211a388c6e78e2b20fe0e3407281870c7e01fc3d287a30ffe217440f87dd0786421c84b84d30bfa0ad438b816b00560de404381d0a0f718ec0f88059070e01ec3ce87a50f4622743ff885d10d6207c3ee9097042e0af483d50a58cd61a82850ce2d0112426e32190998c2a1972845c38d211541ee71a86c58c7e421c2fa86c50bc21a6482fc6a11c61259e8468e2a8e37417c34544398d9a1ce437543058e320b7c6fd40899c5a38bc83d90831c5602247078057060a386c21c879d113a203c4b38f7707ee388c1c28035073a0e6c82e84a3098612642168e331b9e38d46d082a10582010c6fd81892031130e1c2871a887319041c78ccf199a01fc03d817902fe00b401a904d1bf6373c71183f70c320edc1da83cf091e130c21c85010acd259e02b81f10f3a1e8c44e885d101e1f7410c85dd0c7238d47bb83f71c461c6e01a839d20ba128c38d8e330542373a182d099210638ac02b818700fe1e7444e880f0f4621743ee87f7060a37ec4b382bd1c6a140c8524967830e015c0f8821912ce0c0c5f2863904fe0fdc71a871b1c450c168418e2b00ae061c03f879d113a203c3d1885d0f36226c3da87f70f4a1ffc42782bb060942668418e2b00ae061c03f879d113a203c3d1885d0fba1fdc0f88641056a426c10c83031bf6177431c827f1c6a428438d90988113420c715864103f2022470d8fa11bf6089402a8179056a0b5403f8e350f4a1e6c26c87ff1136213c3da81410a42077c5a84089811238ba853c84f0a3d02260fc80891eb14296320838f079e1c641fb86cd1c4642747194089a10638ac0fc8641071e0ad484d8dfb05b20b740448e2321470fdc1e64089830e00d404480811fd73fac40750a1871e0f3c84fc153148d02260c38ccf199a0e1401a839d0736128c0408499085a373c3d18da101ca217402187f700560c0c044827f068a06ce0d9812aa1370ad48418e2b030e015403f879d0f4a1e8c3cd889d0ffe217444d880f109e1fdc3da8305860a0c0c13f909aa13b00d482e509b80aa38ac0c382ed2136388c1c2871b1c6a136429081df0281426e09783f7032e291a38dc035073a417424c8e330c2e1c6a84cc3f71c45420e320838f07fa0f3283dce2f1c5a389c83d9082a12314e429e849908064242845c04b2115425e0f8863b043142563218fa0a127126425e9091873a388a83dd07b211f3e7c7074083827600340e08083018603346da507b80b2423403d907b211d4236016803500624232847ce350c7607c41c3879d0f4a1e8c44e87ff10ba21ac40f87dd0786086437d85e10cce19a4844ce310c7a1a8283dc63b03e201648448dfb211e1e8c83d885d056a1f7410c508f80fe01ec0b7802d006a42366e78e23097a0e3430c908b88060eda7f8c1f102ee0aec7f8807ea113016427b9089031a0b5c0b380e51b9e00c483d807aa11318ec0f880591c36422415a82190fae226c3cd818300fd422670d84f7211205b40be816701ca373a844c05900fe41ee31f907aa10f0e1c0f8863b04320f0c15a908589a61c62841d07f0c7e420a83dc63b03e20e1c3ce87a5113a1ffc435881f0786134c83d508396ba1024840c6190cb941fe7138e2b00b238d483b9061902e226c3cd9060a0fb18fc32e507b8e3217d436290798d4217843348e30a0ef0e1c31b84d5078541d613f8302a0e70de4838c5b1039d41be43a8658a0db003c00f862320d712ec1db506984a6091c1a250679eb62062832c85d0fb913c6301865883a318ec1ef83871b6a33340e881850b62) (ReplayFast.packedGroup 6 0x42340c78dcf01b601e406184d309c238d416a8135826a1c6209ece1b1c4e014444a813d1c56061c3c58e0f045a1ed46fd80651c4e18ec715838700a200043d287a30ffe217440f87dd0786425c26982b502ca3d240e847b589ae42aa3c5ce27112a04f4321888e827b386c028813d00d601947078db5211a060c31d822d070e40f403e82610f4a1e8c71887ff10ba18f440f87dd078601fc84b84d31c6a0ad435085f50e3104f68468e1b00a237ec3c5813d1c1d1e2e0bb90bc827b386c6fd8177211a0e1c028800f0036019c6da81c300f21e743d2879f027a22743ff8891101e207c3e485df209211840928e351c6206ac0f481eb06fe16cc8038e368bbf4014849413d9b9e036c0338db50c86386c1c38051003a007c3ce87a5113a1ffc40787b1103e412471a89670806388c06184d3218212641ce8103050e18043068e331c5e1b3423090030bfd030e3cd889b0f6a1e943ff881f0f3a22743c58387078604f42ef80c30019259e3218f21145d22567138051212201ac0328151029e383c70d822d1b6a259c71588951c6a18fc38c85f508c2417a4b3c63b045a07c40b6908d207a01f413087a50f4638c43ff885d12ce18f440f87dd1c6a421c85dc5f50d4142ae1c390aaa123389c0288e1b1bf642ec70780671b6a190c2309090a183373c8608e330c1e12a41ce50c18c2e1b3437886eb0e3209cc1ac82a8a15708b485550bf8e5e30ea85ec22d00fa3fbc85c48138c32185c71188131c6542ee116863b1fe142ae31d90ab21730aec84b50b7902e226c424851e89a307e47ac44cd899a1534268489580c62252517cdcf1c3638cc1578287145d42d630b8fdea15f134c26a8e350c7e3df2856c38d076d42ae27c83c2a147162c0dc50919c62423e32e90858bca1a8283fc89b0f6941ee15d8218a0cb11141dc44c1871a011c2605005897a12fc83d8e229f970a8425f86f085370b5c187428f85360a3c1a24895a0ee13e403fc1f100fd223e32e86630c32102239ec4d30e2d1c16320838f07fa4102333c5f10be600aa27cd0651039130622283b4873713e42b34225895238ca044c38f0c7e0ff426040739c5a01cc300839b0cce38d404482251c1e08b470d80571c4e225484c85ef0c7a223c718822d1c3622543318e3500ae18042eb84031c46183c71984c31c6e1d2c39e90851c6238d471b874b0e0a42aa39ec60f1c66175c6678ccd056a1c146fd82c9059e1cf47e548959c6a015c2eb85d51c5e182c3068e331c4642c4715907709aa207440b885d113622543cd87031c6a015c15a82c1200a37ec03c80311b9e0a840c4830c8ccf180483e4225811218040fc8643044a198415a907f1c6a199c70d8fa11bf6423c711860d213238ba847c40307ee38ac0418e26a0ff190c0fc8089044a0b543338e1a92cf015c15e82190fae226c3cd800100f6061c4b3507b8c1e38ca7f0c4370acd176e02c90768113022483d85da8e7b180439e83550dd9176e2ed85d51c4e01647f086430c7a18fc7078e3120fe423403d87a310ba1f7434a8216a1031a547184fe18c021972044ce2f0c1a388c1c680890c82428a044ce2f0c1a388c1c6860b1c6618046668e27011217bc31f907f080612ec84583b71f4a1bac3788dcf008e16341ac8da1037e06b4564408980b238bc3068e230c1638cc3008fe11c560c143d287ff103e41dc71a86cd01110c160c28000811317642ea87a50f461ffc42e881f0fba0f0c84384d309ae0c1470740739c5a01cc044481382f20154840408382f218dc83c407380e618541cd8073010638d471380592132190c31e8e0f1026223e7159077102e226c3cd8e2b04ae41348474813845a386c71a888f1026421616090aa90274014409488f856a223c409486b913a21ac2f04fdd8d161cf47e547058c6e0e1c82484e1103a1c1442e8894911f05b46678ccd062209541248273068a0b3c8564813a11a07c47188e350c6e016484280790f4621743ee86990435130e39c8fdd0dd5020e30a907c80e701cc3208e2f010638ac0b48e23006a130c71a90911c1e015c1168e1b215e197430b8e330d8e128482e8813101e217444e888f0f3a1b7403c827f02da0c32857ce350c7207c41c28e2b056a19742f286171c661b1c82e881310ba21b444a85e10e0219a43a4869f1c6142460398641210707e411144c382d2388c01a8e2b2106383c02b822d1c36130c407889d0f3a423e0c28078a10719040fc9083044905a632083f702d1420e71582d505be386c6fd818700aa0e6c30c86171c4638cc840c03520ba3fac03c439b8c821972041d08300e7389c02c8e2f0cce386c8478e0f010617bc2f1863d0c7e38c433490af02da01cc802839b030a38aa802c16d061d0e6e717863d1c6218ec0f88387056a401440c881d113a217440787dd043609846da90b11c460e6c21680cf1b41401631e863f0bda17c42f7863b070e0f0c26990b11c4638c471a90491bf60ad480286ab1c6d4016331863b03e20e1c802881310ba1f748405005999e3334848839b0a6216fc2e2841f085a3fb42b390051b4142c62018662a15f38d431d81f100b20e1c8428e2b20ee206440b889d113621ac3cd85e100f21b1c01a80311c66388c6e790a7898a0a8437850859c6a38c431d81f100b20e1c84680790f3a1e943d1889d0ffe2174435881f0fba17841e186fb2103))) (q (q (ReplayFast.packedGroup 6 0x4aa3fbc53d00de3d7a3dcc7a310ba1fdc3d287ff10ee01c432c84f10c0218147178e330d9a415c3358e310d5e38dc39c871920ea1bb233fc04b00e2196427886010c0a38bc71986cd098a415c1dc867f0dd514f62618e2b1c36061c03886531c4e103c02c853d1bf61ee471a82df1c1e42bc00047b980b201c4317818720ee135440e8817133a217444d88750f36212432c8fc500fa147c3008e23005a3e6a29ece27098638ac0c384d72005130e03884c30a7a134c27984f51c6a37ec8028e2d0ffe1e943dc8f98a00b0ad416084d11c1d3e660ba90529e5b0afc0bb8e2d0ffe42aa716c62d1f3114f6261853d210e14f4261807120f637ec716906b1c6a18b4796806d031a01c484482b505a6383c0f882190fbe1ffc43b8659209e401429d506b9c5a130c83d8dfb00da14f416b90b3000138b6261907b1bf601b429e818d071e01c43d287a31c5a1ffc42e8e0f10ee1f740f8863104320ad40b380130cb2413c30086050c0e38cc8358e22a10312a41cec385073941ee84084c300e21e943d187ff10ba21dc3ee8e2d1c1e18c4828903b1c6a0ad43258f7d1c663d6630286589c5b1e943ff88770a7a130c1c7807103f201bc32783cf1eb20b54716453d9c364304261838f00e21e9429e87ff00a2015c02a88771c1e37ec32783cf05be38b229ec4c3071e01c43d287a30ffe217443b87dd0a7a01b483d8e350c5a01fc8278e0f0c9e0f3a83dc0710c9628bc827863105be383a832c1f1043114f63d1885d0fba1e943ff887709860e3c0388dfb20c6383c037864f0a7a0f3c716ce2d1c69418e0f8863120f514f684584c380e2389c1c3862f00b2130c26983c3103a205c42e889b10ea1e6c81186050c0e38cc71184bb0a7a42f2801c0710c5e0e1c02c83c3102e1c0644d879b0001130e71390c71bf6130c380818d00b242f403d802d006a00c471190631b9d14f602390648987434470781f11c4e1c048638dfb031a400c02c80710c5e194c66787a50f461ffc42e88770fba40f481184f10432085c71986010c0e38bc15a86950a7a388c0b28e310b5612ec35190a50a760de42f784c30ebd43467138701218e37ec867c1f9219b0b4c035821e8a7b14f429c84bb0815432e169830ea18f400c71a8e270e0201641c3904909c2205c44d879b02ea01f45108031031e373a801ce27218e400a859d0892165431e38082d72151400e71387011bf643147079003210305d4000500383e20164038862f0f4a1e8c3ff885d10ee1f7481d8217056a42043228f7d2006408a862c1f921870b5432682208e031c047078e1b00b2430c3d190af10ba38d43ee807ea187430470d50af83e201c431787a50f461ffc42e88770fba085c2788e2f0d2a38c432290a48e03386c02c80710c5e0e1c8628e1b218e37ec03582df1c6a430c0fc80710c5e21dc44b90230446087c2eb8649056a42bc38050c79c3605dc8638e3509c22db2863d0c721931ffc3d28000a18f19340fc80710c5e21dc11180671b6a118471884f1214a38ba862c4d30786205c44d879b2181430e3ff87a52183060c00050bda09a01ea857c6911c610b7e03581f905be3dba832c38d00e218bc81184f10c0241947175075856a41d27ccc877112e3e620b9c07107e207e47ac9079056a05cc6fd87ff02f242ae3d287b920a505ce44b887700e20ad416a8e350c5a3e62039c055212601cc0b94f939f8a196471186051c660a847c9507983f241e2853c1f91eb20b5471a84d916d9424e018817f00f9422e325838f2115424626b83c2a11b01b41e5508780ae421c0fc8e0ea11701bc1e84845908a226442a508780ae01547078dfb20f30b4c7ac50618116159a82fc0691ec140f63029022a0371b3431190a6a00f193483050038c0a38ca7f8c66d0acd3cb66e7803102f601f2716c62d209d368680d87a489ff3fac03e417381b605cc09f439b89fe0e6a038ce2d111e01c2382c06d0e0928be1c7806d0a060f3a4b3c4c5076d0f361c7806f079922560be82870fe308b415e87f100fd223e1e986629027008406647b5897614ea2efc6190bbd1e2e3eb889b0f3601da2efc4bd211501ce3db88790f4101c6716807300e201b46fd8641027a38ac409865c827b0ff433140ff845a3fc2041c17f094a147a038ce2d00e601c40328db51c4e1184718863d211d01c66fd8175010637ec70780711c4e18ec715907905821ed471a4071a11a020c0388dfb027a389c707863b070e0144007801b199a01e43ce87a5113a1ffc40787b1103e41241e18e3509a603fc6e785df024a14e42c280cf1e5908963668712827b05b471380831c1e18ec09e838700a20894032818d02a2053c0c48db51c56373c01880790f4a1ffc40f884f20ee11841e18e351c6242bc38b8e330eae129471b85b90a45089671380831c1e04f40288dfb00e208943c547b58c7e223a3c5ce270c760e1c71584d70786205c44d879b02da01e4067904c844b05b48468079031e373c6fd816d070e1e743d2889d0ffe1ec440f90491c6a03fe31f80db211a033c6d081ad01fe197430c8617044a388a041c13d00a201ac033878b00d637ec3da8e2b027a389c18782b505aa020c71a47b580d637ec0ba813d211a01ac6fd8e2700a20e1c03c87a50ffe207c8248e3505aa0c3a3c5cdb51bf6190c713878b111d030e01880db018601e23c5c16d0c86) (ReplayFast.packedGroup 6 0x2a6117807f00e73fa432c407180e201cc11c8e1b015201648438e26876f193c84140a980e201cc1188e0f0152030e0fc806f0c9e088a054c07100e608c470781f90472386c05490cd1bf502a60ba80711c4e18bc1c383e10152134c1e1881b10f21edc40b889b0f3601cc1188e0f0186019c6da8079000a016a061c0711c4e18bc1c383e10152134c1e1881b10f21edc03982311c1e07e40618005027e0ad410f40c39c4e01c4317838707c202a42698227078502a603880730462383c0fc82391c3643340388e2707c218bc1c380730462383c6fd80a900ce36d40618e2b02f2135c1e188171136070c3cd904b000a01e2061cdfb02ea01c46fd80c31b9e01cc11c8e1b031e389c1188e0f218a38d42708a5c815337ec0388e2707c201cc1188e0f0472386c32981d11c6a1384054840f186902a60ba807100e608e470d80c31b9e063c713838707c208c470781d11c6a412440d88790f6e13840fc8653199a235c522840b097a012c111821f0bc60ad41dc813f01b200ac092858f0151030e71383b701860f2471a40c380e201cc1188e0f00ce36d40b783e109c2030a1e4c07100e608c470781f90472430c70d43b782de00c40388e2707c20e1c03982311c1e08e470d81d11c6a4124113c81711361e6c03c41d183f2401a039c07100e60f4c1f583e107e2388c7138e2b071a0744028805700aa383c6fd864f20810746038807307d6388c1c683f11c560f8471383d303a212f402583b70bd6178c3118e330792134c27984f51c6a37ec31690050d8e1c0c44988790fb640ec707806f04450746038807307d6388c1f88e2b07c2389c1e981d109ea0e3484641d19b9e00c4038807307e238ac1f08e2707a637ec06d816f03a2134c2798e35200a04fc3db88790fb640ec82d8e0e83a301c403983f11c560f8471383eb1c460f4c0e88e35044e01bc707878b20a1089e038807307c2389c1e983eb1c460e341e541d1871a05ce325902c8107228c41c407382e6383c02b807102e6383c31883d1071e07442618e2b00e6373c0418dfb09f614041138e230cfe21d442e87a30609089e03881851185020e0398dcf098638ac11381731c1e01c431881791186388c041865909e218147178e3304ae413403e87a310ba1f74828901b1c69020e2618e2b02f23e62039c4c31c5607441e881731c1e01c431884d302fe424c3d287ff109e21dc44b85210cb216cc2eb80731bf6140c71a86ff0e921db43c28e3680e7130c71581d102e6383c038817f21261e943ff84d3109e020c71987a310ba1f7429090511c6a01cc850417387a2089c0e884d3098605cc715407382f21b340388031212601cc06d879d056a2274809880f0f6238c42608e2308721aa471744398c4610e439c8499204209fc08144c1870a181c82a43d183a2134c2618e2b00e2194c713840f070e18bc02c83c3103a205c42e889b10ea1e6c81e90931c66373c8118fc50c02388c1c6804b12cd089e0e884d3098638ac0388e1b030e0f44260805100ae01547078dfb03f2193c2818e35044e0ad48648e2c8983386c1e8838f098638ac0c3807103a2130429e84fb0a06140471a862d1186388c7cc867f809601c46678ccd0cb213c430086051c5e38cc26283b908863f8229ece1b07a2074429e83c716b914f60e88071098638ac70d83d11bf6267471a89390c9613041c781870a7a19fc31586311c62383c11387110d4519fe03888c30cfe388a29ec4c31c56061c7cc44c19c360f442618e2b00e207442698dcf21261e943d187ff10ba1f74260850300da38d403f8e2d1c1e0ad442544c183a2134c2618e2b1c3601c46e790930f4621743ee83d11bf6267483180731c6a383c15a81f900de3dba1e8c4c31c56061c03881d109a6194c713840f070e18bc02c83c31186207440b8e2310ba226c43a879b0cb213c403e86011c5e130482641d1898638ac038853d0fee074471a862d07a20624072870100da41e48448e0f056a07c402b82190fbe1ffc43b8f928e0301c40e88e35098638ac3298e27081e135461a43d183a238d43fb853d098638ac6e787011c4e41e470780570fee130c71581d11c6a373c3808e2700da0e3c0bf80710c5a424c46187a51c461ffc43b865909e218043028e2f1c660f441e585ef0bda191c71886af1c6e1ce4345839f0dd51c0602c90771fce424a0e8c7f70a7a130c71582d70e02373c0c4908902ca0144036806b00ca3d2471381d11c1d1c0629e87f705ae130c71580710e02389c325806d1efa3e847198e0f0c0a18c402b86591b42424a380c17f006201c402c9047212618148578e330e02383a3fbcdfb098638ac0bc853d00aa2d6c707800100e218c43d287a30ffe217443b87dd0cb241443028e350fee38ca5adc4c31c5614f40388653214e389c20784d716b51fde03887011c1e18c43d287a30ffe217440f87dd20760ad47be864b1c4e1ee61c390908e03193416a8f7c8a7b130c71580711c36061c29e838f0fee383c31880570f721c0471a864b1ebd1c0602b84c31c56061c03f87010fad3d7e0388e2b1186388c7af8f9990ea21743d180009ebf24e433f48c3806a41147e247b98fee383c02b80710c6214f41c784c31c56386c0c38dcf21261e943d187ff10ba21dc3ee8fc500fe388c71a864b0f7206644614f2d9f92159c0768496933b136479648498042)) (q (ReplayFast.packedGroup 6 0x406e02b80531cba1f6c6e1501587f63ad27e6c0d51f993fbe0c28edc9f9b3b34776845d019e370a1dbc26100f63fbc10b42199dda3f3401683b71dc2223c10c8daf008e01140218e9f1c8237dc11482330c26397473c86430fb61f7c6e18e0900a605d403c84610f3a3ad47ad839d1f4a12a476e8ef107fa3c82330c61b0cc13eae1f48edc84330edc770802d001e3eac72e82291c8201340248e9f1bee086475a901508ae3b3280acfab1cba0864809cfe11d69403e202866284333fa402b821900f1401e32083fd0cc13fa60b7817f1c121c1476e42198f3a3d6c7bc8f771d9a0ff421382191db93eae3ed8dc308c23eac75a43b7801e0edc7f48eb49fdb42047784fcd9dda3f346d78fed111e3b8411883e11cba030c75a500387ba0f64766902b1d3d3fb67f690031dc2401c72082290466397473c87df02ea3822803c61b04120d548028e09201e39741168e79048a401a807c06b1f3d401e8028e0902da36246c2828d068a0b3c187500582ee05bc73c829d1bed400e6c48d85046208e411b8e5d1cf239047f9806f00ce3f227f9c24d2106178c104828d048a0d14166821e9fdb00bc7f48eb51fda370c02980790f3a1e9c7f98ee10462030c72e4ff3810a3fcc72082291cba01bc7d5c45d1f553fce320802f0c36026c20f8ff31d3e109c76683fb0cbd3fce1fb83b49fdb00bc7f68ee10fb639741148057045a390403c8e790c361e741048f5b053e3bc4320866102d20ff474f905d1db93fb603483b784620edc72e4fe988ae3b347f0c46101a6370a14cc20905323f7612283449f9b093c72082291cba08dc77087db1b863bb406a845d1d993f2675a84611b853f1e02f82bb20c93f0e41d88509f7718941044f939f2621c27dcc54b0a113ed605a83989e1704747854fad828e03ba3c9c0410c263e9414188150f26080a7d5cf791d993e96251839c9f4711047664fa18c4e08223a7d0150e9d3e667cc8eb49f3b093c720822b10b13e6e2ef8e9e9f3311647664f939efe080a7c8c4591d693e0e08a83570b1e3bea27dc041073a080c24c84fa9cdb18c4118821688a31e747bf82008897015c11890928733112c2a78450843300fc1cc417181ca0864736413b81b605c409d47b980c21ee2429c64d1f391c0e363905d0e06214c40847cb8c9a420a13dc27b0dad1eb63e587ac9ef713141dc4f738bda1a2a666c64519993dbe31e90988733128c1cc4f5f86ee0d127a9c61f0d153d2e19581bc9e93191c7b04f3f86f23cb62d88f0c9e53181c32c4f278c0e01ca784c11101dd36d601d8db49dff183c1ce4e37897a42b271ac5570b9d38ce0e18a089c6309d407742258c7e0892717d067078538b6264855d089138ae2c084491c4f155c2e54e23909a16dc2904e1b8b560732707c4c51e3d37ee2d881d29b9f109c7ea44f989f226726dac4271f99368630f83b4999f02840154ccd9e961c4a457c5ab1e19228e15a871c913b1924841489b8c9e0f3a44cc0c10f19225630e8fdc91273cdc79648918c9a403a440c0551fe521e61f0904690db1c8478440a98c6202a23f8c0570fe121960fc8f728f170e343c5486380ae225242ec3872091216e03190b890b307bc7d148578e4a3f0a42ac4711f751cde390873683ff07bc0ff420383de080a0d8c19b03610e661c2839890170bbc79441c5833a071210dc1f1043508560f8821487870e1c1e1421783e2085a3a7c7230e9d1d5639187548ea31c8c3a8474d8e461d32399c7210e651cd639087348ea71c8c3a947c590161f123f3c8650fcd20ce43288629053219441947ff90ca20a23d2c7ff0f491e4642e8790903b217440e48279102209a071c89901c51fa644c87e88f5f228c3d7478f91461e3a411c8a310451fe645787f88fdb22bc3f6485390f2224a3e5c8790f951f2644887c88f4f22743d34271913609c22f0c86d0bc1152642d854890a321542a447fb90ae15223fcc8510a911f9e42c85488f5f214c2a443258ff60c923c7c7f9064909c63f3827081c71ebc071400d8f1e00323c8c79100192d6e0d190a2948b191c81c4a438b0a402a517c5252069267603190968bb70f7c2ed42b3871e0aca4b3c1f920391b5e39486d691870e4c7f6489787223eaa3a2c7250e8908d611a8fc690ef0e347d6484b80da3dea221c38d088521161c68fa4907301ac7d0481b80da290a40bc1a31dfd03be0d380ee8ebb1c9c3ae475f8e4e1d7a3b0c7270ec108860fc8220883b0e4420e41b7834606da0dcc1a3037106fe0d181be841307dc104421f83f2087a1d9c38d07650ee61c683b88ce71cac33947438e4a1d0a3a0c7250e811cfe392873e879f0e3c1e7427d83fa09f224bc393092d07360d281cc83a706940e941cb834a072a3a3c7250e8d203e1a98f26876b0e341da43b1871a0ec23fbc64b145d1f7e03590948fb7019c7cf47d786ee3ed23dbc7271f711ec61c68f828f47163479f478b88820ed2111c02b0be2088a380c48f0a091bfe0a1802a87a30f9c1e84219819200aa039c63103e201cc10c4297852e0d1233fd05d1ea6148a260c3e70981175e3258f7087970e3c26983ca8a7b191c7b845018cd61a2a278c62f09e23e4481144fb84fe04a2117c22f20c513c60f883870fae205c10c83c3056a134c0b344d788361132261c2c7068910e63bc8a4087a300fc7e28f5109810f262a4884509cd) (ReplayFast.packedGroup 6 0x26630c82190c7a197a02dc2991cba370c0298df70062016c73c822d02fa01dc3ce80dd1eb6382404c85d50c7618c475a8ee100da1c1476e87eb00620fa47d240999b86014c14c8e5d1bee00c402d8e79045a05f403b80dd1c121e6c352879d1f0e085c832825d04be0adc11a8ee1035e3a7c1c284211d9a0f9422c8eb50e0a3b743c980991c81108610c817d006203546d781ad084242d4778442189520a1c08241af9bee0a6472e8dc300b639e411682351dc2186410c863d035e3e421fdc9291d9908d66e18df700b639e414c8e5d045a014c018817d00ee1e6c35290650f3a3dfc11a8e41035e3b341f782b7042e097c12e82e910ea19642ec8098835f00c4029817d00ee40b43ce413b8eb60dea06ec79b20fe1a943ce81f11f8e0aec06d85dd042a226409d40999bee00c414c8e5d00b639e41168dc300a605f403b879d0f4e07c46c18d87049e36bc042809b01321e342108429035e03743fe845b0a9104f614c8e5d045a370c0298217042a18ec15d8eb51c120fec822405ba06a0a6472e8df7027a3b8402d8edd07e2112c3ce8f7f00623e7406b50359bee00c409e8ee10532397402d8edd07e2112c3ce8dc3205b1e9c06a8daf010a06b404c405b827a3b8414c8e5d0c6208c40188dc300a6016c03d82e910ea3ca474f8ff38cb23fa630086090c0a3904778804d20253c563138f1480b700c4029821907a60fbc1f08ecd1d6a191c40d90391c12134c06d816f00ee1e6c83f805a827b3fcc7f48eb5053239747fe8e410452086431e80311b86014c801813d00f53fce14c8e5d1ffa390411480311b86014c09e888f00f904f644782190f3a3d6c14c8e5d1ffa3904114863d0062370c09e8eb508b23b3435085e5206a11443098e9e827b3fcc09e8edc9fe700c442c86010c323fca7fec2191ff3186c7ef4ff39f4a3a7a7f6c049209113ee30984fa9f5700d424c84bf1f560e727c8cecd0cb624a61fb8f908367010c0d940f39eb600bc7f087a70412013404c8e9f070a181c1ce80fb01e624a43c64fe18c02189c3128fed1d3d3f360248625054e0822776c84309c538de02383b2912f0fd471b43cd8c4e01341dc42c78116225a14cc3cd0432192484282190c92420c00782211b12361442c8ee1047208dc73c8e41059a0b1c14c48599fbe08621e6c2190c920f347708fdf086b421410c43cd843219246e1843510b20f4c1f083cd1d69216602984ef1b5e093c720803300f510f601a807c886b08643248d891b0a0edc72090830442003c35186a106ee17943388209049a3fe21e5c5f50bca1bc21dbc79d1efe00cc42c421987960edc70484351dda3f84770821910ea0ba421e82191f9a36bc21a8ffc87973bb410c84351fc23b841e58e410c1218ac32c4fef805e01ea7e4d06309df00bc029807a87973f8477083cb1d3e181c21a84ef04323bb431590629cdb039414e812887973bb47f08ee10d623b341e58edd09de0ba443a84350c560864313804d07fe42b425d8f591de10f2e77683cb1cba015c277879b0d4a3f8477086951cd90f2e27783b71c123f847708eed1b12361403586b11d9a419c74f804d1fe639e40c38fef07963f227f7cfe11dc23bb4358902c89df0edc70484351dda3f84770821909de10f602b80591cba000475a843d0c9e206c7f744ef886a3f346d7802f043201ea1dbc4351f9a36bc017821900aa415c7768fe11dc20edc21ec6b11d990ede3cd8fd30d4a10f47208055086a3bb47f08ee10c560edc76e87b902f23ad427783cba0ce3a7c1f983caa0cf0ba443a8eed1fc23b8431582191f890f2e3d0884d0c4e01341e590aca0270a7c10443cb893210d41e5851e9e2b013485643b78f361a9402a84351f9a36bc10c8eed01a6370c23083b71d6a397427783f91e2910f67768fe11dc21ac4766843d2025415e0ba807c9ffb00bc25cc87505d201ea21ecfe11dc2182402a84351f9a36bc0178eed0c56086421e8edd02f2419a21ec3f900aa10d47e68daf005e086403d879b0d4a13bc21a8fcd1b5e08647768f710c9e034c72e83b71b8510d67f08ee11ffa382421a8e410c1212e221acffd1c1201547e68daf07a63f8477083ef1d9a0f8475a83f11dba0fac74f802f043236246c286270f62013421a843d215a13a425e8df702de01dc7ba879b0d4a13ba7fecfe11dc20fbc76683e11d6a0fc44258edc89733f346d7802f0432015425c817500ed12e67f08ee107d63a7c1f88edd07c23ad41f78ecd07a63f346d7802f043236246c2879d0f363dfc352820309de415c25c84e9086a3dc42f185ed1ff912e621e84b9076221dc3118df705123bc2277cfe11dc23bb4037806909dd415e7f08ee107c23ad41e98f7489df397482b8dc289d313bc2748566a0cf01f4831c2e920dd415e1308e6ca0ab061c000505387e61e2a827c1831cf1413630c84010f15412e0258e0e8f17011c3c547eb8fd63a7a7cdc3ed07ca3e6c76e50498c36411e14e8208a07b0a1481e504580da3dda1dbc635005e0eda81ec61104053f867f08662a037061403e4fe19fc2390482283d31f9a36bc017901b04323bb403d879d1eb6373c81e8e9e9b9f184c6e74fe19dda41043208eb508ae3f8476650459d9a0fec75a8fe19fc23bb2820c61b0cb940f61fb84571d6940d6200865ea05b034c7665021883219ca80ec8150f4a01ea3f9c7f30605)))) (q (q (q (ReplayFast.packedGroup 6 0x134c7ac8ef1026e181c74f804d041209fc14a82a301b2008404681c702d50366018805b1b1236140668f8d038e03641a280fd049606b46d741378132036c06e81031bee00c443c408d802202347c482088207000404c805b1f9a0394778860510f200d40178e9f1b5e021c7c640dba09e036c14e810281b705b40ba8e0901b6040e0bd8df681b7000410c805b0182397402b809900920394104860109e1000602d80651c1205d402d806500d23ad47fe8ee107c2037410c80c11cba18ec704805701320004766813d053a37dc018807d0f361a9410b80db133a0dac1f0809900ae0a746fb803100fa11543ce8f87053e3bc413f8103093e04da09ec05b00d23ad47fe8ee1001e026410486010273189c74f803510f104de1f0863b070e015c0f8809900b602fc10c868d1b06361c13f829d053e37dc778803100fa1e743cd8f870f1a1a940818217094e08f422982690fca1522000c05b00d23ad47fe8ee107c208640608e5d0c760e1c0328e0900ae026405f868d1b06361c236813d0fba2674000879d0f363f4c3dc83c31dba137c26e81370272058474f83ff01962bc20b0cf5b00ae07c401a86070f1a0e747ea84170ae611a40a0c7970ff504f604c82e9103a01f43dc8035005e3b7474f8daf0277189c1ff878a81bb086402d80c11cba18ec704805701fe39e204cc05b0432030472e822901323902060c0671139026610c8231010b3fe4770405b8532397402d8085045206bc0248e40810b026474f803500b60a6472e8dc300a6086406e807b0f3a3d6c04280c1031e3b7482e8ef1064a04ec85a8ee082770ba443a80e38c621962060c0dd1b86014c04c8e9f006a01ec17488750182038c7948ee081c70a6472e8dc300a6037404c8e9f006a01ec3cd86a50182419415a80850f3a3dfc02d8fed1c820c34309827f0405030614c8e5d0c623b8431484350cb9021606e8dc300a6026474f803500f61e6c352879d1efe3d6c1c2805b01e20a6472e81f11b0636246c28d871cf204ec06082b505ce0b8c13c9065133a08540d9812f04da09cc2ea86311d6a097412f839d1dc20e3c03684990e0a04a476e81650092126c6d78e41010a080c14080e2818304ec0a080c102c23c340b082190b621a8a060c05b028203940978e7901ba370c02980991d3e00d403d879d1eb60a6472e816d03163b7482e8ef1064a0c147d583b703660ae415b80c101ba370c02980991d3e00d403d879f0f921e747ad905d1de20c9402d80e51f560c141db82991cba0ba443a84211dc21e84426879b0d4a18ec1098eb5027a01b476685b703d614840e084d302d5030610c82991cba026474f80dd1b86014c01a807b05d221d42108ee10c7a1e747ad905d1de20c941ce849b0f3e1f243cd8fd30d4a0e1402d80f103e2360c6c3821704ba03042db850f1d9a0f0c80a8f20818307ac0f680c106fa038a210c6311f8906ce02d80dd1b86014c04c8e9f006a01ec3ce8f5b03163b7482e8ef1064a3eac18280e502761e6c35282991cba36246c2899d1e4e3ad4770838f00da05947bc80d682cb010c0d9812b1e82333a0a0ce7901ba370c02980991d3e00d403d879b20fe1a9414c8e5d1c12216c15d80ff045e3ad43148ee1028239e414c8e5d1c120aec0bb813b1b86072c719413b9cf2370c14c8e5d043204ec0c181650842382415d81c31f7a2822210c165027608647de816082cb08641bb86a2827739e406e8dc300a6026474f803500f61e6c83f86a50532397409d8e0910b60aec07f822f1d6a18a4770814182da070c0cb814107fa134c81c413b82da39e406e8dc300a6026474f803500f61e7c3e4879b0d4a1e747ad805b0532397410c80e503163b7482e8ef1064a0c147d58165076e07b40f5837f03823bcc09d875b056a419479386291dc21a7c30b85f50de10ede02d81ab076e04aa09dc21903da0dfc09d8ef282cb08642d985b91de61d6c3c2416180b6039406e8dc300a6026474f803500f61e6c7e982991cba05840b2806d09a63ad431d83c2860b0c9406e8dc300a6026474f803500f61e747bf805b04fe0c121dbc0991d3e00d406e8dc300a601ec3ce8f7f00b601241008e40864b026474f805b0c263f3472040e3864a038c3c6430584060a9c72040dd81323a7c1f58ee107ca3b341f4900f1db9026602d8dc300a6012c04c8daf035e037476e85df097a3b841828e4100660edc03d83d307de3e8c43b430580b6012c0d780dd1dba12f404c8daf1b86189c1e6889708823e620d7c05b05323974114822d0462390473c90491dc1037604c8daf00b606bc770904d1d9a3e6c06e41af87e2037618282991cba370c029879b05d21a9443a84211dc218c41f880dd20ca3fa40d78e7888431e8442680991b5e016c0258dc3043218f430c904d1d9a3e6c22c8eb507ee42b424c8f77207201b42698e0902f2147a06ec2e910ea0a6472e863107e2196204cc05b00960a6472e8dc301323b84118863101ba383c778860508423b741f88fc88843016c02580dd043212f485683fb8bc6421206ec2991cba026477086311b8608c41e984ef0f361a94029906505d221d40d780dd1cf108d62f790ba835f0a6472e86310462016c02582bb1c12196407286090c0a390477882a7098a0f34780812a81bb0a6472e8dc301323b84318823109de0ba443a8ff28133370c04c840107f5) (ReplayFast.packedGroup 6 0x77c48048db91b623d2826c1a3034a247e48988eb03ca247a824c9d71206076449043d587aa34f2820c6450d4140ee11c8658a027189480948818c72220278ecf1d040140e6309804101b540d6114807aa05b404c104829d0995407629b852d2071405600780cca00b075c543500383b22c2a7fec06701993fe65a78a8d03ae2bd27f9c57d06a61cd27f4c8c703aa243a6b9ccd3046e35ca7f3c2eb061d261632390a48cbf185432f43e38942271a1edc3db07c6344246dc1d913090f561ea8d208f9f236c48081d5123d07fe3e781fe98ef00bc01a8c769fc3190c32e4fdb802e17fa7e4c63d0d393ef60d68a829f5701641e14163834e069427a81629f4718b432c405b80b601ea7cec61f07fe10fc1da4f9980b208cc7cc4f9b845a3e660c3807c8ccf069c0d4866681ff135407f4f91a03a3f527c6c4f305c9215e2c4835910ad3e2626a90b720ed3e1e30f861d098d3de6395866f0acd3dde2c5808f010e159c19781bc9e9b3d3c0218d829e53055c0ad802a9e4f123c29384c88dc31b8437385fe9e2f0dd42d7815d039d3c3e2c9859718313bfe2f785e30de13bce20884090c823d82778c3750296072a770c5af029a0732232c465108f1e5c4234edd8b5e05340e74ecd86e21a6c78b4eb586ea05640e54ea18c46412c85680b9037d37de2948df69d3f0de43c24e799d1e0f647504e5d9d2a0fbc74e45d98e421dd42ec4e4186be1d0a3fec5910ff9360e2c88d829c6716b43af4e23822e2d6a134c35704d1383e3b28fd88bb3176439a4e09894230ba6fbc1170991126e24d87f89b8711cc3f34db58efe17326d7c5851e5d1d4645987509b1302cc7a74d878b0616a43bd85ce9b0b0e044008f050981360e1af8efa9637120c8124a09816606e2494c5a70a5a172a454c64d04412266033821e895f12bc45248778d2621661b985a50ea52136346886c84d304540db41af86de1a542d18415018a06ba0b7c26902de11a240bc5790e691b463688496902701ac10f41b38afe06ca3ffc6a31dcd1ff61af8f5c8fe70d7c0dd42a38db60a8a18dc38106360a2a3f5c0f109591f9e3b783690d22168419247c9897e14ea257c83b095d1ee63c885e08983168426047a1890605823cfc3510db61cca24fc49f16351e4e349886c8f1b120c2c085ca8e0b02b4382475b8b460dcc260473185f60e02382c0a300551afe24180b50d12105a330c5570899177e22485dd8c3e42b22ecc7e7115117561c08f310e691526348832482cb05942174521882a10ba053c585014d147e2d4877b0b99029e40b8efb0086029c083802a85470d44151873289ff188c1da44e98c92088226ec86b103113162398ef8894f0d6c253449f893e2fec1ad84c4893f127c26e8bfa89bf124c07744dd894e13160eb8ac889831a443a944a78b0a04f224fcc3703be2fea22dc5a3018a0712228c67d0d861cc221ac48f0a0d10ce0588f4e8853169c29685cc8843105423444179c4e11321fbc11d05590ede349832486fb22a441985ba864b1afc3a943058b563c8a173c83108c50b1e2d0841505310ae634d8752835f06bc23442a39e9a0a2a14cc753106211a2140c8a7104e09b620a843284bf048c77d424b8fce22da117c3bd1d11086641d84aa842f0ef475b42158b420ef437e85110912138a0f6c6fd0ea106ce2d381b2836b14cc2bf85cc836714942e641af8f8207120b7c7e5106905963ff88a882c310742b3413d816206f209cc4cb098e012c6d04137897e1bba081c06d1ee903fe02b83df0c7601f47f383c281fb40f414287f281e7010c09581a3036a159a073c0651e1d037631d821681b3060c03e409981ce09f202dc2e910ea3d62004c065102605aa000c0d90432016c0608e5d00120004720803300ae026406dc45100f503660008e410c123b843008858811b16a43af400980b608641e980851d6a0f840048ee0810b01a429e4009843218f480140018432000400483d30a7a3ad41f08ee10c7a1982004c0010432016c0608e5d00ae02640048eb50c8e14f47b080851bee3f34778808d1dc2181406c83f507f213d429785271d3e3b34704803501b6203440a86a50f4a40ec117807d056a39e4802830c81b700d427a8e090c62086402b8d891b0a36d47ea8daf083e0b1c07f84e91cf206d414e812681b302146fb8fcd1de2086402d80c11cba015c0048eb5000214f40468ee10c0a18c402480991dba196443888751eb60ba484e8e9f0c4e082414e90551cf10236024809907ee0ff48248e9f1dba39e401a818709fe4172042c00100123ad410c86471ec214f40428e9f011a4104770408d8432016c0608e5d00ae02640468edd07f213d4297852b1d9a38240b78fda811b00c48498feb0981021600080091d6a0864323805b1ec2134c29e80c11cba015c04c83f307ea3b3476e817f2126388c3d0400984320024042404589523bfa004c09901b602340048df700923f3414e8ef10412181409c4009811a036c10c805b0182397431d838700ae0264018807d0f3a1e6c7e983c300120a7c778860510f100262cd80311eb63f8410c805b0182397402b8099017e1a346c18d87041201340228e9f1b5e181c1ce8db501e612240048160811b036c10c805b0182397431d800100ae02646c48d8501ba040c6fb803100fa1e743cd82e91eb63e1c3528fd310ea3f844ce83c3056a)) (q (ReplayFast.packedGroup 6 0xd743a250dba1b62f52891c35d068940de310868a936b0de439381a51e8226d47ae413fa06e04fa82cc71120b143d660d90f517dd44862f985f90d391d562ce8754a23f0d4440b511d8d221a545db42c58bc61a7a099c1330589446e3189064a1eb0bbc5ea50db98360bf453150c386ee430a7dbc6410bfd35ce1ba90f4863b1edc6fd8efd20810b161b686fd058a07b2135cef10296436c6b9426784d60c741334db7846636da7b1cf630aba3eda151c57d01f60a8a88cc5e30dd9445e45484e90ec5445611b8e769f4301347d051138c2e1bb2888cbef18ce1bf462f510f86d21302886c6490d39442e3048202a213012c154510786b21ba42c48746a20b0b5c83d51038bea17b438c4f63873e3d8a35dc87f0d751d5637e8754a20305640aa802aa1131ca484450ffa18e306a7c5c5871f1543062c881a30ffa26d6860866b0f6d199636686650dd526c64d889b5005543f61548625055943ee0368166a0d709cc83547b98af219f439b4213842608443dc50d3a1a6306a87cc71920f543de2c38446a1eb16bc0ae81d2a1e7192c38a50f18c9a1c5286dd0db05c943be2af85510991434e3b78c668e9f18f43a742998b420a6284bd09721a62d3a860c7251bf61edc2d88645218143b62f885f70d39434e8698beea1d7006410f50e98d363bda873c1cf00ca3c32872c355023e02dc0db50e3913e3c140f650e19fbe19743a7c63f0ec50ade15b874ea1bf185430b8fdc817b162c05e50dd9a1a08e46be50db8c9a019c84150d98c7e1c5286bc4970acd43561168cf6826b18fc09a474f86d60af412e874ea1a70be453150d19c9a08cc70c50cd8cfa300a864c06b11390c86007821e84c7098c19082c2a18f1dd46324f2d8b620de47964f2b8b621edc6fd81cf1e1a1a3437b812f017e3caa862c34d0e65430e3888762a0cf0d5483382a8a1833cdc09650bd8666096a15cc68d0dee41ea082c5a1057104060c681ce800b04140028100a17710541de8464a17307f483746618a96198285bc72b04860d1237fc1490dfd42d60a184dea05f14a4247902ea16714bc0cb50af8f0e37ea855cb7105ea2fba853c829100d428e0359082a14316c4791509d8dd60ab284dc10d023e00aa84bcbef05ee298a84ac36506ce2bea796c86500ce3cb2849c109005542460e78f3902cd423643f8804a11715e42be8acea0df09d401541238b0e0e7c09184c68e1f1c3c8374b8586ca0d8c5c2508984ee0d12843c5e70bc61c627eed06705610a361aa828d1fb9421602383b8a10337ec82087b6a0ff0e7c29a84cca0f716c41bc8762a0eb0a3412d506f8e1217fa800c58b200140861219020a0d70dd41a2425f86ae097a091c55d088d02f61aa8123017a06fa40bc67d102d419e19c825a85270a4c12d506386e20eda2a4c76d0a913d563b78f5492cf0f5c4b347d587d21f527bbc1a31eed3e6e02b8f9a9f330f7c7cc46bf8b061afa750c6231d41415e1b882b89e6b164c79a4ce78c0a3e8a1edc61119cd0f561ed83d49bef123c6fb444b87e2112a6e7c0391b9d3e9601f8fa484e307d413841ed86da07b2663c1e7198d037603180dc82c701b40b1479f8aea1e7a82ac3e92139011601f8044827b0d6c09e425f8b16097a28fc5830a3d214e27b8852912f012c44b4173871e05ca42ec06110b934463118d109c831644720489b80de226a826c5ab0a6617322a4c59708ee1522800cefb037a021c7b341ed8b3a07b27f3c5a906ee1d7a750c3b10b1e3a82053c35b014d3f2e05882689ef702cc7114f6f8f0e1eda79ac50f1e693d561b483b69bf716c41bc875e9ae7052c1ba82e09aa33c3424f4d358b1e06f23a2c6890e8934861bc8dfa92cf00d430388790c5e181c811803510e221bc7ad8fd3073a144c7d547fb92ce073a18cc319062e1fea232c59b091211942724d198066182443c44fb9eb63dfc27d4d1180963dea680c6470d391c6e30e871a99db0f841f58d1099cf0a241014ce18b921e1a039c2bb00e5336603280cc99ab075c6014cc98c2633221edc3db1a6a0f5c68c4cc980823322669c1a3034a127c242904c9997007c8004cc99faa3d541004cc7834606944f8c1e503be27c24fac1d913e932462ad83350ef61d823eac17f0fa9321e3038fd4911b0fcc359c43f0f61199e39c877e8677223436e41d184a20744663833b2136340219dc1d1198e426c67341d18cce09440e8855b066a095c64386151ede41f43b186630cba190c19d8cc919961acc648433b866a0cec3c280d70a6e01947f34c8784ae199c12881d1190e3342665cced0452334a664c07104523382648ccd5045233d2643c06701ad199e0e881a9034a095c196c0cd01ad07466438c91080a094466881d10bc6420a0e8c3350ab6321c648840504a2334444e8ce71a0207443b1848509020ffc06a832d0aa6420c2f785ed0cce1a2c0278fcb0f0a1d0a648c251190e034c8078cd1113a35cc6648c9120b611846654c87801e09447ce8c87201e0694668806f093e332c1ec83e11a41321e12880d3080a0fe46688ccb19b235cc2308c91046e321a66cc6492149332e69e8237199533260d28657093d331e6648233045a331a664ccd904523322680cd01046e3322673c2391aa1334682a8ce70452334282ac231046e331a827cd3d07b234826a8c23319a10f561ea8d50a09b413446dc8db03ae) (ReplayFast.packedGroup 6 0x452c6b542bb87d60aec31cc1f70c3621e215dc3e907ca0e141e98d531ac60aec78884f31aee35e430786c7109632ec02a91a709a233a41608639231a034c6498ce903e21c9c6ba826104362e243ec869710d5469e2798337067a416c17542bb87a6212c6818337067a32ec7c68ce905c20aec1168b449f1b13447c6889a887b01540bb843ca34b10447b84e398e561ca41c78e38a2bf3c5425e915ea34713dc8d0c7290e4e19343894e6d809239b2279c7290e4e13ca879c7290e4e43ca8cfc3d7008913ce32584f30e25467630383eb0d893ede30186051b02356c4468d469e231ca43928f108e7b1e6c7e9873d1d953e3e0328f8e9e230a7c8664c8f88c2324c22b80d31aa513e639487270e261c5426982b509f131be7888bfa89f313e476548798e561ca41c78fb6833f067c0d08c6f03e21e42278c2511a4913be072818b02cd038e01783e101c621e443a816d030e0ba427884ef00ca323a8cdc2511afd46660c3817d194544c6301887898eb00bc0188c74a0a7189c39487252325330639386a2994f09446a04863a2f6189c1c6872b0ac60d0c2ac855103ee3f8c32388631b1e1aa40004863a2f6191c1ca8ca71afe33bc301805701520f4c1f88f15198244c425d8cab10c63632653c627072a1aa435891911aaa020482983f30fba320478a82e9005e46646b291310976329c4318d80a3330fc47cd4c898e4e1a8c683846101a632225d0c691174143b639390eca32f1aa46835195885a3f528c9c4bb0dd546466718cdd19be2234675518f80ae02a28c6c72b0e4e3402660cd3b1a3e359c323917a887b0fac21e407380ae0e3c39587290e4e07dc8bd85ff0c0218948c6918f00e61c74279919080e701cc66051918e521564393855f0e2a14228c7d18d0e521c9c65d8d791a4635dc0bb871d006a01f4279879d1ac63d6c82a518d8e521c9c8c68d791a461c741f484f31ac54636394872707e20fac6968d1f09e61c728c5c3e107d634528c4c3e11ac5461e1ec8d32a1b31ca439390d8a30b12fc37551318c4e225a4f8c9f122622ca28c1c4f50205460667d806319b545fe67180631a6d45f632286a6a2f71cac39481f7071a189c2ff51798c5e18c466f51779a7e0f6469151758c0e181469551739e2a11fc1e65171839a127a8b7c4a10c1e1b728b6c4a71e6545ae0e7849ea1ef0d5485b86a0a1a308b486850b5856a1a944ce5035806640d27fdc02f00f13b2e31d8ffa8fa31f441014ec18aba153c2634e919d823b2c2508e90a0eb161c263855d21ee0354227467f894219fa7f8c355067241d27abc57d0b763d5c4074f879f0e1a2c3958ff087ef09cc18383f69b6f0bbc1c044af8f3e1b6c2574db39b6e36ca68cc2371a313e660198f98a117042c85a504d8ade422a082c37102090f6e2bf904c807b00f41ed44f180c613c22ecc34d0bb105c6032817097030db45c05169a2d223ac0f188c0a2d307640ee88bc879f13d41e7516786d20d941b18b88a2cb081470e422383f2088a7d6c1091f59458e0f28b12964f165c2cc8593164d458631183b8a2bf12ec1564e6986f60d121e7c06d079d38e632785fe888b111471c4e659cca0f647344fdd9fba0eca8aec73511420da440183809e133c24267515b8aba153c265515986b21d1a8abc331064e0aaa36bc5910e8d09d6249827484ef09dc36b4e8d87d63a32835c1a520d5455678a824f0731454e84d8efa9d530e4c2fd85f10e2a142a741ce831d2e0f647544e8387c20fac74151518c46410a7d6c4951f59453e30b861b0555453602582ae98171bf460a4a3ba29a28ec28b8c0aa29b14742878a3c98ab453452c851718a9453628e850f14bd3f760268fdc935b15b42b589ac8dc30d643708746a2970af45a247fb8c9a0b7c3fd4f098f620aba057c0af005509d613a8f08a2930dbc5984fad84ea3eb28a1c1df1581424e58981e514f5421614e91428daf1b8c36b47cb80ce1f2c44c5003a0f60de43fb81ce93eb27d40ef81e514dd27d64fa8aee9ebf010c84947cb8f960ddc3b14e559caa400c55c4e5583be079453b49f583b22a0a4f8c9f113ea27c450581e314e927c60f389f093eb07744fa4e498c3e0ec271cc61f21092c1e5898b0715ed387608c804e9c271c9c1398f5e9c1b384c70e82371c19387611c8e129c1b08c47064e139c2608cc1148e489c2738741168e129c2338e411b82311c2138e671c82291ca93f761aa804700963f728a3c33906560ac287ed0fd182945161768196a2871ec414f84cc980f15bc2b68c06a0df3d048378344a2830cc43b1513f8bde178c3754d35816634d2583c2f5160d44f6520851d181931162b7856d0ad6311287ec50f1819427687e909ca277164c27151398a2e305289bc5fb0be21c6289ac58b027944ce00d800f02551bc62fd85e90de144c657181d514c53d1682b8f45102d433631286ec9bef162c6fb50c1a19a30726dec37903461c9c1af8f41218102de05b8113036d1b4e16b830a85b70b6c3694db7847236da6d9cdb3046e36f27edd0130c4a3f6a369c0eb0da609f27aacf5d0cea3d52897c21f00d60642896c0bf1de144ae30e86f28173163c08980b89e333c640f64f31869a0bbc3cf8f311fb13c4e7898266a2530bec60d475586da1d52893c0931e9d0a2e1a4828a817302e40dc5125869a1cd27f1c64b1fc51cde1a887368e8b))) (q (q (ReplayFast.packedGroup 6 0x89c1e140d9810210146bc830d1ac6348c01f872b0e5205f406c864d1996094444e82099ae2222c6ba40d99a06002c6748063006a08b427c86451aea118464982090f360362104c6a51fa6216c4ce8ecb19760ad4269818b1f1d05f66818d230db21cac394832f0aa20cf42af81f7055a133c6528209050e12a400b8b390bfe19343d5403f861a0204202803f1ac6340c6bb8d791f9a3294362817d0f5708b4674417d8e4a189439486eb00161cac0fb864d234217fc294852702fa2332362c03f089f10141288d711a46158c2a8824f18fe113c310c42d16c900fe278830d0102002c38f862110e221bc43a8f5b1fa60ba43d5803f1a1231cc6958239079318bc01a86c5087a3eac7ea84890b3610542b983c8807f0c340058fcd007e214c67c8c9d00b200c40be807c91231a9439587290e4e24c45b085ff0c9a191466e8d270d360372429c6250e521c943758499233918863d5862f061a002c3108659007f3f34312862f061a020400587290e4a08e46858cf9193600fc3758499073a20347e9889110a6468465b84d300c20f0a448c23119b51886005903b1a110c36040840500162244788830d1aee36543008cf1046213e43228d8d0f161abc6cc430d91220204202830d1af21e2c6ce86b504a20002300c7290e4e193416a8714861b2244202800b0e561ca4393878b061a18043178ccd0e261c5426984f7056a0b5464c869f0c41326666e8c99196a01140308e2e999b002c20288910f160c34300864d0c8a333467b86af19dd333632288911e22002c202878b061a18043938621056a1c5c2698ccd1d9518864488f110f1633843104ccd999a2062670c7d9199b3d6c67086b50d5e466a310c231133918063938d23194a011440686a51fa61804314864d0c8a33a46ba80631d96134c82387168c031ca439387130e2a134c16a8ecb19d10c36202800b0e521c9c62e829d031e18042f18621061a1c4c16a84d3199a348c6b88ce9006a3b2c40c8f5b049e3f542168c7e999b333467586b519ed333611884f89123020420283bb00161ca42ac87270abe358c68f8d6b0c5e3c446b48891194631742f18713201a1c52448c3bb0e52157c3938559112233940318045101a1a947e98ecb09a6333438b8d67208f0ad434a821a9f6f2d7c5ac86db166d3e961188b5c8f5735a426ec6250f55020604084dd0e4e405c2e486a31acd223e171822d1f9d020626e8405111e3e946918d7504a235c46438ce91f6e00d4306800b208e19f43978fd51aee203478886a50102340a823c7250e4e31ac3b7876d090a30727dbcd7100161c9461d800b0ac6154439387670cfa09646164fa5911e137466086b52335321e3958727221913c6303860309e1223e26e84051afa364c69982511b16181c005888f049e32142168c87101a3d6c7e9887110ba408c6628231219233da447c03b049e321226ec88f09ba1aa435782511b1533866cc8d33233e32ca62ec049208d311e241877c89bb09443c584dd111d2e2611c8d04911f10146b1878b1afa1aac446c2511ae1222e355878b1af91ece1188cf089bb1aa46b244059116101430d82510cba18fc3d584dd0abe15442638559077614146c08d251aca1ecc00044dd911610142af85510c361eac26382511fbe197431f888d0c523f8432a83870cd2223c6958d1f19ba34b430581f10bb61b1c26e488f8d561c94393888f0efe35ba447c6ab1712223a040c22d01012e26392872709421a44623867d18b9223e39287270efe36623d5c7290e4a3f343d5488d8016349c6b38d7f1b1e00d430685db10323d6c82e8fa51b1a3f34655474b8e960002445c0d30016156419b8d508f67128426a8c528f5743bc375400b911e002a3c5c5c9202d19562b1855104a20966127844e8277158c2a8844904b2111a005c65500160f4c8bb8d3f1f421ec478a83df07ba09fc20f84992312354c09d84bd18fe329463a8005835a05ec04f80050f661eaa32ac00b07a61e2c8c58f150d6619541f083f11a8234ec29990170d6a35323c5c3ef07c234da32ac3e100160fbc1e98559066e34dc1f58d151f421ec478a8483017a034c78689f08577026c3d8400b857618e41c783d30e56158c1a185590aa207dc32a8d230c4e3e843d88f151c723f8c6748d7904a2026c6b8800b0c1635dc25d888b1ac5026e2b1855104a2093c226400b8caa18e415d8d2322f6191c6ba8559071e07dc2a8872b0ac60d0c3138fe31af238e4674862907a63c543d88fa1111a1e2c6b88c7f0cd2026c6b1888b001635da445c27f1f9a0a7c6528d030f5305fc3f8400b805e07c424c841f04fe002a04dc6550c720aec691862707a61e2c63f802f22f6191c6ba888d1ae219a40fb8e3919d207c42ac838f0aa21cac2b183431fc635e478a84990f62107c3148fa104fe12ec6bb800b8d8e1b74443888b0f121ea4005809a8cab0aec1e983ef07e2195432b8b8886771b1c19d4b89871e0eec3958563068615642a881f71712189c7d0917b1e2a38e47f1827f0c8e12647db8ce11ab2359c6c784bb1b1a1b1c36e88870d4a41444258cbe99c31c9435486af04a235546b28ce11b1546461288d549f6f46443548cee9713463434bcd270d5213c232ac2bb071e0eec1e9872b0ac60d0c2ac855103ee180432a86031c723f8c8c884f1066e0cf47d08f151f6e0a7c25d82e319fe) (ReplayFast.packedGroup 6 0xfc201809b079a14c43be86b70d7235f202dc09b0799011635b86ad1ae900fe23682bb004b00fc061805b007e18e4012800b03ee01146918ce9006a183421281f100ae3f5440688150f4a01ec1168d031e2235dc0408d7500e618d40304081871e1cac39487270c8e3d1c2ff4073992611746ba40619a4618341c2846d00d246346ba86690f121b1c6bc864b09e64692022c04500b700fc31c838f00161cac39481f700e634946b88035010235fc32385ff0c4a36040308ceb0c6208c402b805a80c301cc01f808100c235fa040c073004a00fc31c86b11ae100fe012846d027600fc040819f1a81020601f8d15010234fc012846d081604ec005872b0e4e10945ab823119be44343548d44810300fc012846d02761cac393819f1a821ab41134073804a11b4181406180de2272022c6b7004b01cc0308081007e002c1438d151a7e0e14306861b004a3fb47888c9f1a8e0114406865d0c5218f431f86431a8a352466f86690d8e07c43c44025807e0cdc19e8cfb004a18fc3218d4919be0b8c116914a804b00fc67d861b01021cac39481f70bfe009401f8d150caa093c49a842d18f100960fb87290e56186c2ff801700520094665803f045a088c66f42d599f60cdc19e863f0c8635244478cde850f0184040863900e646346ba80a90d5635f2054c7250e4e1dfa039c03f050e01cc68a918d1a4d01ce1438061007e01cc6a280350102180c01f800b0e561c9c35a8d4d190e337c8bc823100ae0b5467d80a922fa352216ac03f00163c443c58d4702fa34ea039c035050e0184040800b0e4a1c9c0398f11231a363435a8d930f16359c3c181850b6619fa039c28700c20204301830d231a0fe4329800b066e0cf4683823905aa206c7c682e1197e33bc5a082bf00e50c361438061010246340058d671a0e061c01a81f70e521cac1c7860305aa17fc3128d8d0cfe16cc39287270d6a1e0c6c942d58c9e192c677918f1b1d0a1e03086a9010300fc0408ca6844f3f246a240818c72223439587271a02002c393825109e234946bf83850c5600d4040822707f22d841438d8105aa13cc00042d58e4e2d84497862b19ce1b1c437868f0f110a1e128838f0e56158c1a185590aa207dc312878b1fc61d2c6c542279a4a002c6b2817d09ba36020bed05d1ea23f12040c251006a002c395872903ee2e241188ceb0c9e134441c8fdb056a0b5465e8d81000202041fc8d6509b21c0a040c64f1072156419b916a80c304ec030819f1aa9018601f8d370c72354c0be803f231a34da01fc03f0276067c01f82870102354c6aa806102fb1aa46ac4061850e00fc0408d5300c21cac393910d0462338a040c03f0276067c30d8287044e00fc09d800b0e561ca40fb8d55061a35643198669077617fc31f86431aba338c0be81f10c1a0e1c393842d010220347e987891d961be462843bb850e00fc6aa830d1ab2089c09d8727049e31ec216869113790c36395863d0e4e1a72143ccc1050d0c0e09d819e850f115c01f822700c204ec1438d75033e35fc306800b049e320c01d8081102a1e9402c807908b232543ed8cef045a341c7f6817b19550a1e22b803f0276067c35b8d7e844f00fc09d872b0e4a0a1c691861b044e0a1c691803f1a361cac39386ad1f92349a143c03f1a36018422b84591a4e3234060823119b9089e3458d2480c300fc030813b0e561c9411390371a49089e113803f00c2348c35b8d1a84b33f4c352838703e2267476586fb0dfa1e245bc867916cd089e30d803f00c2346c395872903ee1ab4693863d21da17fa0cfc72b0e4a40da0cac53116e105f61278c7a80c300fc09d8061049e31ec12886211aa9020601d919480c301842128427049e09446404061807e04ec5b2403f807e143426e817d0c5e018401f850d080a0eec00587290aa21c94393855f03ee131c8ba81951a56196443788731fa61fd404084a5193a10347db85db1f5609fc14e8d2d09a6144c67c88910606178c45140818a1a157c2a884c7001602020cac17d00c2259c01f417d80c2113a040c40d16b1018601f850d080a0eec00587290e4a10340308d2300b202043128fcd21de329437987d502fe128c14f81951f12340c6bc822d05be33a2040c40500c2348c01f850d0776103400585510abe131c7048d7680c301841188cdd190e1a5a030c239007e1434394872500c202043128fcd053e43bc379408184a200fc286855f0aa2131c20283bb081a002c39380811b0212841188c3319d6321c3488d7e810300fc286855f0aa2131c20283bb081a02043d9800b0ac6154439284a1186219f412c8c26810300fc286840507761034643850d0abe154426380810d523632040c00b1c11018612882311712336c3548c871a0d001e0c084d5000e3e2201fc00b01020c3401f806102fa347c67f823919fe31c4302862f0e3e3d64438886f10ea3d6c7e982e9079105f6030803f061a020400587250e4e1e2c0cf817d044e34320bec6050c5e1c943938f5916ee2dd4438886f10ea3d6c7e987671b3a05f4699422796ee1d9c5ba419f8f160184186840521ba094435a8b8882fb016417483870e3e10f41e4803518da468c0cf40d98e4a343485f8d0480c302042028d791ac6348c1868729066e1c9c19e80d90bc61c4c38a84d309ee32ec1708061190e35d2030cd0302ee00d4030800b0c66)) (q (ReplayFast.packedGroup 6 0x1dfc34985d108da120c436899885771d9c4f642ad8b56159a144d1690f9d067e1c6838f033e0a1e74183df07e20fa4742425989520a244a642278be217ec0a690f8844704443bf42098b8a159a0fac391072617042e38566833f0f4c2f885e90cb506560f981f50f1d06062be81651fe505fe2e285bf1e6d04ee23889b882231c9c2d48f3681c70b3426140db8c2201043e8916e81b303e407a8a88817b2ce454080f71431026e02c803301b502062d585cc80f7075c0f08a0280c32c942888b2280b7195c57b4045899213fc265403f8afe172a01bc9f51ff100c646d891e804b19ac162868a80172dc432b8c36800f01041ce4001804a001c0408007000200fc67e80371a9e00948bd800b0062354c31c863f0c8634dc6ae917f00f500c60038001007e33f401b8d4f004a45ec00580311f9a32840c080451ab2191c32486451a6e45fc7c48d5c808b0004003809a8063001c00080371a9e00948bd8fa104fe002c6ad8605006204ea01fc037000e00947d086270aa2157c14f8c5d0996016a018c6470c92191469b917f007e3572003c007006200947d08061053e3f3401b8729065e1c9419e81112139001e01880bd004a3e84030829f1f9a09fc8bd8627071a002c3958563068615642a881f7000e011431c8e391fc6329467487a91af1011669f840105a9001e01880bd004a3e840308fcd04fe45ec00580071e2a0f342008441194a31fc0c08059008a33a43268d790bb6207c3d28ffa808b32940c087f101b1001e01880bd004a3e840308fcd22f609fc0058499008a1004652800701b335e43228c8f1ae9011601880d9004a45ec00587250e4e30dc61e8b5d18761da480b8d7d0c864352018c0bd004a3e84030829f1f9a45ec0058c9b006205fc68186390c7e190c20082d51a16460478a84991f1100c60128fa100c20a7c313800b03ee00c467d8e3907e63e9466d403180c23f340128fa1053e326c01880bd02fe189c1c6800b0e561ca402c80451a16176c7c4881f09321e941e6844b00fa10fc66d8b891fea465a022c0611f9a00947d0829f193602f48bd800b0e4e011206cc0bd004a3e84030829f1f9a00dc8bd800b22e6126424187b108020fcc0cf80d9193634146818cfb02fe01647c480e31a15036624c85b301b204468cc82391e4a289206ccca51a7e060401880591f12148c6bc884f0c9a1e947cd8ce8808b193466d844b0462011205ec0bd090601847e68037194600947d0829f022233fa05ec061004a3e8406c8fcd006e328c14f8cff0db2000400580bd02231ec420083f31ac634ec0cf9199006208e48988d64817b02f43928727073e2b2461b8c3d1876165c3b48f5681b300947d08061053e3f34394832f0e4a0cf484e4061804a00dc030862718ba15442af84cb01b10186012806101b33c5424083cc80c3009403083f301b2322467d40e38c8a465a06cc02500c20fcc200832f1f420cf41568111023a00dc8bd80d9049e065411c864d144a061c0bb8d691a76339463e8cb90c0a038a0cac02522f6193401b8d6319d2061c1168a2481b3009403083f308023e84197833d055a047401b80d90ab2157c2828d631a7e35e40c384d514b903660128fa1065e0cf4156811d0472060c5124061804a3e8401b800b0f621acc0ca806101b208e45ae40d99a121c943938c4701b106560128fa1065e0cf4156811d0d66126401b917b0c52002c31c863d0c7e190c0ca8cfb1a0a33fc6838d0b19b60e1c33485db03e22064684860b0d8e21aa0cac33d066e18fc32182e3032a2d0450e82f7168d0656321863f05aa08b402c8ce519e601ee0c38f8880c30cbc19e82ad023a340c6b18187148d00de0128fa1065e0cf401b806107fe457a030c00100f601846ad407ba0a60092030c037004a3e84197833d0db20ab425e805a806f00040128627071a1cac39480611fea00dc03d813b9ab2026e35491908103126402d407b806e0094030872b071a1ca43138ff5009a3e7403d4037804a45ec0308643006d01860128fa1053e0184040803701361e2c1ff825100161c94393813b19d6362c1188b5f0ece2d8209dc0251f420a7c0308081006e026c0408037004a189c62e824f18ea0ffc78a84990f62107c3c58fa104fe1ad465980051909026e0128251000245ec3148fa104fe002c39287271ab6338c15d809b1aaa357430286c707ea0f3469b849904621b7412c888681030094201900f057500de0128fa1049e189c62e800104fe354c6528c7f07fe00dc3d88f15083e12640024061804a00048bd863f0c8a094403082091aa50186012825122f61914030807b8f1600947d0829f010201ec6bf8d930e5e3632040c02507fe002c3928c3a80f71abc039c6a91b15018612880011ab21aa46aa403f8d8e41dc44486dc8003000401f8ca700e611b401282bb01360fd403083cc80e7000401f80250c4e07dc1288d411a0a18e471c8d710472218a000c03f004a45ec12880730002115c6bf40019a0a0cdc19e863d0c9219146b88ceb05c6000411c914a80e700fc012825108da026c1e682bb22f601842018d7108ae35fc3248ceb046211dc0ca40458f3642d439e403f807e11b40128fa104fe45ec15d809b079a01843568073081e191c02240738c7a18fc3218d8f1ace341c67781870fe101860128627009a15442af902c807f11b401287250e4e) (ReplayFast.packedGroup 6 0xaec6cc903d0f9a1a9406e8fc7198a019427b8c970e3a09843228d9285771c94393866520da436424c8d33233a35f203fccf700a234340008cd7046600cc03f87d90fba3dfc40e903d1b320cec0368d4d06560aea19dcd0d0002335c119803319ee014403f87dd05d233140bb80768657176c8c3906d1add0b560008729065e1c9419e82d4861b000466b87290e4a09fc14291131b310b5630b8393222504de0008cd70e4a09fc14282831b3204dc65942bb866e0cf437b82e31f9d08be0008cd7046e089e3318d7c844700041a0832f04b503a60748f39064e3bea0fac48f0a4a131a057c33906560aa2052c017014a02ba0f7c0170156333a06cca25167e0bf45a840bd81b202f20cfca031436075c4f9417f802640fa09dc1990592064a088ce55163a3354567401f86921cc200bc0170be217ec00f81a303de04440cf852d05aa16146d786f10e2604ec18285ab03ea112c79b845d1b2904ee09d8111003e0b544f6413b803e07bc4e381110446127c0cf80170a5a007c1ff838f071a274478089b9072e1a44117411193b610141f98111002e089c4f681051289044600b8227073a165400f81ef1e0226b445b883308c204ec2dd401f931a0e0c1868111003e0aec1c88906822317c42f4865b002e089c088817f0676127a00fc30d131a0f540cf80170a5a17c42fd87130a6617a418285ab03ea112c375877f003e170c22c430d861a26321c8c1d703ea24920bfc19f002e14b41ff817e87072634111830d8786276a111c223002d0c0e3f58d82859b20ec41242238a6e067a0f7c25f002e17a42fd81bb07060c320bfc5a909a904461ff8c910879018e1a19056805316a43ae4017802e268403189db033e005c088872503ea0c0c0d1802902fe16f40f74111859a17c400b85e90cb6018c4ed833b033e17ec088853b0dd6169c111433b833e0e3c1c685c90b8a0cec3bf4223833e007c2e183908223018c4ed819f0be2005c2f4865b0afe130c088877f044616f41c8c47507ad088e261857f073e3cda0f7c19f0b0607d42e783030b4e360c3e48e40802f07bc0cf822303ea005c2df80290605005e24280168447121411180178722173c2c2801689ab1d843ae8377226d005e0cf801706050e462d5898d07222382267c5510ab2173a111c19f0b8a088c261c1a503460c0a252c3770ec1005e1ff87b70bd20e3c2fd85310b5607d437585cf0b0a0aec00b8ef51d76115c76a44a38b2e415a250c229046e396a230c9c70a1e274222ec9e712ae1b6c4e3445987fe0e3c76b8ef708ae3af222ac0b508910aee15d89e6889f08a481c444b92d227b437e89d08723076c49240f98aea122407c84ae803f007c1c843d5920e075c4924393a30a0aa2186c38d0726045c186433b87aa0442166c2cd13cd0c0e181833b11d51106676904e887b160c08843d7871e0e3474a8ea707ae3b22203c3e51cb9101649281df13190ffe2fb85f10d410fce3bc898c87c70ef423143c98eee43121e1c1e5120d0eee1ae8f5c850311cc14042278bee17c42d883791e46073c3508226873b0e3c2d7814d1e2e3aa210dc21b1cc909b6239826c87070d7c37641bf86be06fa186c58b099d0a261bc8edc84b3163c504421b87c20fac731403186a23cec3cf40298e4a068c2c88f36802f007c00b857f051222f412c8900802f007c2b48029002e0e34092821b1bca00c424e89070512170c186833b8606244c0f088c0861b37bc656838f1bd632c428685f70be2114c22a84570f5e37e442186a71bf60de437b81cf025e13dc273830d12f90a2647081e313b5086e10d890684b3079c47a421b806203dc470403191f223540f08978803f007c79b821b00620e34698838f1a96068c0d285f10bd20a2412c8531093e0f5c32d8d7a84b30e3469881a3034a00a400b8125195e12a448c88f903aa235210dc38d1a62068c0d28393033e131c6b684a1123223e40ec89c280630e3400f8f371a620e3c6a581a3034a0f640188537093d007e19e832f00020e7400f81290436000466b838d1a660e4c65984cf04b1086e0008cd7031e3434142895682530ac40c782aa803f0e346998001065e0cf40148017003e12642548cb302520aac10d87270bf617c43898d9d0002335c1c78d4d13da274437e84e112d23314169893b045233da10dc39d073e14ac0f7c9db00c723840f3898c803f0e744e3838d1a66000466b860f0e4e17c42fd801f04fe0e7c1e98527000e1c4c408833b1b39007e4ab800119ae07bc1c68d330c1e0e3c6a687270bee17c41c18029003e17ec1428d0d073e0f4c29380070e2620347c08d9d0d4a3f4c31b86c710ba1784662816705a60ad467b806304361a643538d92873f26841c78d4d071a461a1cec38d1a660e4c26383e31add0e461c883931b2e36642b343439f5216ea186c8d703c223f2181c3031196075447a430383b6075c45e42cd8eea26320cfc19f0be217a41c7838d059a196a0fac5830e4a0e441c981f48103020424f42d58346161408842cd890a1022156c829110507d60d282ac833f0e3c1c6819f090a101a0cfc19f07220e4c0fa87250b060b3424f8cd305590b360cf900b093d0b1635087b683eb067c4d2849f034a17dc2f885e90bf60e34162872702221a842bf85810f6e266c37589990d1611cc0fa867d1d210b160cf8971134a1dd44a0916d1352))))) (q (q (q (ReplayFast.packedGroup 6 0x10f42f985fd060a1c6422c443d887a237222cc5f90be6114e350907a88971a540b7444789060e7a21fc903087e111c0f088dc888f0c14222c1d7124110fe21f896505ea24e221fc9e9088a10fc4e681ed12c910fe21f84458ed6278a21fc8b910120da4481834b070110f60f08902884b0f5c45d81e511b10f262b783c8880b069420244218ef6390220bc77513c5101639383791e8106fe2c881be87ff1d9c82b43f3890a1bd21f3c5f30bd619721ebc3d703ce078c47843d791fe07844c043d5830a060c0bd8dd487a304141e7cf031fb10f0e2fc85f30d421d721cfc581082d0e761de83938a2211921c8c5f9004616f43d0438f88fe17421c6c1a30e4a0d7c7a0438388e610821acc6e91e150d06320905e86570064007832a867b1c842ba87ae867716ac117432f877a11aa195c5ab02fa032c0e640178192005a186c70d0e0e0222174c72308a6115c3d788b10e990b961cb842e85c716b43ae42e18ef60d643a142bb8b52160c3af82bb0ec10b5624285d080e70f940394033806608a402b8f1d20c900d601a83e500ae3e42021c0870086005a160cf0d057f0c9c0de42bd857a1de43b98b52857b2dcc3ba8b4e857719147ae866b01b50a160348f74850712242c984e4845f160424185ce81cf1c647098712808f011c22283b90c461d1a045c66d0116107200bc01701cd089e00b9152844b005c3704223802e42e210ec01720dd080e00b8f5e831b005c84d4187802e44020bec0170dfd05e600b870e82ef005c80040a7802e029a0b8c0171e51057e00b8f64826f005c7b3412d802e1c1207fc01702e103f600b900881bb005c7d940db802e04b2044c0170bfd00ae00b802a80ff122403ec575095d0196032889e80e7373c7f58fee80df015c81a406787e22d72032cf050209015639487250c46464a003c0a9000d01060d68aa0807b1a545d04007844e001c6a683e10002335c01e860920460f8402c800119ae00cc25c403d800208dc66b4007845e001c6b78041007a35f430c9006807b00f402a83ef1abd0156020918d1b26015439587250d523d4c6c54055887e01ca01ec559066e45ac0038d6f00ca010402a8d9d0002335c1e784f50bc61ed444b8d991966339c7c2803c80cb01942ac8337031a45aa020c0071ade0104033806f10963312037c559066e04bc8b540679abe01046998067190a01bc5ab842504ae362a037c04100ce32142b1855104ae111a033cd5f1a66000466b842719910106699804107d635f2020cd33000e35bc1f2900f1abd001e02a8d9d0ab20cdc19e855f0a1a019c6998007198a142426c889b19ee0bac16083e917c5001e03380551b3a001c8228d7c800f000466b8d330c26010403287290e4a18b41f3817d07a23f146cc8cb310e20a8407281891eb613ec0038043093244ac111406780ce19046be83f100aa019c327864100fa33da033c50d00aa36740008cd70ab2157c0338d7d0c1201bc7d1886f0d4a01fc662850920a2226c67b407f80aa019c037806500fa20e467b407d8002335c6ce8d7d0c123e8c019887505d2015c80d406f80ce0fc46be40678e561ca430c8ccb1ee101562ac83370fee45ac02a8d7d09e635bc32585d70e561ca4665861907d234ca02ac7f7198a01942798d6f0002335c019823700aa05e41f8807d0f361a9430090f319ee0ad488d40659a1a01940338d7d00fe0374000806f19ad01fe6ce80671afa0194686800119ae01fc6a684d11a1a000466b8233229633da03fc609046600cc1f08d1920462f941798f9280cf34340008cd704660cbc19e80671ade061c03f8d9d0112366415582850d8e2f344a987f101b60f7c67b8d331a9a186471c4089802e01fc6ce8d0d00ce35bc0c3800119ae08cc019872b0e52185c04485ff10f2190c6a680ff19ed022603f8d9d1a1a019c6b7818700ca000466b81f919ee0af43f8895d05060fa4659904b1a6501fe03290d880cf019403390d91b39019e00b8d0d061a0194000872b0e520cbc19e82d505562f345e08953057a0afc67b8cc50c860f3c2ff8d4d0c32461a032c0651afa019c0fc807f1a9a38e40008cd71a1a00cc11982b5011203f46cc86231a660fac44d8559066e427c8b5408980ce01fc6a6864f1a1a05dc0c38cc5079e35ba032c06703f201fc6a68e390c9e0194686800119ae08cc0198337067a185c30c8d991a6640f43e98f8120aa35bc04483cf05c901fe00b806703f21cac394807f1afa190c15d85fe80ff000466b8d0d00df060c68c4067856a34340008cd7046600cc19b8727067a33dc17182e10fee35344ce87d90fba3dfc174903d1f3236646b7813709ee080c11286091af90196686800119ae08cc01983370e4e0cf403282b500fe019c67b82e102be01b46a6899d0fb21f747bf82e9207a3e646cc8d6f044a04dc8858d7c80cf019439587290ab20cdc033806f043a353466582bb1afa0f846a842bb9a1a000466b8233065e0cf430b8619229e36648c38285166d01fe19b833d05c601ac17240659a1a000466b82330ab2157c032806f00d63534662807f1b3a142c15f84e1168501fe394872721e1019603f8d9d00ca03768798d4c80cb01fc6ce8cf71a1a000466b82330e561c9c31d82bb0fba03747e38cc500ca325c130917d1b250aee67b863b00fe3674686800119ae08cc01987290e4e0ba47c08f991ade) (q (ReplayFast.packedGroup 6 0x3624482443d935e362447d42d581ee0b543b2843c887f0b9c25c443d8b4a0e1c1c484730eb60b9e34882e687cf23244bb87f311e50dce07b89e5087a0dcc23f858120490dce21f8721033a0e2c1c484850b460f9c4ba89970af20dca1f3c0f7033a16a42e586f512ee16141f3835311e510fe07b876505a910f607b82d50b461d944f2834d01ee06743bf85a9080a0f9c21e8485007d10f61c58389135615e433e85d887cf1c841c583890aea1fe444f83e6880b16047b543e7902e26da1b9c37307af092c260438d8cfa3fca0c0c67d030103de29b88df0a5614341c2838b071a020c4e781db07ae0f9c21e89eb080a23cc2bb80f7095910160ed8385071606ac21086d9080a12aa21ec59f03b606741c583890e461ebc0ea84058ae625d46c488f287cf14c44e243d78a5614c41c689cf0b3e076c4e2819d07160e2419e8990871b14ac2d188430a1a0e344e7439186ee07ea10cc21910a10e361c5838702621392195cc1f06561ddc3b88c6a8657307c6108769184508b673b822d1cb50c961928e9d07b23aca192c3eb07c23a2a186c38907161eba179c6c1115a2162162c2c505e60bdc5e442c594660bbc52042bb8b061d1a145c1ef1e960242115c10703dd089e2d58187039d03a60d180e90acd08961ad81bc802f18743368088802b005400b4043802a010a101c015065507f600a830c83f7005415d41ef802a07ba052c015014907e600a822683ef005411241b9802a080a0c6c0150319061e00a818682fb00540be4179802a05e20bbc01502ed05c600a817082bf00540af4137802a04da096c0150259029e00a80a681ff005407f40dd802a037206dc01501b5022600a8088805700540154027836e06e4193854b039d00761ab8d34802b262400a8027003a07dc0fd877b03f210cc2918390803b009c00a81f9003a41220fcc5f90be617f4839828902961a8487c4027802a17e42f988dd03b6079c0138325123610141af86a11edd009e00a802703ef007421e40278ef610cc145838c803b10fc27d401593d21a444c4912103f617cc2f5865d058a1c941ae801d002a07f41f38f40803b00740fc81f71cc2390c773822b1266370c23986751da6035401342c58be617ac32e81f903ee1dfc7308e431dce08ac49c41fb858a0f5a013c1fb03ee009a203ce5d080e0fac76444fb83f607dc05884fa803b02d400e41fd8e4a07ec0fe8015082e144c0d2839087cf07e40fb83e719a1149e8688e4d04523882291c5f30bd607dc0fc865d0943128470c82311c7d144e0d1835b1e81142e2b7837d0f3d08067c2820089ff0d54709431b914a22ac3f48809063513ee1ad825a8093012426644f98b1a1d1a274c4e911521d7227ac3691b0913ce295903289e3081411142d985ba0b641a244eb82da0c42273c62718b913860078f7489bb360c21084bf0a3d13661af86d6857f07340e5854b057d1356009800f02cd13465a88a8f03ae2bda03dc19f09a229bc03d8aee89a307540ed8a82898716b426142838a1e0a0a1acc52906b1130e0a99058803b0d7400e44a38eda128a0fac57f03e912e63b7910e88770624736408b8876022a15bc683204109861b58f2a8427098415b41f183e2084a257d0e7212111867248fdc844f0d5c113445d84a24552146c001051911662d89002888b0d744da4017a0e2005c79f442586ce452215dc77b0575105e392912287af105c4c443c3890a14dc80540358c2600d21c8c92d11da075c485438d871a111447481db11750e367f488f0864b10941eb88c6858b26243bc89d70ede1d9439285f30bfa160c4f485a91b0e147c1e1828b12420b1419a8377072213ac38c42c5871a075c481428b8bf217cc16241c985de09bc145401d83f607dc00e402786ba096a011c30f1c190076344825a802b17e42f98fff064e07ec0fb8023002a096c05880d5016a007474f9048803b17cc2f581f903ee00741ba83791c36009c49f892d12b6265410586931c2a08dc32e8e56804f17cc2f581f903ee10f42c1900b0cba42a47068938803b117449f890f12e6031434a84731b7d00560e480230bf217cc7ff8361087e0054824801d125a009c6c3843c803b19d43b281f903ee007421e893f121e23c44c780c50d2a3fcc6dd8db9114e08ac35d401d8cea1d94344877b12061114487899512e6168c34884730649005621f81c90be617ac00a801d2092172424184850cbe0ed47b883b7850e127a013c027125907261bc82570cea008c1b08765087e035c481846d039224fc4ca85a1076d072621f837906c21d9401381e503c207242f985eb002a007447289df1dc2172424184851ec2197c4d383b5050d07261ba834b06c2443c45c880907020bd44b240278cea1162011c361066e0cd419381fb003a07dc01180bf019e034c12d8675087e03341ba83790392009c4968459927a15246e1893712661a2421e40278eca009c49f895b132a1a4c082820b1e25009e21f8027087a1e0a013c43f120607840f286750bf2008c34487390e7610742b3802708b2370c4ef44598be617ac0fc81fd03ee402c32e8e0d061e04a41844027802a007401385fd004626c4467900b0a6624a424b443f8bf217ac2198f010d1510f621e8459087e14b42d385f30bfa1174182814d0e2a14242a68db488bb11144814459920610fc1448444887f240c0eb8921087e) (ReplayFast.packedGroup 6 0xe141c585750959056e21081c9120a056c4f282cd13d50c0e0ef8922859b0b34021892285cf02840b8415b939e27ac210815b059b077c4c5415b8842248c3968721070a41cc0ad81571e7e07bc06485c708b227142ca82cd01e2012c08f816512aa1bbc36d8d28859b15bc0db898b06ae1ddc1868954850712540ab810d1c6108ae2b68385071208ac893843084570e141c5882510760c0a0e4c90508ce3da40e44219a116171c0be81ca8393119c21f822b0392360c7a6810704320a0c16689170086175c4e589610e4625dc37e877105cd0b366c18f4f01e2024c1c2838b070e12b441b883d1082209c89d82cd10aa2452166cd83020e3d3c0498f4d070a010c2eb82cd0dfa21544af42cd870a21544dd42839b06041c0788f4d01ee0e141c583871382247425680430bae20dc4f089631082167437e84e2843303dc16689c10ae626ca0e4c0f7039215a42a08545188a3cbc10c89dc839303dc1c2838b070e0f9c0788113020e072449389dd1392171c2eb84ad1e7e25ac41b89ef10821bf489d41c987ce041c08980f1070a0e2c390847f095a20dc41f88410f3202c408a8107022603c407b8283123a25442eb86db12c607244c14283820e044c1c38283025e248c26ec5c7057d11fe07b89c1122e171c2eb8f3f12c211fc4e586fd05cd0f9e058835b036d08ae21f84670b0a08ac166c56b0ada26aa115c467087e161426e816d045620dc27d83850716360c07884ad03be0f9a115c58509ba167c0ce838b070e0e2442087f909ca0b3411581df12e90b367a784fa845708ac6c184fa8457024c078822b0a4606fc23882cd1391148e1c283870a45161626e859f033a03dc1c2838b070e0e244ee89c113663d3c6c181bf0ae608ac07884ad106e21043fc84e50a47344c0e18069191513767e5859f033a137410cc0f7138208644a8443f88ce03dc2c78f7b01663cbc7a782590172041c0de843f123a27742cd89c112a2067410c443f81e2148c4f289110eee16120dec1bd064e171c0e582c1029210fc0be45c78196171a2ebcef10956171e064802a8b0b0e2c48b807d1219148e2c984dd09f7077c4c844dd833a077c4bb8219129512d62ba830c84331c841c2838b071215d436d821882cb0e141c583890ad60592233c46711bd0a2e25583750b16072c78681550aae07bc14584588957032c75a42e78b260e2c1c3913b05ce1e5418f8750872711dc1c9447f93921da44e54467884211960f3898a88b304dc5ad443f8aae0a2a0dfc35f0b22011c0df804b1a220ee430f84d8884303dc4ec4043a0e63d3c6c180431e7d0b361c2838b07120b32173c38b070e0b9a1cdc48320150b362b98431059a12b207cc419011103de07b898a810b3cfc042845881ef03e44db858109060e6c4f585a90b960e6c4f580f7133e1084482843f0a6614b44e289cf08ca075c49144658a1a0e1c1c48f3f20e602fc097847508c910fe2918421873627ac2d480f9136e120c2c085cf0eca361c4f2850d0716096469a80f1064e0d5c4aa807d138a3dec0908421002a248a1cdc0f70736267a210c1db11bd0e6e23a83938b420e1c1c4843e8567141c32582b2861b0e141c5879f0db63f92173c30d1dd905967e184ac81f303e40b2876f06ce0b9a0b2c47302ca27941c98467073613744f5439b93d60d7c3928585034603dc1c2838708421dec1c88ea10ffa3a2c4c280290c961b3438c80170735119e4f583930eca11cc2d487fd0cea390436c84670b0a0e141c583890ae610bc412883b095614342e6446789ba27121ebc42f059a12aa0b2c385071205921c9c0f903ae241207cc393124603e4253846712120da43b782e7870e0e2423985a105ce13021c9c9e5070a0e2433e87750af20d3440b88a7104e11cc21740f992460e4c0f0857b033603e41eb84678ef61edc6fd86452082429425a43d781ee0e2c1c383890d4613ec1b283d70d2a239c101846713aa3dd42cd8d430f5e20b4239846288cf160c77080d3125103e61c9857b0336107c07c85d706d20f5a07cc39303c215ec0cd838b070e0e242398f3f01f202fc4a388e306ca1a54144846713a620b42cd87af064605ba1c9c1e101ee0e1c1c487650eea11fc3db8dfb08e63cfc8398645017e04bc35090a5096a268c471828907b6274c1c989c8896b1edc33785f506f241cc3938dfb0b5606942c1851f1ef21cfc79c84f7096a125a1ebc72307160e241eb44fb87160e244a4872306d20f5e2d083d689c313841d9447f8ede27aa07cc3850712060207bc0f7124603e44c585c70b020cec1e184fb08fe1dfa2e3c4850b561bd407c898b070a1a8c2e383c30b9e27ac27d89b70efe2414348847306be3d3c0238e928b8f03e43518485131615a42c285830b8e175e4a489ef1376157e1a6877508e6157a2e3c72307160e242d08691097222c43d7819b1aae11cc47b45c18cfa370a2a4c52b09e617440fcc5830efd03e607b8923090a16a437a8d8713160de479f90e7019215242e0850d0a6e27944e289cf09f6237c3ba890501f216140fc89548b8312144c58a430ba210143b2890513ca250c4db84730696157e34a886c8a9312144c5852b0512290c291c4fb120905961a685790cfa1dd40b245138db212aa27dc1e111bd05960b2881686e711cc14c42d5810612b207bc37301ee147c4f5898b06e60b540eb89b708ff))) (q (q (ReplayFast.packedGroup 6 0x22e07481df03ce284c07481e703be10f422985b31e2e022c08f81a3058a0c2c3c08e7101a209f453440d18b5e123c0898f770196034422c427d8dde39fc1c98a32834703a421e808b198e16cc83981570b5e0de408f8f1706b61e1c13e408b8b66010c0d1808a88a71dc43bb8a6b1426010c534443d81d20b060f3828383ca27f2089c58b0b5e044c05582c0823f16bc141811f015602842e381710399047e2d78283023e13740b885c708a503a60748f1714820d7e0ee8b1281d316cc074878701d229040ee81e3162616cc5608043034503a652080e906be07740f18b13184616bc0d2872706f21edc6fd8f3f20e6439c04784f70192055c27e81710ace2b040f7858b227a047c27d86ef0a89047e1ab811f036d0d7e52081dd03c62c4c0458ac081d329040f181dd180a165c3a485b30ada2b0458981a301160cac07488b7106616ec89a913c81d3165c23c84ac811716bc39287fd0b223d3c7a6808b01d20b9a0d1c5af03461e0480b859106be3d3c6c18f4d05ce043480880e9087a022c26c44539e1a0ccc22982c0821f226408744e98b5a1f5c274410f9ae643ac087427d8ebe09f43b045f98746102a2fbc6a3208238ca2fac561068917ce39d868102c117c62d690c28643103c20486191fbd043e6b98321021d019e11c80668bd7132426586e5076917a612080908bc336848258746898f16241c587470ce60372116c22d098e08c472645db8bc63dca2ecc02b03de02421a7c351069e2b0a2ebc7790ee630822dcc76d18450d662c483588b6f0d5478344618762188c23045b58ce607da0fec75703f9167e0b890728b1f0d8c1b28b868a372b2428d8ad883fb0adc0fe4405880a2cb22c2c5710ad62aea05dc3ab01760e62159c14d0b5e0acc81845478ae215b45684545858a0c2c739427d8e0e0fec13e90b703f9148e3b186490d4113661e584d8811f19bc047841c858b148c1628bde8a8317943af853fa0821d82291c2c5146e0bf45e0451d81820baa27dcbc918421b6c60644e78a9a3ee2149c33905250bae13982ea89c71a1c3418088898f08e41164317862e0cf225fc295082d12d685b868a895b1d4c24dc69b1729125673c83eb07c23a0223fc36908f30dc45c0446789ce096a232cfa11f76131a229c54f012110fe121825a887b008424a8160828f05440a3442f8666439c07e42c384160b0a132c31504c9108620a849b085d101659186db1609051e0a3802a80cb01943cf43f981fa0d1203ec54700f90e4e36d8a568687128c23e834284f309e4834438b8d0a1a0404443898d2a0e0a1c3c53708090e16299803e868f0e5c21842c786d20b1a18cc3a3073102de1ad80b6861b0c6413e430386060c3219bc245049a0d1218cc5ef0bea114a0f8c10515c1009e01381f0801b009c006430d804e1782181c0270f210b362ba86db0e6d0b1e1b28bb081cf4224073426b84163932131c27304d5021e1ba8227010e22ba12cc69b08e20b1a0fdc35d03f508ae23a86571df10866322904121ee09cc88141d3869a1dd443641c98fda1f841b1820b04c506fe2c380a5075638b2034c64b00d106f605f8ee083770d743a283b11c92188c3a04027804e10840f2898a80d33d847d380691a4103de1bb87090ec5009e07b802713b105961ad8efa822b12047b1410f8b5e05c40e94027920a0454087898b037e05940138302824307bc7a74115822a04843f989e4822b0454090416591be14744e2415b85de00c208ac1150ade1c84087838b071216d40ad81bb113e1fe40ce81c9037a02cc0b241c98ade0e241c58721021e16d408a81bb113e1fe40ce815b093207220ddc15b0b7215bc10c81bb022e0d1c39986d9205e08ac4ba897b20fe14544b7422b843212640ad81df03933dec0e4421982b616e44c581df037a3e0c115879f04322562115c0b3122d0866287879f129e0a2448641bd937624544d582890a1e26ba0adc5b70b7216d42b7867d02b500561bc8014822b043c08a81bc837f273c28789c4837b273c0de850f072606fa0e4c9ab122a06ec7118329064e02ac0508218837f3da44bb41bd8a2e237a059c2590166163c05c81070379056e1c2838b071210bc41388a706321cd208ac1211ed2048408789c5004e143408a81650ed2165c2b7872107160e243fc815a822b04547d6826903de05440c94165833a248a0adc89f0f3e2552090c46511bd044e2d7848f0b16068c0e68f0d058205c419b9060821f0724482815b084205944e7846507ce1da42cb87490e4603c4090804b021e044c25a82cd061a20dc18f819d1e0a1d4c1158115020e06fc486422b8d362312087c58b021e045c1c3412181e208ac089858b1bee043c09083879192077c45f82e78b5e171c0e682e7058108ae39680f7070a0c343c08d2e822725dc46981df0226041c48b81bf8b8e3b820b2c9e502ca056c2108905037e262c6c487710b2e1c8c07b838507160e1c1c4843d045615b42dd885f10c21fe4411842f0cea13646888d1d1a1e345c25f83f90a7d10f6238822b83ce23420dfcd83120905964c5815b084224140e481df02ca274c3f9843d137e11c411541658b2e1c8c1c28027124e360c3f98d8901e2245c0df891502ca347411584790a5e127a013c14d1dba3b841988327087e009c77d80ab0a9a03bc2e3443f8226041c2e3430d87160e242ba8fc3059b) (ReplayFast.packedGroup 6 0x42bc06f816d0da508de11b82291cb10af631582bc8c9f0fb41f886008c5f037c0b6862f05660bfc3c38445062239ec327867d163a076c60146558cfa2f5a315cb730cfa2d8a17fc2ff0c562d3a327cc1d03b62caa326c011001e0cb2321c011202918be31784eb89d6037a317c2b304a2037c2ed816d0c850af615e862e85ff0bfc1808bc68c9330e45ce8c290abe2fe2317cb73169e2cf45b18b3506ca0d3417e862e8c871e1c2228b7121b6426425fd1151c4102be83380af097d18de0728ff68c4b226406b460f819e3cfa302ce490c09106e1858566879f0da43b7862503c2183c5558349079e1302159cc1b0566106a312c1e1153d0ace21982b2828b053c0a2812c8837306c31b841b01be2e143a287650f0a18941a590731e7e04bc05f90ab17de2ecc5b8864183923c6a31fcee11f5a171a0dcc17d0a9a152c0e781cd0662032c2e381b901dd106e31b80df0e8a106c3c246378c521892316c69b04d918ae17e8b3c8c1f0bf40f08aaa8b8302941a945a58a6a066226fc18302ea3802091c4810a6a048a197c475065d11e61c08fd906d22eda20dd0a114c503de11a80f686a70e6422683ab083600aa18ec31d17a90b9623d82e485670784571426d8eaa20c41f1426385663b820e2c4150d36083a0c8c0c9022704240c840df989607ec08981c501be307413185a109b22e4a131c35106a62f1c7e58abe81bf037c0898749038a0cac0fd82630b820da45958ae5176a0d2c349845309be44b4315426386d204f41ad8fcb016e02c42a78569036e041c0a48b2b16062bd41a6867d05f617520a4c0b10b8e13740a4847881bf044c0e281fb0b4a1d2419580df03ae098a06fc5a506d204f47e5856904da0d3433e84d90baa037c5be426d86d22ed45b98bd710ee3c0c00f426395ca2a7c1a684d88497028c0a38196838b306c08981c503f5083e391848904961d520e2c433041e0bb418e8ae32156075c59481c517a9083e2198ae30696114a106c3691e3107161ba826281bf0bec59a403b8d2a11cc20a867d0af21c840ce85a306de0e0c0b7882d106a0c5411e823f104622843d787c50fca09b429087b9038a099c01d860f0d92037c106820f0605044e60d81fb022618dc316463d83920bd431dc8011fb118e617d80308c6f19f4632462d8c5a31a42af8bb68c6b1e1c130463383ae2b8a316c78704c22ca4863862c8c5f15e42ea462d86ce31941a685790baa0c740eb8ae31f962f52315cbf105ea2dca18ed12916e109862d883790639044e63381fb0c4a18ac5d98261170a0d2c0eb8b2917aa0a2479f811318be02fc3b2859b071242ac434883484c32ecc13f90f50696075c5948bef05123cfc62f80bf0b360e2441788350fde20243f28e0f04c118ae0fd90a10c53075c594462588662b8a310c0c50711042608481190055187629487008c2f0abc39c90668c1b1d3c301865c8a2f144485d42999c1a28920fdca4d1482298c253861303f6145c53589fd1456105425c869108e60da41a58299117202fc40488af1fb20dd43068a3686e7105434883728c1b0bd451241fb94c6184c306837903f629a2309ca41094e0dc61b88a128c1b157c515437183ae27f21a3c573082a11bc1a3421986e21a4c20a8473043116be239906287c7166c20a846f07c503a62d780e88433031414c411386f21edc6fd81a502260862305c1790ec518161e6825a8c070d7434286170e8d180674783e91d7d17fe34282ba8bfb0fa474d456b88221904204451794821dbc53544df882a0dca1afc57907250ca600a81e718090b0e16180150652079c0f1843315710ca600a808b0eda079c6008c070a2e165c23b85bb10be3c142518b8c8587005462841ef820a2e3200ac0150ef200543b2835f0ad607bc6de85908517039c19c90f683df175c00a417784de0b0a09bc4ab051603240bb8459026e0ca405581ef030e137a00ac1e70029136e1aa906a862f20ac1c4401589b60c5c2b581dd21ca0d5405881b7002a2c4a26dc56b011616cc89a8433147613ec37785390f0e3b7a161c36b058502be12280ae863f1c9c1aa906b04820ddc13981a5216e081c1028179030e41ec28e8d20844b02c41ad90e5044a06dc2558551021a03f4835431783ce0c5a161c2f905850c5e04584db063e3c3c60c85170ada11f42dd8861082a22842199135184a304440b8489062d0c7e04585970ada11f460a8517063d136e26d81e31589136e2fe85170b2615b423e831f8b76217c4308f0510561c8c20a86911e86130423184db063e1eba2fec08b03c62af22fdcc0b17bd17860f681051529068e0d18b948bb3077c52045918ef216e22b5c1e31581151606c82ff2051112e23e8595082a112a24ec521093a3f5a27ec35306a229ca27ac69115fd13663b38f44895b012c2f0447981fa176212cc37104b1072617a81c888a71dbc27a4035845200d21c9c77507250a4e1aa8292844f0dd411344458bae43fa1a7c349069d09861bc826085d3168417442138e46084a002c02f000902f60b680bc887b0d341a58ad2811711dc04543d186ca0da45d243938cfa4492185c24104861072024c7b100910a562b6856b149109f625c8aa4822737ec383870d0f6e0de40d2835d022611141c587410bee162433883cb216e0a5412d41a3820a308a089c0ad0146167a074c171039d0346177834907a1)) (q (ReplayFast.packedGroup 6 0x1ddc23e8176802b019c0ef80151481019e509801583ce07742d98067002a2c2a01dc0c5007504d658981d9158104260288afd03be2e52033c01d13e1014603380511729041e2f7911881c31bf45e040a1a10e41ea033c06700a22f22033c0510142038403340e7855e387425d915080d301a47a4907a81c341cc79f80c902fa0de42d890e70212050c0a58f2d1dba16cc1aa812d040a387407380e10c2e040405781071c222d42083d0fd074e059a070c3550f0e039a033c0a100a2019a057c5b106f204d4083907a80cf2904033835520e616c41bc8727034a16cc89c80e70f0e0ca402187a30b1a1b9c374889321c214e420c80af063e05e429180e0815f019c1aa80e7065216cc3c387a30dd202d411b80ae81c338440f18a8280cf16cc033808a815f16cc1bc835501ce1e1c19487a30d12069418780ae80cf019c3c380e08427195c36041078e9e423a073c379034a1edc6fd90410c8a090c07340a180a2041c0508c2282cf305428a8bfa814316cc3c285b902961a8c05087170bf643a2050c5b9014208ac0b3850d0b0a11dc2cb8062837320cc41485430b7505262878ad8820f0144083814883231bf4559414994820b0c00e8ac0820f01440f18a4080a3064402881e5155a02de1f3813d016e041c2a78148832301440f38a3282cf14a4115405180a206440dc80a102cd072611a808f21ad06e651580151745064600e805102cf079455040e19bf61edc32285b106f21c9c0d280e10e0e138c2fb85e5048641cc32c85b70a0613dc19090ad1f69052e7788307029612ac0c8405186ca01441bc85b102ce010c0dc90a11e7e41cc8738f2d017e03240978143021205f41308765025a081470e861705da040410981e515a22acc547844b03920c5431d42138b1a0eac1d1860d03ca2a3c28d8e1080cf1e8c374823706f2019c1878212846f1a2402190730cb218dc7da4213816a1a243d181a5015d074e19482828373059c02182c082cf16cc31a85b302ce1e1c3db83290d1a29a4526847d03a5059e1aa8379034a16cc3c384450f6e37ec322828b1e02019c796830f02ce07945598a8f05ee09aa0b3c30f146e289417a826a81c33e2c20c85f68157120406585c7014a0c62033c3791ae617c4388815d0a39014602885910866019c21985b30b2e02ac0f287850e8a215c251854715a22b6445b847d106616ec286850f04562b72055c4330b6607943c289fd0e8a0ca2033c1e515d501462d9832b03ca01440508aeb01420d942d985970f0606e42b7834d09461a4c26c88b5116e22e4568887f106620241c086a308ee3ebc36085bb0902019a028c1e503ce01445368a010ade0d3408f825f003a298452d8a5108fa164c287837d102d01460f281e70b66165c055834d0f0608dc0458269044a0f9c05890e5021a13742e390fb02ce014403580d7069a15bc2cb872303ce0d942d986a3090e0f4c082869b116222e475c8e611b62371c6c888a11012117c7fd825d0f1e1ebc1e4838104261e6c07086cb04e109a626c89f8846f3c044fe41b981422ba2055c59713fe047c1ab825f1a6a311462a8343149d02867978269015602840dc422b8c7e04640a6819284370bd4106417786fa0e4a091c36f08b502ee7a48320804b306c05d802502463c04555823702ee0acc0f08a3117b22df41b280b517ae0d3422984c121ea22c47788f231142034c7f981cb8cea19820bbc0bb16fa0d9401281231e022aac59e82b317ae0d3411b9073025e3cfc05f81e11462428487a8641177d05660e488008247009478080bb1606075c55540bb84360094780831d024608dc01280bb06d20d945c28a9f176e42840f08a2881770d24018838110021fb405d81e102b102ee1c088031142200415980bb0f0608ac4078ff30db219d40bb845314cd05de0bb845318ad05de05a86a3223a39f46d881ad1bf2042c0c4811b031e171c83a81cb064e0ccc23340bba0e6196479f812f017e03240bb8ff30cea3ed417f8a29144629540e480bb030e28d217fc12f214205f41d5830c82ef27ec85082fe82b308ac839812f0cb216c41bc8727034a2a7c5468ad70b0e05dc558815902aa03dc2e084e304aa0924128874f068a0b641648e0c861b2da45d481c917d10bfe54f8a8d03922ac216fc3790b6241cc32c90e702860d4a115c45315cd048e84a8025069208dc11583810062200c4028f01114221fc091422b804a0bec7808036824700dc4f8863315f62c8453c8ff3101e19d436c812304562c6211bc2b3088903e61cc8f95075203e210dc2b318c9037e11b8e3d0462385a012c2df04360acc06f82ff004a2f5c5e78bc717b20d342bc865522b9009616f821b061a037c17f82b30f0613ac73d84eb01be0bfc1598783004a447473e430d81be0bfc15990c1069211e440188a1061a1e7c33e8c4d188244d41e7430d81be0bfc159845318d10b7e10d90d285b7004c007816a857b05ec6ec421b856618bc10d8f6f20e616c41bc874f2146037c15e90af0c5e18ac8398379034a1c9c15982db0eae0cdc222852684370acc31780df057a18ac839830d02b2086c16f889d20f5086e31790730c56037c15982bd061a05640ae82ff0cb20de40d287271c1a3e8419b82db20f63d2410d840b0c910c368398379034a1c9c7968e0d066e03ac16d830c8c5718bc31590728cb3034c79f462b8566) (ReplayFast.packedGroup 6 0x3bfc7908f1f009a3db4184828b1c1a2d12068c0030e920acc18287170b56160c1e182030a6606d435f87651eea07c45d680d117d907c63a486a306d207c4108c69109820ef445a8eb70f2e1bf41f18be683e30a2c5f241ef80060acc3bd826083db0bfc0f6860107ca3a5a0f6c3ef1d1907a60018c368387381c0e18dc083cf14dc1c741e583ca1dd43b38c2283cb31ac3b78c2083b31b6c2ba81d883c7000c5b841dd80062ca20ecd0e30e65074e0018bd4837f157c58f41a380062eca0c8c0032221020e2ba86db0106228419e84b108460b3206ec0031835026604c8e688087037413d4003800606fc0f381e3066d000e0218002826b064456e407f9a6a27c2021c04300fe1de456081e3087101fe3bc804300fe04d2084c6210f82048a045c48907c60e5c16a882c80ff16cc3b282610421019e18d8c2280a305f40e640438866175a00ac6891f69000e00a8f01000604244fe4015800606fc2ec81a30006022c0df8051002a01fc0218a0d1422282c0ee859300cd010e001808b037e3cfc83980430b2a0a5405f812f03a6079452541d3800606fc14a804303b20d4402185b3109a3dba03fc0150006068c0e98f3f0c1e03240658458802b000c0df80510346022c0f881e9002a28340ee8a05142e2c9c1a140158006005404581bf07ce10cc058813d01e207b40f7854b00fe02fc15f8f0d20320dd426a41f1a26a068a0ecc08b037e16540f481d914bd07be51e8a5f14a60b1c31c8a2083db29245278a3907a218e450f406780ce10cc50a41e5837e29241418a4e83b30a5c52c407f83b201fc52d8259144d0766516825914d9074e0df8a128347000c0df81d2821307945204051802a0144503407d88fe2e641b58be08007000c0ec800300fa09fc028916280fb01f40d181ed02122c4c5a890a11e5a196423b8bdf0612082c1788e4683db07b400141a3800616cc3c286a303da04246118b1303462d4434d88b508ee3ebc43f86c101a608e477883091cf907b60f28b9483bf03145cc41b7861206620a4c17d19b104260f2800280fb0144582407783721d1a031c1ef1811000e001806300ee05240ef8599033a10cc0588fcb1ed204f42b4835b036e04240788c0500fa308488f889f1056188203ec47d172e2e3c390867d223e0d4c03e41df80c60524589410997862c045e58bc5021219f42cc819d08fa1054310882d1046228424e833c829301dc03180030866077c05bcb1f15fa157c5964077958209c4031c0b7158202dc03b8f3f017e428402880630b2a0a941a48aa11fb20c5c4004063816e16cc161806280ef02dc15c8051000605240f6835f113e01dc45541ed816e2b420a4c0b708ee0144031814903e207b40af8adc83db02dc2ca856d0b76014413f825f0a363c5c0a68309216505262d987850ada02dc2ca81ed0b7605245748aeb15420d742c48f5483db02dc2ca805110be07b4782882b1de209f405f838915490b06781831883e3165442f837d1e0a3c5c0f882c08007000c19bcf011581000e00181df1e0229ea001c41f1e02018c39685b30c6a000a033c57900cd0b962b982e4865f38dc30243298b360cba18dc4d30bf501e6007807886330d2418c42ff8a1a193a16fc001066d0a5623b81fa8423164486941e9852a07ea0dfc16d065106e639285f2813f0d74263409d8ece1e4a03cc013037d014e839803c805f0d2418d4003838202d4031872d02da16cc3c186a3005e07a454b87c70d2a1e9c6d8809f00060272017c0630e5a16cc3c18051016a014c0af807908ee1a8c2ca83510ade16ec0178aa080f3014415c885f10ce01de782880904fa007c5bb40538d460d4413f856f0e5a409c37787331dea227c782827d0d2a2a92017c16d0d2a36c476980d31b8e014c017809f0f4e1e7403c80770a2a0bec2298ae080c706e40f28c0503b207942b885b304220b7c58a863508ee16545cb85b3184a1e0c351810500c63ebc45b848110662ff47d88515181e057c60b42df83b20b7a108c27f00a2424a0dcc36315a20bfc0b68393069e2b0c0ef8a7d1546165423b869507920a248508f3f20e62b7c55a80bf025e0c6440088070fc220ac3f681b904ce11ac197880b0a1e08447c443c995461a5423b85b30f062bb43518faf020a120445a8acb10fe084c5484393a2860b7e8498689016a16343a287a30b661e1416f83cb0f0a3a7c77f8289214216c43508f7d0ec50df6433880910be3c141be827d20ae2a5a1bec37d158907b6433880910be3c140f685e106fb0d2418c8ab685ff014417f436384fe01448a18a7a868310241a0841086af19742084353913e229c413842086431a5427a407d80fa142a18fd133032e03940b5431d981a0e5c5fd431986c636da186cec51d1e10b46d441158a6a045217fc2ff1602076455342ff83be079453942c38e5a18d20afcee1019603240af814d0a52064a160ca9d03ca2e42145c34905150ae61b28369154907b656281ed155d0a961778ab2852f143c23884150b76217c415884108d20ae479a428b85de08320c8c19115d501960328c6080ff143c03f42838a1e142a13ec10504f909c60ef909283a7074c520401584fe0052135c11d0b4909a683c87df0819097e0a48adc84bb12fc11982391c7d08de152829683bb283c2878a10831b0f348a6417780da01a200ac0510029059e0c681b680cf)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c231805d012a083c0cd81a103d61eb406340958172080c5d780a70b062a741e180951735036e348847306da02e42d580db172214b477080bf06e61d943b385cd0b06308206dc4150b4215cc136820f171612146ab40b98172036c5d5804104060c142d583db070a057c3b284830e2e1a8c7ba8bbb175a2e1c1b6821081b72e7c05cc5ab090a1bd45d54041860a0a2483981770082121429b80af081d01065cf828900820ef45d6404181b63cfc064907302920a240bb84750286080c1828ba3090602e401880a509de36940208de681b707bc5dc819508f6107c83981ef051205dc1bc83050b5619f413081ab01b60c0c1a3c65907090c0e1de8ba681b73a8c2e480da83570de42ed90a520f63bf4843868a81b73a8c75583f107d23abc06d8e86832b0a2479f80bf20e604bc23d81ef032a0e5c5ca867d0ae60d7c45388270a41065628b8bae812b0d2c23d8397082a06042bd841f0356066c1be80bf1e7e386c09781e103f63b8400f8383104220dc1a38521012e025433a86770cf60e2439184c10d22168445888b50f5e06543cb848b091a118c1df83c106050e265de8bb10b06456424485110a250e0e7828841097205045d8437d883e0df40f081fa86fb0dcc23d8397082a06041be8bbd051241cc5d7812f07390df61b981ef17750dae296822a84b306b4254825886d31b0c7f942799666121413c42bd82ea381213ec183057901ce114807283a709f406e82fd03a605b417f81e103b6038411281dc858f0acc3c3425f84be0b1c0eb829486cf07c415181d705dd0d8e056916486b7037407081d703b90d4e7648ee31b5a10ac088435186aa437a1a1c6630685000e001834d0ba90d26159832b0f060d0e2508036867b16a42e985ca866f1c948ac910711250c6e20a8573072e11bc1eb40038006425218bc00322390ace00182b283f7000c0fd400b8006002a17fc003212d0bee00190aa85e3000c57d42ef80062b9216ac00315b50b360018c1283d7000c0f542c780062c62161c00316390b060018b10857f000c51f42a5800625fa151c00318390a5e0018c02852b000c5fc428b8006299a141c00314c909f60018a6284f7000c511427980062cd2138c003169d09be0018ae684bf000c563425980062b5a11cc0031519085e0018b9283e3000c59541e796ea1dd45a841cb800607ec0f081d508e62c2a0c3c1871582076c53d418783c2061a0e2d05f081d06fe3ba8ae8830f07545894155877a11d475241098b460422055c0c902ee0de40aa8187015617e430a90e082b70a243bf41598aa6154413c812c8283166c2448511077a1392070c00315c5022e20a8141070501961cb8e88806316041cd402f8efe0f6a00fc003003e0194070802f18c62b746308c5f0b52075c592830520e63cfc5d6812f017e1dd42af803109063122017c02f004b000c012402f81c20d24032801f005e0c142d5808b18d62fcc5dc82611e7e0bbc3b280bf1fb2166c34a880110560e241948c4f070e30ea045c08b20e63cfc05f812f0b560c143ba86590063163c1c28031170e056c5d5403182b23cc401882fb168905665f58b6b02b20c62045c775060a163c3bf8bf507b60bbc0188c5a805f007c03280e10116076400f806501c2022c11c85a9005e120c0eb81bf15f900be3ba838503ae2c8c20280fb0f3e00bc17d8af681172bac57485a90eea071453d830515662a842af8f3115a2022c56c41c58b522a8457487750396120c0e241cb86ce2ba41c28ad900620bec54740e18006019400f8aad17b62f745ea85a903ae2c14101830506f221945bf855f17a2120c1c38385015e2cfc184845d1c19036e3a7902a8117120c1c240838b021152032c003003e1d243b7877f0116020c56e8c5f03ae2c941ed8bad00ca314a041c003003e022c3a4877f0ede03840e58c6503b20c1419d83db01b6121404141d983ae2cb20e5c0030e921dfc0e580250b3a0d243b7830506760a2c5c384d917cd072e00187490efe18a42ce83490396075c57e41cb8ede0ffc26c88b103ae228458f8ff3090608bc05a81ca81c3000c5748ae301c20cec55081c58abe2b42070c3491542000c53d8ae30b3a1dbc26c8ad103ce07c424f408b8006007c3a4877f155a2f6c5ea81d7160a0cec5bf855f17a1020e182834901062b6455981d915d1020e0cd859d060a022c805856901c20a2c5c38be717d6041407d8489010622c2070c59d189e2fcc5dc81c518b1022e286853701b615f40708b8717ce2f945f5869b01f6022a070c2ef04de0a8c5d58c2f0c5a310a06dcc4f17e62ee43168c3a803f007c06d8bdd00060acc28f853301a1036e001801f0566160c55680db03ae2c1206dcbd30e92080c18283c31eea1c5c0708b7f0d462f343498216803f000c1598583003e036c29986bf0a3e31446318aeb04720d2418283c307b6459c5fa8bbb187a1d9417786950702429c1f140db80060acc2c180d118b62bac07d857701b608e60eb8b2e81b7318c10183c31eea1a8c5dd8c3d0d2a14441de847501163a942418c5081a3000c159835d0b061dec7ae87430d023bfc06d90a50051007e068801e83e32a8443b8693018a22d43cb8328803f1dbc1b484c11172202400f84d081a3000c1b482b30b06080c18283c301a207c45f6876f058213020f8c0031eea1d2438b82b30ede07c43d18483002a) (ReplayFast.packedGroup 6 0x123c0a384cb03520904809829104b606dc7c385ad06f5005e00b8090808b05940028f27099215542ae8043800a0fcc1598025088a1e1c26686d9022a003c135819304d2404c015846d01a617a402881e309420d9c3298111209a1142015c34101ad003e008800f015a0e9c1b180250afe12140994005808a00ac00780ad000a06640c9807900921c941ae851f0cc61a8c0d6804f075e0224021821f06120d6438b91071eea09dc328838a80870b4c0a982d71eea1944021408986ba1a0421f4043808602220d6d0851f42091418484c905920b3c2fa4133a0160cb203cc48300f101260cc8045005604cc842804882670114015800f000a06640c9802f0cc6127c056816502663dd416d830705a6007c0ab81e907be39446d38e291bd206b41148a8283d336ac7088fbd1be106de12a84b48267198c0d985a7091e054c3b28309000e0d54076825b0bb63e1c7b8813307e20f8469c41339ac20f7c69e402fa016196401740499f42012426486cf219903b619f841a800b0acc00240458b1215fc002402b83d200ac002c02504fe12643318787001611146fa8005090e00f40994005883e02d40028dac805700ac2aa85a90996132431183b5090602d41cf86670ba100ae3c68045070a1734331876501a603543c681930aba158424785e9020605f4015835503d500ae0c980ed070a0354069855d0bd200ac0a781b683df2d545778219166107ae0038199210a07ac12d9147096e0eda0f5cda1076d07a615986630332064c28f86bf0d4617ac2aa855d01da124424783850206035406985e90056053c0358717061219441c59106839317741d98f1f09f1070658f81d715a106ae2a78e348343007c27d419b8b0208bc33085570bbd06562a78e268317139c494417785b2204a0b0c47b0619057e0eb8657151d055e32b84d082872fdc4b68b09171600ec5a341379d9e19f408841338f0e002c7648475093d0486244831a811b16a419982430a7e0232089c4850a6e06f2080c58305c10296159844480cb0a8c17781e1050500f605286a3014a014c01e82b306561e0c03280d3062e11d476940e7877a0b52032c03d014a0acc3c1832b01ce052c770806481cf00f401240b381660f841ec8e9a81673ac41f58e88814b00f405240a788ea1252052c2b30c69019600587170322198c775403d814a14b4029807d0082025410186a3007a3dd434a80650ede11d425c88ad1df10196296853318c6316c1de81551d62120c422806518a10296029807d0082025401e8695012a1a8c05286631db10296101809502263dd4351866307be3ac204ac0a5012a04ca052cf3f019241cc0a1814903de0a241bc8727040616ac0d28483006202cc05283850202062c00f80a707323c5483340a784920d5410280e7068901f6101804100a601f42c084831252198c7ba80a70d2a1a8c01e8eb107ba3b1a053c07d0062120c33183050406087c2c089290b560e14020805306f23cfc8398101017e04bc22e8e0d16962d3434a80a680fb014c03e8121026741cc79f80c902920a2404283050b56098433181330b8a0a1c0258461036d04ce83981431e7e0de439381a50266072483d4133834a3bf4368816082430c1402086950d4600f408987170cc63b94033c5fb00ce3062089c52d035501f6299809500821a54182807d00a6057c61140958b560d1a029cbfb00a607a4089809503de361c24181fa812b07a425381e902423ccc0298095008241cc0978f3f017e2f9431e8b5c812b044c0f483051e2e07ec04a8137033627da090c7751875044e0f484a70329014e5fd8113187a1dbc0ab8053148e2f9417b8c35041a0c4c0994053834207a45fd8c3d0ede014c0a1817704060484564834b02ae30d410d8b5c82af014c0a68a4703d205dc2c1805302ae07040ca8bfa83833d34173419583c22b220bbcbfb187a1dbc0f4877f06760652089cbfb03d2044c253819b1599044e3b7800703d20dd445780bf060a010425c85a111723b34404823b062a3f64253819b13ee136c17e8aa880a730f40f480410b56073c1b0837517f605dc0e680c90196014c7df80bf0972168445c8ecd10120c541c082ed18de137c0898a46837b17440fc85ca83573b84131854d01a6402a0d0c1e9060a2f920cdc1e9060a07845234195808206542d0819b17fa2fdc33e85ae833730ac020855f187506565ff8c2d0abe30fa0bbc76f1879057e1828bdf0b5600c4602826d182a3b8413180bf0a9a0dcc3b285cc807b0c1401e865716a22d145bb84750ede12e43f388b3117219d43ca880906322cfc0af910716d608541b58b6c82bf2ddc3b780410efe057c19d8b6482bf12e445a87970d2a0d941f1855f06e606f45b7403d97f600f4182804116ba0d9461e8be50ede041417a820b116a114c3f1826482830d3422940db877a055424185c903f6146475640b98b560fca020c0411456129c05c8b94818f1dbc5dd40b983c22a82055c5830a76402a053c141108e0ca204ac53b006101761ba88af0b56073c78b8483006202ac29d404180822eec02086a30172080c18285ab00ba160424180b306760e1c49487651eea1c5c3488bad091205545c18a990dfa066c2bb8ed105d23ada02ecba300ba0c145c3405d80821a8c06d84150b421a44239836d017215cc0b681c10ede12e41b988b1116a02fc45087971dc2)) (q (ReplayFast.packedGroup 6 0x2ca031c1df0936070a028c0370a6e198c296806301863834127809c803f00dc29684a7003e2d4432b8037094e14b400f8003181a00dc253852d003e001c29b800300fa198c5608b9518462f24028869301f63bfc1e5869f1be608cc7e68e3a80fb00dc253852d003e001c29b866300062b045ca8c2317921a4c07d80511dfe0f2c34f8e75031e37ca028c35d0b061e8c3a182bb180a1724724809880373c5488481c8800f00dc29b805100fa014401b84a71582006404a80511842001c3b280e1003619d4071401b806e001c2e480b501ae14dc001845d012a1714331852d094e135c7da8ffd019a41b400d81a101bd038e32b847506d1038600387650032014461080950cae301405cc47b0cfa0da204acb5100a300dc29b8019000e1dfc04a84a700a2057c02d405180a200dc29b8019000e1dfc04a80b7894e1342028c037094e14b400f83550a6e0064003877f0b7e1724331800300a2018c04f824f148a407489f864b228204a204fc063013b0a1406b4051806e14dc00c80070efe0254253852d003e16fc2e486630006118405a80d7003603043e5401b8a6e3c541aa8e0d0c86177478f8ff10251001e0038019806e14dc00bc03d093d001e00180370a6e027402881e5000e198c29684a7002e007c2308407064a03542e185bd230605cc80e905b1eea17bc2f680190036107424b856719ea330c6cd8d7b18ee08c4440409d890602d419d80d70c86066a00bc0370a6e000c02881e5002e3c54331852d094e05b423084e10dde06847748e451a323aea00bc537000e198c2968407064a120c06985c30b7a460c80e8f751c3617bc2f680190036005c20e84970cae35ec2b34099863a11ec7474063892a0f941ee8e8480a300dc2d4822f04c214dc29684a7000601440318081184202445894081810206fa048c98716a22e5401d8c048103075c05b4079865e0ec4193854080c7198c03c806307f60ec203cc663094a1d7484383b100c70c9424f405182e62914014403780060acc0128fcb00a214bc3c384450016198c03c863509d2018c01b4079862e1ffa031c22d0942063c127820520263c546fa8dad1dd2096474e4051804a3f2c010835a8093075c07040459dde3b9c35b8ed2808700ec14b4021856611143c3814b0c6a1c5c18b86a303223bda002c25d045a3c5406183248007000c29485350a66002c33182b3004a1e1c22283551f9600142998535007a097c0d186950a6614d42948ee7148a0c9475984bb01ce0f741fb834b0d820bec8468fd8800b085c14a82cd0d2a0ef47738a451d65000e001811d004a15fc00286bf1635002624d8695173100160018117023a002400f811b021600940028189008600842bf804500921a8c34a80510eca17440da84850aaa15642ad84650eca0c240f2866306ba3d74256824901c6384404086570bf90146001811d022e009400281890236042c0218009003e2c4c001811d022e009400281890236042c02180090042011400f804900a208646114051803e3012024c57f0b52147c61083f3070a17340a1846d0eca195c602867d06d223bc01d8a74808b000c08b811d0012007c5ca40438b8e386a017c69502a90086001811709a10026001800503120474012857f145e06cc2d3848f086a142424287650c960c2400384c30e160b2c16880ed0d461dfc04f8565082d0016001811d004a15fc08b811b032e04bc002801f145e06cc247824b029a051c0a8815308da120c24280d30eca090410f86630bd21194706802100122bc45ab81af04f100266888663023a0a1c7b881070a3e0022010c4131d8204e41ca825b06ba2dd45b28181151d003e8028af2800b000c08e8025000a02e403e4005800604740128117032e04bc0028c210d7e147c004800f090a17443b28c0518462e5410c8b12802f07bc5a4400f97ee2e2c0848b0880130d74392857f0216046c08e83d30cc612b4143810300da051c0a981f501fa06a436f8098800b00942bf872d204a120c017872d204a11b400285a90b9a1d945ca8c050d2a06bc27e886c800b00146048b55162e264c01d8b98800b126c3b3800500122dec5c6834f10d900260918b0b09fa0272002c7bf0f86228445b8063223e0e3455340038332064c00b857f0b1200942228787060e00842c3858b0a9e152c0028813000617a406480d300120d9c00783a50086103c7d3804504a214041718348808b04dc1a986b71cbe08c401b4043a0fa05a430e400f899a15ac7cb84108007005c2bf8025060e0bb401085870b16153c2a58005001e051c00180428043005c2bf85870b161624002800f0146035412b819302fa011200bc005001e059400b80b504a6028c06a824704ae06640c9817d028a008415980458f0e11141b3811108e604da010c3f30aaa15642ad85a909960dec1a282910611005e002800f002e02e424283f30332064c51780d70ab60524004824102760b3c20b9024802f0114002811502ca003c012826b03260bb41838049002e456c2658493000600642f480c902d5000e15984450f0e204c0a4817d01ae078c200836702221284826867d04a2000c6e282c1018a085a00bc2b3004a11143c3826b060e204c1aa86e32026005c0a480d703c61004250401780320084120816b04b6171c2ed801680930094002826b060e064c1aa82b3008a0e9408a800f0456) (ReplayFast.packedGroup 6 0x76c00640198e2e00641878fc1001e02f46ef81e10269006618082f71689005e38b8067058a05ec6ef400f861e0aa2006c1d51571002e27882de800f09c40f08238800b2c4c0ea8ac080070064001800d002e00140058007090a17443b284a7003e0d34007877f204a1c9c00d85530ad2160404980ad048e00840cb819305da0a3c078836107021754401867d0f7606c456840218042009c20486190679009e0b4806d1de50086207841100da0cf42f18f60803f000c00b80190016129c0ec8ae88033000c00c8c20800700341aa8017001600140038485032a000c2c1851f0d7e24a4351801f008e091c12b856b0b69007e35f848501ae00ac32183b922c217fa00cc72d001a005c002800b000e12142e88765094e003c3bf90250ad2160400c801b0126301433e82810719006e24280d70056190c19e85e30c32071200cca75152e2a0c477803b1571003600b800b094e001c0028003001a0064184831f033100660018005000e002c2538017001a121400c902506ba1afc00d819322663bcc023804b109204ca00dc6bf06ba12140a7814502663bcc0088241079a0ee4342825a8033000c00280070016129c00b800d090a06542a6854b0aa2044c00c83770036064c16b814f01761d8a00dc00b000e152c0898377000600142538017001a121489981591de6035c02588490199003624281950b4e24a42a4854d0aa200640068308803306640cb80e501e619340954017800a002c00383c30b0612142e8815b040616ac1828113015e01a4207400f86aa00140058007090a174400185a712523eb42a4878d0a9a15442a98583001e054409680d70c8603f400b819900320d1414985db0886429420485030ec500661aa87590a0a0f1400f825b0e36455a00bc189002e14141e280190662006c00fc3cd040e0d5a00dc35504b61c6c158401986aa0a343b1825b07f6140200bc7590a060a34207835120f9003e49485530aa215347d685a706aa17440c98f3d0a0e062c08c83c70eb20fe2006c1530e22062a005c025000a002c11580208017077406e80251f960122003c005000600f400382b3004a3f2c05287870016198c76d849f07d20f7c74e8eb31e2a030c1a14007802e129c01e80050006001c0068475001e2bbc57c8b0d14ea2c2c2bb83970d2a006443d887d1e0a20ac41183e30a422c3c33e85a71842160c28f85cd162e1d94082400f801a000c002803d000e129c007801b14fa29dc2af8a70803700f400b800d00b6001401e84a7002e000c003800d15fa0d2c00786950cc6006c040801f07f60ec40f6828708da291429e86c102a222140cb880905da3f6200fced900c20fa42f88e9b160e11841848e7480371a8c190877f03ca3b9a007c00d0006001401e8007002e129c1ae851f0d460c8433181571db20fa474d83b11c92188c15d400d801a129c0eb8aa1001a005c007847b003600f4253800502ae198c00f851f0d463b1c06980c51b81007e0df85a30c420ab4262401b8d2a1a3400d86911775006e0078005007a005c253851f02ae006c3b28bb901722a8200dc03d094e005c0018005000e198c28f85a9001a023401484a500f222a414387f7032e064c184829d09a22ee43ba84a0801f000c002803d000e003c34a8ba2801f00340018005007a001c00b84a70036147c351801f0cc6009c0078ed8804f0fc41f682f303ae2b52007c657001d007e3b78c50803700f400d8775003d006e00d81d71535006e21e801a803f075c569401b88ea003c109887b110a1ef440481231fb204bc8a2400d8006001401e8007180a005c0b68003094e001401e8007001a195c23a801b171e0e5c0488c210b06147c3518b990d220bcc3b281bb08523a642888b908037129c00b8003000a00f4003847502da006c00640198cae1af410986750cfa006200dc36f0cae1a542d184150c420314415816f10f607cc35e8213007619d400cc7651842160c1dd400d88ea06742128b4916962a0c4958b310d2a168c20a8621035e0e5c2bb80c5105a20d40b788230fca0c8c11f823d08620b94133808b012e19ec02f848d091612240068027027d001e24180b5073e38ac06b86430bb90016001850d006e129c2968537000e160c1ae803d000a03443bd81010e8a3d7436c8675093e006400d801f03ae30340908c04803f2b640908ad080372c8c0908b1e80332b7460a81d71649001601b8537007a129c2688019003e001c1ae80370b0614dc331852d0006195c00287a30e860aec23085c904ae027a002c019003e001401b8537007a0dec00387250cc6006c3448681049209440e88895046e0a448978e0c8037006432b801f000e0d7401b85830a6e000c7ae85c90036014478a81c9209602b430b401b8032007c003835d006e160c29b866300060a7c148801b067e334412d80c3016a011c220401b806e001c2c1835d1eba172400c8657003e001429b803d06f61c94253800320d2035c00d80150c86072200dc66308c205840e08c04800b00dc29b803d093e00dc29b803d094e055c00180370a6e001c1ae8391003e0c1c139801b0cc6018c03e80510b921a8c00280c706fe1a5473a407d806e14dc01e80b680c72d4400180370a6e001c1ae8391003e0c1c139801b007a160c392866300a2120c06985c90d463d743a1868104a2074444a8e0d1b660b7406180630642))) (q (q (ReplayFast.packedGroup 6 0x399c00a8e9301a6121400c8013030a3a64807884b0165005600786a300020084253800302f605d40c28de31c063a6486780e51c9e005400c83f30876049c0928e2504fe00b411481ff00dd00561e983dd23063a22007c6a300020084001800f08da009c1f2801907e606f42958311061e05ec0ba82b50056102c061802f0b8a1dfc05480150062372c6ff8e07053a181c31880331bf900c61398355059e058c1a2824906160cda017c5cf0b0607946fc8e0b1dce398421d86070c6200cc721402b80061a8c0078027094e00841f2801908da06f4187831104e605d40bd852b07e60ff401784cf0b9e154c2c181e51bf2382c75c802b1fda433c02c90691c8639840398db0805f000c187831104e61a8c0008021094e17143bf80a9002a180c83e8fe10cba17bc01582eb118603b420b84db034e32a40bf812480570dd40c3402787ca008426f846d0002129c001801907e6005c061806b1f3e102a00bc4df02f6060c6ed8e4b01ca049409380ad040a368c70f84270069003e35180010042009c0078017090a006200bc4df07a6005a013c02100021a8c0048027057a394c0bd81851bda3b0c01583d307b2460c752402b80ae0064298843b089e01c2013c6a300020084253800301a6121400980170033014c24f40178cc60fa4059884b07d63b62009c1cd002301ec03a849e8013030c00483d30cc602ca004c009219e0af4069848522e1002626f881305ba0024007c1831cdd002606984851aa100060008021094e061a000c003034a16ac00080d501a6120c24288af039a407c3d88333004e0dd41978da10afe004426a8525091e06cc0dc8f868003004c00780010b560694001802f061e0c44113837506aa09cc02590b70562107431180090e4e361c01590f7096e44fa004c00f005e06940018013061e0dd4188835504e642dc20e88af017e16ac0e790cb0002089c02582b11e2e008425386a3037a00dc02a87b51126225420185c50b0607942508b65002e0024022401783c22a4c15c83728027003c00085ab0042129c001802f0026094c05680cf0c1e00c404388af039a00dc4098331007205c471b91610556100c00b4013805e003c00085ab0042129c00180d70062006401b80130b8a160c0f2803d004e073c01c9067007500f638d8443031a012c01dc54502f63782009c0370b5606942e7877f0e4a022420e85670076092430f8e49077214ac009804b092e1b546e481c7082d00ee1ae87250b56069401382bb039e13b444940378b5606942bf84bb0966173c3bf835d00ed006600184a7004200c4065802f001e00042d581a50e4e361c8398039006e14c42bf8525097612cc33180851e12173c2b38545083a023c2f6866d210609f4706803b003203d45438a911506157c53f4037a0e600e41bc87270b56069401b803f0762438401e852b0a8a135407b88c3008e159c2e28fe70ff638340f380bd1bc1011e20e808f0bda19b4841827d1c1a02f400c403f8e4e16ac0d285e70bca230c20e8209210100de1bc8227077203a41fd80a0806316ac01f81bd07aa18dc839402f8146032406b400f8002000c05a803101ae0324007868707520e841d6802701d214ea007c0b501ae0324001800f005e0144187402f8006129c018800f20e600e46c380b5067642c40008021005e08d43ab80291c1a00da01cc4bd0c6d00de01e85450dda00dc6eb8d9f1ba637746ef8dcd0c1200e41f7820119cd00f61aa82a9055e12ec821402f801e41cc1bc85810e4e02d42d5803101ae032c19d90b100020084253800320f60adc0fe8fa70ff605e470684ef095e10dc13e90670a8a006405e8531007603d45458a7f005e2a1201dcb3b166e39ac35680da806f2cfc07a8a8e8033375c3548dda801f1a8c05a85ab00620cec0008021094e000c023877f06ba1e8c344825b09760ce431b8019015601248c1815d061e003c06c80bd1ba6374422b8dda8033129c00085ab0676011c00180310efe1e8c25d8637016a1a241ae825b0672035c06490b1004214ac1d182270c4a0c3c0078017807a006400b40018b560694000824f04a209141268627009a3e842e9803720d6402c2e786252162035c06480cb0b8e08741bc81c70d4609d485683cd07ea0adc3bf87170ca207da010c00303f602d42c08483004200041288245049a135c7da844d009a3e842ae8565035600ec06b80cb0b8e088c10e8379038e03bc15387a30efd00de51784f32159008e18784ff062100862538021000600da010c00303f6120c0118fb504aa09242c080b5089206ac2b185571fa200547158021008e1dfc79f8379019643841a280eb0b8e013c02d80532306029a02dc5310a5601742774023800607ec24180b5007600c485880d70192032c01183a3044e087c18782988047000c0fd8483016a00ec2d5803101ae0cec02381c7019242c451280490046014611383ab00b9008e88b80228093120c05a85ab0062035c19d8047038e42c4001877f0f4612ec29d815d021e00f2023c0b520e6073c3bf8689004d00f600180228077000c309403786e22902015c3770c1500a606080d68043000c0fd84830b0202d425385e70bc60fec34384d7088e3ed422680f90c4e186431183a1075a06ac3d18020804f0c9c85e40218a761dfc2f882210b3e0c3c706819e803f076c0f08a7a80370c0417c8bde801b) (ReplayFast.packedGroup 4 0xacc19583170d461e0c6c981a5004a0d54001801d21ca04f405883e7021a047c11284dd0a9603fc21782ff02ee43ec73e8e6101ae3ae4150829d090e3bd472183d30c2208a404d4005860207841a6845304dd00060008021094e001434a8040800b001434a8a7103b62a5a002c1d503c21a5457c400180020084253800500120fec7ef800f090a003479f8186801f001401084a70006006400786590025003e25380210032001400483fb1fbe00040078085014d003e00c8003002500260048005000200842538003001e006400880850165004e03a807a801f002400280010042129c242818720e641ec7d3840a801300142d480010042129c00180090cc643842428333066a0ddc1bc802300f6006c73380271cdd002630a861b000a000401084a70006198c2428fb50012060c7498e6700260c3c88290728013198c24280050b520004010800f00e212141e980091ca6015c227400f800a16a433183f30042129c00180131e7e41cc83d87db0536005a006c40b0822191c295905e800b0004010800f0aae169c2d5801f094e000c006801300090036006801514ed007e2418082800b129c002802b003e29d2015c1db03aa2af454b8131035d00160f08004802b07845854013839611cc53b81db1571003e35180010042129c001800f0306)) (q (ReplayFast.packedGroup 2 0x157c1614007854a0a8c10b8043058100160008025000606940028f3f06f20324065800b000e002413d4007800a3cfc0648001004a0d5430780cb02ce06941bc800b000e0026307865905660b1c22287b707f600a47ef84a0800b00041598003001201940e9800d000e001406e400d857e050414540098002) (ReplayFast.packedGroup 0 0x802506aa0acc001800500fe07ec004800704e100260ed82f103e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27983 : (runProg 6 (evenMask 217) (s27983,get4 s27983 0) p27983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h39 h56 h60 h68 h72 h80 h84 h87 h88 h96 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u86 := (R (R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96) u120 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s27983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u22 22),Z4920,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1856,(R Z5719 u96 96),Z1856,Z1856⟩,⟨Z2522,Z7349,Z2522,Z2522⟩⟩,⟨⟨(R (R u4 Z167 4) u8 8),Z3830,(R (R u4 Z167 4) u8 8),(R (R u4 Z167 4) u8 8)⟩,⟨Z1318,(R Z5075 u84 84),Z1318,Z1318⟩,⟨(R u72 Z2069 72),Z6084,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u86 Z2769 86),Z7733,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z482,Z4172,Z482,Z482⟩,⟨Z1430,(R Z5236 u96 96),Z1430,Z1430⟩,⟨Z2233,Z6510,Z2233,Z2233⟩,(R Z3021 u60 60)⟩,⟨⟨Z581,(R Z4534 u96 96),Z581,Z581⟩,⟨(R Z1628 u24 24),(R (R Z5521 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2357 109),Z6680,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4946 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1928,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1928,Z1928⟩,⟨(R u113 Z2555 113),Z7521,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3874,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1349,(R (R (R Z5112 u60 60) u87 87) u124 124),Z1349,Z1349⟩,⟨Z2150,Z6204,Z2150,Z2150⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7770,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z503,(R (R Z4242 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1477 29),Z5293,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2267 u60 60),Z6546,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4580 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1750,(R Z5550 u87 87),Z1750,Z1750⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6951,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨(R u113 Z2604 113),Z7559,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z314,Z4056,Z314,Z314⟩,⟨Z1380,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1380,Z1380⟩,⟨Z2179,Z6288,Z2179,Z2179⟩,⟨(R u56 (R Z2865 u24 24) 56),Z7798,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z537,(R Z4384 u87 87),Z537,Z537⟩,⟨(R u93 Z1497 93),(R Z5353 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z6584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3206⟩,⟨⟨Z724,Z4655,Z724,Z724⟩,⟨(R u39 Z1772 39),(R (R Z5595 u60 60) u124 124),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨Z2469,Z7159,Z2469,Z2469⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z5046,Z1167,Z1167⟩,⟨(R u39 Z1996 39),(R (R Z5860 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7629,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4112 u60 60) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1407,Z5182,Z1407,Z1407⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z2979,Z7835,Z2979,Z2979⟩⟩,⟨⟨Z559,Z4487,Z559,Z559⟩,⟨Z1553,(R Z5381 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨(R u16 Z789 16),Z4707,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u4 Z1828 4),(R Z5662 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2505 49),Z7247,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u84 84),Z4925,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1866 u68 68),(R Z5724 u96 96),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2526 49),Z7390,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z5081 u84 84),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6128,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u86 Z2780 86),Z7737,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z488,Z4187,Z488,Z488⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z5258 u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2238,Z6524,Z2238,Z2238⟩,Z3038⟩,⟨⟨Z594,(R (R (R Z4542 u60 60) u96 96) u124 124),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5531 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),Z6684,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z992 4),(R Z4974 u87 87),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨Z2575,Z7533,Z2575,Z2575⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1354,Z5117,Z1354,Z1354⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u56 Z2841 56),Z7776,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z509,(R Z4261 u84 84),Z509,Z509⟩,⟨(R u93 Z1485 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2272,Z6557,Z2272,Z2272⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4588,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R Z5567 u87 87),Z1755,Z1755⟩,⟨(R u109 Z2411 109),Z7010,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u86 Z1125 86) 88),Z5022,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1972,(R (R Z5804 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z7582,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4079 u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1389,(R (R Z5154 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2184,Z6358,Z2184,Z2184⟩,⟨(R u49 Z2901 49),Z7807,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z543,(R Z4419 u87 87),Z543,Z543⟩,⟨(R u29 Z1501 29),(R (R Z5364 u84 84) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z6596,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨Z770,Z4667,Z770,Z770⟩,⟨(R Z1812 u103 103),(R (R (R Z5605 u60 60) u96 96) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2478,Z7177,Z2478,Z2478⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1172 u24 24),(R (R Z5054 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2001 39),Z5868,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2682 49),Z7699,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5190 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2217,Z6428,Z2217,Z2217⟩,⟨Z2991,Z7841,Z2991,Z2991⟩⟩,⟨⟨Z563,(R (R Z4504 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1557 29),(R Z5398 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6644,Z2329,Z2329⟩,Z3267⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z4726 u60 60) u124 124),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u4 Z1833 4),Z5688,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2509 113),Z7259,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z953,Z4931,Z953,Z953⟩,⟨(R Z1870 u68 68),(R Z5737 u96 96),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2531 49),Z7494,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1337,(R Z5086 u84 84),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6146,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7743,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z495,(R Z4211 u96 96),Z495,Z495⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5263 u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2244,Z6534,Z2244,Z2244⟩,Z3044⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4547 u96 96),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5536 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2365 109),Z6697,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z999 4),Z4986,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1946,Z5772,Z1946,Z1946⟩,⟨(R u49 Z2579 49),Z7542,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3882,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1358,Z5133,Z1358,Z1358⟩,⟨Z2161,Z6231,Z2161,Z2161⟩,⟨(R u56 Z2846 56),Z7783,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z519,(R Z4276 u84 84),Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z5329 u84 84) u87 87) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,Z6566,Z2279,Z2279⟩,Z3179⟩,⟨⟨Z696,Z4602,Z696,Z696⟩,⟨Z1759,(R Z5576 u87 87),Z1759,Z1759⟩,⟨(R u109 Z2424 109),Z7033,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u88 (R u86 Z1134 86) 88),Z5028,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1976,(R (R Z5815 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2626,Z7599,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z383 72),Z4087,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1393,(R (R Z5162 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2188,Z6378,Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z7813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2316 109),Z6606,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨(R Z774 u80 80),(R (R Z4684 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5622 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2486 u80 80),Z7239,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3493⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3794,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1278,(R Z5059 u87 87),Z1278,Z1278⟩,⟨(R u39 Z2032 39),Z5926,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2720 113),Z7711,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,(R Z4146 u96 96),Z459,Z459⟩,⟨Z1415,(R Z5198 u84 84),Z1415,Z1415⟩,⟨Z2222,Z6440,Z2222,Z2222⟩,⟨(R Z2996 u124 124),Z7846,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z568,(R Z4516 u96 96),Z568,Z568⟩,⟨(R u29 Z1568 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),Z6656,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3274⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4904,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u4 Z1838 4),Z5700,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2513 113),Z7272,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R Z4939 u84 84),Z960,Z960⟩,⟨(R u109 Z1905 109),(R Z5742 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2551 113),Z7500,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3861,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1344,(R Z5105 u87 87),Z1344,Z1344⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u39 Z2803 39),Z7750,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z499,Z4228,Z499,Z499⟩,⟨(R u29 Z1472 29),Z5272,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2251,Z6538,Z2251,Z2251⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4556,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1734,(R (R Z5541 u87 87) u96 96),Z1734,Z1734⟩,⟨(R u45 Z2386 45),Z6708,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z1009 4),(R Z5003 u96 96),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u49 Z2590 49),Z7546,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1365,(R Z5139 u96 96),Z1365,Z1365⟩,⟨Z2173,Z6268,Z2173,Z2173⟩,⟨(R u56 Z2854 56),Z7793,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z531,(R (R (R Z4302 u60 60) u84 84) u124 124),Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z5345 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2291 u124 124),Z6574,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3195⟩,⟨⟨(R Z719 u80 80),(R (R Z4612 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1763,(R (R (R Z5584 u60 60) u87 87) u124 124),Z1763,Z1763⟩,⟨(R u16 Z2454 16),Z7091,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1140 86),Z5040,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u39 Z1984 39),(R (R Z5850 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2652 u60 60),Z7620,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨Z1400,(R (R Z5175 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2199,Z6406,Z2199,Z2199⟩,⟨Z2946,Z7819,Z2946,Z2946⟩⟩,⟨⟨Z555,Z4467,Z555,Z555⟩,⟨(R u93 Z1533 93),(R Z5375 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),Z6616,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3244⟩,⟨⟨(R u16 Z781 16),(R (R Z4699 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u4 Z1822 4),Z5646,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2493 49),Z7243,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3500⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3823,(R (R u4 Z163 4) u8 8),(R (R u4 Z163 4) u8 8)⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,⟨Z2742,Z7725,Z2742,Z2742⟩⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1421,(R (R Z5224 u87 87) u96 96),Z1421,Z1421⟩,⟨Z2229,Z6496,Z2229,Z2229⟩,Z3011⟩,⟨⟨(R u4 Z574 4),(R Z4528 u96 96),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u93 Z1595 93),(R Z5417 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2337 45),Z6668,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4912,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R Z5712 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z7289,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R Z4921 u84 84),Z907,Z907⟩,⟨Z1858,(R Z5720 u96 96),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z7358,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1321,(R (R Z5077 u84 84) u96 96),Z1321,Z1321⟩,⟨(R u72 Z2071 72),Z6088,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u86 Z2770 86),Z7734,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z483,(R (R Z4178 u60 60) u124 124),Z483,Z483⟩,⟨(R Z1437 u60 60),Z5242,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,Z6512,Z2235,Z2235⟩,(R Z3023 u60 60)⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R Z4535 u96 96),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1659,(R Z5522 u87 87),Z1659,Z1659⟩,⟨(R u109 Z2358 109),Z6681,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4947 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1930,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2556 113),Z7523,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z3875,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1351,(R Z5113 u87 87),Z1351,Z1351⟩,⟨Z2151,Z6208,Z2151,Z2151⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z7771,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z504,(R (R Z4243 u60 60) u124 124),Z504,Z504⟩,⟨(R u29 Z1481 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2268 u60 60),Z6548,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4583,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1751,(R (R (R Z5556 u60 60) u87 87) u124 124),Z1751,Z1751⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6988,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z5014,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1967,(R (R Z5799 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2605 113),Z7563,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4058 u84 84),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1381,(R Z5146 u96 96),Z1381,Z1381⟩,⟨Z2180,Z6290,Z2180,Z2180⟩,⟨(R u56 (R Z2866 u24 24) 56),Z7799,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z539,(R (R (R Z4411 u60 60) u87 87) u124 124),Z539,Z539⟩,⟨(R u93 Z1498 93),(R Z5357 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6587,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3207⟩,⟨⟨(R u16 Z729 16),Z4656,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1789,(R Z5599 u96 96),Z1789,Z1789⟩,⟨Z2472,Z7165,Z2472,Z2472⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),(R (R Z5048 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1998 39),(R (R Z5861 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7688,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,⟨Z1408,(R (R Z5184 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z2982,Z7836,Z2982,Z2982⟩⟩,⟨⟨Z560,Z4495,Z560,Z560⟩,⟨(R u29 Z1554 29),(R Z5385 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩,⟨⟨(R u16 Z790 16),(R (R Z4722 u60 60) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨(R u113 Z2506 113),Z7253,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R Z4926 u96 96),Z941,Z941⟩,⟨(R Z1867 u68 68),(R Z5732 u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2527 49),Z7394,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5082 u84 84),Z1330,Z1330⟩,⟨(R u45 Z2089 45),Z6131,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2781 u120 120),Z7740,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z489,(R Z4190 u84 84),Z489,Z489⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5259 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,Z3041⟩,⟨⟨Z595,(R (R (R Z4543 u60 60) u96 96) u124 124),Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5532 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),Z6688,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (R (R Z4976 u60 60) u87 87) u124 124),Z993,Z993⟩,⟨Z1940,(R (R Z5758 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u49 Z2576 49),Z7539,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3879,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨(R u56 Z2842 56),Z7777,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z510,(R (R Z4269 u84 84) u96 96),Z510,Z510⟩,⟨(R u93 Z1486 93),Z5305,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z6560,Z2273,Z2273⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z671,Z4595,Z671,Z671⟩,⟨Z1756,(R (R (R Z5569 u60 60) u87 87) u124 124),Z1756,Z1756⟩,⟨(R u109 Z2412 109),Z7016,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1127 86),Z5023,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1973,(R (R Z5808 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2615 113),Z7584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4080 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1390,Z5155,Z1390,Z1390⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨(R u49 Z2902 49),Z7809,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z544,(R Z4427 u96 96),Z544,Z544⟩,⟨(R u29 Z1503 29),(R (R Z5366 u84 84) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),Z6598,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3216⟩,⟨⟨(R Z771 u80 80),Z4671,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1813 u103 103),(R Z5606 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2483 u80 80),Z7184,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1173 u24 24),(R (R Z5055 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2002 39),(R (R Z5872 u60 60) u124 124),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2708 113),Z7706,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z5191 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2218,Z6432,Z2218,Z2218⟩,⟨(R Z2993 u124 124),Z7842,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z564,Z4507,Z564,Z564⟩,⟨(R u29 Z1564 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6648,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3268⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4727 u60 60) u124 124),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u4 Z1834 4),(R (R Z5690 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2510 113),Z7264,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R (R Z4934 u60 60) u124 124),Z954,Z954⟩,⟨Z1871,(R Z5738 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2532 49),Z7495,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1341,(R Z5087 u84 84),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6148,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2796 56),Z7744,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z496,(R Z4212 u96 96),Z496,Z496⟩,⟨(R u29 Z1469 29),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2246,Z6535,Z2246,Z2246⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4549 u96 96),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5537 u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),Z6700,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1003 4),(R (R Z4988 u60 60) u124 124),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1948,Z5773,Z1948,Z1948⟩,⟨(R u49 Z2587 49),Z7543,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3883,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1359,(R (R Z5135 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2164,Z6232,Z2164,Z2164⟩,⟨(R u56 Z2848 56),Z7786,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z522,(R Z4278 u84 84),Z522,Z522⟩,⟨(R u93 Z1490 93),(R (R Z5330 u84 84) u87 87),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,Z6568,Z2281,Z2281⟩,Z3181⟩,⟨⟨Z714,Z4603,Z714,Z714⟩,⟨Z1760,(R (R (R Z5578 u60 60) u87 87) u124 124),Z1760,Z1760⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u88 (R u86 Z1135 86) 88),Z5036,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u39 Z1978 39),(R (R Z5840 u60 60) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2628,Z7608,Z2628,Z2628⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4095,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2189,Z6386,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z7814,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R (R Z4458 u60 60) u124 124),Z548,Z548⟩,⟨(R u29 Z1510 29),(R (R Z5371 u84 84) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z6608,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩,⟨⟨Z776,Z4687,Z776,Z776⟩,⟨Z1818,(R (R Z5640 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2487 u80 80),Z7240,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u93 Z1281 93),Z5060,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5942,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2731,Z7715,Z2731,Z2731⟩⟩,⟨⟨Z466,(R Z4147 u96 96),Z466,Z466⟩,⟨Z1416,(R Z5199 u84 84),Z1416,Z1416⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨Z2997,Z7848,Z2997,Z2997⟩⟩,⟨⟨Z569,(R Z4518 u96 96),Z569,Z569⟩,⟨(R u29 Z1569 29),(R Z5410 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4905 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1845,(R (R Z5705 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2514 113),Z7279,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R Z4941 u84 84) u96 96),Z962,Z962⟩,⟨(R u109 Z1906 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2552 113),Z7514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3866,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1345,(R Z5106 u87 87),Z1345,Z1345⟩,⟨Z2138,Z6192,Z2138,Z2138⟩,⟨(R u39 Z2807 39),Z7755,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z500,Z4234,Z500,Z500⟩,⟨(R u29 Z1473 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,Z6540,Z2253,Z2253⟩,(R Z3050 u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4564,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R Z5545 u87 87),Z1735,Z1735⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6710,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z5005 u96 96),Z1042,Z1042⟩,⟨Z1960,(R (R Z5786 u60 60) u124 124),Z1960,Z1960⟩,⟨(R u49 Z2591 49),Z7553,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u86 Z292 86),Z4050,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1368,(R Z5141 u96 96),Z1368,Z1368⟩,⟨Z2176,Z6272,Z2176,Z2176⟩,⟨(R u56 (R Z2862 u24 24) 56),Z7795,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z533,(R (R (R Z4304 u60 60) u84 84) u124 124),Z533,Z533⟩,⟨(R u93 Z1494 93),(R Z5346 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2292 u124 124),Z6576,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3198⟩,⟨⟨(R Z720 u80 80),Z4619,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R (R (R Z5585 u60 60) u87 87) u124 124),Z1765,Z1765⟩,⟨Z2456,Z7103,Z2456,Z2456⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z1146 86),Z5041,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u39 Z1986 39),(R (R Z5851 u60 60) u124 124),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7622,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨Z2203,Z6408,Z2203,Z2203⟩,⟨Z2965,Z7822,Z2965,Z2965⟩⟩,⟨⟨Z556,(R Z4470 u96 96),Z556,Z556⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z5376 u84 84),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨(R u16 Z783 16),(R (R Z4700 u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1824,(R (R Z5650 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2494 49),Z7244,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3503⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3826,(R (R u4 Z164 4) u8 8),(R (R u4 Z164 4) u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2042 56),Z6072,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2746 56),Z7726,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,⟨Z1424,(R Z5230 u87 87),Z1424,Z1424⟩,⟨Z2230,Z6500,Z2230,Z2230⟩,Z3015⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4531 u96 96),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5510 u87 87) u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u45 Z2338 45),Z6670,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3293⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4916,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z7312,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z926 86),(R Z4923 u87 87),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1861,(R (R (R Z5722 u60 60) u96 96) u124 124),Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z7373,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R Z5078 u84 84),Z1322,Z1322⟩,⟨(R u72 Z2074 72),Z6100,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u86 Z2778 86),Z7735,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z485,(R (R Z4179 u60 60) u124 124),Z485,Z485⟩,⟨(R Z1438 u60 60),(R (R Z5244 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2236,Z6516,Z2236,Z2236⟩,Z3025⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R Z4536 u96 96),(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5527 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),Z6682,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1936,(R Z5752 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2557 113),Z7527,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3876,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1352,(R Z5114 u87 87),Z1352,Z1352⟩,⟨Z2152,Z6212,Z2152,Z2152⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z7772,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z507,(R (R Z4244 u60 60) u124 124),Z507,Z507⟩,⟨(R u29 Z1483 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,Z6552,Z2269,Z2269⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4584,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1752,(R Z5558 u87 87),Z1752,Z1752⟩,⟨(R u45 Z2398 45),Z7001,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u86 Z1122 86) 88),Z5015,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1969,Z5800,Z1969,Z1969⟩,⟨(R u113 Z2612 113),Z7565,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4067 u87 87),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,(R Z5147 u96 96),Z1383,Z1383⟩,⟨Z2182,Z6292,Z2182,Z2182⟩,⟨Z2893,Z7803,Z2893,Z2893⟩⟩,⟨⟨Z541,(R (R (R Z4412 u60 60) u87 87) u124 124),Z541,Z541⟩,⟨(R u93 Z1499 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),Z6588,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3208⟩,⟨⟨Z750,(R (R Z4663 u60 60) u124 124),Z750,Z750⟩,⟨Z1799,(R Z5601 u96 96),Z1799,Z1799⟩,⟨Z2473,Z7166,Z2473,Z2473⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),Z5049,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1999 39),(R (R Z5866 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7691,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5185,Z1409,Z1409⟩,⟨Z2211,Z6424,Z2211,Z2211⟩,⟨Z2989,Z7838,Z2989,Z2989⟩⟩,⟨⟨Z561,(R (R Z4502 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1555 29),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z6636,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3264⟩,⟨⟨(R u16 Z793 16),(R (R Z4723 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u4 Z1831 4),(R (R Z5669 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2507 113),Z7256,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z4928,Z942,Z942⟩,⟨(R Z1868 u68 68),(R (R (R Z5735 u60 60) u96 96) u124 124),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2528 49),Z7490,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R Z5083 u84 84),Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z6132,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,Z7741,Z2787,Z2787⟩⟩,⟨⟨Z491,Z4203,Z491,Z491⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5261 u96 96),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,Z3042⟩,⟨⟨Z601,(R (R (R Z4544 u60 60) u96 96) u124 124),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5533 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),Z6692,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨(R u4 Z997 4),(R Z4977 u87 87),(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1943,Z5760,Z1943,Z1943⟩,⟨(R u49 Z2577 49),Z7540,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3880,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1356,(R (R Z5124 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2158,Z6229,Z2158,Z2158⟩,⟨(R u56 Z2843 56),Z7778,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z511,(R (R Z4270 u84 84) u96 96),Z511,Z511⟩,⟨(R u93 Z1487 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2275,Z6564,Z2275,Z2275⟩,Z3158⟩,⟨⟨(R u16 Z682 16),Z4596,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1757,(R (R (R Z5574 u60 60) u87 87) u124 124),Z1757,Z1757⟩,⟨(R u109 Z2420 109),Z7026,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1132 86) 88),(R (R Z5026 u60 60) u124 124),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1974,Z5810,Z1974,Z1974⟩,⟨(R u113 Z2616 113),Z7587,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4084,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1391,Z5156,Z1391,Z1391⟩,⟨Z2186,Z6370,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z7810,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4444,Z545,Z545⟩,⟨(R u29 Z1504 29),(R (R Z5367 u84 84) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),Z6600,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3232⟩,⟨⟨(R Z772 u80 80),(R (R Z4682 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5614 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2484 u80 80),Z7204,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,Z5056,Z1254,Z1254⟩,⟨Z2030,Z5890,Z2030,Z2030⟩,⟨(R u113 Z2713 113),Z7707,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4126 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨Z2219,Z6434,Z2219,Z2219⟩,⟨(R Z2994 u124 124),Z7844,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z565,(R Z4513 u96 96),Z565,Z565⟩,⟨(R u29 Z1566 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6650,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4728 u60 60) u124 124),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u4 Z1836 4),(R (R Z5695 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2511 113),Z7268,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z957,Z4935,Z957,Z957⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2549 113),Z7497,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3856,Z256,Z256⟩,⟨Z1342,(R Z5103 u87 87),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z6156,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7747,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z497,Z4219,Z497,Z497⟩,⟨(R u29 Z1470 29),(R Z5266 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z615 u68 68),(R Z4550 u96 96),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1712,(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6704,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3688,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1004,Z4997,Z1004,Z1004⟩,⟨Z1951,(R (R Z5776 u60 60) u124 124),Z1951,Z1951⟩,⟨(R u49 Z2588 49),Z7544,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z3884,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1360,Z5136,Z1360,Z1360⟩,⟨Z2165,Z6244,Z2165,Z2165⟩,⟨(R u56 Z2851 56),Z7789,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z525,(R Z4280 u84 84),Z525,Z525⟩,⟨(R u93 Z1491 93),(R (R Z5335 u84 84) u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2283,Z6570,Z2283,Z2283⟩,Z3182⟩,⟨⟨Z715,Z4604,Z715,Z715⟩,⟨Z1761,(R Z5579 u87 87),Z1761,Z1761⟩,⟨(R u16 Z2442 16),Z7087,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u88 (R u86 Z1136 86) 88),Z5037,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨(R u39 Z1982 39),Z5841,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2644,Z7612,Z2644,Z2644⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4096,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1395,Z5164,Z1395,Z1395⟩,⟨Z2197,Z6398,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z7816,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,(R (R Z4459 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z5372 u84 84) u96 96),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2318 109),Z6612,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩,⟨⟨(R u16 Z778 16),Z4691,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1819,(R (R Z5644 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z7241,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3799,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u93 Z1286 93),(R Z5062 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6036,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2734,Z7719,Z2734,Z2734⟩⟩,⟨⟨Z471,(R Z4148 u96 96),Z471,Z471⟩,⟨Z1418,(R Z5203 u84 84),Z1418,Z1418⟩,⟨Z2224,Z6446,Z2224,Z2224⟩,⟨(R Z2998 u124 124),Z7850,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4519 u96 96),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u93 Z1591 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1846,(R (R Z5706 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2515 113),Z7282,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R Z4942 u84 84),Z982,Z982⟩,⟨(R Z1920 u103 103),(R Z5745 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2553 113),Z7516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3868,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1347,(R Z5109 u87 87),Z1347,Z1347⟩,⟨Z2144,Z6196,Z2144,Z2144⟩,⟨(R (R Z2834 u103 103) u120 120),Z7758,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z501,Z4235,Z501,Z501⟩,⟨(R u29 Z1474 29),Z5280,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2255,Z6541,Z2255,Z2255⟩,Z3051⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R Z5546 u87 87),Z1736,Z1736⟩,⟨(R u45 Z2394 45),Z6712,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1056 29),(R Z5006 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1961,(R (R Z5787 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u113 Z2602 113),Z7554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u86 Z293 86),Z4052,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1369,(R Z5142 u96 96),Z1369,Z1369⟩,⟨Z2177,Z6276,Z2177,Z2177⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7796,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z534,(R Z4310 u84 84),Z534,Z534⟩,⟨(R u93 Z1495 93),(R Z5347 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2293 u124 124),Z6578,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3202⟩,⟨⟨(R Z721 u80 80),Z4620,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1770 39),(R Z5586 u87 87),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2466,Z7122,Z2466,Z2466⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R Z5044 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u39 Z1987 39),Z5852,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7625,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4110 u60 60) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,(R (R Z5180 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2204,Z6412,Z2204,Z2204⟩,⟨(R Z2970 u60 60),Z7825,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z557,Z4474,Z557,Z557⟩,⟨(R u93 (R u86 Z1535 86) 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u109 Z2322 109),Z6624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩,⟨⟨(R u16 Z784 16),Z4703,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u4 Z1825 4),(R (R Z5651 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2497 49),Z7245,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3827,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1304,Z5071,Z1304,Z1304⟩,⟨(R u56 Z2044 56),Z6076,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2748 56),Z7729,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z480,Z4168,Z480,Z480⟩,⟨Z1425,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1425,Z1425⟩,⟨Z2231,Z6504,Z2231,Z2231⟩,Z3018⟩,⟨⟨(R u4 Z579 4),(R Z4532 u96 96),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u16 Z1618 16),(R Z5516 u87 87),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2339 45),Z6672,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4918 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1852,(R Z5715 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2519 113),Z7316,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z927 86),Z4924,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1865,(R Z5723 u96 96),Z1865,Z1865⟩,⟨(R u49 Z2525 49),Z7384,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,(R Z5079 u84 84),Z1323,Z1323⟩,⟨(R (R Z2077 u103 103) u120 120),Z6114,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u86 Z2779 86),Z7736,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z486,(R (R Z4180 u60 60) u124 124),Z486,Z486⟩,⟨Z1442,(R (R Z5255 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2237,Z6520,Z2237,Z2237⟩,Z3037⟩,⟨⟨(R u4 Z585 4),(R (R (R Z4541 u60 60) u96 96) u124 124),(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),Z6683,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z988 u87 87),(R Z4972 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨(R u113 Z2558 113),Z7531,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3877,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1353,(R Z5116 u96 96),Z1353,Z1353⟩,⟨Z2155,Z6216,Z2155,Z2155⟩,⟨(R (R Z2839 u87 87) u103 103),Z7775,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z508,Z4247,Z508,Z508⟩,⟨(R u93 Z1484 93),Z5302,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z6556,Z2270,Z2270⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4586,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1753,(R Z5566 u87 87),Z1753,Z1753⟩,⟨(R u109 Z2409 109),Z7003,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1124 86) 88),(R (R Z5018 u60 60) u124 124),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1971,Z5801,Z1971,Z1971⟩,⟨(R u113 Z2613 113),Z7580,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4078 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1388,Z5152,Z1388,Z1388⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u49 Z2895 49),Z7804,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z542,(R Z4415 u87 87),Z542,Z542⟩,⟨Z1500,(R (R Z5363 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z6592,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3209⟩,⟨⟨Z767,(R (R Z4664 u60 60) u124 124),Z767,Z767⟩,⟨Z1800,(R Z5603 u96 96),Z1800,Z1800⟩,⟨Z2475,Z7169,Z2475,Z2475⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1171 u24 24),Z5050,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2000 39),(R (R Z5867 u60 60) u124 124),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2681,Z7693,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5186,Z1410,Z1410⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨Z2990,Z7839,Z2990,Z2990⟩⟩,⟨⟨Z562,(R (R Z4503 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1556 29),(R Z5389 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z6640,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u16 Z796 16),(R (R Z4724 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1832,(R (R Z5677 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2508 113),Z7257,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z4930,Z943,Z943⟩,⟨(R Z1869 u68 68),(R Z5736 u96 96),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2530 49),Z7493,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6144,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2789 56),Z7742,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z492,(R Z4210 u96 96),Z492,Z492⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z5262 u96 96),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2243,Z6533,Z2243,Z2243⟩,Z3043⟩,⟨⟨Z607,(R Z4546 u96 96),Z607,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5535 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z6696,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z998,Z4981,Z998,Z998⟩,⟨Z1945,(R (R Z5771 u60 60) u124 124),Z1945,Z1945⟩,⟨(R u49 Z2578 49),Z7541,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1357,(R Z5127 u96 96),Z1357,Z1357⟩,⟨Z2159,Z6230,Z2159,Z2159⟩,⟨(R u56 Z2845 56),Z7782,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z512,(R Z4273 u84 84),Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2277,Z6565,Z2277,Z2277⟩,Z3169⟩,⟨⟨Z688,Z4599,Z688,Z688⟩,⟨Z1758,(R Z5575 u87 87),Z1758,Z1758⟩,⟨(R u109 Z2421 109),Z7029,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3405⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3732,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 (R u86 Z1133 86) 88),Z5027,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1975,(R (R Z5814 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2617 113),Z7593,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4086,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1392,Z5160,Z1392,Z1392⟩,⟨Z2187,Z6372,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z7811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4447,Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R Z5368 u84 84) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z6604,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3233⟩,⟨⟨(R Z773 u80 80),(R (R Z4683 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,Z5620,Z1815,Z1815⟩,⟨(R Z2485 u80 80),Z7207,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R Z5057 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2031 39),Z5902,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2719 113),Z7708,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R Z4145 u96 96),Z455,Z455⟩,⟨Z1414,(R (R Z5197 u84 84) u96 96),Z1414,Z1414⟩,⟨Z2220,Z6436,Z2220,Z2220⟩,⟨(R Z2995 u124 124),Z7845,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u4 Z567 4),(R Z4515 u96 96),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u29 Z1567 29),(R Z5406 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),Z6652,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u4 Z1837 4),(R (R Z5699 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2512 113),Z7271,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z4936,Z959,Z959⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5741 u96 96),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2550 113),Z7498,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z265,Z3857,Z265,Z265⟩,⟨Z1343,(R (R Z5104 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2133,Z6168,Z2133,Z2133⟩,⟨(R u39 Z2801 39),Z7748,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z498,Z4227,Z498,Z498⟩,⟨(R u29 Z1471 29),(R Z5267 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2249,Z6537,Z2249,Z2249⟩,(R Z3048 u124 124)⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4551 u96 96),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1723,(R (R Z5540 u87 87) u96 96),Z1723,Z1723⟩,⟨(R u45 Z2385 45),Z6706,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z1005 4),(R (R Z4999 u60 60) u124 124),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1956,(R (R Z5780 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2589 49),Z7545,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3885,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1362,Z5137,Z1362,Z1362⟩,⟨Z2170,Z6252,Z2170,Z2170⟩,⟨(R u56 Z2852 56),Z7792,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z528,(R Z4294 u84 84),Z528,Z528⟩,⟨(R u93 Z1492 93),(R Z5342 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2286,Z6572,Z2286,Z2286⟩,Z3183⟩,⟨⟨(R Z718 u80 80),(R (R Z4611 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1762,(R Z5580 u87 87),Z1762,Z1762⟩,⟨(R u16 Z2453 16),Z7089,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u88 (R u86 Z1137 86) 88),(R (R Z5039 u60 60) u124 124),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u39 Z1983 39),Z5846,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2647 56),Z7619,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4100,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1396,Z5173,Z1396,Z1396⟩,⟨Z2198,Z6400,Z2198,Z2198⟩,⟨Z2942,Z7817,Z2942,Z2942⟩⟩,⟨⟨Z551,(R (R Z4460 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1532 93),(R Z5373 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),Z6613,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R u16 Z780 16),(R (R Z4698 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1821,Z5645,Z1821,Z1821⟩,⟨(R u49 Z2492 49),Z7242,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3498⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3800,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u93 Z1287 93),Z5064,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6062,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2737 56),Z7722,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,⟨Z1419,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1419,Z1419⟩,⟨Z2225,Z6448,Z2225,Z2225⟩,⟨Z2999,Z7851,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z573 4),(R Z4527 u96 96),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u93 Z1592 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),Z6664,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3280⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4911,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R Z5708 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z7285,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4943 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1924,(R Z5746 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2554 113),Z7518,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3873,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1348,(R Z5110 u87 87),Z1348,Z1348⟩,⟨Z2146,Z6200,Z2146,Z2146⟩,⟨(R (R Z2835 u87 87) u120 120),Z7761,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z502,Z4236,Z502,Z502⟩,⟨(R u29 Z1475 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2266 u60 60),Z6544,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3105⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4579 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1749,(R (R (R Z5548 u60 60) u87 87) u124 124),Z1749,Z1749⟩,⟨(R u45 Z2395 45),Z6906,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z5007 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1962,Z5788,Z1962,Z1962⟩,⟨(R u113 Z2603 113),Z7556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z4055,Z300,Z300⟩,⟨Z1370,(R Z5143 u96 96),Z1370,Z1370⟩,⟨Z2178,Z6280,Z2178,Z2178⟩,⟨(R u56 (R Z2864 u24 24) 56),Z7797,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z536,(R (R Z4378 u87 87) u96 96),Z536,Z536⟩,⟨(R u93 Z1496 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2294 u124 124),Z6580,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3205⟩,⟨⟨Z722,Z4651,Z722,Z722⟩,⟨(R u39 Z1771 39),Z5593,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2467,Z7148,Z2467,Z2467⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,Z5045,Z1165,Z1165⟩,⟨(R u39 Z1990 39),(R (R Z5854 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7626,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4111 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z2978,Z7831,Z2978,Z2978⟩⟩,⟨⟨Z558,Z4479,Z558,Z558⟩,⟨(R u93 Z1536 93),(R Z5380 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),Z6628,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨(R u16 Z787 16),Z4706,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u4 Z1827 4),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2498 49),Z7246,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3506⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3829,(R (R u4 Z166 4) u8 8),(R (R u4 Z166 4) u8 8)⟩,⟨Z1307,(R (R Z5074 u84 84) u87 87),Z1307,Z1307⟩,⟨Z2067,Z6080,Z2067,Z2067⟩,⟨Z2768,Z7731,Z2768,Z2768⟩⟩,⟨⟨Z481,Z4170,Z481,Z481⟩,⟨Z1427,(R Z5234 u87 87),Z1427,Z1427⟩,⟨Z2232,Z6508,Z2232,Z2232⟩,(R Z3020 u60 60)⟩,⟨⟨(R u4 Z580 4),(R Z4533 u96 96),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u16 Z1625 16),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2356 109),Z6676,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z904 u22 22),Z4919,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1855,(R Z5716 u96 96),Z1855,Z1855⟩,⟨(R u113 Z2521 113),Z7328,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27983 ok27983)
