import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963869282075574288) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 1130534361642156102) (lf 12416491657) (lf 12416491657)) (lf 9076798001593970114710) (lf 3244363)) (node (node (lf 9740205138888510980100) (lf 783712103512260636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 7305658333195195957270) (lf 31339638579237) (lf 31339638579237)) (lf 7852597349) (lf 3473789)) (node (node (lf 46732801187861) (lf 963869282075770932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515673) (lf 882802290967740464) (lf 1515673) (lf 1515673)) (lf 16577880275) (lf 89620667334684)) (node (node (lf 972878684850667656) (lf 1130494776001740822) (lf 972878684850667656) (lf 972878684850667656)) (lf 57730333745223) (lf 3277077) (lf 963875879145439267))) (node (node (node (lf 1335435) (lf 117653516156944) (lf 1335435) (lf 1335435)) (node (lf 2885984269) (lf 7305586267904576503816) (lf 2885984269) (lf 2885984269)) (lf 778267) (lf 3211609)) (node (node (lf 1155085) (lf 85768350040092) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 107763951239216) (lf 134702322458773) (lf 134702322458773)) (lf 7986815079) (lf 86865915133968)) (node (node (lf 30238650343447) (lf 105558754033728) (lf 30238650343447) (lf 30238650343447)) (lf 12953559221) (lf 7986798647) (lf 86866519154718)) (node (node (lf 990895282651873428) (lf 13153894427) (lf 990895282651873428) (lf 990895282651873428)) (lf 1495237412451287052) (lf 3473695) (lf 6443073603))) (node (node (node (lf 10000343173) (lf 6715398552731947221016) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 101164465455116) (lf 61026049810471) (lf 61026049810471)) (lf 6510338135) (lf 3228003)) (node (node (lf 25839664226311) (lf 86866519457822) (lf 25839664226311) (lf 25839664226311)) (node (lf 101717107859607) (lf 108864805060676) (lf 101717107859607) (lf 101717107859607)) (lf 1621353597059760200) (lf 117660831105040)) (node (node (lf 118209782145171) (lf 1130494775062216712) (lf 118209782145171) (lf 118209782145171)) (lf 1153027620231151800) (lf 140753998905528) (lf 95663954444323)) (node (node (lf 1351843) (lf 1130512369261789222) (lf 1351843) (lf 1351843)) (lf 16309215443) (lf 3506477) (lf 83567715745808))) (node (node (node (lf 4764852231) (lf 864774696439644184) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622097) (lf 90169885884436) (lf 35737416622097) (lf 35737416622097)) (lf 876611) (lf 3482023)) (node (node (lf 1224988445433233416) (lf 864786791067549742) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107974297) (lf 135254426697816) (lf 101717107974297) (lf 101717107974297)) (lf 7449960495) (lf 83569326710808)) (node (node (lf 48929945329673) (lf 1130494775464869902) (lf 48929945329673) (lf 48929945329673)) (lf 97926681115943859833552900) (lf 3293443) (lf 878307492667850806)) (node (node (lf 10847144912192639614982) (lf 1130522266074546232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 65426781003799) (lf 3375425) (lf 864777994168942608)))) (node (node (node (node (lf 548883) (lf 100061195714576) (lf 548883) (lf 548883)) (node (lf 101166211170440) (lf 1130533263338471512) (lf 101166211170440) (lf 101166211170440)) (lf 48934106603545) (lf 3440973)) (node (node (lf 10268778631) (lf 7084369465202851627036) (lf 10268778631) (lf 10268778631)) (node (lf 64324987412501) (lf 108862657576996) (lf 64324987412501) (lf 64324987412501)) (lf 7315693605) (lf 3383707)) (node (node (lf 99516071190675) (lf 864791189114060854) (lf 99516071190675) (lf 99516071190675)) (lf 1548467) (lf 7852679221) (lf 963856087936163868)) (node (node (lf 221203) (lf 1130512368188047382) (lf 221203) (lf 221203)) (lf 48933166948361) (lf 3326231) (lf 107215269396544))) (node (node (node (lf 7158066364012550996100) (lf 117654187327504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267621) (lf 108860778528776) (lf 7315267621) (lf 7315267621)) (lf 1810643) (lf 3490139)) (node (node (lf 1946296333) (lf 7084333437505344225310) (lf 1946296333) (lf 1946296333)) (node (lf 9002839869819446395028) (lf 134152230699056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7449927751) (lf 100060054863888)) (node (node (lf 47832447049751) (lf 105559559405632) (lf 47832447049751) (lf 47832447049751)) (lf 12953575599) (lf 16577880247) (lf 86867056287774)) (node (node (lf 1288081172555055126) (lf 16846094424) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 1663175) (lf 3195173) (lf 117660831105108))) (node (node (node (lf 11074117765) (lf 783709903683698712) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842871013457934) (lf 9396092940) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 6376054815) (lf 3178857)) (node (node (lf 10671480971) (lf 963857187447930910) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651925142) (lf 135253084520516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449976939) (lf 702645109250031640)) (node (node (lf 118209782145159) (lf 1130522262853320712) (lf 118209782145159) (lf 118209782145159)) (lf 1597507) (lf 3113076) (lf 98960878886964)) (node (node (lf 1351717) (lf 1130534359494672422) (lf 1351717) (lf 1351717)) (lf 48933972254741) (lf 3277107) (lf 711654505045000208))) (node (node (node (lf 9597689991) (lf 83568521445400) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 108861583835156) (lf 12953460911) (lf 12953460911)) (lf 1876163) (lf 3211639)) (node (node (lf 1543675923) (lf 95663149350958) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 16509747304) (lf 12953526455) (lf 12953526455)) (lf 16040943791) (lf 783715955829489692)) (node (node (lf 10330573011789929414664) (lf 1130522263255973902) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 125357547602052) (lf 3449251) (lf 100061195821110)) (node (node (lf 15503515783) (lf 1130538758749208632) (lf 15503515783) (lf 15503515783)) (lf 103367511432038939215151126) (lf 3506497) (lf 963857187447488528)))) (node (node (node (node (lf 1204357) (lf 105558217064464) (lf 1204357) (lf 1204357)) (node (lf 385067) (lf 138004682096744) (lf 385067) (lf 385067)) (lf 53332287332377) (lf 3391829)) (node (node (lf 1006739467) (lf 864776895194464284) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 17181212708) (lf 64324987297813) (lf 64324987297813)) (lf 16443613413) (lf 3506559)) (node (node (lf 99516071190661) (lf 100061195894838) (lf 99516071190661) (lf 99516071190661)) (lf 1564843) (lf 13724904574675183108148) (lf 783715955963707422)) (node (node (lf 1269899) (lf 1130537656955863062) (lf 1269899) (lf 1269899)) (lf 12101460469257547055112) (lf 3391773) (lf 13086916680))) (node (node (node (lf 2483101701) (lf 702645111196188696) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265060618276) (lf 17180983304) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 1827027) (lf 3408225)) (node (node (lf 85771370446980) (lf 810734800788160542) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772796951) (lf 108863999754296) (lf 31339772796951) (lf 31339772796951)) (lf 6912794663) (lf 10939334672)) (node (node (lf 118207768879251) (lf 6443139144) (lf 118207768879251) (lf 118207768879251)) (lf 12819226783) (lf 17249001717) (lf 810743601377476654)) (node (node (lf 999903581552459926) (lf 16375832692) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630351) (lf 3162407) (lf 13087014996))) (node (node (node (lf 13221798021) (lf 7084360455804573614104) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 82472901722126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1826975) (lf 3342697)) (node (node (lf 11745222791) (lf 810743595539005486) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 129755660517446) (lf 1515577) (lf 1515577)) (lf 1941613) (lf 810731500307120152)) (node (node (lf 1253401) (lf 10403020812) (lf 1253401) (lf 1253401)) (lf 680003) (lf 25636552798) (lf 98966985932852)) (node (node (lf 15369412773) (lf 1130511270421233712) (lf 15369412773) (lf 15369412773)) (lf 12544182333624451366932) (lf 3178809) (lf 85766739034128))) (node (node (node (lf 10134610055) (lf 83569326850072) (lf 10134610055) (lf 10134610055)) (node (lf 3691405331) (lf 17181081620) (lf 3691405331) (lf 3691405331)) (lf 1892547) (lf 3342711)) (node (node (lf 10134659219) (lf 963865983540953134) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703129) (lf 17181802604) (lf 106115288703129) (lf 106115288703129)) (lf 16040911023) (lf 810733699330375708)) (node (node (lf 119307280507029) (lf 1130494775867523092) (lf 119307280507029) (lf 119307280507029)) (lf 98531217821732469624815622) (lf 3211529) (lf 105557948653632)) (node (node (lf 11879637157) (lf 138001863475268) (lf 11879637157) (lf 11879637157)) (lf 135804116164807) (lf 3260741) (lf 864786790262095888)))) (node (node (node (node (lf 1204359) (lf 5100863504) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 1130538762775740532) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14564384921) (lf 3359063)) (node (node (lf 11476770955) (lf 864776896805077020) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 134151559610406) (lf 134702322573477) (lf 134702322573477)) (lf 16443547813) (lf 89620398407696)) (node (node (lf 810731505810817156) (lf 963870382258569270) (lf 810731505810817156) (lf 810731505810817156)) (lf 1400987) (lf 2023543) (lf 878307491057238046)) (node (node (lf 156132597514252) (lf 11812429872) (lf 156132597514252) (lf 156132597514252)) (lf 1663115) (lf 3522845) (lf 10939433036))) (node (node (node (lf 2483200005) (lf 711652309645639704) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 82472767504396) (lf 26941189349415) (lf 26941189349415)) (lf 2056395) (lf 3514795)) (node (node (lf 10470137988) (lf 864777994974527518) (lf 10470137988) (lf 10470137988)) (node (lf 65424633258023) (lf 130854232637496) (lf 65424633258023) (lf 65424633258023)) (lf 16577781927) (lf 10939432976)) (node (node (lf 118207768879239) (lf 117654187327572) (lf 118207768879239) (lf 118207768879239)) (lf 21475369016) (lf 17248755897) (lf 95662612267043)) (node (node (lf 303139) (lf 2097307) (lf 303139) (lf 303139)) (lf 1071978770662473870) (lf 3326247) (lf 783709901133381648))) (node (node (node (lf 2617319431) (lf 819738700165857304) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 101164599672846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 23623114840) (lf 3244399)) (node (node (lf 26939175854093) (lf 819750794525327406) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953542169) (lf 14496366680) (lf 35737953542169) (lf 35737953542169)) (lf 893029) (lf 107212584845336)) (node (node (lf 31337759301641) (lf 1130522263121756172) (lf 31337759301641) (lf 31337759301641)) (lf 1728707) (lf 3187075) (lf 98962489499700)) (node (node (lf 1368103) (lf 1130537658700693552) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3391803) (lf 85768349646864))) (node (node (node (lf 13356032135) (lf 711654509474201628) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 108861718052886) (lf 12148170899) (lf 12148170899)) (lf 1990819) (lf 3375485)) (node (node (lf 46730922074131) (lf 819754094670823476) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622745) (lf 7231952435987167510576) (lf 12416622745) (lf 12416622745)) (lf 1941681) (lf 864776894858919964)) (node (node (lf 828746454143238280) (lf 1130522263658627092) (lf 828746454143238280) (lf 828746454143238280)) (lf 1035945575395639430) (lf 3375377) (lf 107215269232704)) (node (node (lf 11879637129) (lf 1130538759554515012) (lf 11879637129) (lf 11879637129)) (lf 8191327264458147414166) (lf 3293511) (lf 963865983540641808))))) (node (node (node (node (node (lf 155653) (lf 98962489376784) (lf 155653) (lf 155653)) (node (lf 12416589961) (lf 1130538759688732742) (lf 12416589961) (lf 12416589961)) (lf 1777753) (lf 3293515)) (node (node (lf 9740205143286557491204) (lf 810733700471226396) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638579221) (lf 91270471270436) (lf 31339638579221) (lf 31339638579221)) (lf 7047258181) (lf 3506557)) (node (node (lf 83417800140907063963435012) (lf 98962489573428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417835) (lf 891809490222497840) (lf 417835) (lf 417835)) (lf 9224480056519836713138) (lf 85767544659996)) (node (node (lf 972878684850651272) (lf 1130500273559961622) (lf 972878684850651272) (lf 972878684850651272)) (lf 48933166964745) (lf 3162391) (lf 963877535526600768))) (node (node (node (lf 1597579) (lf 6443073552) (lf 1597579) (lf 1597579)) (node (lf 7315218469) (lf 96766150443016) (lf 7315218469) (lf 7315218469)) (lf 680011) (lf 3359067)) (node (node (lf 1140957195) (lf 963856087936303132) (lf 1140957195) (lf 1140957195)) (node (lf 6936804533563976614036) (lf 108863462883376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7047274567) (lf 95668450738192)) (node (node (lf 47830836387863) (lf 963875879145537600) (lf 47830836387863) (lf 47830836387863)) (lf 12953559197) (lf 7986667575) (lf 86866519416862)) (node (node (lf 990895282651873420) (lf 16845930564) (lf 990895282651873420) (lf 990895282651873420)) (lf 1495254455082893324) (lf 3490079) (lf 13087014988))) (node (node (node (lf 11074084997) (lf 7084333434206809341976) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 107761535320076) (lf 61026049777679) (lf 61026049777679)) (lf 794719) (lf 3260771)) (node (node (lf 25840603766799) (lf 86867056361502) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968320663) (lf 118760409858116) (lf 135801968320663) (lf 135801968320663)) (lf 1621353597059760200) (lf 6442737680)) (node (node (lf 100615985488007) (lf 1130504670667014152) (lf 100615985488007) (lf 100615985488007)) (lf 1153027620231151792) (lf 140753864687800) (lf 819754099167117364)) (node (node (lf 1368227) (lf 1130522264866586662) (lf 1368227) (lf 1368227)) (lf 14430134419) (lf 3359023) (lf 83567984181264))) (node (node (node (lf 2617434119) (lf 864774696976515096) (lf 2617434119) (lf 2617434119)) (node (lf 4362477585) (lf 91269397528596) (lf 4362477585) (lf 4362477585)) (lf 942147) (lf 3178869)) (node (node (lf 1225005488064806924) (lf 864786791604420654) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12416639157) (lf 15838576744) (lf 12416639157) (lf 12416639157)) (lf 7449927727) (lf 734173611149213724)) (node (node (lf 48932092846101) (lf 1130500273023090702) (lf 48932092846101) (lf 48932092846101)) (lf 15302435010) (lf 3326211) (lf 100060390514742)) (node (node (lf 12282355879) (lf 138001058168888) (lf 12282355879) (lf 12282355879)) (lf 65426780905495) (lf 3408193) (lf 86866250678288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870381587218448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882275464) (lf 1130534362850115672) (lf 101166882275464) (lf 101166882275464)) (lf 53332287348809) (lf 3457357)) (node (node (lf 10268778629) (lf 819740899189112860) (lf 10268778629) (lf 10268778629)) (node (lf 31339638464533) (lf 118758262374436) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 3408255)) (node (node (lf 99516339626131) (lf 864791189650931766) (lf 99516339626131) (lf 99516339626131)) (lf 1548459) (lf 7852564565) (lf 85768349704220)) (node (node (lf 1286299) (lf 1130522263792844822) (lf 1286299) (lf 1286299)) (lf 57729259970569) (lf 3408153) (lf 13086851144))) (node (node (node (lf 1089541) (lf 702645109585575960) (lf 1089541) (lf 1089541)) (node (lf 7315267597) (lf 118756383326216) (lf 7315267597) (lf 7315267597)) (lf 1810635) (lf 3539291)) (node (node (lf 42333143965709) (lf 783713201681711134) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 135251742343216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7449927719) (lf 105564055535632)) (node (node (lf 84023517546404981246148614) (lf 963875879816708160) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12953575583) (lf 16577781943) (lf 963859941058854942)) (node (node (lf 1288081172555055118) (lf 2056296) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 1663119) (lf 3260709) (lf 6443139107))) (node (node (node (lf 13221601413) (lf 7895990173451506008088) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221927) (lf 134149814779916) (lf 131403519221927) (lf 131403519221927)) (lf 778271) (lf 3211625)) (node (node (lf 11745222795) (lf 86867861733406) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 17181474884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449960523) (lf 711652308504789016)) (node (node (lf 7895918115861830975622) (lf 137997836943368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 565315) (lf 3113068) (lf 107214463893556)) (node (node (lf 3557072901) (lf 1130537658029604902) (lf 3557072901) (lf 3557072901)) (lf 64327403610133) (lf 3424565) (lf 783712100156669968))) (node (node (node (lf 10134560903) (lf 83569326751768) (lf 10134560903) (lf 10134560903)) (node (lf 1581233) (lf 9932963860) (lf 1581233) (lf 1581233)) (lf 1876131) (lf 3228023)) (node (node (lf 3422740499) (lf 95663149383726) (lf 3422740499) (lf 3422740499)) (node (lf 12416639129) (lf 2097256) (lf 12416639129) (lf 12416639129)) (lf 1958119) (lf 783712101566103580)) (node (node (lf 10330573028832560988180) (lf 137998239596558) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 125357547602052) (lf 3514795) (lf 107214598209590)) (node (node (lf 100617059360903) (lf 891820483057057819) (lf 100617059360903) (lf 100617059360903)) (lf 135804250415303) (lf 3522881) (lf 86867861291024)))) (node (node (node (node (lf 1335429) (lf 105558753935376) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 138005084799080) (lf 11745452171) (lf 11745452171)) (lf 48933972287513) (lf 3424597)) (node (node (lf 5033271307) (lf 864776895462899740) (lf 5033271307) (lf 5033271307)) (node (lf 11363716797751741530148) (lf 101166210285606) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 15906676933) (lf 3539327)) (node (node (lf 99516339626117) (lf 963870381587398710) (lf 99516339626117) (lf 99516339626117)) (lf 2056383) (lf 16443662517) (lf 810737553727979550)) (node (node (lf 1286173) (lf 1130538756467507222) (lf 1286173) (lf 1286173)) (lf 7181279307) (lf 3440925) (lf 117653516124227))) (node (node (node (lf 4630585349) (lf 6420178589958019465240) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265060618252) (lf 7305658325498614562824) (lf 1351139265060618252) (lf 1351139265060618252)) (lf 2056415) (lf 3440993)) (node (node (lf 85771370446980) (lf 819741998700740638) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772698647) (lf 118759604551736) (lf 31339772698647) (lf 31339772698647)) (lf 16577847527) (lf 13086818320)) (node (node (lf 87421443301511) (lf 117653516222540) (lf 87421443301511) (lf 87421443301511)) (lf 1581121) (lf 16577896665) (lf 864786796906020910)) (node (node (lf 999903581552459918) (lf 16846323828) (lf 999903581552459918) (lf 999903581552459918)) (lf 1826959) (lf 3211559) (lf 117654187327555))) (node (node (node (lf 1105927) (lf 810731500911099928) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 90169483231246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 193520556818520) (lf 3506539)) (node (node (lf 11745353871) (lf 810743596075876398) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 134153707094086) (lf 35737953558581) (lf 35737953558581)) (lf 7315742797) (lf 819738698689306648)) (node (node (lf 13745439023113) (lf 16845471756) (lf 13745439023113) (lf 13745439023113)) (lf 1614019) (lf 25636487262) (lf 98961684193332)) (node (node (lf 15369281669) (lf 1130512369932877872) (lf 15369281669) (lf 15369281669)) (lf 12544308436063486623764) (lf 3211577) (lf 85767007469584))) (node (node (node (lf 11208351879) (lf 963853889584152600) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 6789194534027151147028) (lf 7717969971) (lf 7717969971)) (lf 1892515) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 95663954755630) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 135255903092846) (lf 12953526453) (lf 12953526453)) (lf 2105583) (lf 819740898585133084)) (node (node (lf 119307280507017) (lf 1130500273425743892) (lf 119307280507017) (lf 119307280507017)) (lf 12027736550504384708614) (lf 3293449) (lf 107215269199936)) (node (node (lf 12416508069) (lf 1130533261996294212) (lf 12416508069) (lf 12416508069)) (lf 118211661586583) (lf 3293509) (lf 95662343831568)))) (node (node (node (node (lf 1335431) (lf 5637734416) (lf 1335431) (lf 1335431)) (node (lf 3288686629) (lf 76974940848136) (lf 3288686629) (lf 3288686629)) (lf 14564376728) (lf 3408215)) (node (node (lf 13624254603) (lf 85768350007324) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 135251071254566) (lf 134702591025317) (lf 134702591025317)) (lf 15369543845) (lf 83567380201488)) (node (node (lf 1237015) (lf 105558217130048) (lf 1237015) (lf 1237015)) (lf 2056363) (lf 7986896983) (lf 89620801454110)) (node (node (lf 103914386137229) (lf 16845766704) (lf 103914386137229) (lf 103914386137229)) (lf 59928551710733) (lf 3359007) (lf 117653516156995))) (node (node (node (lf 4630683653) (lf 7895918115857467949080) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 90169349013516) (lf 26941189316623) (lf 26941189316623)) (lf 9224371956932425629850) (lf 3539297)) (node (node (lf 1171471) (lf 864777995511398430) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 134152767569976) (lf 65424633258007) (lf 65424633258007)) (lf 15503777959) (lf 5637693456)) (node (node (lf 118209782161559) (lf 1130481580922486792) (lf 118209782161559) (lf 118209782161559)) (lf 21475369008) (lf 140753999134936) (lf 95668451049518)) (node (node (lf 319523) (lf 1130500274633703462) (lf 319523) (lf 319523)) (lf 1728595) (lf 3375405) (lf 810731499300257808))) (node (node (node (lf 4764803079) (lf 819738700702728216) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 118756785979406) (lf 1450033) (lf 1450033)) (lf 843877) (lf 3260783)) (node (node (lf 26939175854089) (lf 819750794793762862) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405154423445291032) (lf 129756868477016) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 893005) (lf 83567984533528)) (node (node (lf 48929945346057) (lf 137998105378828) (lf 48929945346057) (lf 48929945346057)) (lf 46734412161093) (lf 3195139) (lf 107214464090164)) (node (node (lf 10846928735012479320070) (lf 1130538758212337712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 65426915254343) (lf 3506491) (lf 783713199668314128))) (node (node (node (lf 1122313) (lf 7084333436405832597532) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 10067181590) (lf 16308936883) (lf 16308936883)) (lf 8929278100447367282850) (lf 3391869)) (node (node (lf 29139004497941) (lf 864790089602433076) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 7969822198936891752496) (lf 12953526425) (lf 12953526425)) (lf 2105521) (lf 89620667236380)) (node (node (lf 972861642219094152) (lf 1130538756333289492) (lf 972861642219094152) (lf 972861642219094152)) (lf 48933166964805) (lf 3457297) (lf 105564055699520)) (node (node (lf 12416508041) (lf 140754334285892) (lf 12416508041) (lf 12416508041)) (lf 9076798002144061571222) (lf 3342663) (lf 95663954444304))))) (node (node (node (node (node (lf 548871) (lf 864791188308672528) (lf 548871) (lf 548871)) (node (lf 828759099600830600) (lf 140754334302278) (lf 828759099600830600) (lf 828759099600830600)) (lf 53332287348821) (lf 3375437)) (node (node (lf 9740205143287027277830) (lf 7896017197248293535772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325255864371) (lf 96768029491236) (lf 64325255864371) (lf 64325255864371)) (lf 7047258149) (lf 3539325)) (node (node (lf 83418980840614172431630340) (lf 98962489638964) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 172626681348122) (lf 1153030369411907652) (lf 172626681348122) (lf 172626681348122)) (lf 2007157) (lf 107212853379100)) (node (node (lf 237595) (lf 1130504671606538262) (lf 237595) (lf 237595)) (lf 57729259986953) (lf 3211543) (lf 105564055797824))) (node (node (node (lf 1335443) (lf 117653516222480) (lf 1335443) (lf 1335443)) (node (lf 7315218445) (lf 101164197019656) (lf 7315218445) (lf 7315218445)) (lf 1558297153620230170) (lf 3391835)) (node (node (lf 1140957189) (lf 85768350105628) (lf 1140957189) (lf 1140957189)) (node (lf 9002857885867424759972) (lf 118759067680816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7047274535) (lf 98966985670672)) (node (node (lf 47832447000599) (lf 105559559340096) (lf 47832447000599) (lf 47832447000599)) (lf 12685058205) (lf 13798700558169410289718) (lf 107212987531294)) (node (node (lf 8117414155484147122316) (lf 16845946950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12249124496039062568972) (lf 3522847) (lf 117658683621460))) (node (node (node (lf 13221568645) (lf 783709902878392344) (lf 13221568645) (lf 13221568645)) (node (lf 11142049619144025096206) (lf 108861046964236) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 6510338079) (lf 3309923)) (node (node (lf 9961448974183116652550) (lf 963857187447865374) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010591510958326464662) (lf 13154189380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 197919140266056) (lf 6442999824)) (node (node (lf 118208171532423) (lf 1130511267736879112) (lf 118208171532423) (lf 118208171532423)) (lf 1153027620231119024) (lf 2056435) (lf 878301994975412276)) (node (node (lf 1400995) (lf 137999850209318) (lf 1400995) (lf 1400995)) (lf 64327135158293) (lf 3457327) (lf 83568521052176))) (node (node (node (lf 4764917767) (lf 7896071238244798824472) (lf 4764917767) (lf 4764917767)) (node (lf 12953460911) (lf 96766955749396) (lf 12953460911) (lf 12953460911)) (lf 106994141370981130044981282) (lf 3277173)) (node (node (lf 1225005488064806920) (lf 7896071250339426730030) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12953526455) (lf 15972810856) (lf 12953526455) (lf 12953526455)) (lf 1648378493627318318) (lf 711654507528044572)) (node (node (lf 48932092846089) (lf 1130504671069667342) (lf 48932092846089) (lf 48932092846089)) (lf 13222035588) (lf 3350935) (lf 107214598111286)) (node (node (lf 11745419399) (lf 1130534360702631992) (lf 11745419399) (lf 11745419399)) (lf 103367511432038939215151174) (lf 3440961) (lf 86866519113744)))) (node (node (node (node (lf 1106053) (lf 100062001020944) (lf 1106053) (lf 1106053)) (node (lf 101166882259080) (lf 1130538760896692312) (lf 101166882259080) (lf 101166882259080)) (lf 53332287348761) (lf 3490125)) (node (node (lf 83572078723204) (lf 819740899725983772) (lf 83572078723204) (lf 83572078723204)) (node (lf 64325255864357) (lf 134151425392676) (lf 64325255864357) (lf 64325255864357)) (lf 7852564517) (lf 3441023)) (node (node (lf 86321931657349) (lf 864791190456238134) (lf 86321931657349) (lf 86321931657349)) (lf 2056381) (lf 7852564533) (lf 89620667432988)) (node (node (lf 1302683) (lf 137998776467478) (lf 1302683) (lf 1302683)) (lf 57730333745161) (lf 3424537) (lf 10939433032))) (node (node (node (lf 872488965) (lf 702645109854011416) (lf 872488965) (lf 872488965)) (node (lf 7315169293) (lf 9127657480) (lf 7315169293) (lf 7315169293)) (lf 2056413) (lf 3318163)) (node (node (lf 5167521805) (lf 783713203023888414) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 17181311024) (lf 1499191) (lf 1499191)) (lf 7986798663) (lf 105557613084688)) (node (node (lf 87421443301523) (lf 5637767240) (lf 87421443301523) (lf 87421443301523)) (lf 12819292335) (lf 16577650871) (lf 963877533244899358)) (node (node (lf 855771350710796430) (lf 15838961772) (lf 855771350710796430) (lf 855771350710796430)) (lf 1827015) (lf 3309861) (lf 10939531348))) (node (node (node (lf 11074183301) (lf 783709904489005080) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 135249326424076) (lf 96218744414351) (lf 96218744414351)) (lf 1827031) (lf 3260777)) (node (node (lf 96217938911367) (lf 963857188119035934) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 118760544075846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13355938164705535279146) (lf 783709901133471768)) (node (node (lf 7896026202252887867526) (lf 1130533257969762312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 581699) (lf 25502318700) (lf 98966985867316)) (node (node (lf 10773348927598900822020) (lf 1130538757541249062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 64327135043605) (lf 3506485) (lf 819740897712504848))) (node (node (node (lf 11208302727) (lf 963853888912982040) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 134150351650836) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3252619)) (node (node (lf 5570224147) (lf 963865983540887598) (lf 5570224147) (lf 5570224147)) (node (lf 1515703) (lf 134156257230956) (lf 1515703) (lf 1515703)) (lf 16040911023) (lf 878297595318222876)) (node (node (lf 10330573028832560971784) (lf 1130534357884059662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1630279) (lf 3547567) (lf 100066497658934)) (node (node (lf 127005875364007) (lf 1130512371275055172) (lf 127005875364007) (lf 127005875364007)) (lf 119311441649815) (lf 3547567) (lf 810743593928343568)))) (node (node (node (node (lf 1597573) (lf 963875879145439248) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 138005219033192) (lf 15772016811) (lf 15772016811)) (lf 53332287234073) (lf 3490133)) (node (node (lf 5033287691) (lf 864776895999770652) (lf 5033287691) (lf 5033287691)) (node (lf 11363716797751741530132) (lf 107763280150566) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15906676901) (lf 13086515216)) (node (node (lf 6641530511650192507012) (lf 100062001201206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466539) (lf 16443547829) (lf 878301993499017246)) (node (node (lf 1279038238836817932) (lf 16845684774) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12175328511995280900106) (lf 3473693) (lf 117660831105096))) (node (node (node (lf 1409392645) (lf 7084261376612771282968) (lf 1409392645) (lf 1409392645)) (node (lf 1351139264657915916) (lf 78074720927756) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 1728715) (lf 3473761)) (node (node (lf 9463480452) (lf 819742000042917918) (lf 9463480452) (lf 9463480452)) (node (lf 65424767508519) (lf 12348883000) (lf 65424767508519) (lf 65424767508519)) (lf 16040911047) (lf 5100560400)) (node (node (lf 100615985504407) (lf 6443139148) (lf 100615985504407) (lf 100615985504407)) (lf 175926222979120) (lf 17249001689) (lf 878307492130979886)) (node (node (lf 8191210140077751713934) (lf 16846340214) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1958031) (lf 3260711) (lf 702645106632753168))) (node (node (node (lf 1006706695) (lf 810731502253277208) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 91268994875406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 193520556818520) (lf 3162479)) (node (node (lf 783713206178758790) (lf 810743596881182766) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772813337) (lf 135253218738246) (lf 31339772813337) (lf 31339772813337)) (lf 893035) (lf 819738699561877528)) (node (node (lf 31337759301653) (lf 1130494775330652172) (lf 31337759301653) (lf 31337759301653)) (lf 1630403) (lf 2105537) (lf 963877534721294388)) (node (node (lf 125906229436549) (lf 1130522265537675312) (lf 125906229436549) (lf 125906229436549)) (lf 12544308434414017740820) (lf 3277113) (lf 85767544340496))) (node (node (node (lf 11208417415) (lf 7084261378811794538524) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 101165136543766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1925283) (lf 3187075)) (node (node (lf 1220629) (lf 963865984212058158) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 135256305746036) (lf 12416622745) (lf 12416622745)) (lf 2105581) (lf 878301993364799516)) (node (node (lf 119307280490633) (lf 1130504671472320532) (lf 119307280490633) (lf 119307280490633)) (lf 15503909063) (lf 3326217) (lf 105558217064483)) (node (node (lf 11208532105) (lf 1130534361507938372) (lf 11208532105) (lf 11208532105)) (lf 135804116066455) (lf 3342661) (lf 95662612267024)))) (node (node (node (node (lf 1597575) (lf 6443040784) (lf 1597575) (lf 1597575)) (node (lf 3288686605) (lf 78074452492296) (lf 3288686605) (lf 3288686605)) (lf 778323) (lf 3424599)) (node (node (lf 11476787339) (lf 85767544733724) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 17181229094) (lf 103915996881045) (lf 103915996881045)) (lf 1892455) (lf 85766403489808)) (node (node (lf 17044108140563) (lf 105558754000960) (lf 17044108140563) (lf 17044108140563)) (lf 2056347) (lf 7986896951) (lf 86866250981406)) (node (node (lf 846763051944411276) (lf 12348489755) (lf 846763051944411276) (lf 846763051944411276)) (lf 59928551661581) (lf 3408159) (lf 117660831105100))) (node (node (node (lf 4630814725) (lf 711652310450946072) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 91268860657676) (lf 61026184060967) (lf 61026184060967)) (lf 1810588) (lf 3162467)) (node (node (lf 17043571204107) (lf 7896071241543333707806) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 135252279214136) (lf 65424633159703) (lf 65424633159703)) (lf 1108016365720617126) (lf 13086916624)) (node (node (lf 100615985488019) (lf 1130485978969063432) (lf 100615985488019) (lf 100615985488019)) (lf 175926222979120) (lf 140753999134904) (lf 107214061338670)) (node (node (lf 352291) (lf 1130504672680280102) (lf 352291) (lf 352291)) (lf 5839167571) (lf 3391789) (lf 819738698689216528))) (node (node (node (lf 1543626759) (lf 7896026202248525037592) (lf 1543626759) (lf 1543626759)) (node (lf 4362477615) (lf 134149948997646) (lf 4362477615) (lf 4362477615)) (lf 827459) (lf 3285391)) (node (node (lf 26939175837705) (lf 7896026214343152943150) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288719541) (lf 130856380121176) (lf 106115288719541) (lf 106115288719541)) (lf 15906717924) (lf 89620398899224)) (node (node (lf 48932092846103) (lf 1130485979371716622) (lf 48932092846103) (lf 48932092846103)) (lf 97926681079912863791333380) (lf 3219847) (lf 864791188308672547)) (node (node (lf 10847144912193109418018) (lf 1130511270958104632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 48934106488855) (lf 3522875) (lf 810734797835190288))) (node (node (node (lf 40133852274697) (lf 783712102170083356) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 135249997512726) (lf 12282388627) (lf 12282388627)) (lf 1876069) (lf 3416479)) (node (node (lf 46731190542357) (lf 864790090944610356) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581241) (lf 828759095439196208) (lf 1581241) (lf 1581241)) (lf 140753462198448) (lf 85766739353628)) (node (node (lf 972878684850667668) (lf 10066550806) (lf 972878684850667668) (lf 972878684850667668)) (lf 57729259987013) (lf 3522833) (lf 105558753960000)) (node (node (lf 12416589989) (lf 1130522267014070342) (lf 12416589989) (lf 12416589989)) (lf 9076770979996205891734) (lf 3457353) (lf 864790088797028368))))) (node (node (node (node (node (lf 286739) (lf 100060658843664) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 138003205652568) (lf 101166882275492) (lf 101166882275492)) (lf 48934106603593) (lf 3391821)) (node (node (lf 9740205143287027277828) (lf 810733701276532764) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987412517) (lf 101166076067876) (lf 64324987412517) (lf 64324987412517)) (lf 7852630117) (lf 3359103)) (node (node (lf 86321931657363) (lf 963869282746941492) (lf 86321931657363) (lf 86321931657363)) (lf 1564861) (lf 7852679253) (lf 963859940924637212)) (node (node (lf 253979) (lf 1130511268676403222) (lf 253979) (lf 253979)) (lf 57730333745221) (lf 3277079) (lf 105559559266368))) (node (node (node (lf 1597587) (lf 6443139088) (lf 1597587) (lf 1597587)) (node (lf 3288637453) (lf 107761266884616) (lf 3288637453) (lf 3288637453)) (lf 1827037) (lf 3440987)) (node (node (lf 42332338626565) (lf 963856088607408156) (lf 42332338626565) (lf 42332338626565)) (node (lf 9002857885867424759956) (lf 11812012080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7986864231) (lf 98960543219728)) (node (node (lf 47830836371475) (lf 963875879145603136) (lf 47830836371475) (lf 47830836371475)) (lf 12953575607) (lf 16577880279) (lf 89620801552414)) (node (node (lf 1288046537603203086) (lf 14496235547) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1495254455082844172) (lf 3178789) (lf 117653516222531))) (node (node (node (lf 10000375941) (lf 783709903146827800) (lf 10000375941) (lf 10000375941)) (node (lf 11142328842871013457958) (lf 118756651761676) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 778327) (lf 3342691)) (node (node (lf 96217938911371) (lf 86867861667870) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 134153572876356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 197919140249672) (lf 13087014928)) (node (node (lf 118209782210711) (lf 1130512367248523272) (lf 118209782210711) (lf 118209782210711)) (lf 1153027620096901296) (lf 2056427) (lf 864790095440904244)) (node (node (lf 1466531) (lf 1130533259983028262) (lf 1466531) (lf 1466531)) (lf 64327403610181) (lf 3195187) (lf 83569326358544))) (node (node (node (lf 4765048839) (lf 864774697781821464) (lf 4765048839) (lf 4765048839)) (node (lf 1450159) (lf 107762072190996) (lf 1450159) (lf 1450159)) (lf 1892581) (lf 3162487)) (node (node (lf 1225005488064790536) (lf 864786792409727022) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 106115288719513) (lf 16375513192) (lf 106115288719513) (lf 106115288719513)) (lf 1958123) (lf 878288799225069596)) (node (node (lf 10330428896601853558792) (lf 1130511268139532302) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 125357547602052) (lf 3416479) (lf 100066497560630)) (node (node (lf 15503581351) (lf 1130537659237564472) (lf 15503581351) (lf 15503581351)) (lf 103366625961301253300994070) (lf 3473729) (lf 86867055984656)))) (node (node (node (node (lf 1138821) (lf 105557948629008) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 138004547862632) (lf 1400875) (lf 1400875)) (lf 53332287332425) (lf 3375445)) (node (node (lf 1138699) (lf 819740900531290140) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 135250937036836) (lf 64325255864341) (lf 64325255864341)) (lf 6778560549) (lf 3473791)) (node (node (lf 99516339658901) (lf 100062001168438) (lf 99516339658901) (lf 99516339658901)) (lf 1564851) (lf 7852433461) (lf 85768349966364)) (node (node (lf 1269907) (lf 1130534358420930582) (lf 1269907) (lf 1269907)) (lf 12101532535098123534404) (lf 3375389) (lf 5637734467))) (node (node (node (lf 1409359877) (lf 702645110390882328) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279309082636) (lf 135249057988616) (lf 1351106279309082636) (lf 1351106279309082636)) (lf 1810587) (lf 3375457)) (node (node (lf 5167620109) (lf 810734799445983262) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 107764488110136) (lf 31339772796967) (lf 31339772796967)) (lf 7986798631) (lf 107215269134352)) (node (node (lf 100615582834835) (lf 117653516157000) (lf 100615582834835) (lf 100615582834835)) (lf 12819292319) (lf 1112522164304265398) (lf 86867861594142)) (node (node (lf 999886538786652302) (lf 16846274670) (lf 999886538786652302) (lf 999886538786652302)) (lf 1958087) (lf 3326245) (lf 6443139139))) (node (node (node (lf 13221666949) (lf 6715425574329711493144) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 17181016076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14967038111) (lf 3309929)) (node (node (lf 10671480967) (lf 7084360467899201519662) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 13288407110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9224444023324234301610) (lf 810737553325326360)) (node (node (lf 7896026205551422750854) (lf 1130538755527983112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 614467) (lf 25636552814) (lf 98961684070435)) (node (node (lf 12148056197) (lf 1130504673351368752) (lf 12148056197) (lf 12148056197)) (lf 12544308436063486623812) (lf 3359031) (lf 864776894657298448))) (node (node (node (lf 13355786375) (lf 83569326784536) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 135249863294996) (lf 3691421747) (lf 3691421747)) (lf 1990887) (lf 3277175)) (node (node (lf 82814444134824463330082835) (lf 95663954690094) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416639129) (lf 135255768875116) (lf 12416639129) (lf 12416639129)) (lf 1958063) (lf 810737553593761820)) (node (node (lf 84122774184073) (lf 1130538755930636302) (lf 84122774184073) (lf 84122774184073)) (lf 12027736542807803314182) (lf 3178761) (lf 100062001127478)) (node (node (lf 8486322024707295297670) (lf 1130522266879852612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 135804250415255) (lf 3195205) (lf 819750793317302288)))) (node (node (node (node (lf 1138823) (lf 105559559241744) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 1130538762373087342) (lf 15771984011) (lf 15771984011)) (lf 12691792317210304249880) (lf 3539285)) (node (node (lf 9597722763) (lf 7896071240443822080028) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 108862791794726) (lf 99517816152213) (lf 99517816152213)) (lf 16443547845) (lf 117660831105059)) (node (node (lf 702645114753925252) (lf 100062001266742) (lf 702645114753925252) (lf 702645114753925252)) (lf 2056371) (lf 134706416615604) (lf 864780749256523806)) (node (node (lf 156132597514260) (lf 11811553307) (lf 156132597514260) (lf 156132597514260)) (lf 1925323) (lf 3490077) (lf 13087014984))) (node (node (node (lf 4630618117) (lf 711652309108768792) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 81373255860236) (lf 1433647) (lf 1433647)) (lf 2056403) (lf 3490145)) (node (node (lf 10470137994) (lf 864777994706092062) (lf 10470137994) (lf 10470137994)) (node (lf 65424767508503) (lf 129754720993336) (lf 65424767508503) (lf 65424767508503)) (lf 16577781959) (lf 13086851088)) (node (node (lf 118208171548823) (lf 117654187327564) (lf 118208171548823) (lf 118208171548823)) (lf 175926222979120) (lf 17248985305) (lf 95668450951214)) (node (node (lf 1335331) (lf 2097179) (lf 1335331) (lf 1335331)) (lf 16040648847) (lf 3309863) (lf 711652306021711888))) (node (node (node (lf 1543577607) (lf 7084369463003828371480) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 96766553096206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 23623114846) (lf 3211631)) (node (node (lf 9346855575561) (lf 7084369475098456277038) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 17181491270) (lf 35737953558553) (lf 35737953558553)) (lf 7315693645) (lf 864780748853870616)) (node (node (lf 48929945346069) (lf 1130504670935449612) (lf 48929945346069) (lf 48929945346069)) (lf 1663171) (lf 3162371) (lf 98966986031156)) (node (node (lf 1026919682161262724) (lf 138000521297968) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12544308436063486509076) (lf 3359035) (lf 963856087935844368))) (node (node (node (lf 13355901063) (lf 711654508132024348) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 107762206408726) (lf 12282405043) (lf 12282405043)) (lf 1990851) (lf 3219847)) (node (node (lf 15944596496403) (lf 819754093328646196) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515701) (lf 17181868148) (lf 1515701) (lf 1515701)) (lf 17248919729) (lf 864780749122306076)) (node (node (lf 119309428007049) (lf 1130512368053829652) (lf 119309428007049) (lf 119309428007049)) (lf 14430036103) (lf 3244303) (lf 105558217089088)) (node (node (lf 12416589991) (lf 1130537660042870852) (lf 12416589991) (lf 12416589991)) (lf 9076798002144061571270) (lf 3162439) (lf 95663149137936)))) (node (node (node (node (lf 1204363) (lf 5637767184) (lf 1204363) (lf 1204363)) (node (lf 7315267627) (lf 6124994647185017716744) (lf 7315267627) (lf 7315267627)) (lf 778315) (lf 3490135)) (node (node (lf 7453250302387237781643) (lf 963856087936237596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 101166881374256) (lf 134702859460757) (lf 134702859460757)) (lf 7449944167) (lf 107212852920336)) (node (node (lf 30238247673875) (lf 105559559307328) (lf 30238247673875) (lf 30238247673875)) (lf 9224227824150015983770) (lf 7986798679) (lf 107212987498526)) (node (node (lf 990878240020267148) (lf 16845832248) (lf 990878240020267148) (lf 990878240020267148)) (lf 1495254455082893380) (lf 3440927) (lf 10939531340))) (node (node (node (lf 9463472261) (lf 6641611576436974796824) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 96766418878476) (lf 61026184060943) (lf 61026184060943)) (lf 1826911) (lf 3195235)) (node (node (lf 17043571204103) (lf 864777996316704798) (lf 17043571204103) (lf 17043571204103)) (node (lf 11437512781245968695334) (lf 17181376568) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 197919140266084) (lf 117653515821072)) (node (node (lf 118208171532435) (lf 16845438984) (lf 118208171532435) (lf 118208171532435)) (lf 869299194305118384) (lf 135256306548920) (lf 963865988708352046)) (node (node (lf 417827) (lf 1130511269750145062) (lf 417827) (lf 417827)) (lf 5704933395) (lf 3457325) (lf 864774695634010128))) (node (node (node (lf 2617368583) (lf 819738701508034584) (lf 2617368583) (lf 2617368583)) (node (lf 3288719377) (lf 135249460641806) (lf 3288719377) (lf 3288719377)) (lf 843843) (lf 3342703)) (node (node (lf 10035244958226898321416) (lf 819750796135940142) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416639157) (lf 134154915053656) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 83568521404440)) (node (node (lf 31337759285257) (lf 16845488142) (lf 31337759285257) (lf 31337759285257)) (lf 97926681115941660810297348) (lf 3227907) (lf 864791194952532022)) (node (node (lf 10847144907794593103878) (lf 1130512370469748792) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 65426915254295) (lf 3350935) (lf 819741997224149008))) (node (node (node (lf 9739988966106397196292) (lf 783712102706954268) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1482805) (lf 17181098006) (lf 1482805) (lf 1482805)) (lf 7315726437) (lf 3441021)) (node (node (lf 46732801155093) (lf 98962489540660) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 7305793455477668479024) (lf 12953526425) (lf 12953526425)) (lf 7986913395) (lf 107212853280796)) (node (node (lf 7969822186296669536392) (lf 16845553686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 40136939708425) (lf 3391763) (lf 107215269298240)) (node (node (lf 11879620745) (lf 138001997692998) (lf 11879620745) (lf 11879620745)) (lf 9076798002144061472918) (lf 3195211) (lf 98961147199504))))))
set_option maxRecDepth 524288 in
private def p18009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d2077c57f01dd002e2af800a8aaf155c00545618ac2002a2b1c56300152e260338ba4859b0d541664b7583822e22551c06716e90b061a98aa2831f01dc160409d80e60272079c18f01e5140e2a285028433071410c419d831606720cfc18b033d06960c581a483af07040eb436586a60d92267c547099d0de61aa8378835f06340d741b5831a06d20d6c18d03590d8e1a98362978712dc5e145f180f217c25a9c35316a52f9e18a8311058d2f960968028967f0e1c59f41e1894a06ec5ee81e0973f00ec5cf4be386aa0fac1664be189260d9a5efc27f023116e62ef85b896e306ec11e8b708ab3128c2ac4b3f807616c459f8b9e97bb2dbc2614bdb8906128c5bf4bd98c62184633e8610973f0d2c2418b9e97af070c1044bd580b2130c5e28bd097a72cbc19a4bcd869a2f321afc34b06bd17de0dd81e08bdf06ec25285ee8587128c2fb41ef80ea070c16181ee97a300bc0b08082979f032c0144bcd87ba0dc21ffc1bb07fd2f2e25284ac9793120c24f84c0978f03740404b818aea2e042604bc5970215d25e1c35500ee0fd41bc4a51894e18fe26484e508ca195c33b863e8cb719bc32e865a8b13110c5284007894e132429286690ce219dc2ef863f0b121194003812a9783122c1e68510977f0ad405c80868cb319b432c4bbd89ca197e2dc85df0cbd175e34485d7060912b60dd84ac97470f745d14bbb8bbe16225d1c34d09622e8c5dcc2b317492ede0ba804101192ed629682ca87b7019c1ed4bb38a5a0ff21b4c35306d12e8e5d183708b0719d42c14621856e14922f7c2b303c10d9e1a9804b06cd0f6e1ed8ba3010f06ec04344178bde0f2433b8621082d2e8e5d185f8976319dc2f783c6975f19dc31f84648ccf149433186750ccd2dde0dd8059010f12bc5bb4085810a00040434bad869600cc1af4bab8b2216725d4c215063d2e9e01983c6974b06ec25881e0895b08ec0ef43db869a12b41ed83708ca319442dc458785660a3c05c8586974718b42db4ba188fe130a218cb670c910ffe11e81de878f0d2c24583c706bd01161aa804487fb0ff421883fe973f0f241af4b9d892e140258fc353163d000e02b812b0006020a5cdc2bd0b0d19462ef8651097d2e2e5c5805b0c9e020c2b9c62d0ae50b3625b806f06f10b2e165830f05992e6601f84b896c706e45b145878376161a5cbc14d002202322bbc66d0aed161e252806303c10aae32e858685530aac18482a8972b04dc22783fa97272bdc548829114e12e462228ad0822b03c408a4b8f815a2d6c26d8233171b1a042dfc6610b7d2e2e25184c29713126c0eb4b87819200a21b5c35309360daa5c2c32d05892e0e078814a9703177c3284b7f898615662ac864896fb03c408c44b9812e02d20f7c4b903dd2dee17e83448bbb0c142f685dc968f0cc45a341a38316068a5bcc2fd067d2dde15a81e08bef15bc2acc5590bee0dba5bac4b106df0d341b746658cba19925b9c277063d2dc626081df16df2c743244b6d8bee19d42b74b6b879e2da633f86138ce6184a280c353008b01141b4443b88f61514280843a8cf70c142f086890bad159e33d85670c6211521aec34b06b92d9e33a85f696cb01ac0464b638516121401c81cc8b63120c1c384c281730b6c2d886750ba102de0788116801f02dc00780b896430cbc5904ad195a211525aec187024206a25adc4db0a952d6622b8ad18676167e31b86390bd106c60c681b089fb103c229442f87d215a42cf41b3885e109c0d94197830a11541e58196868f09a427e4345868e0c1c1a24aa3809e0d922aec3c307620fe22adc00b0aba156a04dc09b0169294622b88698aa61636343862e8a8319cc2c6405380b2016c06e805315462a5c0f88ad080a7015c02a805307622942160c35510d1014e5ac805900aa2d6c5ae835500a612ec2f882c105860de41f684fb0a81093624f84c4813b027412680d496c309dc1634b5f8b52174a2eac65d0ba92b46544822d09f22b425aec3b114a92d6e06e805b00aa099c5a44b5981ba016c02a8b4896af11c4233836a8cab2d5426143ad8cea19521d4c3a9075a0fcc21d4b558b52192a5a9c49b00a20d9a2d4c6770b5121a61f683788b5f0f2443445658aca16ba04fc191013d2d2e1d883af04a915b62d284570ada18ea2cdcb4b0b352d4626f8254969f070c0f74b4d81a609525a5c6890c5d2d2652b83b115452d1e228818d01a606ca2f8c1c3097607ba082c1050be2160632e8580968b19dc2f746198d12186230fc5910c6116f633e85bc8c3b2c5c31845f38c72187a2b4c5690c3916b62f9862d0b592d0e2e586730b252d062618b3f8bde19dc3254b3784ca2cda59ec5cb0ce619fa59dc56b0d052ce63438678966f0bec19f4b3585e22c3a167c2cf062a0962599c1c5038e0c7a598cb2706712cbe2f185918cfa1642596cb27066d2cae1ab835908752ca61de83e8964f2c5c2f14b25864a2c8e08781a09643063409a81b0963f125c1b44b1d8cea16c258dc26106751a3e34983370bd715b42f5463d8ab218f423245c58d1e19842e245c38d12170a58cc18d03652c5e33e867a962b1784589c6890b352c4634885a38c72168a343c6890d0d2c3e190833e961b119432486750c792c2e34386890bc1165e0c2825d067602a42f481990ad715ac2cb41a183160682584c185032d2c1e0c384450351) (ReplayFast.packedGroup 6 0x112409181a88b1b11542c68550965310145944a21865a288265ec59f08ad32ee09a832f058930961288255012e309265cc0ab033132de12e8211066a0c1415782448c7300c424286388cdf01643374b4189062d045d34bdf8b522f7a249c49306c52fce5f981cc996b0acc0f04cb380e2053a658c483070e18da657c08d02ee081a656c2c90be116be0b085ae8b07169c2c1812a9957036c040435d89060d72654c61d0a9517d609d817c8aeb17d42ba808486df0dfc1b74ca782b20212652c44b035526e658a833887bb178c19a438382b60f741c14999933213d44dc450189261402650c37d094613025f6c2ef027632825b4c0ff16d12ee65dc8bec994711d426e4ca18a5a0b22643c04d190d327e36084050d7932760338636993707040e182069933128426149ad82ca020a4ccc999135a08ac4a84c0380b611fc1c284a31805325e1ce838b06b931de2228c76992b0d541dc4c93815e0662648c30102fe01341064c8f8fee103c3f94c8d86b20d541fc4b319662152a645c13f028a00a2644c443030a1762643c2a118d53216109825499070cbc2278147036132061978135035931fe2278137035d31f62278137036131ee638861f08a931e6638861f08ad15f62be863a98ef06ac63ac59b08a931be1338c6e98e71a1c5898c510356137c05d83b898e302a40cc4c6f83c6094a5b4c50f0a9a2da41de840907a531b608782a898cf09746334c6b8932075a12bc44d06ee0ee2129c2570622094a626c325189931a62b38b5a98cf08441194c6583c60b2a631c519058d2f9e0f18be704a131862f5842498bf1a342a84c5d9616154262dc21104be2e3a62cc2fb18af09ac3304b3786522cda62ac32918a9310617f8c4098ab099419f4c5386420bc41a04c3b987619fa628c44b0aa5313e1cc809e989b043c0ce4c2981ea30a25a8c0bb16a1312e2eb85bb046131261948c4785e60d02622c5551841310e201818298830c8c1a04c3f84d60d121a1c32904d20d0a149c4db0a99086e181821b052530f62878b3c9877184c1e94c3983d62e1261bc5610c4930d6282854885cf0c9c17345f38a1e15221f4c5f307d130ce13b82a698632c9c2a4436989260da22edc5db0d0530be593854a983330641cf4b3d967a1522616c4ef04a1185e2cc86169857043c1534c298a0a0a9a613c55505fe0d12612c0730051308e5c6823098430c9c1748340983f03ec5844b3d967a0a5260ec613079d306e111857e961f148c2a84235850e08d20b3cb0f02cd17ce2f986909833177c3414b6d8d02182c1d14b0f8b22162a540c32705ba2c3a519c11b0a320b22510c1e3049d287e2bd85a0896312c4510806700ca287a510c4b11466018c51044b180ae016402d8a80870701641c184b101062db41b84c1782de2e0a60ac48d051a2d7a2d6c03d091a16b41e34c138962077a029c08300a602125f6c4a517d91a261e68688982300cc31c436789360d9a607c4a509852f7e2478bde981b113c58c4c0b8c360f92604c04b06c9301e0198082972f15cc5cb4c0587da190a601cb8101012c7e0a98082809f013c58f43ff89560ffa246c28d09193006342854c891b12340e64bff84ee0b225afcb5f05b52ff625581de96cb05cc5b24bfb80c60acc2fb4b7f80ce1294241837d16fd2fe6309860097df2fbc3254b6f84ee0cb41644131826203ca2b2c4ad16de16c21e4c03d091e0d7c14585f50aca07321afc3c906bd2fde252865596c6121432a4bf5890a2d8c5f9c5a90c9612fa5f8c44d07ed2fbe2d481cc97170acc5c54bed890a130a5f5c4a509812f7e01e8bdf03992f4602c8bd097d30cbc1644bcd80ca2f32173c2e7067d2f2e22a85d90c61085610a847a977f05d408b4bbd847e13922f7c591161117b603185ee882f105c2f64bb98c922e965b38aa2974310c45d04ba3968a2e7e325845a972f193c22d4b8b890607825b8c48109851a26245835e898b192458e85f6818b1314062467d864606822bbc32f0359131e13c80f2898b15dc005445b898e116c26242cf865a0b3a33bc451035d19d62b085b68ce7017c5e5466f894a077a260c483098119b625a83788b73192425f406180c216e22fdc399005116e655184b1047617ec2dc81de8cc315541a2465d88fe12fa0a5c14b029a0cbc329c4511631191e2648bbc8c8b1964272464389760de2320c071172d18e61c28b8a8c6f12945b8462d80b22efa315c067174518a60338bb8834f061c0d341ab830e06aa0e6c1b9039906660c28198832b06140ca436186960d820d4c1870351076e0dd81da86e30d341b841df8376077a0eec1bb03b90dce1a683728bdb0e1c5cf45a58bda16922ccc5ed0b3115f62f6857c8bb718e42ed46158c7218da306c6390c29177e31c860c8ac7177c2b145758bbe15d22e3c62d0b8d158631685608bf318b42fc460b8cc2182a2fec6610bf915ee330857a8b9719cc2e545d98cfa17622bfc67d0afd03be33e80ee8c0f19f430345ff8d1217fa2e7c6890b9d157e32e855e8c4f197433743958cda0e522e4c6770b9109d633b82748aaf19d42ab44cd8ca61332232c64708c9189632284648c47190c23246038c821192212c62b0849180631384248bff188c21245db8c5210922ecc62508490e5630083948b9317fc1ca45c78c060e52182c5db060915fe2ec830484eb171c13a455f8b92)) (q (ReplayFast.packedGroup 6 0x30d661f87850f1208cc6318c3518db11446864c63864a044c1548049033930d622887850f120c945e882a5054e01340858b87035e14f42a183ef08352c3603b814c95f3313c0144a1f8ca630fc2ef870b8a0a08445c685bb1249194e61f85cf8bbe344447340e3987e177c0718c6d117d038e61f85cf0bbe030c15c8b1301c6178405685a186762492071c5df0b4215ec0714305860a0ae22e7cc3f0bbe239c456833b0896178434385cf0aa2141428c853c8bbf098c12f88e68b9f239c13185bb98620cea182c5a3060913de2df86810a991226103820d00da2d3a1d1ca1f01bd09ce2ef83a28467315c119889903662204108825f09120cec2f08b130d0e170c15c887908a216ec139827719060cbc4538b19088e02ec2a88c63048909ce44c833b0bc6178444082110e1e1c2c4478d13048e2a7c57c84e309c213dc1398ab7156a136458684be8b77226455f8d13190614f44538519088e1542123c5c3048d0afe0888642846708cc2cb826319f2340a119c185091209fc62b88e70152097c1088c710b760afc2e78307046602ec0618653117d16ee2c785bb032a30d411745cf854a0a9c0e480f5196d090634385cf0482175a65bccff032930d607a8d18891334f462b889904c62264124c33b0bc62c5c61a42338422097c2c785950b2215ac2e185d70af616fc2f18249048a06fc06f8233045e138c2708059091200c40e685a7163a17dc1398cb70f0e18f269ec5051a012e361498b8d19a934ee2288b2098c707646314d019a0231c267fccff045d30062cc8c009a73163c58982b89a6f060c0bc8419029d2cbe5978338885f11242174133826619da69ac3c3080134ce58a82b89a630cac1a04d2f889609dc1638d291a2f146408d8d169a5b13bc1294527970e19da281c3c10a4e144c2814d2b953a0ad455f4d2984ee0b12038c1b100e22c62693c6790d0e2c3a692c42708560ee22fdc5fb07712d3601f808c9623112458781291621059e0b38b08852f0a5c18f4afd823604a40bf84191255162e22881b115fa2c620b6c6110b15047e209816c81f30cc45a640ef823e03e407741478a5a051c1644d2388962d72690c2d70671344e41882d7111d10862108550969b13bc5a645c19a261702686c30f04f22e1c58c42418482153a64cc419026e05f2591c44d00f12bf60968b8695f714540e882a895f326742bf4a73839e0a8a321c1cf0551105e08882a283670be40d9406980d201c40bd41b39a1a190c0c58325021e06cc13b832d0546073c6268b23016a10b4109831e8367190c0878d0d02a2099c0d9826319ba0cec2f08687118e24546638c17161e29cc57e8519126e106457d853f082e326457c4cdf99be1a4a0d9c1b31a3f022c0e7820c9a3b144c5e841b3864a0cc46268b23097206ca67ec35b074d309618783151849190e686864304ee33f468dc2630675345e60b8b11962206a267ec32d0bc2178c58986870b2233dc682844b1467305c51981a88c873434131833b0bc2178c3438591162e33f461a8b0f1a2e346c22586431a09346e19d85e30b2217843438cfd161e345c2a88519083214fa68cc1c90551345e63888a69a2b071c6784b5198a22d446524643826e190a689c35b0bbe0e9a686c2631a1a344666e88ee9a1b098c19d85e3162e34345e78d0f9a1e030c6364d0f84c60cec2f08b13194a31b666e88c6979f0c946268b23084e15242828bd118da0c3c5e742b988963392123c2b9048d3436131833b0bc633a42c88c711141342e33c86851a13331c66f4be582662f92683ccf91611341663888789a0731c44404b87819e2e1a15fc26d0bad09061818241057d2f3e58c8049097103460688bce99eb033467a4d019676152267fc5bf0b2933f6638888e99f7042c089802899f32cbc19d4cf7826a190a18ccb1506750c2e64581b0842b0c541858319042933d60638028992b0d5c64a450384f6140a679c397099d33c613c802899df31c459d854a99db178c2c88c7083cb0794066825299d7068467581a2842b2ccc10a831e99d7011c05a4ce9962e2d6a673c26319b9339606181aa99c726e45ae4ce18176046c0d64cd589b6335266fc5eb067133765ad86850bd60cea633c5bf18cd336e0948449035133661338a9e99af074410645298a3214fa0f6c47b0a5207b4163452b8a0e2eba294c5290a5611ea66ac0ad046513ae03d80e689cf139c275847a97d309dc5f44cc5864a0682274c4e909da11ea2b2c4a50ac92d061c68b408b5f0e242d749ad80b226b220bc387082d2f6e1be8bda9933125c1b14b2988822ca2615c48119310dbe02d836e97a30c946154053805a014a256c38d17a10d7e01d835e8313017c25640ef831203ba2afc1bf0abd09d60df8274872b0d3c1ca45c9869e17222e3c34f0b8d161e0aa8586982f112c2a84c1380ce304a5d3c389174d1a2601d868880d701ac60b4c0580ee3012321c451198901e603c864296eb01445ba4cd396261a1c6694c7d865631f2669c44b19a315440d4851902360fea667c44b0cf21a1458986870bd606ac628823f067530a62c88b17161230a42a44ccd81fa2c22665c1e317092c3e2238b0e9993098c19a4cc788962c4c34381a9056e1542662c33101a606d2661c44308a9309613c8c249983110422a4577828e15da217c42f03510ae634385530a9e108415c85d6997f) (ReplayFast.packedGroup 6 0x320c5a784710052322c69a492d882224b2511ca2315422a9c5a48d3d80b62f6a686cccb04c634325a0c9af135624fc4d18b411365125e22184550c5e18c45898591092d34b65c3817882630f0c0984d1984ba0cea68bc26304be21ea68acc930b321a145ad4497994a328a1b1cb5306c60b0424b82a89a2733fc4084a65888631a22d7ca65144616bc5504c5d98ba0cea688cd1110c610344934d11882210144324ca9888632a422a4d0f88862b42686c7b708221f9a2c6c4430b1934161928d15054e0a940e08cfa97af07045eb420583820812651c7c919261f92351c26304ba1a8a5d0c46b194504c613c813095bb060c0c08109029d08160e18204956f2a1c1168ab69437036c06c8a1a89532b345158adb15ba2b6456184a9070a2e841b7459b8b3606a263ac44518ea06a25c3c11102122e1a0d2ccdb0349340e084811101a133fe12e87f499f3097c4724cf1864a062c676cb3319e20c7a66fc61508ad0696454825f0fc1026e192820d0416073c2f883b90856026c0d24c8f84ba098c6474cdb84ba098c3ed4ccb888a115c2cd81aa98072b345158aa5148e2b6c56c802d01ba300a392cb5b0e49206e208881a9967105403e8390975711041f24afb8e6a1de462d86ae94af2d0c5d58cda947f09bc66c4019803232ca248c2f715f5035651f8a2301ae295a00cc01f00320352181c4910a2d04be09783028d1f1a3c58744eb965a17ca185c44f0615059e196816688430284275427d84fa332a120c6870842090229dc5050a7504ce5c38133005110ee25b843a99b308442bf4ccb85da332a65bc32d03c6112c6658d17058d0d06191832b05fa0d025d4ca8717522c2262ac30104152a7e54f8b42987f008400d80d49683127c5a04b3d8a1e03fc59e4b3b96862cec2f94c1385b22cbc60f4a9f82022a7a144c6790b1e2c24144854896a32d442f04675869a19d2167c1e3059d19d60338675182530d661a8a20987b099c2aa8b7a986b0c546654c259802309444c826300d6221c19d85e3162e17cc452429384c60a4a612cc710b2216642f1868516b6346c492430384fa332a117c303050208ba600c55505fa30fa5a8cb131949059e58986870ca60c545a840fb81f6059a5e7c591162e2c24147854897530a442a44b4382022c2259ac10118792be628c8550953f2d0c14a45a19802066220bc267066203e457c81e70429005e153804d0549003600b800d016906ce0e7841681c7112c0d4406b81c62d1c03540478972060c29b804680d706cc17185a101c606cc196827703c6332c13382c7166a22fc1318a9f155a14b41928531041601ac1534b3581c62c5619681e31a5d2a7e54f88bf19f2341254fc6530b1e1784638833b113116860d980e304ca2a020d9c2f703650a4e676833a8367038c0d982930b4222d445f883d04c60b5c66c45a1852616844868a7f84c6337448a45a183660a4c071826714fe348c2ce8b13162e17845ad85a1162e2d6c131892494ff219c53f8a9f06762bf666385e0943f0ce43c4cb151a450a4e071832118a906ce57e8b35036622fc0718a1f04ce09ec187810f0366112c57d87850f123134071829309d20afc6124a1f821e2bec49284db117e1e143c48c4d064a2f4415182330a0a144c05a854d002e007c33c8d37162607fc2748a1e966b2bf41928b3701c52bf60718b3503661e243c2890d117e22642258c710b1e2c4c65281a90176046c094892b083206040be811102120224014821315f92cd65d480e304ca2cd25d4c0e306220ca40d987890f0a243445f8899089631c42c78b13194a06a405d811b025224ac20c818102fa0444084808900522bf60078c4e95f3034c6964a7f84c6219a539c4df0176094a0eac11303aa0aa2149c27b062a071c28287890a2a13a412a80bb0356167458b8293124928ce66f8552943f112c4868ca5035202ec57e81f504a51e8e1098c4e8f3f07140e182508a9f03442a7470b83ce094a2e7c2770a2a144c0f645c38a8e2ea2107c687041e137c628420f830e2c4c3438ca5057602ec2eb820f04a904f60a1813d0051153e1298c8503d600a215dc44b182e0aec0d44047808e0124154424788560e6467540e385ee038a119c325022629ca0d3cb130b86069c122811b03b20b120a2c1c1038e0a92071ca1f01c6153c12f8211171e08cc0a2832f08a206c40388b19027a03242e74147865e051a0a2ca1f01c6153c12f8211171e08cc192814508a206c40388b1901921c2c1238bcf029a004407884b903391c2e09f85cf94fe318c3cf87a300510fa62238523161e10241de812507d10516071854f04be08445c781450b9e28cc48a45cf8bc21682123c6850b9e17ac19d890c828b08cc071825f04222e3c50f87a30a9e0c4418783250e160a9c1528c63021607040e48b87122a113c10881af124a051419d85e10bc6091c2de84df045e32540508af88e17038c2a7825f0e152bde046820894ff09244924a338d0e2c3c49b45cf8cf21a1434385eb161e0cec49540e381c615542e74a1f8a9e177c50f8d0f1a21287e2a785df11ce08445c789248ca7112c58986871465153e2aa80e28a870a8c24c82a6880314142a143738a321002071cc3f01c6194c50f85df186a06cc19d85e10d0e2bdc29e854315d6146424085510a9e111c27184bf0c922d9c20d83ef07d629fc56b806506e5))) (q (q (ReplayFast.packedGroup 6 0xffc4b289e513c22f341db89de80cf15142198437130a25741ed8993076226241fc80670a5e0ffc259898e87b7262c15a83db09e5093e33984a5049e26144ae84cf13260ad45c484f383ba262411e83b7131d133e5f18aa31311093e2528bfb173627a45f18aa313bd00660fa845b0c962d1400c849d094a093c21e401983ea07fc10084ab00022c742a2801906ea19cc2fb82ad099e13cc2b5c4b707eb0fd429744f396ce2c741ff85f7055a1514279852f09662a8c50044f387b20dc44d244cf89562c741ff8201099e25944f283b7174a277a267c4ab163a0ffc5b3808712de285c1db8aa314050dd60fa8994849f07d41aa80430a8e15140e084a908f626fc24c81d113961a242798970803300645e181f5049d00660fa8019049f26940338994803307d41008019132a267c15a89b480330c5c18981f504020b1c0ff84ab00022c7418d8019049e23641ba8673047a0ebc4b6437592c208fc1d789c8803307d42558b1d003207744ca401983ea080411b831706260b1c29883550086151c2a281c10a7e126423d835506ea19042c5801880032c7418983171376273c25285ed1306116c3258b45099e0b1c4ed82b5010e2e2402f89d312c60004298c3ed02e61902000c9d500022744022c49b008900060008043167e0f1c4b989d9054213ce0b78b7c899f2c744e785ed13062d9c5518bc313a512ae324845b135512a62a3854503820d4c24d847a892f08ec1db896a887b128c25289c0885726544cd867312bd105e4ff89f106fe252a1dcc483090227da1d5c55518910ea6191819c8733330c1cbc59f06710c2e2228b58832f178c2f48591162e1854081c1970a9100ee0aa80e90076040a05cc0b91711077e11f84ab03be197c5de42bf805a2f1a14cc405198109e62b58b0884af111c62e424786560c2a090c12118e9085e5a8833c840b17cc2878c3a83d308141c5838515fd079e3348524825f0bac09741a385ea0afa0c6c3231a6105e606587a2828b112c639413981163242098c13b176503566858b5a819f033c3ca84050f21034e25b852e819f102c20787a881372cbc0cc4073821204c2023c04709be01cc20180f88133030c63b404780e614dc29c809b064a051463180d5008e106c2268503192a02640d1842b1a4a095c1ba8d05189e085c0674099808e0354039809b0836140c27a85370a720c940a28c63089a32541928247016a0ee404c837519e6033e66b847a8137026c2aa80d500e6100c0bc80ce80eb01d45c140cf88b218ec2f58631162e16443178b13019e034c651813906722c1c0aa8b0882f3011c14c40d580e6106429c85370806026c02380d504ee2f4422c862f0c622c4c2c8818d04ee2f4414c40d581aa2c940878bd11a4a05e413c8077029d035622c86310b2218bc589800f01aa063665180d3160e2c2408d80f502f104e65ad881080e7155403982f70306043c00784f509e613ec08481110302026c02380d50756079c21e8397031a113409c8c950bf506360c1810f001e03540c081e9193e079c0c1810f0212044456e802904ee06340078399189e1e8c1dc8311087e115c0f2862f0ca606921cbc35500ee0e5c0148999189e0c6c1d443b38b36115a1b1c4bb08f50636409840510290276318845680e713cc17b804709f613d41b1809d00e6063414cc00f01ab035450d8a1d01ba28d20c6c325048e06341dc843f08ae18bc3188687162e15242828af90a7d0636192824706aa0e5c281825706ea06345eb820d19ae073c23d8299016906361cb837506aa0c940ce8bd719ae063467d439780f2082a04eca2b14b62b645528adb1586036c1c584db103101ce04e80728533085c267420596020dfc58141e980ea082a0c6c47b042e313a04dc4f509f60bdc2288047041a073c04d818d0a6e2c6433b830f060e0a9c0b880b6831b026c17b820d039e335c10582050aaa11440238b5309e6003c64a8b4707660ee421a839707320634289853105420a6423d83f703d200a4079812d180616bc6478d10831b11440c641ef8432110c66f869083cb110c5ac418d83de14fa04dc2f7041a073c1058451008e0c9404d853709e632540f283b3048e0ee207cc44310d2330a04dc4f305ee083466b8451008e325424b85130542026c07c831b082d026e192820d039e082c228818d065e026a24bc451192a08340e7820b0a7e07940f7c1ef035d0866221855083cb07941988c851a0906b61878307054906360d6807508a232540c683b3077210e41cb8399043233b21d9c5f10aee01e21d5ca47154a08ac56d401f803e004405a404789e6011a069ca650fa5033e53287c280e7206c3e0404789f601cc17c855501760ecc27a83b107560d8c0678047001e10f42548a23034a081410680d30806125c131844318f621d2069c9990306300c68182a116822caa067c2f901a603240678b21040a082c10681cf169e1ac42388d2c8d6308141058be508e22d3a023c2f9021e011c62641e78d62103c35c409d882a103c3e240738aaa02ec17b836317ae13ec1d984f507620eac105820d039e074425c8073013a288c67984a9034a079c5538d0d106a105445b4aa788b2300c318841b162e140c392847a8953111422b8c730c5d01ce03983b107660d8c06980c9154e032406983b1076602ec51184a9191e2bec688802919161572553c41b0a6a) (ReplayFast.packedGroup 6 0x253c156856a808b120c25284be80330064015c38508b60e1402d855880332d4c000820b133e000c00c89bf094a00ac5bb8b1d0c92197427c89f2805727b45e189f880330e2c5d18003133e0064024838b090600ac2b9864f181e014a015c003133e0064024838b0056011402689cb0d1225c2026c38b0906151402c81e100ce0ab40af802d12ee0fbc069402b890600cc1c58003133e006402481c1009a03c402980590056078403382ad02a204640e889a50a8e10e418e8433085a0d54586843b07da2832029c9c117862732024c38b09060c4c18b851909420b1c261864b0c922d1458e8b771382272c03b8ba70d12270c4b883ed01e205c40a640198716120c01985470a8a126402484a10986192c324864f168a2c742b98b770a2e073c15084dd12e2271c0af80190106255402a84b912c1012624c838b0906151c21c8545063a10cc21681c100920d5423d843b093a130c3278573008a0a8428b40498716120c01989c11406303c3278573005614cc4fe4045939a25ec02c815f00cd00b60b2815f12f100ae1c689ac800700042a28313062e0b140018943137a278c4c28059094a00ac4f4802d008a2774260864f009215cc4ef8067096e056c29783eb13c1012625280590c92193c58e8b670ae62e241b8812500cd0116000894313c600b402c854708720c74219842d03820d4c24d843b13be1564000894313c600b4024804513cd01262528b70808b10cc0e08353085a151c21c831d093610ec4ef8c8712ea00bc1c1853313c100b61c5838513ba277c25b84a8805700040018943137a01644c289e3173616dc58e85730c9200ac1c58b5313b900ae61589e7190e25d40178b1e803300b423f8c96800700040018019005627144c6805916ee05642d985b70ae601144f8834b0066020c03f84170c5a09fc02484af037631ac0eb8a1308fa125427f8a0f175e13241d78a10809301244ad80d7076225aa022c9c502b22dd413f862c8057011400180190056116c1c58b5309f627ea015c6490c9a193c58e85d50ae62ddc4c08057056e056416d806704fe2dd44df40198002252c4a0893d17362c7432484a5000212fc241802a80070c5c18982c50002151400180191296250449e894f094a17b425b8b1d095214bc324894507d616c44a4401986aa151c21c8545063a10cc21681c1003227144c089cd00ae056425b843b095214bc24c89bf07d6272c03389c300a615c200cc059003212dc50a89930bda05642db857300ce2d4c4fc40678716301a00cc05906aa151c2a281c1095211ec23e84990032019c079852f07d6027a079ccb51325027e2528059196a130c4c389911316014c3254067803215144c68a1513e2284c0ac852f0066020c1f58571140e014e5a28ba68033151400c8a1513e214bc1c483eb140d00662a2838d071627e44f783eb0a5d000e18b8313058a000400c84a90006105c0298385071627b2029c001013e251a001c4b100ce000c4a5894117162512001c0670006014a033c545131a264c4c48987087a14bc1ec837108623282001c2b302b2000c31485ed13fd000e2a285b50b6e0aac2b9800301060f64019852f13f1014e4e28981138226fc0ac84831821006600084b1093a00644e28941130227044e6838500a615bc2b98b670c9e2f345b889c30a66272a029c159070a014c041895500660d9c4df4019893a00042588019096628544a7899314060e142f681590b6e2c742b9864901062dc40178a19190e25ea00cc001096212f400c82b3127a26344c483850ab2019a04fc00112960df4015cb531289006624e85f7163a1924015800113fe28041268947071a00644fe402b893a17dc58e86490b6e15cc2da85d508ce0004033802b013e252c65084bf128a11fc02883691299027e0008159070a0b6c20b827f16e900ae000845b1296056416d808304fe00ac0eb4067927a26344c783850499011610580018a8e10e418e8433085a07040fa81ff040200044d58045013e03cc0338355096e10ec2548495075e0ec40ed8965139e26f44f089dd00be15920edc1db138627544c58a0b141212942f6823d0c8d076e1c38987137e27444f989f500c613241d881df12cd019e079804306d6019a079cbe316a610f4079837d130e26fc4ee85ed163a19242998189877212fa079c43d0311027e02289ab000208040fa809f087a2d4c079818993be27044c489ed031217b2079c37d1345027e0fa8201008a07fc219843700de027c1fd866d06360c4c1288433086e0fec18b82c51352266c4cf89b512fe26544d782b507be08f446e409f80de0d5402289ab03fe07d4021831b08720c5c21b81c1176e03cc01483b1013e0d9c4da842b134612840c4cb1d090616e2022c04316ca0114000818917860d544d5820103fe07d42a38545038214fc24c847b093a12d40ed83871345076e4e189d513c2283450589ef056a08f4241865103b901160228189800226ac5a989a306fa2692033c06706fa0e044f7406793fa0e1c4f640198a6a2812000c00100ce00644ff4067800212ac0fa8ba51389006600084ab163a08044f181f5138a07fc4eb8019131a15141d8896b0476017c0c481db010e127415683f514290066031862905660ffc4ff81db092e2842000c4ab16ce2c7410081ff03ea0c4c18b800100320b141ba84a50ce6093c033806317f6)) (q (ReplayFast.packedGroup 6 0x33e16e8b60806f2a6c579824314bd008e0408023006e110c22b8631162e15242aa80ce83a7100c029824c804f0b745ff402380461a0c30a804d0101008e2aa8037002a008c05a80270e4a020422284570c5e0d541ab81d30289009e1918027002a045c08c83a883a7020421f844d08ae106c3188053162e0a8206ec7a9161e1daa01bc037055611c42348015004602d462681d705f609ac14d8488806f09ac1558081056a0cac0e981db01ba00dc02986ed0806026215acb7901ba014c15582fb08d20054184832103ae0d142388535041a12240b982c88567061c18242ab85f6099433042a196b61e2a14dc32305cd09ce26d86b683bf077c040424f98a2154c223872c849b1e4420886d8808b15540224239864608ae19581f384d62de20f0c5190a75077e26f858883b700dc34f41d3806e1b9a0e8c22b033106ee1918b3683430c8c19f418f85da31920c4c74b0be61e42082c353020a2b2a0b8c0370dd9057e305863482b70cbc09a8bfe81a70d541ac8419089e034a0accb430c2e0f4a0a7cccf0a9105362878a6c824b0c84092408181021ec43cb846908ee09fc28b850f06aa0d4c5638ad306fa2b9a098cb270be5049613b82dd054d045e1958c46820b0d5456b837d15d5033e1a98acb004e005408b80370e0a0f34538405195be2acc1468a8a803b014c00e8c590ee5007600e805100a61d2a028c0530f2e0144067879101e718c458b85f2803b007401b80530dfd007617c8051004e007400a8325021e03cc082850517a20c3c13b81a102fa3134213814f09722c62082c05100a615243418615019f1e540678cc080a3014c1aa81310eca0144079c0530f2d014602980f300a20b4c3a5405188860142079c03701e6152c02984db0f1503ce33c86850bd60ce4079868706aa0d642218cc70aa214641fb8b95084e2c9437340f38d0e2c4c1aa813105f21bd408784430aa2326428c871507fa046c583405186721784343805081bb00dc37f40d786563032069c13707f1014e06980d706aa014c1c38ace81af0d4c1bd83811589034e56c835301a60df456140d386aa2b3204fcbd907a1014e1aa83531581012622283b2806f0d4c01b8355158201245628381013e1164318859116120e145138ac300a62c5c2a5854901ae05dc557817314ee161c54a81f901a5035e00e80150119034e1158aa080a700dc1a9835515820124562838115860e14513801d002a06642c885990c621a145db808d08b21524533817701020a3c557403780920074069837f06f60df456c8a2d01ae2ad401b80a103322edc2c8859914d618c434284590a920a3c04040378092034c1be837b15b20dfc51680d7156a2bac00e8015149200dc06e8bb716ca02345358a7b02a203a4029863108b2027e04f86c680a7014c5e78105162e014c2a4848b06c103761ce84f515c5035e00e801502ee0232069c04906aa2b3c56b838b14520e1c56683550a6a14e429b8ad515622b4c27f819306aa034c54481f5152e0d5400e8015176e2d94534858714f1034e1aa8027002a00f4146848d0b5619945e08bbf14d1027e0c98c24810f06f40df857e810b0c841d540818d8e01ac3ad40778886154a026c44308ad01263c88797009a0d4c0248ac300a618c422c40538b222c5c58483cd0a9101263cb804d009101461aa83590aa214645f8404d88061e2c02681850f2e11543188591162e2c240cc85490a960e6c2ec83c50f21013622187968093012420880cf0c621b6422b843f088a323409b871e80932c5c2c8854916120f2c3c8404586460d0a016c64916ce128c1b7401980b600bc0af80828007149426486450cd5000618d8313062e000400181f103e6006402684bb00f212a4022804912960e240168a06809301e425d831b06260c5c1c58387005a2522022c07909760c6c1898317128a27c41c689ef005b2d2c0c783eb195900660268019008a000c0f981f1038212ec028849903a600b402989ab00ee012422d864f0ae625fc03fc05702b2019a03bc9cf1306015c0ac845b178a019a029c9ab0066014c06e80db031e26cc22d864b168a2e9c4ac84b912d1014e4ec818f08b627545d8864a805b0704001805103a2074c24c84bb003201140f981f1005a275c4e78077031e014a016c1c1000601440e881d3093212ec00c804503e600b44d580770093261402b804917920ebc4f2407788b6193c2b98ca712fd00b60c780530066278c5098a07005a15d41e340538066014c4f389e117460f1a029c02d172e0212016c15116fa00b200cc0191345013602689a480a3151c2a2835506c50136000893f005626aa024c0330c9e15cc04080dd01b6255c25c8964800726540018045800224fa001c049163a19244d5800316a601142528188809301644d5800303fa01241c5838505ee01345ba89d0809b0ffc5ba89ed075e27d2024c003008a26ac00c804900a201344d9405180b2000c0fe89ab0032266c32483ff0ce627d44b383b7174a27b2026c9ab003201243258b45077212940dd834b175a14ac00181fd135600644cd80490c9e15cc019864b168a01641ae82bf0cde08e41ff84d3072609cc26640498772303a022c5450536126428b4019895201445ab40039356267c001800116a600644a0894516fe251c022805f076224ea022c00116fe251c2528545008a192458e80870bee) (ReplayFast.packedGroup 6 0x179c64d826b06761d1a0cdc2ed00a202d410e80b900f62d1c06941158036009405d814a81a7070c0e2871301a6045412c83a3194904560e181c504b630b2069c713038e1cc41b0821104be037c0d38578816b014405c807b009e1414176821d03820c9c197832d035a1d1c38983610e62098c1d182b880a3006c17681c3038e02e4009808d1976013c05a8b6502760a0c0e0850500a230fc08a80d301861c6c39584070e4d034e39b873f080e1cea05ac2ed0386071c05c80130036023465d804f043a11cc0db81c1170a30fc08a80d3018602f45da83790e7e02d414681cb152629d455881270ce902d600981c1004202d2069c1c105da013c0e181c7170a0b14193821d0026008438b871101a60a3405ac0b51475034e543899d01a6332208aca59051a294a05cc2ed17ad013e17681c30382082410e82ed033611cc23581c30026006c23c8021011a0a7c05c817d176a013c1bc81150162043c28b4115947a29045238a451472292452183870c5502e6009801b011a0544156821d05da0454197832d060e11cc0e381c102de04ec151837904420acc5208a37148a28ec14580b88567004c01080b4844330fc0e181c115262a0c52a822114c50a7e0e180130a662d94165422185160d8208ac19b05da08740e18013038a071c01082ad058e0b1411080b112a6254418f8a41038228ec0098533148e2f5c524823b146e0a7c0b7811484770a2c5b1816316bd08862358013038a006c23c802104420b9c28b4221804210b41868cea83370bb410e8013038a006c0e381c10042292c4d88abb13662a3405882b3060a0884554823b063e066c536828b04c61d1a11dc1c315320cbc1968c3f04762972110c01305da006c0e181c7055a099c1b18cbb04410d8e0e18a9903822a3461f8a5d00be2b9c24284a5098a12fa1b0c71301861cc211dc6a304761cca159c18b06c1087610e81c117420bb455b428384ce326a12cc0bb09de0962110c08d17ad087610e82d10386004c00d81c115ed087605482d10386071c65d83630dc608741108d29170a0c9c374802f0ded088605481c3038e32ec37181c104420a8c0b782088443070c1838d2e843b0d8c05482d10386071c65d86e303821bbc1b382b3023605bc09d870708920a0c3718187038206a42ce857f19b2087411086e904ce2a12141c28305022982159c6e305a2070c0e381c1170a30fc37480c30422294c14082b286cf07040e182d104110d8e1b180a1189a02b43a6850f0f310d8e0508c4d08d611e428b847503822a3411684dd15d90d86193832316650396072857d08ad0d66035881c86af26e40d442e184ee30e207ec27705c20a9a029c0fd00a60d6c2ca85930c16184c1d0842307a10c66130831919c9036634586910d2616442d185eb0332329406c833a8247048c2068c74866f097419b435599d218c21a9c519085d0d262068cc0868b30bc19d434388860cfe2b385f2863b0be40be431781ea17ba189cb13160d0566080815883b711b4171827708de119c0ed42b180aa32aa075c0eb056209d42c2812a848f0ef422083e68017002c12343058016341217dc00b170d0b9e0058cf085bb002c67d413d801604f2099c00b02650b3e0058526857f002c2a742738016173a127c00b09cd0856005858a83db002c63640d1801603420f4c00b19e9077e005821483b7002c0f641d3801613a20cac00b19150626005847a8053002c0144083894a01642428031031217dc0ca808305aa2fbc6074195890a2e020c4c4a5090a2f720b8c2e316c103c6078816f00822f7a082c49f16aa1972076cb5516c50376169833881b70b5c50f40d3850e33642f140a799d2178a040c48517e5014e07e8194805f34cc58d40239a2224a4495840910cd00561708b6e80170204221800b08ae18ec2f586b31a36008a005c0530806020400a84590c622c5c392808100a6100c22c862f0d0e2c4c0e984190886061c0d58b07017600bc15c80bd0016074c029841903be0374637873c80170174040801503a6014c20c840308b218bc343824f0432129c31886110c0e110c1a480d30d2e1e741ad80db0bfe0e7c1d080ed0992029c27286590015036e253842309960f441e784e501d213fc32b8baf0ab6121c01a83a681a7020400a81d300a6106420184590c5e1a1c1278219094e18d42fe844306aa0d4c1de83e31796132c27286570b920d6c582839109f6036c0f4402f80a6100c04084590c5e2c4c00a844303562c1c02e81870d0e093c10c84a70c6a17f4318861106921a5435e86c1077a146c09383e31796132c04a86b706b60e3c1c883d1079e12040178c36808f09d42eb401581022d1c00a84430046076c0b8801d84c22d6200ac1d3003a100c0e9808101a6330c31786310d0e2c5c0c481050a7214dc00a8451164203742f98755161e1d1200ac4fb0102074c00a8b2517a2109c18781b116ca011a0c4c1d301a606243ca8b25161e109c59087648047008c0e982730f06106400e427380461abc3bf82730e3202040ef8b11080a1d8463b8c750b1a02ec061811b0a320b3c39a42738046074c069878301021014661862f0d0e2c3c69d876083a702040e98273004611643188b1716b61de2139c2b5198618c458b82730a950ad61318d0e854317bc318424d997a0ce2121c2d90671075e63b8b91047e03e2013c327004d)))) (q (q (q (ReplayFast.packedGroup 6 0xdca02ac0b1008702a4527403b84d600ea01ec2b3189900ee355825b0d720cec2f18b17038e07042f985bb0d4a141417b8283054900de06680c7005204f413e403384ce082c0218206805b017404880c480332ba400c8ac9005a0df456a805b090619445748019159200b41c58a2f06fa2b540198a8f03fe2aac1d7838715c200dc1f68a7d04b2020a01bcae900322b24016837d15aa01e454d83b1058d00ce0198abd005a00645648ae906fa2b5402d838715c20e2c517834b037200f401b817302ea29f453780e916c60a2c2d385ab163a16045fd803b1536064c0fc83b11556297c113805d149a155c01f808f016500de0198abd005a00645648ae906fa2b5402d838b145e01bc1c38ae1169a29341138aab03f22a6c5db808d14de00445b185a7163a2fec53e83ed0762052a019cae900322b24016838b145e0df456a806f070e2b840bb8203169a2aac5268201044e2a3a016cae908b6015c5178649163a015456a802d00662aac02c83b1075e07dc01b40338c9e15cc02a8ad5003200cc564405580322b2402b8a2f1a7a2ba2016cabd00322b2402b8a2f15d20184324864f005a2c7456a857300fe29f41d783b114be0154033803702ca0afc03c403380ae28bc01982b10635016e574849f05e9016602c805a80af2ba402b8ad50946017c54d8019159207d40fd8a8f157a018c65086550551018e53e806515d200645ed8ac880af017c54d81f5151e07ec55e805700da2ba400c8ac9075e2bcc5db8bc901da29ba02bcae100322b2402f8a9b03ea2a3c0fd8abd079229bc574805715562c8c03c806301e22e7a031c01915922b840fa8a8f03f62af42d68af515d200f424183fb0782018432585a904520734577827f0605018622d8ae880af015c02fc105151e07fc555805f15aa018c0308a5e80c72ba400c8ac90906041454781ff1556017c56a8c9d076a2bca02fc105151e07fc555805f00c6297a02fc01915922ba4241805f0621018e0378105151e07fc555804315d2129400c8ac909060edc5798637179208f4031864b0c9229f45a28b1d03ba0ab42988ae106be05bc046410595d2054c325810482a72ba400c8ac9007a2d141ae815309b62bba0a9c2e709f22aaa082c01917d62b2201bca9b15e600dc5fe408383ea2a6a00cc2c1062e00640418abd15d22fd4537405783f22a6a00cc083157a00641868aab15d229bc25184a5093e2b5454d8af303e2301403c81f904962a3c53e83d9145e17c45b1805702a603a415685828107020c547810500962934116849315dd04161b48aef045a30245264083861a07f45554019861a2aac00c8abd063e2ba41868aab00322af40418ae1020a28bc1c68a6f090a05845ea8a9a82c30c34555801903ee2af2041c4a500b707dc54d401980322b545748ae1020a28bc1c6830d155629bc02d8a8f0106195411d8a9b093e0ab4579824b0be1016e5748ae1020a28bc1c6830d155629bc0f88a9b172e12b200cca6f15c204145178ae9071a016c0b08abd058600620b0cae914de2b840828a2f061a2aac0b0831f83fa2a3a0b0c1610c710416570831f151e04141868aab15d229bc0fc820315362fdc55e4105861a2aac5748a6f07022b5428083af15de2bcc1018abd020a2d8a18fc30d03fe2aaa18dc3b114bd0c5e5a98a8e861b2d4c1868a8e82df05bc53742e785ce0c3456442e7862e297c17383b115a90c5e1738ad5062e28bc037825b0392076402f8227149a00fc1d78af315d232bc6588ae0862f2ba41868ac9091e01641738ad507160c4631b82f4861b089c1148a4d17c22bba17ac3af15e50b9e1138ae9149a2ee41be8c0915910b1e3398a5e858b0ec412942bf87da2b82154ca6f01e2192a13cc0f504f21a0a0abc5e10bc62c4c2c88b0702ae2c2214fc32d053d09ce1718272848f101412341178642045a0cdc26b0335033e19380ce83bf0c440ef429f8f3e0afa139c32d04e506ce17a81b283db071c0f641df8636077a148c39708a908861108338847f329411f8c508507070419282230299096603183ff15e62e6c57241198676178c2c88198822b341c14885ba816b0f7c60b404f829a096405a87510232013c0e583cb0731013e168804f0b760f2c68740b5967602d460986dc816b2cec0e18301022a2f3c16986310ece02d43d28cc108161e3208ac339038204542f14259829a1d5c59d87ac844716ec19d85050bc60c5c1544119961216442f18119067508862f08b130d0e071210ec505060214fa0dbc2d30395053638681190e021bec2078d0e8233096c01283011935009601282f7193500960db8c9b05a20bb401285390232053436787570ea2098c2088aa4829b05342878263155105360e08767199209bc1318b310bc2265c54282230bad046634c814d0d4900960128013023207045568b9304c61a92104c26f1679072e6188338838b32945398c50836f11ac23c8516835b104422a41a7888a33920cdc2fd1935047e36b874708d6004c01284790a2e046408f877a829b037c35c411f81fe053208ac591162e2f3c5d440df8be62c9c12140d380fa047a05cc3bb07a902d609d8bb480a315fc1ee404f84b6326a00dc1c30026006c0e381c105da013c28280b9016a0b1402882a902de0232028c1c305da071c05a82c500a202e403d821d01a6320c65d811503361cc412f80df0af6) (ReplayFast.packedGroup 6 0x61c2ec868b0b3a3342038cc4d0142071a004c44306a20d3c3a4871d0be6061c2ed40058096110c1a8834f000a1df463e8729030e17fc3178456800b05441ec8443001200141a8834f011a1ca40c380d100e217fc2ec86710bc21a2c5dd83390aa20adc095408d8886320c09987690ea60b4c126407186a20d3c0c385d90189012e005804b082a10443c7404b8db6136c0a3402586aa0132005c02501e2012c059800b00e2110c63486da80e3110c1a8834f179610644d3400b8166110c038809f08aa18d42fe834b069a023400586a119661c72046c0f5011a0d2c1a686bb19661e3a04fc0d708860d2c1a684550c6a17f404f86ad19661dc204fc3510696110c22a86310c220f3c282863b0bd6163407c808d01ea0544231845f0522348416885250cd6196404f84550c7617ac22f84611636139204fc09f02321aa206bc77d088611543188b170a9218ec2f5858d08c6117c22e81931a42199c28840b394ca1e6a04fc6a704861a6a046c34b06a2027c22a404b81e200943d9804b011a035c39781870896047c05940d785a215540c6408d8f66012c3c3808d0e5e113c06b875919061dbc16b81330dc1035e16c82d30dc22c843b7408d8f66012c06b85e10676112c0c3846308be118404680d10d1616742a88553194a0adc5de865b0a49035e225818706a20d3c2ff404b80961cbc22580d70f0e061c1a8834f0229035e025872f0896061c06b86e101660bc420c8ab281af012c39787af01ae03fc3ac811f80d61b1206bc44b030e047a025c44f009603d409a878718fa0cac37081b10f5e046c06b816d02d504d602580f50672178c30887af01af0d2c1a883d08097002c3c383390bc62c5c2a584db0f41002e227834b069a035c19583a9012e06c4005804b15860fb45604133826e1064087831c825b2d6c12e8b2c82170f0c09f810b098d03c634e80f10df21c3c22180250e120d2c1a8834d069e2f2c22a81870c6a1b942fe8c7d0d9232cc37e40f18e1e110c0cd86e5004a1c241a8834f0b1a2f2c14882d101e21b240c982d70de2041437940f1889e04dc590897d056e1bca038c4450335009601280f10dca05340388d3b0de503c601280f10df21c3c220814d030e052c09982ff023604a428c86f3064e0b241848c4481e3009438784410336009438780f10bd2185466140f1804a1b94387814d02a601c428c86f3026a1a7419d8261031e1baa012c14d004a03c4220812d03361a8469d80710d5104b6220812d18d21dda096c441038503c636287af027a01ac3ac4071888e0d441a68160804b067c1a5834f0752028401287a102ca1ebc1a583510c0a18243438613079e14142878759024a2c3c3b74025833e057c2208351069e00940ca8722804b19f421383a906960d34012832b163201c408d812d012e03c4014804b076227aa0afc441075202840af419f821e067c086834b06a20d3c2208bcb06ca2682076c34b069e03b20e3c34b069e03b439140b38f5e02cc3ac41c388aa070631d85eb1a3506e61958058833f1d6409e87ae81670d2c1a8834f0a1e02ca08fc34b06a20d3c08f414d829a1b24370819f0a32054a0cfc6e102a61b84220834b06a20d3429186d50dbe04f4368832505c6067c08d82470c3618441e883cf01ea1414619419f84ee1b84164832f0d96066e1a8834f032b061c5e5416f864631120a9c44106a20d340a98baa829b0f640a6844106a20d3c0b78bca83270b64148415f86960d3c22a815f0741062619181f282cb136c1d2414d8f5e059436283d906960d440b7806b029a1d6430780ff07a105960b283d902df106c4d34165829a18bc66041178aaa045a012c32b004a19f20b0c52307ca054e2b48c5e829b0d441a784470bfd04ce1a8834d0265052e22380f0828f0d2c1a78c1916b503c61a8834d01e104f61a583510be6143c5b54133811a302a08fcbf907a104661928c32822b318419c410584ee051a078c08d0c360f9a076cb5b09b61a0430583a481a3061c1a8834f084a16940d440c588c6117c345859d0bc6305c0d48621067102ce60e860080a3084402840b1865a078c1288221062a0b4465b40a996261a1c11f408f809a187c65c408d869e0d442ec4083865a2f9a040c4110be60814341841d0c2a06b203fc225043e046201bc35911fd004e009803680df004c0ed400b8026002a036c01305f5019e00982dc80cb004c09e4063802604ca030c013059d017e009827280b7004c12740598026085202ac01301a1013e00981e8807b004c0e9403b8026065201ac013031100a60098028806306740cf8307004b109c0d840138026326c180819b05ee047c0098024805b03a401a802c80432d6c26d8c228037111418c401384d613ec018805b0076070c133873300361d7c00980210e8e00f43bd86d70822163417b8d2a804308444db826f0bae19e42f9877a8027004c01080550ded00c627d81c11522070c54e825b00b2053408a804f00620b44111405984ce00ec00d84fb03822a440e18a9d136e096c02c803105a2017c398874304220cec157867a80bf071c0e0832504920a92018cabf040628c45758031094a020202cc4fb03822a4412d8059051a16ea02cc4fb03822a4412d833d0bc62c5c2a4854b050e134402c405b8f0a00ec12d806b00361d5c3b682d309d61eb202cc9b71522306c57840578236)) (q (ReplayFast.packedGroup 6 0x1f4c05b881e828b07e420a841111d1015e3438b13089a05140718c17086a015a08ec415125903c60aa82a081530a740ee406f865a01ba002c4870009000e00183d9015203c40e681ff03de1624253844508ae18bc5898b5d0c622c5c1ec811d0e7223ac2a585490992142c27f800503cd04760f78589094e111422b862f162606a408e863b0bd6090c5ae8631162e061c1ec854b0a92134c26b84ff0a4a19a413a816d037a175a0e6c8330886162466584570c5e18c431d8b13162e17ac0d4805d039907fe01288aa81e307fc054c0f10006110c22b862f040a02a40f2420599b60792078c443040a069c07842058006080e221819b1171067631d85eb1a3103c60cd8810812321845ae890880070f6404880f1033a0ab4221858903de115c30e8002833b110c0ce40f181e202420ffc8e10fe207fc0fec19b16b6136c20f8b6c8123110c22b8631162e066c2a488111242143c048810511f5067604887ef0f720b5c126415f84ba3372089c32502260672048c1190122110c12f80e783362382048c119088607f40f785890402066c22184570c6a15ec3188b170a3a129c1ec877511c2246c27085490a9601f4243892101ca039c0bd8091018202940af827101dd08064308c5b108507fe05688e083fb242462d88d683f7305c41941038b3a2c4c2c88b170c5e040a0fcc849081e21120a4c1eb02922ed205bc1ad0c3e333200ac2770a5a0cb4171801517fe0a9c00b80b680db04dc63f806d038d07de17b853e83e718bc684863a83e31f8c20787e6820b0b8c08241e985a620220eec001052d020607f808083b711642be80e683a714642c6401582760052004c6830c2a0022001c4a70a92152c27f8002839b1a1c60b8b13160e15242a5833909fe121c6638006836324842f988fa827f113c1988b19036204fc02741c788320c720e2c2d50411023609b8301011a32620d3c4450ada069a09ac2e316dd036606c8c16823f006c09a811f0387096c613411f838604d4016811f04c608dc4958781117a110c09541c3968e047e09a811f005906d61958555188104d60da8135005a01ac483833b0bc62c5c2f98938836b079409a41a18a6e060a09ecb390be504d600d8135055604f20cfc5c702f504f609e892a83370d5422b41358036316409a419588960d142dd833b09ae134c2f086870aa2314425384ff0327139432c8188800b0014295418f800a158a003c005000d0626002860282f70014312416d800a2eba0b5c00508c90596002862282c3001431e415f800a15820a9c50f0a99053615c859d0b7a051e12f821119a9016e289851500b5014e055841300a5006e0a3801b005a24ac439806b120e037c49c414b84c207920a3c147023200b20a3c01b027b0094491413591ca00b462d892281df001427f850b0c46189431385610a4a0efc077411984c6079200dc1350036046447a8239005a21cc453806b120e307c2ca85bf04be084466a8936826b2d1c00d411980360cac0c48117088600b422b86310b2231c422184570c622c5c44285f31145006e0168c01003621cc466892b00d6241c16c844b01b600bc5198243123223d426f85e11626329405d8c6e820f0b5c671401b805a3004083801b04c60c2a00dc02d1802006c0838443046e21943c08119035a249a08cc0050c5e18c43438b1702323142095c00508ae162431786310d0e2c5c08ccc170a92152c27f84a7090e18fa083c8bd1076110c1318106803700b422181190256219400d884a8257047c09588e515a21044478412b8632030c6888c76823f098c67c4119888622f441d81a5020f041c568411584ee30a2083c4111191027e32b8bbc813b0c9c17281a0805b20a401687e9013e205404e80f184ba079204fc09f0aaa00b41a087e8813f027c3eb40b3807a095204ecb470ff1026e1448cd8805b026c01688150676178c58b80b2805b00b43fc821101e22004083880b01ae0272083c09f02de1f5a078c02d0ff220a4108844b05e60314405855501ae18bc33c84550a92100c20040d7830e2c4c34382bb0bad03161358a80813f3454410409d8cf2027204dc02d0ff202a433c80b2805b00b404d8045102a0314400825b01ae027a076c5190a0a14fa06bc44b05da02c465b84df062a154c51086910176168c65240d184ee0b7c65b40c5810a205417b8b151016342c059cb5b1041027e4058d0b013b17cc412409b8fae026c40a825b030e01c45898687038a078c4058d0b0576152c03f85d681371f5c194825b00e2083c40582e902cd01c62c78679013d00b6038802d0d7e08dc4008815000a112c19d85e10d0e154c2a884a70b760d14284850d0c7d00b6022807110021f5c11b844b0d7e027440a8d07067616ec2f1828f0b22085c04d802d06ad02761348555155901c6002823708961afc0428815068a16ec19d84870bc21a1c2a8855309fe2942016c005005a2c22002c071088600141a8834f1912027204fc1d10a95025e1098064811b041c0304005800a01c63d080ed015a1b12025c08b025e0224014403b89de0a7a005c44f007606d2002c00500161bf420787028013111422b400580160014004840b080a1e3a004c7a7081e1e4a002c04b00160014207800918fa320c09987490ee21d8c28781b680d3025c0bd8069007e00a2004c40f080600245928427085201c42218351069e) (ReplayFast.packedGroup 6 0x91202dc44305f204cc08f810f198a109c5908125189a016c0f68453007e310a092c62f0c621a1c58b8b0f16b6242202dc10f198a109c59083250266047c17c8c4d17a206cc25c81af0236016c692836d024a18bc229840508162472092c6870c322c3c123890a8247006c08b802704021efa08ecd150f8504562218c7a82172f4463181ec8037042c00d81150fda339c468411582320be408a811f023a0864587851902b61fba08ec68b162e2d6c3fa411582661f2c68a87f48217052c08a815f0ffd03de5878808803703dc013810b107e1ee4082801b03820a64424410b82961eec0ce810500360a643e240f781ee009c420814b0f7903de07b811d021604643dc412188862cc419c81cb1466121c2f084c90d0e086427f85210325042e16b810b1a41047607b8115822a09742dd8d0f0a0a100c1688d190bc21a1c2948218822b0ce4085c1cb0bc217a428286870c2a08646618519080607da07bc0f7004e213a07bc10b05ae03da085cb310672072c2f085e90d0e1854085883f088606b4469410b81ee121c26a84430aa608640d684e309fe1444331874f02c103de08c87ba81df0cb432940cf98960a1427b8230819b0a541ad84130b9a18341eb40b7947e1a2a054c1bd037e175a041c4db01062d6a048cd2716b5020e633868080ff086c2ee407585da020a032c50f02b100160328c3d00fe01d441e884d042201944378239106206140024075909a21bc0a687c680cb019442f886710de01d403fc85500d61f1a03acb5b164e0372032c065002620f4032886710de136c5ad83450cf2096c176816680cb21bc433815f1099014612e82d304de0142027c4f109760b12013c027012201fc0018075016e033420683490c622c5c2c68519088601fc687854905221414168804f064a0ccc0c5832f04ee2fa46198017054a0194054821304c6344a066c44312661044687829104ba0b5c4768013122502de03a833300fe000c05b840d0246163407c85190a46137c68788b304b60b8c04181a4816f110c462810712260b8c499841108aa2e440eb862f04b6059c476407580fe000c03a806f081a0d242c6863b0a4617ac12188f7002634644684075823e048c1a488af0c7617ac1214027812202dc192807f0006047c2068349024618bc3188687162e2c3c01381170eea2424171832f124215246548505090e141c26a8c3301ea10341de83490c6218441e886330a8218bc30c858d0a32147c5ff817b023617e4123836f02d1009e00188b9116616342a485190a0a009c0678075024902de03f8003023e0d243178687161e048c05b8909047222ca05bc3490c622c5c0b781b08123024403f8003016e227c066840d0692163431d85230bd6222c0098d1910f902de05b8155069102de22180b7126503962218ad1198632a4318859103a1024607283490c622c5c2c8862f0d0e18ec206809100fe03bc13f81170eea224c5878185161206642a5854901ee121c11284d50b1a177428d851f012d03be07283490c622c5c2c8862f0d0e103403f810b0aaa03bc587888b0a920ba428281d30a7903be63880ee8217055c44940e5812201fc0018923000601fc44f844301ca307c08b890081cb16443188455082a24ba048c06f00fe0d24066862f0c622c4c343859101ca048c45c832101222c3c45940e5997e0392066c12310ed031e16c83348147084c05140978abe0592009c2ed04ce078c01980131442025c61a409185c6045203fc06f081a2992037c11f00070094060800310c204643e140678016342c06b807f0a95002e2f080710675000e012800b00060474221804f9a1e0a4416b80428007002c00184430a5a13bc12682d104ce020a01ac52d065a062c19282e300de09dc28181350292170c01a814100be150c0ea8029054a084c054404384c6201a005c0c1004a000c04884430086115c2c4863109be2c5c2a485050362042c00580c7019a013c03382f70c8502460608025117211140488003004a03042968121117102460488b130c5e06b44904121924210440408c75024223ea021c15d004a010c3e9800302c62d1c43b4163888a346c2f48615035a2272021c02502ba000c0218b4705261f920aec0c1004a000c4088893168e22e4078c44518f1010e222804308aa0a440788c7482af307c47d41558c6218ec2c885eb16120ce419d816303a232a2090c11b026903062aa80c081df1f4c60f87fe81cb21dc60f88ae80170bdc133833104aa321418a823300150306001826916f502be13384ed0e150276132809c814b11140cd40a3865a2dca021c04302ae0ce42c7815d0625010e584815702c60ce2007c40f067d001626d8c93015e163c2ca85a10bae16fc11a4003804a00144238003001e010c45588eb022e02044684043864623ac2088121188a236a007c0030aaa009400287f5001e010c43e4005804a00143e18003013220b419181a7045620da04cc44318f100160aa8025000604740c6832307b208ac22184550c622c5c07c84e309c202642c687211186230412f85490a0e32a403e8487000a05ac0ed80e50cd2028c05280c10a4a03bc138818e831b15540c68411103d063635a844307b2163422a80f9195218bc31884e109c62c4c58b881f0a92020428380050ffe19a41798525031a348c3f24155800615540aa825f04d62ab20aac443004a))) (q (q (ReplayFast.packedGroup 6 0xd400a400984d20a6a003cc59000e00c4004819b03fa111405687e08013001c01888b9088a1dd404f812a800f002405280068013001c02480310012029c68c80dd001604ec296807319ce1f6a005cce70fbd0026018800b00cd001e0058031009201dc1ec81510012001c40f400980160544024803100ee0214005803100ee00242f9408587b2001c3ff40778fca098c45780851185019e67387dc80930464221811f00ee019c024881880ef00c40cd87e480cf019c5ad400784c60d1426c81871a36178405485bb088a2c4c0d580bf160e1a1c18c821900ee025427f8006812f342c2f9406984c60212033c4db0cf2019c654404988160122033cb130d0e02d4071405185a602f2018c051036a019c0188b47088601a408c8c5b124101a60cd88ea80cf2d1c00b803100a2207c3fb81b5102604b469d81e880632d1c033811f00a231fc09b8419011a0046008810d00d200c2033c087002d017609e8b0e80a3025c04c8097168e005c02e8c7d030a019c3fb88131a32084402885e30afe2024136832f17d9017604b8099168e005c04b818500ce1fdc02e802c812f019c3ea809718fa046444a409780ce1f5400588831146025c44a8b4710fe097c69d888d161e1a2c51f826b132d025e03381190fa9019e0338b471676005a033c067168e005c04b8c7d0686103c4484097968e005c02dc05b0685021e079829880cf11445908b47002e0ccc0338d17010b04c419d40678886019c1998ad10522345c16987cc80e70bac632406d961e2c2c06e406185a61a3a02ecd3b101202dc07b405b880a047a02ac62f0c621a1c58b8b0f0221012665484d9010d010e13f8060801709fc0308b470016010c024811903e2330a024c6310c762c5c2f58d1b16b61f92021cb470016008c62c82028017002c0118c59008e012408f805516221114021840503362442021c44508aa2e441aa804280ab2c44485875d00da2012024c00b00460be41338d1f00e601542818023021e106417c8325007a05fc08d8048807b099c24880af03be00f40598253061e07d41514047821e0c940c58277065a017c07e400b81a22d1c02387c9008e002c0688b47010a03943f040478016111422a8631162e034402d854b0a9218bc589818704fe008c0a887d5010a141c02387ce80b7002c22284550c622c5c2c8862f1626061c13f81991612152c11280bb0b1a03e407180e9012d011e5c88c7705222c1c023821f00ba016a005c00b01a22d1c0f8400b801603443ea800b01a2019e20787d080170344042802305f2035c409800b00ce035440440d788061014222819702063454042827f00460be40c381511022002c583833b067206ac08d805d01ae09e40be40d78a92152c283821f00b5034606b80d1010a11140cd81191125035e07880d081ab09dc07740d1810a03445a380d510ea339c43b40d598e203542c8840f0bc6346c45b40d5852622ea068cb47022a021415a8874817b04a41ab40a38322028a059c2670165008e13f8061010a000c084802701d6008c07380d10006039c05e80d701aa2172075c27f00c2021400181090886009c22a862f0c621a1c58b810b18ea305c08d8519026a03ac0f9811081af101406b40e79072101441d40959a362bf40904087830e11543178b130c6203e42c68ca501c6021c26484a70a360f840c48bcb012a0e5204bc4a7162e152427f8b170a96152404385d7090e132404b40bd804e000c07380bc81d703ac432411196b62162085cb5b106d017e2e1805e821309fc5a3806081af035c41c40eb9622215a073cb1110b1035e588885a80c3300403040bd804e21b2030c01b002e01840af80bc80c3110c05e8061034e2d6c40986830c2a13f440740bd817a035c222831919fe079206bc0bd034a230c687840f118102f645c809f834e2042030cc5b0fc1016e07585d68037006c62c805a808f11140c3840505322e441488c750c5e18c40948127162e0b6c2a4854b0ba6141c10f804680b7006c030809f088a054406b80bd023e101414c82911952163407c81f30a3e1324272805b05b5035e08c87f6817b027c1ec8151017a103c08c87f2817b111422a8c7718ea32a42c680f90c6207cc02e84d9162e001c28385488177111465484550c5e18c406b8591044a066204fc44501cd01b6222819b030e10141de8ca90b1a31dc5e584d909aa146c28f80bd033d018600b88a9034a079202dc3ad0ba1006e036801b002e009c41985550642000c4258b111842210200dc017004e210c0a28833088a1b3422a8c77172218bc3188687162e152c2a4848703f603e427f84a7099205b404f40178036005c030805b18b2233a02dc05b0fe2238405d808f10f502ee22188e10266238c08f840518d1018600b8061022e01b6013883e80c3005c00d80271085005e0368061002e006c62c87fc80db018462c80170036097c1088b8f11f5018600d801700c20bf400d801718ae01860138850802f048c02d801b0246005c00d809900da047c228881116b619e45908687161e201200bc01700b70cac62982f1037204440d1808b03410166282810a802f016c3e7844305f2345c10880bb111201b444b8b0f0a461a2c3468b170ad2152428280170346016200bc06d112e0be41878307112a2ca408d8017054e042403040bb84ee32040ad8cbb017614640ec85510b8a) (ReplayFast.packedGroup 6 0x17402a8a57010d0146223805080b3098c02e40578006047a029c26301350146001802c806f005c0314031821e04ec0e3402980e6021c05a801700ba17cc340860b09b602b467e806e80072d1c0208003005202fc0608239006200dc0138067019e01b201bc037002a031c16c85e300a616f407f805080a700dc19a85e30bca16f42a080d300a302140a38092809b00c402b4037806a021c0678072806300c403780df013100a6641804d008e00a40268092805300dc020800300a2030416a804d00520cac04c80ab183e16542bd807d01c2338407d4051811a0136020800301820134053809f00a60272026c041006e000c287826f05aa2a7c02680cd00a100de05f806d017e0124060804100d200dc02980668053030405f8041168e320c02c804900d2029402e80c905ae00a403340598082320c068805900b601d2068c0bf01a2304c03140d180aa037c02340c9804e098402e405b80b60b4c1378b35011d030664180bb0082010c06080bf822e2d1c00b80b501720104021810501760b5c09680b280c7017405f805480830c0420c8137089e31fc0c0817d019201042ae8062819b143c07f80cc819f02b426d85c1028d030e11c80770176061c03583230186010c04a85f304de19e42eb8211166e02e2061c0bb018301ac0e28094817f2cec043401b80ee005c59d8080800b006c01840038006001201bc003006d02f6001883c8177000c40640b980061fea05bc003109902d600188168167000c41140af80061eaa054c00311bd029e001888e814b000c47c409f8006245204ec003121d026e001890c8133000c49840958006209a049c0031269024600188ca811f000c438408d8006245a043c0031251021600188f28107000c43c4081800622c203fc003117d01de00187ea80eb000c433407380062492037c003123d01b6001890280d7000c401406980062152033c0031209017600188fc80b7000c42f4059800620c202bc00310d50156001889880a3000c44d404d80062282024c003110d011e00188a4808b000c3ec404380061f1a01dc003110100d600188e68067000c40e4031800623fa014cbd31999006e001889b167624c2008c003120e006c458400980060094003811f083200443f58803089611344118b5b0cf219fc34386130aa2207428c88270012143c1ad82ef027617d41fd80f5017100260018803104e143c40682d300110096012800311fa249449480ad09b6054c340860b19fa247a012c007023e10640088007023e00a468d85e10bce2c4c2bd8ca504c6003413380248053000c67388c6804b015c226841919a60fc41e183f306ee0c0409c853f18d600a4106842102f100260018803102e1fac0048827101a061c33f868509d609bc2e5807e802b005400fc0030bbd0056001881704ba1fea006c00301861d040ca88ee8013000c00a8802800f001c5a38009189a007c006800f05f2001c023810f064a34dc5cc803c801f0be413d8d1c8013000c0078007168e22c4401800900372c4447c40098006002447e8ce71205003e00381bb001e006c003802500622d1c00188b50122231a018c0030892014453f40258006003c4068091104500761318b2d16b5006e001800f124a000c048890c801f001c1778267025e078c019803a800f000c003800f004e1fec00bc00300d5003e62c801d002e003c17c8c4d0142008c02c801b1a4e1522011c003102e020c411400f8006001c0078802802f000c00e8007002e01ac00187eb1622203200ec16f1a76000c0038017064a043c07e850500d6000c3f5814f102d005e0018803116200bc47e400f98b6240a003c003000e23cc00b805d11bd001e00b8007001e0984030801b8006316c48a400f8006001c0078d3b101a09bc1698523048219e400a40078006003c0da8006802f34ec00740158be6209a007c003001e1fac00188ad18b6231a007c003001e005400b806911e5005e007802f002b000c0078449030e209c3fd86c3077a17cc33c86810d0a1a1c2ff85bf0bd6314460b84e109c6146c108825d066e175c140822f0042033c04984d9033d003e600800311ce001e108881704be24945c6850f1251000e003800f002a000c00b808f052633bc43084d109de15541a34017800e000c00a811c800700542218003033620b2001c0150006001c011802510a5000e00d8017000e003c11b8003023e01b4369804d0b1207bc318851f0a362c5c2a480350a95006e2218007001e115c3188b170be601144314017802e003c0f281ef0b12096c28c84df00e9005e003806f001e027400380230061003e00a8007001e212400d8017003a010c02d401d801e006c00387b9002e01a4421400f802a019c00e801b002e003c2aa844318f60124680840303c21542007c007003601542218017105e003c415406780aa006c00b80070f6a2cec3e2405580360074021811f000e01340b78054803b006c00380670886005c001811f010e0074431404398fa030200dc01b03fe006c0218007002a316c41b40438036001c02187b70fba02043f34035899214340c9401b80ce0054001811f034e006c003803480cf001c001811f002a010c3e280870f75000e0038002802331fc0468137002101961de8064809306143458687013500c60188850806b021c4244031810e218a013c01b11a900560a880268017)) (q (ReplayFast.packedGroup 5 0x34047800f8a1e003c2dd40118022002c02440119802015400082630676178c58b85f3008d003e1318000800b070c005800501920044007802500aa04040434011801e002c01280050192098401d81010109003e00f800500160044130800e8023002c012807f00aa00d469c8b08800b098c005802500aa007c03f800505de096c0b38070800b001400f80110016009400b80150092029406c83011a16027200ac00b002a008c06c81b70a32087200ac047012e029a008c00b000f009403140058386007c0058025000e096c00a80590602315420c807903c6047c002805300422892003c419003e047c0038019001605dc0b98403005600b402580108057002c064802b00aa0194043402b84c200aa016c01f023e001c005825b019630d4008c02d00420042016c023014d0086169805a8033022c0bb8019059a2ac455a802106ca2aba00cc11f02e605dc53a808904b600641f1802d00f20de433682cb15262ae415e823d009e02a2016c00b02ee05cc0ba801f02a229a453c8ab10832047c0178ac1005a2b5a017cb9d16a62b4c544828f007202040948c14805b002c0bb81750a6e29a45588ad3051e0f34033401f84b6309c5a3801e805700ec59d80848047029459d808c800b01ec1068b53000a2b140118ace800b00ac560838b0009008e1bf800480430df4002401b805e065200bc08300360242007c09b004d002e00b800080130a4c02e4001801201140078277064a062c00085050a921a142f5800b01720cb402f400b8046346405a4001804600c4004800f05c609dc022832518c60a940e4800101720054108802101650006004800f05c601141928277054a000402180950146002c1968305005a0b840a181eb08120ef408d807706a605c2018c00f00120114018804c80470024062800f980201140048325007e013408782f9001e1064626818301422e64011803d017100fe0228009012a02d402880bb008601b4083825b002a01dc17b803f027e0fa4016403f8226073c01f820c80a3112c028400980d601bc02280b50012010c06f809480a3014403b406f808a05bc04c404d808a001c0164005800a3004037403380fa1782002c3330066005c0028025009900160198017000900360068017013e13bc06d80a504ce02c204fc0df19ce024a006c09f001a098404d400d813e031c2f08b13001a329204fc017005e009a04dc09b0109027607685488137026c05b833304fe2cec004803a8137037c04240998186011203ec687161e0102022c0b31a2a0112036c017016a02ec02182d700da01dc3c4833480db005c05d80b500860b5c34780568083010408f405b80fe) (q (ReplayFast.packedGroup 3 0x2c003805d0012000400282ed002603242dd85050006047c12b8519083614fa003c00900ae001c043800500ea2da426d8072800f0014000800f011e0b6400e8092800b001c000800500160024006805d014a00cc19d400d801600040128037000e002c0008025002200140048b3b011a01840204007801a002c000802500220054003805d0b2e009a00ac011010e165c0424007801600040128011000a2d0c2c885e30676002c0038000801b33dc004c00b0002003400b8011001202bc04380671826023c002801b01250026008800916760042006c0290002009400a8081001a01a200ac0150122037c05e40158002) (ReplayFast.packedGroup 0 0x3004004800b000a001c0338069000202941f480568003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18009 : (runProg 6 (evenMask 217) (s18009,get4 s18009 0) p18009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s18009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4832 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),Z6588,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2241,Z3665⟩,⟨⟨(R Z164 u20 20),(R Z5110 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1309,Z7323,Z1309,Z1309⟩,(R u49 Z2524 49),Z3877⟩,⟨⟨Z478,(R Z5619 u102 102),Z478,Z478⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7646 u116 116),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2933 113),(R Z4162 u106 106)⟩,⟨⟨(R Z616 u80 80),Z6244,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1826,Z3417,Z4529⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4870 u72 72) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1101 22),Z6770,(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u45 Z2305 45),Z3726⟩,⟨⟨Z247,(R (R Z5160 u102 102) u112 112),Z247,Z247⟩,⟨Z1353,(R (R Z7424 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2577 49),(R Z3983 u72 72)⟩,⟨⟨Z518,(R (R Z5718 u102 102) u106 106),Z518,Z518⟩,(R u93 Z1527 93),(R u63 Z3017 63),(R Z4217 u102 102)⟩,⟨⟨(R Z720 u80 80),(R (R Z6309 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1946 u40 40) u46 46),Z3464,(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4967,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R (R Z6935 u16 16) u80 80),Z1161,Z1161⟩,(R u45 Z2383 45),Z3769⟩,⟨⟨Z306,(R (R Z5268 u100 100) u102 102),Z306,Z306⟩,⟨Z1394,(R (R Z7444 u16 16) u80 80),Z1394,Z1394⟩,(R (R Z2651 u20 20) u56 56),(R Z4028 u72 72)⟩,⟨⟨Z554,Z5980,Z554,Z554⟩,(R Z1655 u80 80),(R u124 (R Z3103 u116 116) 124),(R Z4401 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6416,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2121 109),Z3533,(R (R Z4741 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5003 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1209,(R (R Z7188 u16 16) u80 80),Z1209,Z1209⟩,(R u49 Z2500 49),Z3830⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5533 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1442,(R (R Z7472 u16 16) u80 80),Z1442,Z1442⟩,(R u63 Z2802 63),(R Z4103 u112 112)⟩,⟨⟨Z580,Z6120,Z580,Z580⟩,Z1737,Z3325,Z4472⟩,⟨⟨(R Z960 u20 20),Z6508,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2205,Z3614,(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4842 u72 72) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z6636,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,Z2246,Z3674⟩,⟨⟨(R u84 Z175 84),Z5127,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1317,(R (R Z7402 u16 16) u80 80),Z1317,Z1317⟩,(R u49 Z2529 49),Z3881⟩,⟨⟨Z488,(R Z5654 u102 102),Z488,Z488⟩,(R u93 Z1485 93),(R u62 Z2953 62),Z4167⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6260,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1833,Z3430,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4889 u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1108 22),(R (R Z6784 u16 16) u80 80),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u109 Z2314 109),Z3739⟩,⟨⟨(R u22 Z261 22),Z5224,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1357,(R (R Z7431 u16 16) u80 80),Z1357,Z1357⟩,(R u49 Z2587 49),(R Z4003 u72 72)⟩,⟨⟨Z531,(R (R Z5733 u106 106) u112 112),Z531,Z531⟩,(R u93 Z1581 93),(R u124 Z3029 124),(R Z4227 u106 106)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z6324 u16 16) u80 80),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u104 (R u103 Z2004 103) 104),Z3489,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4972 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u31 31),(R (R (R Z6940 u16 16) u80 80) u116 116),(R Z1172 u31 31),(R Z1172 u31 31)⟩,(R u45 Z2395 45),Z3793⟩,⟨⟨(R u103 Z341 103),(R Z5292 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1409,(R (R Z7451 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2682 49),Z4051⟩,⟨⟨Z558,Z6004,Z558,Z558⟩,Z1659,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R Z4431 u100 100)⟩,⟨⟨Z883,Z6436,Z883,Z883⟩,Z2151,Z3559,(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5014 u100 100) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 Z1236 120),(R (R Z7193 u16 16) u80 80),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u113 Z2509 113),Z3852⟩,⟨⟨(R u1 Z408 1),(R (R Z5544 u100 100) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u120 Z2817 120),Z4134⟩,⟨⟨(R Z587 u16 16),Z6144,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z1762 u100 100) u106 106),Z3333,(R Z4487 u106 106)⟩,⟨⟨(R u84 Z972 84),Z6528,(R u84 Z972 84),(R u84 Z972 84)⟩,Z2212,Z3618,(R Z4778 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4850 u72 72) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 (R u22 Z1044 22) 29),(R Z6660 u116 116),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,Z2255,Z3708⟩,⟨⟨(R u1 Z195 1),(R Z5138 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1327,Z1327⟩,(R u113 Z2553 113),Z3885⟩,⟨⟨Z499,(R (R Z5673 u102 102) u106 106),Z499,Z499⟩,(R u93 Z1490 93),(R Z2970 u60 60),Z4198⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6284,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R Z1840 u40 40),Z3452,(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4916 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1117 22) u30 30),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,(R u109 Z2318 109),Z3759⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5242 u112 112),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1363,(R (R Z7435 u16 16) u80 80),Z1363,Z1363⟩,(R u49 Z2591 49),(R (R Z4010 u72 72) u100 100)⟩,⟨⟨Z542,(R (R (R Z5769 u100 100) u106 106) u112 112),Z542,Z542⟩,(R u93 Z1593 93),(R u124 Z3079 124),Z4370⟩,⟨⟨(R Z773 u80 80),(R (R Z6338 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u104 (R u103 Z2010 103) 104),Z3498,(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4980,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R (R Z7053 u16 16) u80 80),Z1196,Z1196⟩,(R u109 (R u103 Z2423 103) 109),Z3800⟩,⟨⟨(R u103 Z345 103),(R Z5512 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1413,(R (R Z7456 u16 16) u80 80),Z1413,Z1413⟩,Z2734,Z4071⟩,⟨⟨Z565,(R (R Z6042 u16 16) u80 80),Z565,Z565⟩,(R u49 (R u1 Z1679 1) 49),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4442 u106 106)⟩,⟨⟨(R u84 Z924 84),Z6456,(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z2158 u46 46),Z3581,(R (R Z4758 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5037 u106 106) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2513 113),Z3857⟩,⟨⟨(R u65 Z434 65),(R Z5566 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1451,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R u103 Z2832 103),Z4139⟩,⟨⟨Z595,Z6184,Z595,Z595⟩,Z1789,Z3352,(R Z4515 u100 100)⟩,⟨⟨(R u84 Z1016 84),(R Z6548 u116 116),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2229,Z3637,(R Z4815 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1091 u86 86),Z6704,(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u124 Z2278 124),Z3716⟩,⟨⟨(R u65 Z226 65),(R Z5143 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R (R Z7420 u16 16) u80 80),Z1342,Z1342⟩,(R u113 Z2557 113),(R Z3974 u72 72)⟩,⟨⟨(R Z509 u106 106),(R Z5693 u112 112),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u93 Z1496 93),Z2999,Z4212⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z6302 u16 16) u80 80),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,(R u109 (R u103 Z1912 103) 109),Z3458,(R (R Z4594 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4930 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,(R (R Z6917 u16 16) u80 80),Z1149,Z1149⟩,(R u109 Z2325 109),Z3763⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z5259 u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1375,(R (R Z7440 u16 16) u80 80),Z1375,Z1375⟩,(R u113 Z2616 113),(R (R Z4022 u72 72) u106 106)⟩,⟨⟨Z547,(R (R Z5838 u106 106) u112 112),Z547,Z547⟩,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R u124 Z3097 124),(R Z4385 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u103 Z2029 103),Z3506,(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4993 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R (R Z7071 u16 16) u80 80),Z1200,Z1200⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3821⟩,⟨⟨Z356,(R Z5522 u100 100),Z356,Z356⟩,⟨Z1425,(R (R (R Z7468 u16 16) u80 80) u116 116),Z1425,Z1425⟩,(R u62 (R u22 Z2752 22) 62),(R Z4084 u100 100)⟩,⟨⟨Z573,Z6076,Z573,Z573⟩,(R u113 (R u65 Z1705 65) 113),Z3318,(R Z4451 u112 112)⟩,⟨⟨Z936,Z6484,Z936,Z936⟩,Z2189,Z3591,(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5068 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2519 113),Z3873⟩,⟨⟨Z463,(R Z5593 u112 112),Z463,Z463⟩,⟨(R u124 Z1455 124),Z7633,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u120 (R u104 Z2882 104) 120),Z4147⟩,⟨⟨(R Z612 u80 80),Z6208,(R Z612 u80 80),(R Z612 u80 80)⟩,(R Z1815 u100 100),Z3392,(R Z4520 u102 102)⟩,⟨⟨(R u84 Z1021 84),Z6564,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2237,Z3649,(R Z4820 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4833 u72 72) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1032 84),Z6596,(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z2242,Z3668⟩,⟨⟨(R Z165 u20 20),(R Z5120 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1310,(R (R Z7398 u16 16) u80 80),Z1310,Z1310⟩,(R u49 Z2525 49),Z3878⟩,⟨⟨Z480,(R (R Z5620 u102 102) u112 112),Z480,Z480⟩,⟨(R u29 Z1477 29),(R Z7654 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2942,(R Z4163 u106 106)⟩,⟨⟨(R Z617 u80 80),Z6248,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1827,Z3422,Z4532⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1102 22),(R (R Z6781 u16 16) u80 80),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u45 Z2306 45),Z3733⟩,⟨⟨(R u22 Z250 22),(R Z5172 u106 106),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1354,(R (R Z7425 u16 16) u80 80),Z1354,Z1354⟩,(R u49 Z2578 49),(R Z3994 u72 72)⟩,⟨⟨Z519,(R Z5719 u102 102),Z519,Z519⟩,(R u93 Z1529 93),(R u63 Z3018 63),(R Z4219 u102 102)⟩,⟨⟨(R Z721 u80 80),(R (R Z6312 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1948 u40 40) u46 46),Z3465,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4968,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z6936 u16 16) u80 80),Z1167,Z1167⟩,(R u63 (R u45 Z2385 45) 63),Z3771⟩,⟨⟨Z308,(R (R Z5278 u102 102) u106 106),Z308,Z308⟩,⟨Z1406,(R (R Z7446 u16 16) u80 80),Z1406,Z1406⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z555,Z5988,Z555,Z555⟩,(R Z1656 u80 80),(R u124 (R Z3104 u116 116) 124),Z4422⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6424,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2122 109),Z3536,(R (R Z4742 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5005 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1215 22),(R (R Z7189 u16 16) u80 80),(R u22 Z1215 22),(R u22 Z1215 22)⟩,(R u49 Z2502 49),Z3842⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5535 u106 106),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u124 Z1443 124),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u63 Z2805 63),Z4122⟩,⟨⟨Z581,Z6124,Z581,Z581⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),Z3327,(R Z4475 u100 100)⟩,⟨⟨(R u84 Z967 84),(R Z6512 u116 116),(R u84 Z967 84),(R u84 Z967 84)⟩,Z2209,Z3615,(R (R Z4774 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4843 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1040 84) u116 116),Z6640,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,Z2247,Z3675⟩,⟨⟨(R u84 Z181 84),(R Z5129 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1321,(R (R Z7404 u16 16) u80 80),Z1321,Z1321⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨Z491,(R Z5656 u106 106),Z491,Z491⟩,(R u93 Z1486 93),(R u62 Z2963 62),(R Z4169 u112 112)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6268,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1834,Z3433,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4911 u100 100),Z35,Z35⟩,⟨(R u22 Z1111 22),(R (R Z6786 u16 16) u80 80),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u109 Z2315 109),Z3741⟩,⟨⟨Z262,(R Z5226 u102 102),Z262,Z262⟩,⟨Z1359,(R (R Z7432 u16 16) u80 80),Z1359,Z1359⟩,(R u49 Z2588 49),(R Z4006 u72 72)⟩,⟨⟨Z536,(R Z5738 u112 112),Z536,Z536⟩,(R u93 Z1582 93),(R u124 Z3034 124),Z4230⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u104 (R u103 Z2007 103) 104),Z3493,(R (R Z4653 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4973,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1181,(R (R Z6943 u16 16) u80 80),Z1181,Z1181⟩,(R u63 (R u45 Z2398 45) 63),Z3794⟩,⟨⟨(R u103 Z342 103),(R (R Z5293 u106 106) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1410,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1410,Z1410⟩,(R u49 Z2693 49),Z4055⟩,⟨⟨Z560,(R Z6008 u116 116),Z560,Z560⟩,(R u49 (R u1 Z1669 1) 49),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z4432 u100 100)⟩,⟨⟨(R u22 Z900 22),Z6440,(R u22 Z900 22),(R u22 Z900 22)⟩,Z2152,Z3566,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5016 u100 100) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u113 Z2510 113),Z3853⟩,⟨⟨(R u1 Z420 1),(R (R Z5552 u102 102) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1447 84),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u120 (R u103 Z2819 103) 120),Z4135⟩,⟨⟨(R Z588 u16 16),(R Z6148 u116 116),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1763 u102 102) u106 106),Z3337,(R Z4488 u106 106)⟩,⟨⟨Z979,Z6533,Z979,Z979⟩,Z2223,Z3619,(R (R Z4779 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4852 u72 72) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z6664 u116 116),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2257,Z3710⟩,⟨⟨(R u1 Z201 1),(R Z5139 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1329 u30 30),(R (R Z7412 u16 16) u80 80),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u113 Z2554 113),Z3886⟩,⟨⟨Z502,(R Z5674 u102 102),Z502,Z502⟩,(R u93 Z1492 93),(R u124 Z2976 124),Z4202⟩,⟨⟨Z671,Z6288,Z671,Z671⟩,(R u45 Z1879 45),Z3454,(R Z4567 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4923,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 Z1119 22) u30 30),Z6809,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,(R u109 Z2320 109),Z3760⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5249 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1368,(R (R Z7437 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2612 113),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z543,(R (R Z5796 u102 102) u106 106),Z543,Z543⟩,Z1606,(R u124 Z3081 124),Z4378⟩,⟨⟨(R Z774 u80 80),(R (R Z6340 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u104 (R u103 Z2012 103) 104),Z3500,(R Z4675 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4982 u102 102),Z88,Z88⟩,⟨Z1197,(R (R Z7068 u16 16) u80 80),Z1197,Z1197⟩,(R (R (R Z2456 u40 40) u46 46) u64 64),Z3808⟩,⟨⟨(R u103 Z346 103),(R Z5514 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1414,(R (R Z7458 u16 16) u80 80),Z1414,Z1414⟩,(R u62 Z2742 62),Z4073⟩,⟨⟨Z567,(R (R Z6044 u16 16) u80 80),Z567,Z567⟩,(R u113 (R u65 Z1695 65) 113),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4443 u106 106)⟩,⟨⟨(R u84 Z925 84),Z6460,(R u84 Z925 84),(R u84 Z925 84)⟩,(R Z2159 u46 46),Z3582,(R (R Z4759 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5042 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1267 29),Z7227,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u113 Z2514 113),Z3861⟩,⟨⟨Z455,(R (R Z5567 u106 106) u112 112),Z455,Z455⟩,⟨(R u124 Z1452 124),(R (R Z7484 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u120 (R u104 Z2874 104) 120),Z4143⟩,⟨⟨Z600,Z6188,Z600,Z600⟩,(R Z1791 u39 39),Z3357,(R Z4516 u100 100)⟩,⟨⟨(R u84 Z1017 84),Z6552,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2230,Z3639,(R (R Z4816 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1096 22),(R (R Z6716 u16 16) u80 80),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3718⟩,⟨⟨(R u65 Z227 65),(R (R Z5152 u100 100) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R Z7421 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2558 113),(R Z3975 u72 72)⟩,⟨⟨Z512,(R (R Z5708 u100 100) u102 102),Z512,Z512⟩,(R u93 Z1497 93),(R u63 Z3011 63),(R Z4214 u100 100)⟩,⟨⟨Z714,(R (R Z6304 u16 16) u80 80),Z714,Z714⟩,Z1934,Z3460,(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4931,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R (R Z6932 u16 16) u80 80),Z1154,Z1154⟩,(R u109 Z2328 109),Z3764⟩,⟨⟨Z300,(R Z5261 u106 106),Z300,Z300⟩,⟨Z1376,(R (R Z7441 u16 16) u80 80),Z1376,Z1376⟩,(R u113 Z2617 113),(R (R Z4023 u72 72) u106 106)⟩,⟨⟨Z548,Z5960,Z548,Z548⟩,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u124 (R Z3099 u116 116) 124),(R Z4394 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6404,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2083,Z3527,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4995 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,(R (R Z7075 u16 16) u80 80),Z1201,Z1201⟩,(R u49 Z2490 49),Z3822⟩,⟨⟨Z359,(R Z5523 u102 102),Z359,Z359⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7469 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u62 (R u22 Z2754 22) 62),(R Z4087 u102 102)⟩,⟨⟨Z574,(R Z6080 u116 116),Z574,Z574⟩,Z1723,Z3319,(R Z4452 u112 112)⟩,⟨⟨(R Z957 u20 20),Z6488,(R Z957 u20 20),(R Z957 u20 20)⟩,Z2197,Z3595,(R Z4770 u72 72)⟩⟩,⟨⟨⟨Z141,Z5104,Z141,Z141⟩,⟨(R u93 Z1287 93),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2521 113),Z3874⟩,⟨⟨Z471,(R Z5599 u102 102),Z471,Z471⟩,⟨(R u84 Z1456 84),Z7636,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u120 (R u104 Z2886 104) 120),(R Z4150 u100 100)⟩,⟨⟨(R Z613 u80 80),Z6228,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1820,Z3395,(R Z4526 u106 106)⟩,⟨⟨(R u84 Z1023 84),(R Z6568 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2238,Z3651,(R (R Z4821 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4838 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1036 84),(R Z6600 u64 64),(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z2243,Z3671⟩,⟨⟨(R Z166 u20 20),Z5121,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1311,(R (R Z7399 u16 16) u80 80),Z1311,Z1311⟩,(R u49 Z2526 49),Z3879⟩,⟨⟨Z483,(R (R Z5633 u106 106) u112 112),Z483,Z483⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R Z7740 u64 64),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,Z2946,(R Z4164 u106 106)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6252,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1828,Z3424,(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4883 u72 72) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1105 22),(R (R Z6782 u16 16) u80 80),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3735⟩,⟨⟨(R u22 Z259 22),(R (R Z5173 u106 106) u112 112),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1355,(R (R Z7427 u16 16) u80 80),Z1355,Z1355⟩,(R u49 Z2579 49),(R Z3998 u72 72)⟩,⟨⟨Z522,(R (R Z5720 u102 102) u112 112),Z522,Z522⟩,(R u93 Z1532 93),(R Z3023 u60 60),(R Z4220 u102 102)⟩,⟨⟨Z722,(R (R Z6316 u16 16) u80 80),Z722,Z722⟩,(R Z1949 u46 46),Z3467,(R Z4650 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4969 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u31 31),(R (R Z6937 u16 16) u80 80),(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R u45 Z2386 45),Z3773⟩,⟨⟨(R Z323 u39 39),(R Z5279 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1407,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1407,Z1407⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z556,Z5992,Z556,Z556⟩,(R Z1657 u80 80),(R u109 (R u93 Z3150 93) 109),Z4424⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6428 u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2146,Z3540,(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1232 84),(R (R Z7190 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u49 Z2505 49),Z3847⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5536,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1444 84),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R Z2810 u39 39) u56 56),Z4123⟩,⟨⟨Z585,Z6128,Z585,Z585⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3328,(R Z4476 u100 100)⟩,⟨⟨(R u84 Z968 84),Z6520,(R u84 Z968 84),(R u84 Z968 84)⟩,Z2210,Z3616,(R (R Z4775 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4844 u72 72) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z6648,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,Z2249,Z3677⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z5131 u106 106),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1322,(R (R Z7408 u16 16) u80 80),Z1322,Z1322⟩,(R u49 Z2531 49),Z3883⟩,⟨⟨Z496,(R Z5658 u112 112),Z496,Z496⟩,(R u93 Z1488 93),(R u62 Z2964 62),(R Z4170 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6272 u116 116),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1838,Z3434,(R (R Z4562 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4912 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 Z2316 109),Z3756⟩,⟨⟨(R u22 Z263 22),(R Z5230 u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1360,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1360,Z1360⟩,(R u49 Z2589 49),(R Z4007 u72 72)⟩,⟨⟨Z539,(R (R (R Z5754 u100 100) u102 102) u106 106),Z539,Z539⟩,(R u93 Z1590 93),(R u124 Z3035 124),Z4232⟩,⟨⟨(R Z771 u80 80),(R (R Z6330 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u104 (R u103 Z2008 103) 104),Z3495,(R (R Z4654 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4974 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,(R (R Z6944 u16 16) u80 80),Z1186,Z1186⟩,(R u109 (R u103 Z2419 103) 109),Z3797⟩,⟨⟨Z343,(R Z5298 u112 112),Z343,Z343⟩,⟨Z1411,(R (R Z7454 u16 16) u80 80),Z1411,Z1411⟩,(R Z2705 u61 61),Z4065⟩,⟨⟨Z562,Z6012,Z562,Z562⟩,(R u49 (R u1 Z1675 1) 49),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z4434 u102 102)⟩,⟨⟨(R Z907 u20 20),Z6444,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2156,Z3569,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5023 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R (R Z7199 u16 16) u80 80),Z1254,Z1254⟩,(R u113 Z2511 113),Z3854⟩,⟨⟨(R u1 Z421 1),(R Z5553 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7480 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u120 Z2820 120),Z4136⟩,⟨⟨(R Z591 u16 16),Z6156,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1765,Z3339,(R Z4494 u112 112)⟩,⟨⟨Z980,Z6536,Z980,Z980⟩,Z2224,Z3620,(R Z4813 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4853 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z6668 u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2260,Z3713⟩,⟨⟨(R u1 Z207 1),(R Z5141 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1330 u30 30),(R (R Z7413 u16 16) u80 80),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u113 Z2555 113),(R Z3894 u72 72)⟩,⟨⟨Z506,(R (R Z5675 u102 102) u112 112),Z506,Z506⟩,(R u93 Z1493 93),(R u124 Z2987 124),Z4208⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z6300 u16 16) u80 80),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R Z1894 u39 39),Z3455,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4926,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z6886 u16 16) u80 80),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,(R u109 Z2322 109),Z3761⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z5253 u112 112),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1369,(R (R (R Z7438 u16 16) u80 80) u116 116),Z1369,Z1369⟩,(R u113 Z2613 113),(R (R Z4013 u72 72) u102 102)⟩,⟨⟨Z544,(R (R (R Z5797 u102 102) u106 106) u112 112),Z544,Z544⟩,(R (R (R Z1627 u16 16) u30 30) u31 31),(R u124 Z3084 124),Z4380⟩,⟨⟨Z776,(R (R Z6344 u16 16) u80 80),Z776,Z776⟩,(R u104 (R u103 Z2013 103) 104),Z3503,(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4986 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,(R (R Z7069 u16 16) u80 80),Z1198,Z1198⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3818⟩,⟨⟨(R Z347 u72 72),(R Z5516 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1416,(R (R Z7459 u16 16) u80 80),Z1416,Z1416⟩,(R u62 (R u22 Z2743 22) 62),Z4075⟩,⟨⟨Z568,Z6052,Z568,Z568⟩,(R u113 (R u65 Z1701 65) 113),(R u124 (R u120 Z3308 120) 124),Z4448⟩,⟨⟨Z929,Z6468,Z929,Z929⟩,(R Z2161 u46 46),Z3585,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,(R (R Z7296 u16 16) u80 80),Z1278,Z1278⟩,(R u113 Z2517 113),Z3866⟩,⟨⟨Z459,(R Z5572 u112 112),Z459,Z459⟩,⟨(R u84 Z1453 84),(R (R Z7486 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u120 (R u104 Z2880 104) 120),Z4144⟩,⟨⟨Z606,Z6192,Z606,Z606⟩,(R u103 Z1808 103),Z3359,(R Z4517 u102 102)⟩,⟨⟨(R u84 Z1018 84),Z6556,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2235,Z3641,(R (R Z4817 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4863 u72 72) u100 100) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1098 22),(R (R Z6733 u16 16) u80 80),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u45 Z2302 45),Z3719⟩,⟨⟨(R u65 Z232 65),(R (R Z5158 u102 102) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1350,Z1350⟩,Z2575,(R Z3979 u72 72)⟩,⟨⟨Z513,(R (R Z5710 u100 100) u106 106),Z513,Z513⟩,(R u93 Z1498 93),(R u63 Z3012 63),(R Z4215 u100 100)⟩,⟨⟨(R Z718 u80 80),(R (R Z6305 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1943,Z3462,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4932 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R (R Z6933 u16 16) u80 80),Z1155,Z1155⟩,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z3765⟩,⟨⟨Z302,Z5262,Z302,Z302⟩,⟨Z1380,(R (R Z7442 u16 16) u80 80),Z1380,Z1380⟩,(R Z2626 u116 116),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z550,Z5968,Z550,Z550⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u124 (R Z3100 u116 116) 124),(R Z4396 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6408,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z2084 45),Z3528,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4996,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1203 22),(R (R Z7079 u16 16) u80 80),(R u22 Z1203 22),(R u22 Z1203 22)⟩,(R u49 Z2493 49),Z3823⟩,⟨⟨Z365,Z5526,Z365,Z365⟩,⟨Z1440,(R (R Z7470 u16 16) u80 80),Z1440,Z1440⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z4094 u106 106)⟩,⟨⟨Z575,Z6108,Z575,Z575⟩,Z1735,Z3320,Z4469⟩,⟨⟨(R Z958 u20 20),Z6496,(R Z958 u20 20),(R Z958 u20 20)⟩,Z2198,Z3596,(R Z4771 u72 72)⟩⟩,⟨⟨⟨Z159,(R Z5106 u102 102),Z159,Z159⟩,⟨(R u93 Z1292 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2522,Z3875⟩,⟨⟨Z472,(R Z5603 u112 112),Z472,Z472⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7637 u116 116),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u120 (R Z2888 u116 116) 120),(R Z4151 u100 100)⟩,⟨⟨(R Z614 u80 80),(R (R Z6233 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1821,Z3399,(R Z4527 u106 106)⟩,⟨⟨(R u84 Z1026 84),Z6576,(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z2239,Z3656,(R Z4827 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4840 u72 72) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z6632 u116 116),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,Z2244,Z3672⟩,⟨⟨(R Z167 u20 20),(R Z5122 u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1316,(R (R Z7400 u16 16) u80 80),Z1316,Z1316⟩,(R u49 Z2527 49),Z3880⟩,⟨⟨Z486,(R Z5638 u112 112),Z486,Z486⟩,(R u93 Z1484 93),(R u62 Z2952 62),Z4166⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6256,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1832,Z3427,(R Z4535 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1107 22),(R (R Z6783 u16 16) u80 80),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u109 Z2313 109),Z3737⟩,⟨⟨Z260,(R Z5178 u112 112),Z260,Z260⟩,⟨Z1356,(R (R (R Z7428 u16 16) u80 80) u116 116),Z1356,Z1356⟩,(R u49 Z2586 49),(R Z3999 u72 72)⟩,⟨⟨Z525,(R Z5732 u106 106),Z525,Z525⟩,(R u93 Z1580 93),(R u124 Z3028 124),(R Z4226 u106 106)⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R Z6321 u16 16) u80 80),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R (R Z1950 u40 40) u46 46),Z3488,(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4970 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1170 u31 31),(R (R Z6939 u16 16) u80 80),(R Z1170 u31 31),(R Z1170 u31 31)⟩,(R u63 (R u45 Z2394 45) 63),Z3774⟩,⟨⟨Z340,(R (R Z5280 u102 102) u112 112),Z340,Z340⟩,⟨Z1408,(R (R Z7450 u16 16) u80 80),Z1408,Z1408⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z557,Z5996,Z557,Z557⟩,(R Z1658 u80 80),(R u109 (R u93 Z3151 93) 109),Z4426⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2150,Z3555,(R (R Z4746 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5007 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R u113 Z2506 113),Z3850⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z5537 u112 112),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1445,(R (R (R Z7476 u16 16) u80 80) u116 116),Z1445,Z1445⟩,(R u120 (R u103 Z2816 103) 120),Z4124⟩,⟨⟨(R Z586 u16 16),Z6132,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1761 u100 100) u102 102),Z3331,(R Z4486 u106 106)⟩,⟨⟨(R u84 Z969 84),Z6524,(R u84 Z969 84),(R u84 Z969 84)⟩,Z2211,Z3617,(R (R Z4777 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4849 u72 72) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z6656 u116 116),Z1042,Z1042⟩,Z2253,Z3707⟩,⟨⟨Z194,(R Z5133 u112 112),Z194,Z194⟩,⟨Z1323,(R (R Z7409 u16 16) u80 80),Z1323,Z1323⟩,(R u49 Z2532 49),Z3884⟩,⟨⟨Z497,(R (R Z5667 u100 100) u112 112),Z497,Z497⟩,(R u93 Z1489 93),(R u62 Z2965 62),(R Z4171 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6280,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1839 u40 40),Z3451,(R (R Z4563 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4914 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 Z1116 22) u30 30),(R (R Z6791 u16 16) u80 80),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,(R u109 Z2317 109),Z3758⟩,⟨⟨(R u22 Z267 22),(R Z5238 u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1362,(R (R Z7434 u16 16) u80 80),Z1362,Z1362⟩,(R u49 Z2590 49),(R Z4008 u72 72)⟩,⟨⟨Z541,(R (R Z5755 u100 100) u102 102),Z541,Z541⟩,(R u93 Z1591 93),(R Z3051 u127 127),(R Z4235 u112 112)⟩,⟨⟨(R Z772 u80 80),(R (R Z6336 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u104 (R u103 Z2009 103) 104),Z3496,(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4979,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1195,Z1195⟩,(R u109 Z2421 109),Z3799⟩,⟨⟨(R u103 Z344 103),Z5510,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1412,(R (R (R Z7455 u16 16) u80 80) u116 116),Z1412,Z1412⟩,Z2731,Z4070⟩,⟨⟨Z564,Z6024,Z564,Z564⟩,(R u49 (R u1 Z1678 1) 49),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4441 u106 106)⟩,⟨⟨(R u84 Z923 84),Z6452,(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z2157 u46 46),Z3572,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5024 u102 102) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2512 113),Z3855⟩,⟨⟨Z429,(R (R Z5554 u102 102) u112 112),Z429,Z429⟩,⟨(R u124 Z1449 124),(R (R Z7481 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u120 (R u103 Z2823 103) 120),Z4138⟩,⟨⟨Z593,Z6164,Z593,Z593⟩,(R Z1788 u39 39),Z3351,(R Z4495 u112 112)⟩,⟨⟨Z988,Z6544,Z988,Z988⟩,Z2225,Z3633,(R Z4814 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4854 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z6696,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R Z2268 u60 60),Z3715⟩,⟨⟨(R u65 Z221 65),Z5142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R (R Z7414 u16 16) u80 80),Z1341,Z1341⟩,(R u113 Z2556 113),Z3950⟩,⟨⟨(R Z507 u106 106),(R (R Z5688 u106 106) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u93 Z1495 93),(R (R Z2997 u106 106) u126 126),Z4210⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z6301 u16 16) u80 80),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u109 (R u103 Z1911 103) 109),Z3456,(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4928 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R (R Z6902 u16 16) u80 80),Z1148,Z1148⟩,(R u109 Z2323 109),Z3762⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z5258 u100 100),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1370,(R (R Z7439 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2615 113),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z545,(R (R Z5802 u102 102) u112 112),Z545,Z545⟩,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u124 Z3090 124),(R Z4382 u100 100)⟩,⟨⟨Z830,(R (R (R Z6345 u16 16) u64 64) u80 80),Z830,Z830⟩,(R u103 Z2022 103),Z3505,(R Z4734 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4991,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,(R (R Z7070 u16 16) u80 80),Z1199,Z1199⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3820⟩,⟨⟨Z354,Z5521,Z354,Z354⟩,⟨Z1419,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u62 Z2751 62),Z4078⟩,⟨⟨Z569,Z6060,Z569,Z569⟩,(R u113 (R u65 Z1704 65) 113),Z3317,(R Z4450 u112 112)⟩,⟨⟨(R Z934 u86 86),(R Z6472 u116 116),(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2162 u46 46),Z3589,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5064 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R Z7297 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z460,(R Z5589 u102 102),Z460,Z460⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u120 Z2881 120),Z4146⟩,⟨⟨Z611,Z6200,Z611,Z611⟩,(R u103 Z1809 103),Z3385,(R Z4519 u102 102)⟩,⟨⟨(R u84 Z1020 84),Z6560,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2236,Z3642,(R (R Z4819 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1099 22),Z6766,(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u45 Z2303 45),Z3722⟩,⟨⟨Z244,(R Z5159 u102 102),Z244,Z244⟩,⟨Z1352,(R (R Z7423 u16 16) u80 80),Z1352,Z1352⟩,(R u49 Z2576 49),(R Z3980 u72 72)⟩,⟨⟨Z515,(R (R Z5712 u100 100) u112 112),Z515,Z515⟩,(R u93 Z1499 93),(R u63 Z3016 63),(R Z4216 u100 100)⟩,⟨⟨(R Z719 u80 80),(R (R Z6308 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1945 u40 40) u46 46),Z3463,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4966,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R (R Z6934 u16 16) u80 80),Z1158,Z1158⟩,Z2382,Z3767⟩,⟨⟨Z305,(R Z5263 u112 112),Z305,Z305⟩,⟨(R Z1382 u31 31),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4025 u72 72)⟩,⟨⟨Z551,(R (R Z5972 u16 16) u80 80),Z551,Z551⟩,(R Z1653 u80 80),(R u124 (R Z3102 u116 116) 124),Z4398⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6412,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z2090 45),Z3531,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4997 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1204 22),(R (R Z7080 u16 16) u80 80),(R u22 Z1204 22),(R u22 Z1204 22)⟩,(R u49 Z2497 49),Z3825⟩,⟨⟨(R Z374 u16 16),(R Z5527 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z7471 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2787,(R Z4095 u106 106)⟩,⟨⟨Z579,(R (R Z6112 u16 16) u80 80),Z579,Z579⟩,Z1736,Z3321,Z4470⟩,⟨⟨(R Z959 u20 20),Z6500,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2199,Z3613,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5108 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1307,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R u49 Z2523 49),Z3876⟩,⟨⟨Z475,(R (R Z5612 u100 100) u112 112),Z475,Z475⟩,⟨(R u124 Z1458 124),Z7643,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2895 49),(R Z4152 u100 100)⟩,⟨⟨Z615,(R (R Z6236 u16 16) u80 80),Z615,Z615⟩,Z1822,Z3403,(R Z4528 u106 106)⟩,⟨⟨(R u84 Z1027 84),(R Z6580 u116 116),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2240,Z3663,(R (R Z4829 u72 72) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18009 ok18009)
