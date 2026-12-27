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
private def s26022 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008895937332641822) (lf 90117) (lf 90117)) (node (lf 91276186993368266130636814) (lf 698134917183275016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704470204565) (lf 6051171642093026263048) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 8560181064089500958776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 117653516173347) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 1130494775464869902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 9002803818478277361676) (lf 16980386013) (lf 16980386013)) (lf 2072827)) (node (node (lf 7896026205551422750854) (lf 15033172020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516143) (lf 792723704772952100) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9076590799171296296980) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 3288653861) (lf 8855355984270085161004) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 138001058037816) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 792723700276658212) (lf 1957999) (lf 1957999)) (lf 3195235))) (node (node (node (lf 1335443) (lf 1116999921515298860) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715618958) (lf 1130511267736879112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 8560027915313891016712) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980628) (lf 8707908152260916215888) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9961448981879698046982) (lf 1080987068958376032) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120639541) (lf 1107970730014720014) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 7305586271203111387150) (lf 1843297) (lf 1843297)) (lf 1024113)) (node (node (lf 1269899) (lf 117660629778496) (lf 1269899) (lf 1269899)) (node (lf 869299194305118384) (lf 1130537657895387172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 6789140491931134230550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 3825606665) (lf 1135002771931119662) (lf 3825606665) (lf 3825606665)) (node (lf 130306960629957) (lf 1062957274601717828) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 882795692824231972) (lf 62129856946257) (lf 62129856946257)) (lf 3309941))) (node (node (node (lf 11074117765) (lf 112163272884276) (lf 11074117765) (lf 11074117765)) (node (lf 131954281685166) (lf 1130538755527983112) (lf 131954281685166) (lf 131954281685166)) (node (lf 12691900407449987498068) (lf 8707691939896383438856) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 135805189939383)) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 137998642118676) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 792711605648752654) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 15101075615) (lf 16643981390) (lf 15101075615) (lf 15101075615)) (node (lf 14295801989) (lf 1062940781927301158) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 792716003695263766) (lf 15772246187) (lf 15772246187)) (lf 3227975)) (node (node (lf 59926672416805) (lf 8855401025763917086774) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 138002668650576) (lf 53331750412365) (lf 53331750412365)) (node (lf 7583965233) (lf 9076734923155465437220) (lf 7583965233) (lf 7583965233)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 963875884313002048) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 891797947766325260) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 6124994649384040972300) (lf 1728667) (lf 1728667)) (lf 8121131065)) (node (node (lf 2080563219) (lf 100067235512366) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 891797948437413910) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 6493992585651732906004) (lf 7852564549) (lf 7852564549)) (lf 3277079)) (node (node (lf 3557138469) (lf 138555109113976) (lf 3557138469) (lf 3557138469)) (node (lf 15637995657) (lf 1044931880975925296) (lf 15637995657) (lf 15637995657)) (node (lf 139104127639725) (lf 9076870023447705403414) (lf 139104127639725) (lf 139104127639725)) (lf 3408215)) (node (node (lf 130304007577741) (lf 9150593979034708475980) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1062977065811017832) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 8560181054193896308774) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 878297596391964716) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 698139315229851656) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098995421161226388) (lf 6493920521460625080328) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434528969722038816768052) (lf 8707908139066776682552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5167751181) (lf 963886881576763476) (lf 5167751181) (lf 5167751181)) (node (lf 9076653869361651826838) (lf 882790748645785614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 891789697939456012) (lf 1826911) (lf 1826911)) (lf 8389566573)) (node (node (lf 3825393673) (lf 105565330604086) (lf 3825393673) (lf 3825393673)) (node (lf 12953575583) (lf 882795697320525860) (lf 12953575583) (lf 12953575583)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 3825606695) (lf 1080958476085739564) (lf 3825606695) (lf 3825606695)) (node (lf 44535388872717) (lf 1130533261190987832) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 9002803831672416895012) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309929))) (node (node (node (lf 872488965) (lf 864786796906020910) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 1130517864806744072) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108003719927611542) (lf 6789149491433807593480) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 1071984262045827160) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593105864873598982) (lf 1117024662070427760) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 136902151184567) (lf 738675560972320788) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305041) (lf 6493992582353198022670) (lf 15101305041) (lf 15101305041)) (lf 991329)) (node (node (lf 156136825651212) (lf 138551351017536) (lf 156136825651212) (lf 156136825651212)) (node (lf 1630403) (lf 1130500274633703462) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 738672808166719510) (lf 16175145191) (lf 16175145191)) (lf 3522875)) (node (node (lf 3154485291) (lf 105558351282228) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1130538759554515012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 9076680879959936892964) (lf 62129856913457) (lf 62129856913457)) (lf 3309943))) (node (node (node (lf 13221798021) (lf 131954482479156) (lf 13221798021) (lf 13221798021)) (node (lf 16308953267) (lf 1130484879725854732) (lf 16308953267) (lf 16308953267)) (node (lf 1558297154291384394) (lf 6051171644292049518604) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 9150697582724241866934)) (node (node (lf 5704425491) (lf 11543150636) (lf 5704425491) (lf 5704425491)) (node (lf 1564827) (lf 1130533258775068692) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1071934784022446094) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 15033958558) (lf 131955623329876) (lf 15033958558) (lf 15033958558)) (node (lf 12027664488512300269574) (lf 1130537658029604902) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792478765) (lf 828744800714293270) (lf 68726792478765) (lf 68726792478765)) (lf 3457357)) (node (node (lf 90673421238059478307651620) (lf 7896161332227578953792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078771788) (lf 1130534362313244752) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192107185) (lf 1107975676206186532) (lf 132507192107185) (lf 132507192107185)) (lf 11544059948))) (node (node (node (lf 13355786375) (lf 112161125417036) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 85221547114508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 6493992581253686394892) (lf 1810525) (lf 1810525)) (lf 8120901689)) (node (node (lf 5838921751) (lf 116559910174766) (lf 5838921751) (lf 5838921751)) (node (lf 8389107757) (lf 1044920335768289302) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 7674584206371291693076) (lf 15638241477) (lf 15638241477)) (lf 3375389)) (node (node (lf 125355869642914) (lf 864777995108745246) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638077577) (lf 1071953478740197424) (lf 15638077577) (lf 15638077577)) (node (lf 132507057823917) (lf 7305658340891777351716) (lf 132507057823917) (lf 132507057823917)) (lf 3178841)) (node (node (lf 8707655931444491223180) (lf 1135023662652096590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1130537662458789992) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 8560118009296671146032) (lf 7852679251) (lf 7852679251)) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 918841537910636588) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 1130493675550572552) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254343) (lf 6493929528659879837704) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 9076734941847163109446) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 94567463469188) (lf 1080980471888609364) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825655861) (lf 137998239465486) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 9076861010750892507148) (lf 778327) (lf 778327)) (lf 1139548161054703804)) (node (node (lf 5972860937) (lf 117659958689846) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 1130517866685792292) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 9002947938064399990804) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 7046897703) (lf 954858784151732270) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114947140) (lf 1107986673805738040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 7674674287159932289060) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 954870335063883822) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 1130531058946473992) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 9002758780282980319240) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 9076861061328427384936) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871016292486) (lf 94568603549726) (lf 86871016292486) (lf 86871016292486)) (node (lf 16644571321) (lf 828747553519894548) (lf 16644571321) (lf 16644571321)) (node (lf 942181) (lf 7674584203072756809742) (lf 942181) (lf 942181)) (lf 794689)) (node (node (lf 1288081174635470870) (lf 123158993305676) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11953940565911115702338) (lf 1130511269750145062) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16712016101) (lf 9002749780780306956310) (lf 16712016101) (lf 16712016101)) (lf 3547567)) (node (node (lf 11745452171) (lf 954875276826345524) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 1044943975603830854) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194665) (lf 8707755005684329529380) (lf 7584194665) (lf 7584194665)) (lf 3391869))) (node (node (node (lf 1543577607) (lf 918834390481076278) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864357) (lf 747682759690207244) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (lf 8121147509)) (node (node (lf 5704687637) (lf 11543363628) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 747682760361295894) (lf 1400987) (lf 1400987)) (node (lf 1990819) (lf 6124994653782087483412) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 319523) (lf 131955757547606) (lf 319523) (lf 319523)) (node (lf 14430036103) (lf 882802294390292528) (lf 14430036103) (lf 14430036103)) (node (lf 68726792233005) (lf 936831191771381782) (lf 68726792233005) (lf 68726792233005)) (lf 3211601)) (node (node (lf 90673421238059478307602444) (lf 9298122889031309770816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513271053890756684) (lf 138004279394392) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057856721) (lf 7674638259462424887334) (lf 132507057856721) (lf 132507057856721)) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 963882483530252364) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 1062934733606715404) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 7674584201973245181964) (lf 6241820749) (lf 6241820749)) (lf 136905775456441)) (node (node (lf 118208171532435) (lf 136351119769646) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1071941933532561430) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901)) (lf 3490077)) (node (node (lf 1368103) (lf 7822203208151649861676) (lf 1368103) (lf 1368103)) (node (lf 127556637982856) (lf 1107982275759226928) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104127590605) (lf 8707610890496253411364) (lf 139104127590605) (lf 139104127590605)) (lf 3391835)) (node (node (lf 1433647) (lf 8855401042256591503444) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1099008061853302892) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 8560226095687728234544) (lf 16577880275) (lf 16577880275)) (lf 774708756708950046)))) (node (node (node (node (lf 1597575) (lf 963877534184423468) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1130500272620437512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 6125057697579801018376) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 9076843028238220197958) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 918828891447050372) (lf 1135023667417153620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 466999) (lf 1130533258372415502) (lf 466999) (lf 466999)) (node (lf 778271) (lf 666610816082149390) (lf 778271) (lf 778271)) (lf 7986864223)) (node (node (lf 1261056277933637652) (lf 138550679928886) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575601) (lf 1062939682415673380) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015)) (lf 3391797)) (node (node (lf 7046832165) (lf 8855355985369596788782) (lf 7046832165) (lf 7046832165)) (node (lf 130305886871749) (lf 1130517868833275972) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 8781478931584518651940) (lf 131407344877742) (lf 131407344877742)) (lf 3457393))) (node (node (node (lf 10000343173) (lf 1135014320159031342) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607919) (lf 1130534357481406472) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 9002803816279254106120) (lf 66526963769429) (lf 66526963769429)) (lf 136905775440087)) (node (node (lf 783713206178758790) (lf 112160789856286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1414164371881738282) (lf 891797948303196180) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925349) (lf 8781388847497343172622) (lf 1925349) (lf 1925349)) (lf 8121098337)) (node (node (lf 12819095703) (lf 14227767374) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943859833552900) (lf 91269867700262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 9076545764274534137878) (lf 7449976939) (lf 7449976939)) (lf 3260741)) (node (node (lf 1417261) (lf 1135023662652096564) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 1071965573368102982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 8560226089090658467876) (lf 62129722499121) (lf 62129722499121)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 1008906383028650038) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 828747552983023628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056415) (lf 666609716570521612) (lf 2056415) (lf 2056415)) (lf 8121147481)) (node (node (lf 116558232961156) (lf 131952938975276) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 828747553654112278) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 7674521155976508391444) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (node (lf 15637995717) (lf 936845489918836784) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091627) (lf 1062931982679998486) (lf 139104396091627) (lf 139104396091627)) (lf 3391829)) (node (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 138004682096728) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919587536) (lf 7674674288259443916838) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 13691805772))) (node (node (node (lf 1122313) (lf 1117004868713644108) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 1130485979371716622) (lf 135802102669479) (lf 135802102669479)) (node (lf 761933) (lf 9002749775282748817420) (lf 761933) (lf 761933)) (lf 136905708437688)) (node (node (lf 963857191810515078) (lf 13690830900) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 1107970730551590934) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 8560036929110215540756) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 1035927981531652258) (lf 1135001672419278892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772262603) (lf 891813891691561016) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 6789194542823244169252) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375457)) (node (node (lf 61026184060943) (lf 9298239993616737894484) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 1130537662861443182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1107982273275953200) (lf 2007157) (lf 2007157)) (lf 819744752982736926))))) (node (node (node (node (node (lf 286725) (lf 1116982328389730334) (lf 286725) (lf 286725)) (node (lf 91277957943850287122169894) (lf 1130480481410842632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653364932) (lf 6124958618387998687240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 936849883469054008) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624270987) (lf 131954482479182) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 792718756098211854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 828739303156154380) (lf 14832804045) (lf 14832804045)) (lf 2056435)) (node (node (lf 1543675913) (lf 16107044916) (lf 1543675913) (lf 1543675913)) (node (lf 516127) (lf 1130500274499485732) (lf 516127) (lf 516127)) (node (lf 7449927751) (lf 828743701202665492) (lf 7449927751) (lf 7449927751)) (lf 3162407)) (node (node (lf 3825524773) (lf 954857684640317484) (lf 3825524773) (lf 3825524773)) (node (lf 59928551710789) (lf 1044936279022436408) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 8560081973902582349860) (lf 7584211023) (lf 7584211023)) (lf 3309923))) (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 891797947497889800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 8707601867903835865096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982748884) (lf 8781695128555888640080) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9961593097067773902854) (lf 1117015863829921888) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639541) (lf 1130538755930636302) (lf 8120639541) (lf 8120639541)) (node (lf 6510288977) (lf 675618015336906766) (lf 6510288977) (lf 6510288977)) (lf 1024097)) (node (node (lf 156134677839884) (lf 123158187999296) (lf 156134677839884) (lf 156134677839884)) (node (lf 565315) (lf 1107975678689460260) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 7231862349700968775702) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 7046897713) (lf 7896161322331974303790) (lf 7046897713) (lf 7046897713)) (node (lf 130305886822541) (lf 1130533261996294212) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946225) (lf 8560172045895129923620) (lf 62129856946225) (lf 62129856946225)) (lf 3162487))) (node (node (node (lf 13221601413) (lf 116559171977268) (lf 13221601413) (lf 13221601413)) (node (lf 131954281685164) (lf 698136016963354636) (lf 131954281685164) (lf 131954281685164)) (node (lf 761939) (lf 936823495189987336) (lf 761939) (lf 761939)) (lf 1117028513516142806)) (node (node (lf 7748434236364146507923) (lf 136350046027806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 1044920335634071572) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 828740402667782158) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 1573022) (lf 16912449614) (lf 1573022) (lf 1573022)) (node (lf 8412670172895966150788) (lf 1130533259983028262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234301610) (lf 8560081966206000955414) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)) (node (node (lf 59926672416781) (lf 963875879145553984) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434573) (lf 1130531063778312272) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225344864161882050265136) (lf 1044925280483475492) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1080969474624847936) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 1130512367516958732) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 6493929530858903093260) (lf 2056395) (lf 2056395)) (lf 66528306077785)) (node (node (lf 5838659603) (lf 105564793733166) (lf 5838659603) (lf 5838659603)) (node (lf 499765) (lf 1130517865746268182) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 6789140490831622602772) (lf 6778560549) (lf 6778560549)) (lf 3375385)) (node (node (lf 88255274414894044026257412) (lf 7895981169550786134046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638077637) (lf 1130531061630828592) (lf 15638077637) (lf 15638077637)) (node (lf 130307900154029) (lf 6494001601647080685604) (lf 130307900154029) (lf 130307900154029)) (lf 3424599)) (node (node (lf 130303739076749) (lf 9298167931624653324364) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 1130533264412213352) (lf 16309215443) (lf 16309215443)) (node (lf 1085497268139327664) (lf 8560226090190170095654) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 15033720928)))) (node (node (node (node (lf 1138821) (lf 94568939159596) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 1130484879457419272) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 6789068426640514777096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 9076861034940148318264) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797121270128132100) (lf 1008922875703066708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 1130511268139532302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 936825694213242892) (lf 6510338135) (lf 6510338135)) (lf 68727329366077)) (node (node (lf 5972877321) (lf 112162400469046) (lf 5972877321) (lf 5972877321)) (node (lf 12819292335) (lf 891802896575283236) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 891794095985967124) (lf 6912794663) (lf 6912794663)) (lf 3391789)) (node (node (lf 3288653833) (lf 1116987273641574444) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162573) (lf 1071957876786708536) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 9076590807967389319204) (lf 132507192090799) (lf 132507192090799)) (lf 3195245))) (node (node (node (lf 4630585349) (lf 918829992434565166) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 85221278679048) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553853078) (lf 7674593206973476683784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440148023) (lf 1108013059601662040) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96217938911371) (lf 1135039058432458864) (lf 96217938911371) (lf 96217938911371)) (node (lf 12886417590) (lf 1130493676355878932) (lf 12886417590) (lf 12886417590)) (node (lf 123709958095056) (lf 6789140487533087719438) (lf 123709958095056) (lf 123709958095056)) (lf 991297)) (node (node (lf 1279072875734794252) (lf 13690847308) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1663171) (lf 828753601303609382) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 8560027923010472411158) (lf 16712016103) (lf 16712016103)) (lf 3350935)) (node (node (lf 11745468587) (lf 954868679756480564) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 1130517868967493702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211025) (lf 7674737337554715590692) (lf 7584211025) (lf 7584211025)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 136350381572148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089971177395601554) (lf 698140415009931276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827037) (lf 6493893502061884063756) (lf 1827037) (lf 1827037)) (lf 1117028512710705334)) (node (node (lf 434197) (lf 100067101294636) (lf 434197) (lf 434197)) (node (lf 2056383) (lf 1130534358286712852) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 1107963581578280974) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 15033958558) (lf 136353669906516) (lf 15033958558) (lf 15033958558)) (node (lf 12027736546106338197510) (lf 1130538757541249062) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 8560117995003019984918) (lf 68727060930637) (lf 68727060930637)) (lf 3359055)) (node (node (lf 90673421184014633310388236) (lf 8855392024062220468288) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1513262256791076940) (lf 1130537660848177232) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 132507192074449) (lf 8781695104366632828964) (lf 132507192074449) (lf 132507192074449)) (lf 13087637548))) (node (node (node (lf 10134610055) (lf 112163272900684) (lf 10134610055) (lf 10134610055)) (node (lf 93694038668630720082395158) (lf 137998105247756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 6789140486433576091660) (lf 6510321749) (lf 6510321749)) (lf 66527500640313)) (node (node (lf 30238650327059) (lf 117659421818926) (lf 30238650327059) (lf 30238650327059)) (node (lf 1024061) (lf 1130531059885998102) (lf 1024061) (lf 1024061)) (node (lf 15638241445) (lf 738671708655091732) (lf 15638241445) (lf 15638241445)) (lf 3391773)) (node (node (lf 1026915284114751620) (lf 963857187447881758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127557309087940) (lf 1130534360165761072) (lf 127557309087940) (lf 127557309087940)) (node (lf 139104396091597) (lf 7674593222366639472676) (lf 139104396091597) (lf 139104396091597)) (lf 3211609)) (node (node (lf 8707709976289488486540) (lf 1080981565829988430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 1130538761970434152) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 8707691961886615994416) (lf 16577896691) (lf 16577896691)) (lf 16644333688)))) (node (node (node (node (lf 1138823) (lf 94568939372588) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 747682759421771784) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 6789077433839769534472) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 1044943972181147718) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112159649513604) (lf 1117009266760155220) (lf 112159649513604) (lf 112159649513604)) (node (lf 3825655861) (lf 1044920335231418382) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 5534689832924518449166) (lf 6376054815) (lf 6376054815)) (lf 1139548161054572732)) (node (node (lf 5973155861) (lf 123157516910646) (lf 5973155861) (lf 5973155861)) (node (lf 4362543153) (lf 90170356072484) (lf 4362543153) (lf 4362543153)) (node (lf 15638257831) (lf 9076734914359372414996) (lf 15638257831) (lf 15638257831)) (lf 3457327)) (node (node (lf 7046750217) (lf 7822239238048180518958) (lf 7046750217) (lf 7046750217)) (node (lf 100344237589254090412032012) (lf 891820488761327684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 828752497295687716) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 1008901984982138926) (lf 4630683653) (lf 4630683653)) (node (lf 7583703085) (lf 1062934733338279944) (lf 7583703085) (lf 7583703085)) (node (lf 5973401685) (lf 6789194527430081380360) (lf 5973401685) (lf 5973401685)) (node (lf 113038991888536552793096246) (lf 9076870070726705397868) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 95667109314694) (lf 95668115193886) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 1130504671472320532) (lf 499755) (lf 499755)) (node (lf 843811) (lf 738668410120208398) (lf 843811) (lf 843811)) (lf 8389599345)) (node (node (lf 1288081174635470862) (lf 131955086458956) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 11953868503918561476612) (lf 891803996086911014) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712081641) (lf 9076536757075279380502) (lf 16712081641) (lf 16712081641)) (lf 3178821)) (node (node (lf 15772016811) (lf 1080976068271767604) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 1130531063107223622) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 8781541981979301953572) (lf 62129722695761) (lf 62129722695761)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 954863187500105782) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 1130494775330652172) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 6493920523659648335884) (lf 1810587) (lf 1810587)) (lf 66528440393833)) (node (node (lf 10000416900) (lf 116559775957036) (lf 10000416900) (lf 10000416900)) (node (lf 2056363) (lf 1130494776001740822) (lf 2056363) (lf 2056363)) (node (lf 8929278100447367282850) (lf 6493929535256949604372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707)) (node (node (lf 352291) (lf 136353804124246) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 1130511270421233712) (lf 15503777927) (lf 15503777927)) (node (lf 110016824881924623630630988) (lf 8560226081394077073430) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244369)) (node (node (lf 97318390292645) (lf 1080976068271784012) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 129752774836312) (lf 15101206733) (lf 15101206733)) (node (lf 132507057856689) (lf 8560081975002093977638) (lf 132507057856689) (lf 132507057856689)) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 1008918479804039244) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 1130533258238197772) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 738667310608580620) (lf 8389369941) (lf 8389369941)) (lf 136905641238713)) (node (node (lf 118208171532423) (lf 138550143057966) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 1130534358420930582) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9076536755975767752724) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 3691372583) (lf 918828887084269612) (lf 3691372583) (lf 3691372583)) (node (lf 127557309087880) (lf 1130538758212337712) (lf 127557309087880) (lf 127557309087880)) (node (lf 139104127590573) (lf 8781397866791225835556) (lf 139104127590573) (lf 139104127590573)) (lf 3490139)) (node (node (lf 26941189349415) (lf 9150548947436481200212) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610133) (lf 1130537662727225452) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 8707800048277673082928) (lf 16577880243) (lf 16577880243)) (lf 878296495940796446)))) (node (node (node (node (lf 1204363) (lf 1008900885470511148) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 828747552714588168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103366625961301253300994070) (lf 6493992579054663139336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461982863588) (lf 9076861042636729712710) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 112161729912964) (lf 1117010366271782998) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362543157) (lf 1071941932995690510) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 8781316789903305113614) (lf 15101321431) (lf 15101321431)) (lf 7986864191)) (node (node (lf 1261056277933621256) (lf 112163071557696) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559225) (lf 1130533259848810532) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 9003083046053221351444) (lf 16577781959) (lf 16577781959)) (lf 3424565)) (node (node (lf 3825508361) (lf 954858784151945262) (lf 3825508361) (lf 3825508361)) (node (lf 112713566560397) (lf 138001863344196) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 9076626836764408348708) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 100066497314868) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 1098963530357309448) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (lf 136905775440055)) (node (node (lf 1204243) (lf 10603839518) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 1130512368053829652) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 9002749776382260445198) (lf 1990885) (lf 1990885)) (lf 8121098305)) (node (node (lf 12819095695) (lf 14362001486) (lf 12819095695) (lf 12819095695)) (node (lf 14295867589) (lf 137999850078246) (lf 14295867589) (lf 14295867589)) (node (lf 16040960235) (lf 6789194535126662774806) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 26941055131685) (lf 963870381587415094) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 1130534361642156102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584161873) (lf 8707800041680603316260) (lf 7584161873) (lf 7584161873)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 1116992774085738550) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 1130504670935449612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 8559955859918876213260) (lf 1826971) (lf 1826971)) (lf 66528440295513)) (node (node (lf 116558232961156) (lf 136350985551916) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575925) (lf 1130504671606538262) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 675621313871790100) (lf 7047258181) (lf 7047258181)) (lf 3162383)) (node (node (lf 1400995) (lf 138553498501216) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 1130517867491098672) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873101) (lf 1071939182068957206) (lf 132507057873101) (lf 132507057873101)) (lf 3424597)) (node (node (lf 130304007577765) (lf 9298113888429124780108) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430988) (lf 138005084799064) (lf 131956429430988) (lf 131956429430988)) (node (lf 1085498367919587504) (lf 828753596807315494) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1597518))) (node (node (node (lf 9195012228) (lf 1117004870861127756) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669463) (lf 738675560569667598) (lf 135802102669463) (lf 135802102669463)) (node (lf 1024093) (lf 9076536751577721241612) (lf 1024093) (lf 1024093)) (lf 1121531563521933496)) (node (node (lf 963870386419851410) (lf 639028) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 1130538756467507222) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 6789194534027151147028) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 1035923583015338118) (lf 7822338316140471222316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772246155) (lf 1130512370469748792) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 7231916400593078714404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408225)) (node (node (lf 25841409253391) (lf 8855446079352376918102) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974708232082422267924) (lf 1130538762373087342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727597867123) (lf 8707908134668730171440) (lf 68727597867123) (lf 68727597867123)) (lf 864780749256523806))))) (node (node (node (node (node (lf 90119) (lf 1134996726899245086) (lf 90119) (lf 90119)) (node (lf 91277957943850287122169870) (lf 698136016694919176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990909030104334484) (lf 8559928836122088685576) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187077582389332) (lf 8560226100085774745656) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624500363) (lf 136352529055822) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 1130500273023090702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 8707691942095406694412) (lf 16980353237) (lf 16980353237)) (lf 2056427)) (node (node (lf 3825393685) (lf 16643981364) (lf 3825393685) (lf 3825393685)) (node (lf 12953575607) (lf 828752501791981604) (lf 12953575607) (lf 12953575607)) (node (lf 7449927719) (lf 8560117993903508357140) (lf 7449927719) (lf 7449927719)) (lf 3227943)) (node (node (lf 2617548809) (lf 963864884029276204) (lf 2617548809) (lf 2617548809)) (node (lf 42336231399437) (lf 1130531062167699512) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 8707655926492527198244) (lf 7584210991) (lf 7584210991)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 95668450787374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1130512367248523272) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 9002749773083725561864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105863866925062) (lf 1135030262339436640) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 532537) (lf 698140415546802196) (lf 532537) (lf 532537)) (node (lf 12986944728738600517712) (lf 9076473702282449567758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1024065)) (node (node (lf 156136825323532) (lf 131954281152576) (lf 156136825323532) (lf 156136825323532)) (node (lf 581699) (lf 1130538757407031332) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 7305649325995941199894) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 7046832137) (lf 918834384642424884) (lf 7046832137) (lf 7046832137)) (node (lf 8707854109071898132676) (lf 1130534361507938372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211049) (lf 8707745998485074772004) (lf 7584211049) (lf 7584211049)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 123156241842228) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 1130481581190922252) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931)) (lf 1117028513516142774)) (node (node (lf 1220629) (lf 138549069316126) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 1130531059751780372) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 891790797451083790) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 1835166) (lf 117661971955796) (lf 1835166) (lf 1835166)) (node (lf 1630279) (lf 1071947981182058534) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 9076590800270807924758) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 59926403915789) (lf 1116998268757852224) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 1062963871671484496) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 1062939679261392932) (lf 132507192107241) (lf 132507192107241)) (lf 3539327))) (node (node (node (lf 10134560903) (lf 1135012670153392192) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508503) (lf 936833944040112140) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 8559964867118130970636) (lf 1663131) (lf 1663131)) (lf 66528306077753)) (node (node (lf 3691241495) (lf 112161863598126) (lf 3691241495) (lf 3691241495)) (node (lf 8389107765) (lf 85222218203158) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 7231862348601457147924) (lf 15906709733) (lf 15906709733)) (lf 3408153)) (node (node (lf 125905692565637) (lf 8855256897381701435422) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366537) (lf 1062946279485440048) (lf 14027366537) (lf 14027366537)) (node (lf 139104396091621) (lf 6789149506826970382372) (lf 139104396091621) (lf 139104396091621)) (lf 3490135)) (node (node (lf 6936768500368374268044) (lf 9150666036628746534988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 1071984265065775208) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1044926379995103270) (lf 1990771) (lf 1990771)) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 107213926858796) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 698140414741495816) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653250196) (lf 7674512142180183867400) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 9076861041537218084932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112711552835723) (lf 1008922877850550356) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 1130512367651176462) (lf 1515577) (lf 1515577)) (node (lf 6510338127) (lf 1062926485121859596) (lf 6510338127) (lf 6510338127)) (lf 14020088509751603462204)) (node (node (lf 5973155863) (lf 12214452278) (lf 5973155863) (lf 5973155863)) (node (lf 12819292319) (lf 1130512369127571492) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 936830092259754004) (lf 16040927463) (lf 16040927463)) (lf 3457325)) (node (node (lf 7046832167) (lf 1135001672419491884) (lf 7046832167) (lf 7046832167)) (node (lf 59929625468997) (lf 1130534360702631992) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507192058031) (lf 7231952429390097743908) (lf 132507192058031) (lf 132507192058031)) (lf 3244397))) (node (node (node (lf 1409392645) (lf 918841538044854318) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 137997836812296) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 1108015258624950360) (lf 7986896983) (lf 7986896983))) (node (node (lf 96217938911367) (lf 1135043456478969976) (lf 96217938911367) (lf 96217938911367)) (node (lf 16644513974) (lf 747682760227078164) (lf 16644513974) (lf 16644513974)) (node (lf 843877) (lf 7231862345302922264590) (lf 843877) (lf 843877)) (lf 925793)) (node (node (lf 1302559) (lf 116561923440716) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1130504672680280102) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 8707601875600417259542) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 11611234443) (lf 1116998268757737524) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 108862053744710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 891802892078989348) (lf 7584210993) (lf 7584210993)) (lf 3187075))) (node (node (node (lf 1105927) (lf 138549404860468) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 738675560435449868) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 6789041407241773760524) (lf 1810643) (lf 1810643)) (lf 1112522164304265398)) (node (node (lf 696341) (lf 105564659515436) (lf 696341) (lf 696341)) (node (lf 1466539) (lf 1130537656821645332) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 9076861011850404134926) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 1835200) (lf 138552693194836) (lf 1835200) (lf 1835200)) (node (lf 12027736550504384708614) (lf 828759098861748272) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 7674737329858134196246) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 90673421238059478307651596) (lf 9298113881832055013440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1513271052884099148) (lf 1130538760359821392) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 132507192074417) (lf 9076861023945032040484) (lf 132507192074417) (lf 132507192074417)) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 954875276826345507) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855654) (lf 1044920335097200652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 7231862344203410636812) (lf 6510321741) (lf 6510321741)) (lf 136905775554793)) (node (node (lf 47832447049751) (lf 123156980039726) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1062934734277804054) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 8560027921910960783380) (lf 16443613413) (lf 16443613413)) (lf 3440925)) (node (node (lf 125355399856260) (lf 1134993975838097438) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362498449544) (lf 1098975076504469552) (lf 114362498449544) (lf 114362498449544)) (node (lf 139104396091565) (lf 747687704002871332) (lf 139104396091565) (lf 139104396091565)) (lf 3277145)) (node (node (lf 8707709974640019669132) (lf 1117010363385823310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135158341) (lf 1071986464089030764) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 891809489148756016) (lf 16443662547) (lf 16443662547)) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 107213927071788) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 1130494775062216712) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254295) (lf 7674521149379438624776) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641205973) (lf 1071965570348023878) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 918828891447050372) (lf 1117009268907638868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 1130531059349127182) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 6051198666989325418510) (lf 778319) (lf 778319)) (lf 1139548160517701820)) (node (node (lf 5973155849) (lf 131953610063926) (lf 5973155849) (lf 5973155849)) (node (lf 11806208975238779568176) (lf 1044925283906158628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 1071938082557329428) (lf 16577847527) (lf 16577847527)) (lf 3506479)) (node (node (lf 3825606693) (lf 7896026214343152943150) (lf 3825606693) (lf 3825606693)) (node (lf 100344827939109294114947084) (lf 1130512371275055172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436268718) (lf 8560118002699601379364) (lf 131957436268718) (lf 131957436268718)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 1116988376039227438) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 1130533257969762312) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288983) (lf 792708307113869320) (lf 6510288983) (lf 6510288983)) (node (lf 136905775538391) (lf 9076897092324469669996) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95668115988618) (lf 10603626526) (lf 95668115988618) (lf 95668115988618)) (node (lf 516147) (lf 882790749048438804) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 8560027918612425900046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8389533793)) (node (node (lf 10551960982613777367054) (lf 136353133035596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940561512599404548) (lf 1130512369261789222) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 6789149499130388987926) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195205)) (node (node (lf 15771984011) (lf 963886874261880884) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 1062958374113345606) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695729) (lf 9076689887159191650340) (lf 62129722695729) (lf 62129722695729)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 963870386754863158) (lf 4764803079) (lf 4764803079)) (node (lf 64324987297813) (lf 792718755963994124) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 6789068428839538032652) (lf 1827027) (lf 1827027)) (lf 66528440393817)) (node (node (lf 116558232961156) (lf 117659287601196) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056347) (lf 792718756635082774) (lf 2056347) (lf 2056347)) (node (lf 1876069) (lf 6789077440436839301140) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 891809493645049904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630630956) (lf 9076734915458884042774) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293521)) (node (node (lf 97318390292621) (lf 1135019264605536332) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 138004547862616) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 9002803832771928522790) (lf 132507057660081) (lf 132507057660081)) (lf 13690830883))) (node (node (node (lf 13356032135) (lf 1080976071694614604) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091751) (lf 1130534357749841932) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 8560027917512914272268) (lf 761941) (lf 761941)) (lf 136905708437736)) (node (node (lf 118209782210711) (lf 12214255668) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 1098963531296833558) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 6494001592850987663380) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 88859811120685952352403462) (lf 1080958476085526572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309071496) (lf 882806692436803640) (lf 127557309071496) (lf 127557309071496)) (node (lf 130307497500845) (lf 9002758795676143108132) (lf 130307497500845) (lf 130307497500845)) (lf 3539291)) (node (node (lf 26941189316623) (lf 9298122900026426048596) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 1108015261108060268) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 8781587024572645507120) (lf 16309182643) (lf 16309182643)) (lf 783715955963707422)))) (node (node (node (node (lf 1335435) (lf 1080958479508570156) (lf 1335435) (lf 1335435)) (node (lf 8781442908838841073806) (lf 1130504670667014152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 6789140484234552836104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982863572) (lf 1071971067906162768) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 1130534357884059662) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 9002677718788222386190) (lf 15101321375) (lf 15101321375)) (lf 1720439936224313406)) (node (node (lf 1302683) (lf 12885540928) (lf 1302683) (lf 1302683)) (node (lf 12953559217) (lf 1071946881670430756) (lf 12953559217) (lf 12953559217)) (node (lf 16577781927) (lf 6125057705276382412822) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 7046897701) (lf 963865983540903982) (lf 7046897701) (lf 7046897701)) (node (lf 130306155323589) (lf 1044942876092203076) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946281) (lf 7305793448880598712356) (lf 62129856946281) (lf 62129856946281)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 105564055535668) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 1130537656016338952) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120901717) (lf 828737104132898824) (lf 8120901717) (lf 8120901717)) (lf 136905775308983)) (node (node (lf 1543675923) (lf 116558836432926) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 1130517865612050452) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 9076536752677232869390) (lf 1876163) (lf 1876163)) (lf 7584096321)) (node (node (lf 14966841503) (lf 15033172046) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 1044926383417786406) (lf 15369609413) (lf 15369609413)) (node (lf 15906726091) (lf 7305703369191469744150) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 24741897609229) (lf 1135007169977630774) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1130537660177088582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161841) (lf 8781587017975575740452) (lf 7584161841) (lf 7584161841)) (lf 3408255))) (node (node (node (lf 2617434119) (lf 1135007172595253302) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025196665124454420) (lf 882790748511567884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728715) (lf 9002677717688710758412) (lf 1728715) (lf 1728715)) (lf 8121131113)) (node (node (lf 14228299908) (lf 138550008840236) (lf 14228299908) (lf 14228299908)) (node (lf 4362575917) (lf 882790749182656534) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 8559964871516177481748) (lf 7852630117) (lf 7852630117)) (lf 3211535)) (node (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 15638077639) (lf 96767425839152) (lf 15638077639) (lf 15638077639)) (node (lf 132507057873069) (lf 9076843001849941131286) (lf 132507057873069) (lf 132507057873069)) (lf 3539285)) (node (node (lf 103915728511117) (lf 8855401037858544992332) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 135250333057112) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 8560118003799113007142) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 14228414548))) (node (node (node (lf 1138699) (lf 1135019267223158860) (lf 1138699) (lf 1138699)) (node (lf 135801968418967) (lf 1130493675953225742) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305045) (lf 6494001588452941152268) (lf 15101305045) (lf 15101305045)) (lf 136905708339384)) (node (node (lf 963870385950048390) (lf 14227767348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 747687708499165220) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 7305703368091958116372) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 1035927981061849222) (lf 7896125292435443646508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053954476615417994) (lf 1130517868027969592) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 7305703376888051138596) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3514795)) (node (node (lf 61026049810471) (lf 9150666042126304673878) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400518164) (lf 1130538762775740532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 8781695110963702595632) (lf 68727597867093) (lf 68727597867093)) (lf 954852741804097566))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783720904101576748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510375) (lf 1130481580922486792) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269653364884) (lf 5534689829625983565832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 112434676557187077582389300) (lf 1044936275599753272) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 138551552344142) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 1130504671069667342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 8781478918390379118604) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 5972877333) (lf 16912449588) (lf 5972877333) (lf 5972877333)) (node (lf 12953575599) (lf 1130504672546062372) (lf 12953575599) (lf 12953575599)) (node (lf 7986798663) (lf 8781478922788425629716) (lf 7986798663) (lf 7986798663)) (lf 3309863)) (node (node (lf 7046750245) (lf 1008900880974069804) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162629) (lf 1062950677531951160) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 8781442902787499622436) (lf 7449731119) (lf 7449731119)) (lf 3211625))) (node (node (node (lf 1089541) (lf 819750800632234030) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 936833943771676680) (lf 3288719405) (lf 3288719405)) (node (lf 1108007568553951382) (lf 6494001586253917896712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147479) (lf 9076861048134287851600) (lf 8121147479) (lf 8121147479))) (node (node (lf 9961593105864873598986) (lf 1117024659922944112) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 991289) (lf 1130485979774369812) (lf 991289) (lf 991289)) (node (lf 15101321425) (lf 6125057700878335901710) (lf 15101321425) (lf 15101321425)) (lf 991345)) (node (node (lf 156136825651220) (lf 136352327729216) (lf 156136825651220) (lf 156136825651220)) (node (lf 1614019) (lf 792724804284579878) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 7674584207470803320854) (lf 136905372803303) (lf 136905372803303)) (lf 3506491)) (node (node (lf 7046897673) (lf 954863182198259764) (lf 7046897673) (lf 7046897673)) (node (lf 8117504253868195217548) (lf 1130537660042870852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 8781532974780047196196) (lf 62129856913489) (lf 62129856913489)) (lf 3277175))) (node (node (node (lf 13221666949) (lf 131952334995508) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 698139315498287116) (lf 3691421747) (lf 3691421747)) (node (lf 680011) (lf 9076861008551869251592) (lf 680011) (lf 680011)) (lf 1117028513516011702)) (node (node (lf 172051) (lf 95669054717996) (lf 172051) (lf 172051)) (node (lf 1564843) (lf 1062934734143586324) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 9076689875064563744782) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 15033958558) (lf 123159530176596) (lf 15033958558) (lf 15033958558)) (node (lf 12027736550504854511682) (lf 1130534359494672422) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478797) (lf 7674674279463350894614) (lf 68726792478797) (lf 68726792478797)) (lf 3342663)) (node (node (lf 90671650296583557193433100) (lf 1135012667535769664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 1130533262801600592) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 1071946878650351652) (lf 132507192107217) (lf 132507192107217)) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 112155421147171) (lf 11208302727) (lf 11208302727)) (node (lf 30239992635415) (lf 1130517865075179532) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956932425629850) (lf 6125057699778824273932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121032793)) (node (node (lf 5838725143) (lf 11677581358) (lf 5838725143) (lf 5838725143)) (node (lf 499757) (lf 137998776336406) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 7305649324896429572116) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 94569074278532) (lf 9297978755151535980574) (lf 94569074278532) (lf 94569074278532)) (node (lf 15637979273) (lf 1130533260654116912) (lf 15637979273) (lf 15637979273)) (node (lf 132507057823949) (lf 7231871364596804927524) (lf 132507057823949) (lf 132507057823949)) (lf 3539287)) (node (node (lf 8707709976289488486564) (lf 9298239989218691383372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8929188018558074372242) (lf 1130534363923857512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 9076861025044543668262) (lf 7986913395) (lf 7986913395)) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 918828892922937388) (lf 1335429) (lf 1335429)) (node (lf 131404458762415) (lf 738675560167014408) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 666607517547266056) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 936857580050448454) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552835717) (lf 1080980469741125716) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558581) (lf 1130517865209397262) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 1107962482066653196) (lf 794719) (lf 794719)) (lf 1139548161054703836)) (node (node (lf 3825377289) (lf 116560447045686) (lf 3825377289) (lf 3825377289)) (node (lf 12819226783) (lf 936838892849070116) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 8781587009179482718228) (lf 16577798375) (lf 16577798375)) (lf 3506477)) (node (node (lf 3825524745) (lf 8855392013067104190508) (lf 3825524745) (lf 3825524745)) (node (lf 59928551661581) (lf 1130537659237564472) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 7305739405685070168100) (lf 131957436268774) (lf 131957436268774)) (lf 3309933))) (node (node (node (lf 2483134469) (lf 954858789453594670) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 1044920334828765192) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 8707610875103090622472) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 8781713156148537688168) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206178758790) (lf 1135043458626453624) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136352328261814) (lf 792718756500865044) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 7305649321597894688782) (lf 876645) (lf 876645)) (lf 925761)) (node (node (lf 1288063580368977934) (lf 117661435084876) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 8781388851895389683734) (lf 16175145189) (lf 16175145189)) (lf 3408193)) (node (node (lf 15772000427) (lf 1135012667535654964) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 138001997561926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856716849) (lf 8560181053094384680996) (lf 62129856716849) (lf 62129856716849)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 1006706695) (lf 1006706695)) (node (lf 31339638464533) (lf 1130493675819008012) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 639588118806249484) (lf 1810635) (lf 1810635)) (lf 2039929)) (node (node (lf 5704687637) (lf 112161729380396) (lf 5704687637) (lf 5704687637)) (node (lf 1466523) (lf 738675561106538518) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 6051207677487115059220) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (node (lf 15503909063) (lf 1130504673351368752) (lf 15503909063) (lf 15503909063)) (node (lf 62129722466349) (lf 8560181045397803286550) (lf 62129722466349) (lf 62129722466349)) (lf 3178833)) (node (node (lf 90673421238057828838834188) (lf 8855401031261475225664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1513271053890756686) (lf 127553751547992) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507191877809) (lf 6789194543922755797030) (lf 132507191877809) (lf 132507191877809)) (lf 1335348))) (node (node (node (lf 13355835527) (lf 954875282128011340) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 1130531059214909452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794717) (lf 7305649320498383061004) (lf 794717) (lf 794717)) (lf 136905775554745)) (node (node (lf 84023517546408279781031942) (lf 131953073193006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980123837) (lf 1130533258909286422) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 8781388850795878055956) (lf 15906676933) (lf 15906676933)) (lf 3473693)) (node (node (lf 1026915284114751620) (lf 783720898397323308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476048404616) (lf 1130537658700693552) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507057627309) (lf 8560036937906308562980) (lf 132507057627309) (lf 132507057627309)) (lf 3359067)) (node (node (lf 8707709976289488437388) (lf 1135043453861691470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327403610181) (lf 1130534364192292972) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 9076689893756261417008) (lf 16443662515) (lf 16443662515)) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 954857689941966892) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 792718755695558664) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003847) (lf 675614716802023432) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 1107994367903858758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112161729912970) (lf 1135023665269669972) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 6375989279) (lf 6789068429939049660430) (lf 6375989279) (lf 6375989279)) (lf 974959)) (node (node (lf 1261038683465875464) (lf 136351656640566) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575609) (lf 1130531060825522212) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 1107966880113164308) (lf 16040911047) (lf 16040911047)) (lf 3375413)) (node (node (lf 3288637449) (lf 7822338317239982850094) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939107644646129676) (lf 936856485035114564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 8707691955289546227748) (lf 131957436235950) (lf 131957436235950)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 1135002774548742190) (lf 9463472261) (lf 9463472261)) (node (lf 132503030849709) (lf 1071941932593037320) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901719) (lf 8560081958509419560968) (lf 8120901719) (lf 8120901719)) (lf 136905775538359)) (node (node (lf 95668115988614) (lf 100066161770526) (lf 95668115988614) (lf 95668115988614)) (node (lf 417835) (lf 1130511268542185492) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 8707601871202370748430) (lf 1892581) (lf 1892581)) (lf 8389533761)) (node (node (lf 10671546511) (lf 138552156323916) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565910645915652) (lf 1130517866820010022) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8560036930209727168534) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 8633859947400709554314) (lf 1080980466318344244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 1130533262130511942) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194641) (lf 936838888352776228) (lf 7584194641) (lf 7584194641)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 963877534855512118) (lf 1543626759) (lf 1543626759)) (node (lf 93089501971846011145191444) (lf 1130500272888872972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 7674512144379207122956) (lf 1827019) (lf 1827019)) (lf 8121147497)) (node (node (lf 14228299922) (lf 123156845821996) (lf 14228299922) (lf 14228299922)) (node (lf 9224227824150015983770) (lf 1130500273559961622) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 7305586274501646270484) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (node (lf 14027382981) (lf 1130512369932877872) (lf 14027382981) (lf 14027382981)) (node (lf 110016382146554406048989228) (lf 1044917583902081046) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375445)) (node (node (lf 103915728511141) (lf 8855392030659290234956) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353741) (lf 130852286480472) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 7305739406784581795878) (lf 132506789224625) (lf 132506789224625)) (lf 13691543628))) (node (node (node (lf 7305658333200028598407) (lf 1080976073842098252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107859607) (lf 698140415144149006) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 8781388846397831544844) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933496)) (node (node (lf 819742003734659206) (lf 12885426228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532543) (lf 1130537656955863062) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 6789149498030877360148) (lf 15369543845) (lf 15369543845)) (lf 3408159)) (node (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302231115) (lf 1130511270958104632) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 9076545771971115532324) (lf 139104127393965) (lf 139104127393965)) (lf 3318163)) (node (node (lf 61026184060967) (lf 9150666041026793046100) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 1130538762238869612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1071953475720118320) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620801290270)))) (node (node (node (node (lf 1597579) (lf 1116987276527599660) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 882790748243132424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976533143) (lf 7674584199774221926408) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117027414004498644) (lf 1107999865461997648) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 43433863667727) (lf 1080987066810892384) (lf 43433863667727) (lf 43433863667727)) (node (lf 466997) (lf 1130537656418992142) (lf 466997) (lf 466997)) (node (lf 14967038111) (lf 6051207674188580175886) (lf 14967038111) (lf 14967038111)) (lf 1024121)) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (node (lf 12953526449) (lf 1130534359360454692) (lf 12953526449) (lf 12953526449)) (node (lf 15503777959) (lf 6493992586751244533782) (lf 15503777959) (lf 15503777959)) (lf 3408183)) (node (node (lf 7046733833) (lf 1080959575597367342) (lf 7046733833) (lf 7046733833)) (node (lf 130306155323533) (lf 1130531062973005892) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211053) (lf 7674728330355460833316) (lf 7584211053) (lf 7584211053)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 112161125400628) (lf 10000375941) (lf 10000375941)) (node (lf 131953275027628) (lf 1107970729612066824) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120967257) (lf 8560117987306438590472) (lf 8120967257) (lf 8120967257)) (lf 135805995245751)) (node (node (lf 10134659219) (lf 117658348077086) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 85222083985428) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 8560036925811680657422) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 16107044942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758931077) (lf 1130531060959739942) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 7674638250666331865110) (lf 16040943787) (lf 16040943787)) (lf 3211591)) (node (node (lf 26941055082509) (lf 8855392018564662329398) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1130538759688732742) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 9002947946860493013028) (lf 62129454063665) (lf 62129454063665)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 954868685058244672) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593222676) (lf 1130511268005314572) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056403) (lf 6051207673089068548108) (lf 2056403) (lf 2056403)) (lf 8121131097)) (node (node (lf 1237015) (lf 11677368366) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 1130511268676403222) (lf 532541) (lf 532541)) (node (lf 7315693637) (lf 6125057704176870785044) (lf 7315693637) (lf 7315693637)) (lf 3244303)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 138000521166896) (lf 14027382921) (lf 14027382921)) (node (lf 139104127639757) (lf 9076861016248450646038) (lf 139104127639757) (lf 139104127639757)) (lf 3359063)) (node (node (lf 130304812916909) (lf 8855446073854818779212) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 138005219033176) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919390896) (lf 8707691956389057855526) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 14228676692))) (node (node (node (lf 1006739467) (lf 1135019269370642508) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 747682759824424974) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 6789194529629104635916) (lf 15101305037) (lf 15101305037)) (lf 136905574121656)) (node (node (lf 963870386419851398) (lf 14362001460) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 1130494776941264932) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 792714904183635988) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 101165472350264) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 7674638258362913259556) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162467)) (node (node (lf 61026049777679) (lf 9298276029010826690656) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 6493884492663606050824) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 9076861030542101807152) (lf 68727597867061) (lf 68727597867061)) (lf 963859941058854942))))))
set_option maxRecDepth 524288 in
private def p26022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ce41a54eff8cb218ca1a5c34b1ad6062c6bf818f1e6a36421a5c51306963d047968d908697144c0ac817d1dfe09e46dd8d9109be3c5c1a54f0989ba36fc3398f089e8701547834f0b8bde0b5a1aacdb91e163ce46e083551e7b1434798435586aa3c2c79c8f211b813ce63388f089e170d5477f8f0b0a1a3cf23c0c7af0f0212d2797c7770f513c2e77f8dc109ca14d42e28f309dff139428785350ba635fc0d0818b1b2235ac13c8f0c86ab36ec7978eff0c9e0d546e08f0b1ad6063c6c886731b6e36fc2f386891e2e3cce01583ef1dd21814364c6c90e751e8e3d687a29e173cbc2888db7022a3c2a1aac511065219c46c8818f1ad605640be863d06a93bfe79785111b760d646cf802b1e723d0c6b58053031635fc799818b1afe063c77f8d909e6737042848151064636dc1308f330a6a12e42738dbf0bce3ba439d87770f061c1c25a81750a7207c42c88dbc9e673ccc6e04f439e5e3ce46db85111e823c2a79ccdb71e7235ac0c7818b1b2235fc0858d2704f63bfa79cc51102b23ce40be4f41834235fc7828f3c9e7309e47844f2f9b7636ac79c864f00aa36dc08a8d910ce219cc7978dc11b7e35ac2838f070822179c344873f0e8a1ebc3bb879d0f52181431983e907de0fcc1348d9f19d2349c79fc04707253ce66dd834b1e72364279ecdbd0d2e370279dc4010c3d3ce67978d6b1e6f062c6bf8f35863e0ac2799c5cd1e631a5c6de4f2f8a263cb67468f139a4e042c6db434b9b560154192818f034235ac6bf81590a2605ec7828f1303e236f429c850306961d143bb87970b3e1622795c4e50a693ca629d857c9e4f07dc2c44f2584f205f2791c32300560cda790c6971b7a3c7e2e28e729e3b17ac3224f0b9e16364278dc6eb0ded3c660d982d69e2f0d646cf4f1580563ba2789cf05041636f41db8cb09e23144c7464f0f9ad6144c786c15902f93c2e746810b1a4d3c266db81151b213c1e192850708220d32782c20d1d1507762f3863283ab07740ea82d69e07397439f4f018212349a77fc31f055d3bbe3a28eef0a493bf622b83a49df71ddc383878902ea3be62928ef783e2166c1204ef583c20e8c04a4ef38a2a1934778c4c90b313bbe3bb87889ddb3a8c3c24eeb84f63702774c32309c20fbc19b4ee7826e03ea215c9410b062572214c42908aa10aa772c3e1084d3b8e1f88336858b0c7c0a142898a0e10641a64287850e0b141444ee180ae01fc0034edf8f4a1b7a76ec00d001203da76dc00901f119262f5866f0c911b863ca86e09cb701d472d40ff806e01ec009809481f703fc00a80fa935b055c0208166854b0a9c15289ac8c4702fc069461d8c4612ec30e4ed987a611fc1d7470d8f361c320b7c4f702dd3b5e29d85909dab02040484ed384e60b5a768c0bf01f13b3e25c85908c97020404a46478c8e130c3254df39be637d42ce8df09d2b0c1c74a4ecd864e11f423f83428e530ae439887288e431eac39041ad83ce07bc0d680929d971914321827f08493b2613d84249d8f02040494ec58242024a761c7af0f393b0604080b09d7f056c0d680249d7b28ec32a8a2a9d77005c2694eb98a163ade192834a9d6b0c94030834c8f3f1e543cf4eb382b214642694eb18a32019c0bd4eaf83ea239a756cead120e17f447e4ead8bfe18044a647558eee1d52755cea30e9d3a1600a8e849d5306ac10c4ea7971e093c566475b8f561d6a2f8c4d30d0617c42334ea58a1a14d219ac32306690d1e19283469d471eb439e4ea188a611941d34e9f8646136c19a4393817e035204dc37708da0e4a04bc0970016026a74ec48306760e9a74dc2fb01ca04c274cc2ff013e04ca74bc53307aa178a30bc6170c1e134a74ac1ab046a087a20ec41d0d9a1be234ac4870d293a4e34086930d2a17ac27684d281af035c00680dc9d23055c01d84f502d91b1600386c50d853a3e0398e8e8dcf1eac3734e8f8652108428d83549d1b056413b817c9d170564289817a9d13139c29a4e87826e03e4742c01b01613a0e12482d69d03011c06c4e7f817e03f23d0c32702ae012401247918f5a1e42364c6c90f412a6e54e8a9b08cd39f63bb873a9cf704dc05a4e75826e39d2103c209040e0b5a3b6c7950ed939e618383209cef1b3c37d4e758162006c07b4e738a76163a738c51d02f9030606080f69cdf02fc07b4e6d89061012735c51b1cd30ca41aa4e678652147c1aa417f82b2147c0bf4e6588fe0f4c1d34e638e6e1b663d286d88e971eec3a5478d8f4a1e32730c47f074d397e34086949cbb1ebc39a4e5b8a3e05f23b2c78d0f4a1cda3a6c6eb0ef51b3e367874c8e171ecc38547638efa1d92366c6cd0ec539661768e468ed71cd43d7876a9caf1c6c3d586ec9c7712d471d87329cab1cd43d787869ca7047409080b09ca314542c74e4f8356086a726c4c30992163a725c4b70972163a3dac6d10f691e6636787989c93056c0ae82d69c8f06ac0f54e458e5e1bae3d986ea8e331ecc38c477f86560cb4233475f87be1072381c47b024d1b4e369875f0839165e123826e8b2b1eb438140b78b2a13042cb40b5816a004c05b46c18d821dfc25a4e43840a1f04389c79b0e251c463dd87109c8302fc0124e3f87c2101a3d8c7b30f611bd63dd86f49c7b1f0c37ec77d0df91ee63dd87b89c771eb43bf46d18da21bc271cc8db011224d271bc3790749) (q (ReplayFast.packedGroup 6 0x5b60ab816c82d3055c0b4416b82ae05aa0bbc15902ed0d0e19383428a871a142a146938d021a4a348c6810d211a3e340868e8497057412543e7865a0f9a0b3c15702cd04fe08e813e84ff01c413f434b80e23c420bfc06d1e11030603a817e80fb016c0308ca680bb0d2c6d580c100fa0174032805b0e7519261f084228697192403e805d00ca0d2c7ae8f4e8f53166c2c7434b80fa0174032834b0e7732c43d4807a869701746b5834b031a35fc0c88d9100fa0d6c6cf8db700ca016439d8f449a4f1b6c399473b8e7609847ad473b8696136c28081511e621cec18f8efa8c9319246db44af895e1622324c05d069619ac32d86631b2237046df84210a3609ec3244ce987d203620f7c06702b2082c0bd41e983d20afc0f7467b8c7a19ea02ecdb700fa01740338f511a4d01766938d6b1b6e041c674805d018201f401c8f5f80d201ea3b9c59d0a49085622482b9042a1dca7acc07f01493cc60198ee29e07034c743c01b012103060608e8706953ac67818eb6818301f41a585230182349c032877d80f600f41b5470780721c9a060c34b1b5636dc27f832500fa148c2098107069a33a43a280390eee01ec3c4836b002a030429284d91b7e100406c40c19b6e1df41a58dab09fe0c94209834d0e8a1ddc383810d1b220c7c06081510b3609040f8817504c20aaa3bec0c1069606346bf472780ca01ea378c6f1057208563be8726818335ac0608f3082fb019c0ac8eb10a32084c10a817c9e6301f46748f1380721036033807a818301f46b5806702b23c4c7388dc11b6e10340604f139b22044c6db4e878cce36da738c0671e491c26395870882fb05f46dec27105ad31c601e807a983f018c588c07b001602ca587c065161d103613b840c818303040be4b0f81fa003403d46df8bd6193213fc15904fe39c2104c0651d0d0756362873e80fb0d2c60f81a71b2201f402a8f5f1b5501f61a58c1f032635ac0d38d9100fa3d74789407d8696307c0c98d6b02b2069c6c88f651afe36ac19284ff18e2103c1a687410f4a1b7c03e8ce91b6e042c693827700e23a3473781770a3204b40f8820b1b7a32c41db80a881831464798407d983e0d2c6d584ff064a31c4207834d0e821e9436f81931ad605640d38d911eca35fc5888b0f1ed6349c13b80711d1a05dc28c81f10412082c6de8cb1076e02a4052812d00fa01fc76e80c103a931c61a58c1f1b56064c6b58159034e36447b28d7f1eb209dc038817d02ee14641058f671b7a32c43a083b70f4a1b7c7b28d7f0696307c0c98d6b00e205640d38d9104ee05dc1058cb103e203ec09680a883ab31c40ea80909edf056413c851d02f13db607080a2840f05640be817b04e2081a7b5c103183d3c960ac8f248eb31ecc3ac4f3b8cde3cea771c32309b63b8a0a4c12d0291391672283149ec30c947b04f6983c2090a19bc323066d3d9e105820d19621da46de4f65983e06941a54f5d82b23d727b1c47d09553d86209834c9ebf014c7af81591ad5396e0ac82791cb53d7e02980511ad6349c7aec2771cb53d560378e689e7717ac2798f3a9e4b14747924f3780ea399a797c49f08591e2e3d7878a8c1313841fa86089e4304b407c46db8f5a1b6a3c9c7a50f2536ee0e184df071e3cb26dcc13701f11ea60058f168e471eec39182b886970d2c3d48069183e01cc78947a9869601346dc8dab064a36ec3d4806500ce018c6938d6b1962142c7978f371b6e104c1a687450eee1c1c0a8831f055e09840ba81f103fe3c841204f2f8a16193c33886731b6e37046df84131e0e179c1348f2e9e6f019c6b58063196235fc0fa804d00ca349c2858151064a36dc209834d0e8a1ddc383817504c20ab23d4cdb9069636ec6d58c1f1eaa35ac2858f370c9e19c43398db71b8236fc7a184110bce1d143bb87a90c6609840c58d7f1eb70c7c1554f3786963d546b58c1f1e6e36ea7accf13183d3d5e2f586429eab307c0388f129dff0edc7a587689b7736ec6c880651dfe349a6ddcdbb183d3d4e06a833b012536ee6c88dbb00e2063c6b5479d89ca14ec2e2857c8ed3140c1db8eb6881b041c693434b8696307c6dc836108191cf60ac8e5a8e6b18f4143440d8696307c6dc8dab0e6a193c7a786710ce636dc6e08dbf0822179c2068d271e2235ac0308f070e7e1cf43d787ad0f3a1da41b38d9f09c20fbc3028f0f8d461102206c507064a017c14487450eee1ea4319826104d23c3a204c409089a1032258c4b10c653bfe0868db69dd718f421447359b560c941a58c1f1b723d3c7a98d271e2235ac030850b06ce36dc6cf807b001a009c01c80371dd633a4638834d07e21cfc3a287410f5e1ddc3d287350f521b7c19b84b11dfe3b74157812d026e0c7c6588d7f00fe07d40504eff84c209ec77f8dc09ea736dc7a8c1071e891b1e36387409dd7103c2088eeb01f93b867818ee88d8f1e9436f80a08d87142c0308151064a01fc0fa8ee10d961b1c361872b0eee1ebc3a387070dba0d340ba80ed01413d3e6c88db702263d127a6ceb71e9702947a4cedf0e813d1e28785349e8b33a47a0c03900f53cf601b807a9e5f1d1479786329e7309ec1574f2d8a72155a71dc5391c753c862e68dbc9e2f04dc0584f0984163a2a780c4c5098e00926ddcf011b210d5601f8092869736e41aa8f171b820d2c6dd8f3d1e410d2e784834a9e2f) (ReplayFast.packedGroup 6 0x1734050808b03e206e411f40c783be32cc0ef80c700ba2c341b54ecb83c20242674c07f0712028c1e5812d0eab12840a2470580b21c140708754961b00f46b68dc31b5a3dfc02c83b31b223d6c3a08ea3063e01ec76f878500263be46e28ef518e601fc05281f103fe09042e48dc68eab0c8c02c81511df51c1603f8ecb1b3d077e063836b007a077c6538caf1efe01f43938c9f00f600546578413069a1d0c3b6805d020e3254251820f99d211020efc0c706d600f402e81df1ad20ecc3938d1d1b4a35a20efc0c706d600f402e8f7f1ed6077c6d783b300f601946d28d2a83bf00f402e807b002600540328705076636cc6928b0d16160c7c0838f53094616ec0ef8db11df20e2c3aa41df8b922544120824301d236d40d5820f03be3b4c48a4f9d89021a3a7a9cc6f1ea6339a77bc4d70b663bba382c31f00b201743828d910e821d1c76f87530e12128c1e7859b0b6609040f880a5015205d403f80e518be3bd46964705863e017469284a3020e339c3828f5318dd1c1602e807f1276016407480e701461b6c76f874f0e0a0f3c77b81748eab1d541e84f9b87d20d0a7b6c4d90a493dae063836b007a3dac6ca807b00ca3e7a7b5c0c700ba3dac1d981911b1d3dae063836b007a01ec03281911b1e36946904ef989ae16cc2924da5882624ea063c05d00d20d6c0638ca71ade35cc6b68cb99e7a128c6b38c671cea3daa063c35b00d201740638cb5195a140426d8f3d1892367c72e87870a4a169c65c8d8d8a2e39a2063c15106b601a402e80591b1a031c6e18da10646339479e8c7300fe367c0188da70e6634a436d8f6d000d33961da8e690a2e371a063c06900ba33940638f4100d23cf402c81511b4a3be46958ced1f5231d277cc0590a023be27c8c10718a13be67c884db063e3be27c8cf311f393be63998e5d0db61e1c292859b048207c40548cef825a050a063c0691e8201a479e832300b2054477c83b51b9639a428b8cef18ee00cc798807f018d3be679e805902a23e1c28084db1e7a369c18f807b18a2003479880f90e66397409686db0f0e3be40544f879f5631d26d3c32300fe367c0188fa10e6536961da8e690a2e33bc0838d2e99cb0d6c034805d1b4633940348f9100d23cf4636807f0a02016403d800d01f203f4096826101461b6c76f87850e0a05d40f881ff1b4e0c7c120859b0b92149426b8da49b1b01640a8835b00d201747cd8f5b1b1a3e1c79e8c751f563e9c6954fab80623e8c1f483f119da00e41c94fa3864601fc1c48fa11f453e1e03d803909b614040c88ce31e6239743c38f869f5300cc03f83891f4936366d181911b193e9e03f803107123e947a08cec9f4b0c8c05e83f1000e3e8e399833299cb3d046728d229f431b6c00380a31e4302ec7904f9f821a34aa7cecd9f18a13e6e1da8dcb1cd2145c0c88d989f3319a46bc4f97822632526b9c3b51cd2145c6b9409586fe0e1c04a8f9583c237127c9c12d0145372e1da8e690a2e372a063c733018e001a7c8c3b51cd2145c6d34efb80fe00c477d4d27814a349c1994f819f02338c0838d929f1f34946918c5f0766016c03f83891e133c240524ce599ca041c6d04d9f8062367a0eec64f0ce232f413481dc9f1b138419b4f8b81c202827c4c4a307953e1e2dd85249f0b36040838ce09f07360420a8d8a9f0304140868cea9eff14042858dae9efb04346d64f7b9a4234740c48d1e9ef310646e44d339a5210446994f779a3a34ac0c68d1e9eeb11542554f578a1e19b47ab479b8f3636546b2818d1af13bee77d8d9e9ee712b419a4f7180ce1e526dac413082a36d27b5c0311b3e0f2c7b3c7530e6d3d9662f841318e53d6e6c98dc3032235b26d9c3b5076636ca7a8cb0b161a119a7a7c3b300b63ae4788827f0a2605ec0f880a90dba3b7c72e87411d6e12b42838da918f63d161c483349e23016c1d98c671ace39d403f80a31e131b7476f8e5d0e823c0e19a84ad1d6d3a366be8caf18de01fc1308d691e0601640fa827b014236d476f85091d193c0e6b48d8f031235f277dc0070e653b2e69380a29d73016c6c887411dbe028c054807f03ea31a274ccdaf1ad206346be4e8d8e0a05d273acc670712359a6e0cd8d071231aa6dbcdb71ad536fe27f8eb68eab1d543c44dbb89fe16fc75b8db79d560f3a6d5c5bf0b5e372a6cfc3891d3d1eee33f85eb0cf91ece6d6811319cd1ebe01683f107120cca3d6c02d0d891eae72686428f4f143473947a587660ec465c479b8f36360c0c48d6e8f3706440d18d628f2b08343c1c51902f51dde13080fa8eeb14747654771807e3c0a398c06b1ce91cae031807a8513168c6dd4163864a0a2204dc3c10135053e0a7816286630c8c198433386460cca19cc323067105d60a88174869b0c941a64349864a0d2237fc7310dfd1bce39886f28d971cac36547458eee1d123a4c79b0e911c6e3d5871a8d7f1ecc35f42b98f660ae2392c7bb0e491c763dd871c8edf1e543d347538f4a1d4a36bc7af0dad001e3d68006896b1e0c25a44498eea1122392c76f08911afe3b8844885731c9415c40078d7e001a365c6cb000d3646285806107663ada3b4c05b0ed135fe0328f3c82df055c0b74d6b80c23ae234ac6810d2932c624b8e988e7701c474640c3823e030a2fbc6830bed06de0ad81b682f705640bd417982b205e21bec32b06f9))) (q (q (ReplayFast.packedGroup 6 0x36d469240959b5a0d846e1407d9caa149202cc05919660164653805d012a038c657850b00fa32a42e0818d196a0d9c65681df0f4a128c259864f018e32dc1c384df07a21d443a78e5d1d460cc4218834c896717040c68cb506ce32b40ef87a50946142c0c48cab09660d343a087430ea61db41e88441070e0fbc65b8cbb0ce6031a259c4130822327c65e867104f60ab20efc4a31b6d03ae28a87aa81c732a41b0818d196901660718d6d00ba02540718d6300b20ecc0758da51a3903ae0328d7f03be0d9c0758d6e83bf319c02d83b31ace39d40188f11025a3b4466f83f11f460ccc2598eb081d7016c1d984ff0b7e3adc3a0875309460f3a071c05900b601741d9850b1b221d043a38edf0e1203ac0fa80a902ea038c0ef80e51a51077e02c805d1b2203ac3a0875303be0ecc21f85c1079d077e02c805b00ba36443a387090a1603ac0fa817507661d0476f80a901ca016402d805d1b221d1c384850b01d607d41d987411dbe029400080e303be0d9c39f8e5d012a3dec6918ee91a6219cc4a04669820e00dc79e8dc119c103ae02c809500ba03ac68f8d81082612b61d9893a83bf016402e8d910e8e1c243a08edf0a16016c1d9809503be07d4054817501c603947bb41df812a360404a805900ba360c1a280eb1eee06446bc836b03be196c3318d8b1b123cec7c241df807a104c6c88ea30f0a1d0c3b6850b07663be46c284ef0946077c220837f1f3503ae6c8873f02a2016c1d9832500ca35fc75c8c69025a01fc76880f919c202ec3d640e381c602a202cc09500ba01646b18d6906c201a41ad8d731ade3cf46b385bf1cea319c1e68f671b3d028626f807f0062070c0458e630669016602e80950cd236b402c801500120194692810701a6339a02cc6691d320d9c6ce83231b5a35f40fa805902a23cf4637807f00620e2435c8d250b82128c1e887510e9e397436286db0b2a0cd405084ad01d605d235ccc6f071200c403f83230d72339c1f883330e661b6c0038f2101411ae676880bf025a3a3407e466986c201a41ad8f3d0cd2370c0c68d808cd301a4334818d03ea01646e58da318ea01fc0188389014a1b7436d86d70e9e022c11983cc8cd301a46c18d7b18d214043338d831b3e39743c384db0a4a169c6c68d8681c704b43bb8174818f143427285c50a69025606380951966193c3348f351955025602e80e306c20d9c04a8d691ada359c1d9805b0f5e347420983490e7e1d0472e8edf0ea633a463380371e7a004c00a810719be024c06a809106fe0fa40f0833109be35c20eec4131a390256071836706c2031c02e805903ba36b46d083b31b221d0476f875319d231cc01b8f3d002602546c8874107661d4c0ef86b90799077602c81dd00ba0ecc6c8873f1cba1d043a98edf06ce2c346748705087e077c1bf8d2d006e3cf400980928e0b01640328d7f0e4e0034013803901f204b463b80a883bb0d8432786691e6a363a071c0c703ba1c146b68d6f068a193c32d866301c60dac6bb8d75063e3cec79c8cdf020e3472382c7051b86193c79a81911b251c161a2864f06d600f439386671a56043479a8d9483bb01740ee8d6f1ad235b4034835b1ae632e20eec05d018e33b46248dc303ba36b40348ce483bb07746948dad00d23cf43828c72989335fc6244ced80b2054402e86671b5e01a41ad8dcb1e7a01ec6d18c751f0e009c01c807f071234ac7d28cec81c735bc0718d6c9b4f3d9c1e64c499ada0774032805902a2370c6398dad19ca369a0eecdad06b63682071c66b1ac9031e02e80c706c20d9c0718ca7196632bc656807d0a16312464f8413069a1d0c3b7810d19563cd40ee86731975312628580651afe1c9c624800d004e00e41c480fd192a09841f883330e66165475181751ad607c43d2850d0b9a164c76b8241047e14fc18e81ec83bf35ac75583ca81c7031c1b3836100ba038c6b48d6d1ace0ecc02d87af1a3a104c1a487411dbe1d4c6748c67006e3cf4009810d1aca0c7c0a6814303be024a3d7c0651afe1c9c006802701f204b478840e3818e017402c80e30766364439f87411cba3b7c3a98ed30f5e33a463980371e7a35fc00980151a52025477a80d501220fa40f08dc506613bd66758ef50066174c19a8dc589be371277acceb1f0200cc18f83350486137c7ca4dc1802a034a3d7c05d00b2364439f8e5d0e823b7c3a98ed306ce0ecc2858dc100ba0ecc67487af007201ec0098d2d01260dfc7c44d2d9eca24ea3d7c05d0f5e3694667803307e20ccc1bf838701fe078469647af9f221eba6e0c7470e121d043a98edf0e7e397402c80651afe1c9c0068027007203f4130817518ef07fc7748ce918a231e463b83f109ce173475283330ce6044c6e047af98be1ebc6674ed380ba36443a08edf00b22c361b38da100ba0ecc5868da51a452c360328d7f0e4e31b4006807f1f2603e2071c0c706c236b407180371afe349479e8013002a3df46c7831f020e339c06a8093029a050c241849d0955077e24e847f0955038e063836106ce36741918dad00b2054402e8c6f00fe00c41c481df1a4a2c3418f80e31b6617341218241037207c404586d50db63e2c00340e39a4a017449d84a307961d4407186c4961b34940868d8e83bf0e24018807f00b205440328727001a00e407c8ce7025a0fc41998fa30e661cdc6d986db0db2) (ReplayFast.packedGroup 6 0x9c40eb82d703a614fc0db4a7d8efa083405b877c8973132425c861e8fab011415747b380d63c5a3d6c4e31e891eae1bc85428f4b04dc0358ec08efb38cc10387a51c62001c62387ab1bce06146e680450ef91dde0038777188d1eae0038c470d8f1b1c0038c470696382c08a8e2c8f4b00240038c470326069c0d2819f1bce382c6ff8dcd008a010468c8c910f4a386c02a87ab1abe09dc0bb81f10416333403f8efe8f57001c0818c468f4b001c62381a71c16064c6f38f5d0206357a103c007188e081c71887831b9a06140cd8de71c160d2c363c6c71abd1e0e275816c8efb34643bbc1111c59081e0038c4717ee2fd40c981a7034a067c6f38e0b1bfe3734103801500e2357c08180d31a31081e0eb8207096e05b20ebc1d702cd1b8628f817a8d8f042c71646c38942053226ac03b02d50abe27a816c83bf019c07741d589d605aa016c3b31b75001e016800680af0fc419b402d805a37fc02b8dcd02fb00ec3934057833206040ca8e311bce0d2c705400780ae386c034800702f9015e0ea8e2d068a10a40168dff03be38c402b818d1bcd015e6af8413199a015c0ef8e3109fe0d3439f8e5d00ce0abc71383651c1a3cc47a08d18855f357c20984ad1999077e6af8413199a0da42568e2683ab001c6488149806e1caa003c007199a018c043802d1bfe052470d835b06c20d7c7068e311c4e03742df8389126617740c680bb1bcd05267168d5f000e33341a2805f082610a40ea8e3109fe0524776834c83ab021c1b383691c1a389c06e8389125d0526031802d1bfe06340cc8de71b9a02ec7488e331c6a16a43318f6c800f357c716807f000e04b40a48f4100ae00b46ff806900ce386c6f384130a1607d4363834c829305246af4007805a37fc03f8d5f00ae38b40038e1b0852104c45f810701c234640ea86c31e26379a0eac039005e00c46e68e0d09ee05b2003c08706b60d841af8e0d1c62389c06e832300620e246cf87d511721ccc07080068293041c68c402d83aa379c7b88e3300ce077c66682af1c36016c3b483b70e7e1d0472e8edf09aa324403f802d1c4e02940f88e8b1c62367c3d68e0c805b38b40ea8de706ca38340a48d1909aa324401681df199a3dc471982af1c361da439f8e5d1dc60da471844d583aa379c1d7c0671e790abe0ea8de700ce05f41af81d51bce3dc471981491a32077c6668e27076a0d6c1b08e0d1c5a38c479883890b4e369a0eace2d029234640ef8ccd03aa38c41b38e0d00660fc41b483611c4e386c6c8873f1cba0cdc19984d509c60e246e68c910076083e0ec816a83ab38b40a48d19030e373401d8727020e357a05ec0bd00fe00b419281d501290526716803902921c9c6af4149807210346f3820f1c3601a41b081491c61083e01c840d1bce142c1d780950e8e1c243a1876d00f6005418f80df068a10a420981df199a015c370820f02ea07c40ff82411c660f642e68e271c620ecc0c3866713da37347488674841f128401c8261055e193c10746e1875e0c7c0a643af821a382a0efc06303be018c03d83af1bce018c0058027007600e46e68d1909c6061c718836106d238b470d8e2707e20cdc3998ea31ad60ec405982111c650ebe031820b16210ea603180ee83bf31c4706417d9e7a32420a4c1871b9a03be01d807a81bb0ea422783ae8177085c3c140a79a66104c7bc409580be3d8202cc60b09a50006000805903be32bc0538c9f00be32cc20987771ce232f40b187430dc21db404a8a7d14f6019c28c817d1e1a09840838c9500720c6c06e82b107d2034c3278441017612840a480ee8eef00040538c9f1966043465540a7800201640338cb30eee0d2c0538caa8e0b179c77486330ede1ce2053cf411f2d025602e87a51275000602c877700ce3cf4289817b03e20d9c1b0805d012a0ecc02d80a70e0a1df40008c7300fe0e240188f088003019c289817b03e23cf41d9877d00b61eac7b28c5f149a293c1a4873f0e82397476f80a500023ba463c810d18d619cc0be831b05611eae02d83b300fe00c40528f8f1dbe104c3a083488efb016c65b87ab1e920d22382c0a7012a016c02e83b300b21ddc0338f3d0a2605ec0f8877d0766016c38287411dbe029403f8d2c814f025402d805d076601643bb80671e7a144c0bd81f106ce0d2c13f87b31e0a029c6398dc900fe141c7a640a780b60ecc6368b0d1da204b40538f4f1dbe00c43a08f0718f52c36586805b076601fc01880a5195a3b7c1f887411e0e33ca636c05b18da36a403f8f4b1e0d1ece02c877700ce144c13f834b012a016c02e83b31e7a05ec0f887b30efb371c3be8c72961b31ac0898c508f670ecc49d8411161a366a3bec76900fe3d2a04ac0590eee019c79e851306ce0d8402e8d9d18de0e2404a877d1e0a35f40508f1f1b6102561b383611b3a148c04a80671e7a31bc018805d0a2605ec0f887b31a4a015c65683f11e26339a3d9c0670696363c7a087b29973104c6904cb79b42104c6914cad80fe0e246934c7780620e241e687510e9e39747518f0298eb016c3b481f91e9531262df85a71b0d2c3614f88fa8f5f0dac3d6c03d08191eae6918c6d00ae3d62054c1b309a5029e0548005014d1df67338db28eef016403381df0ef91c1602d87690692104c69746db9d563ada35cceef1d6d12ce200834283bf01640338e6681c7)) (q (ReplayFast.packedGroup 6 0xb0422d84530a6612ac25189e10d2e1a7c5b88d2113c50ce60a780a10a220db20a7c0a116ba2d4401c8aaf14aa114c23083f1080a0da45ac8ea1071224b2050c049007a011c5808a17155e066c0c28b4d164e0d2c56a810716b9012e3e580a100962d4401e8a17008e053a025c0a114aa2d943e5804b038a2c0401d8045142e053e557811116b9012e2298465065e0eb40508a5516ca0e3c3e582c105a207ac0258045155e032c4b9404b865e028452a8b65071e137c3e58b01029e285c0258339142e2c040cd8b4c867304740c28b271a522b540858b5c829f2c040138039155e032c0a787011cfa033419c40a18f960b0416881eb08ca114c0508a7112fe0eb45d08a5d146600ec41c8b191c7a2f141b4819917c138f61c488ce9c63394c54b4a5d81420b0416881eb14ba37fe0d28be094bb065c4c48b1892ff012401e8b19032e28ca404c11117a502863e582c105a207ac2328453014229740e1897f007a0eb47188dff10120da40cc8b9c9c63070c1c788ce9c4f01fc045497f8f96028416082d103d629744bf846508a638c4197838f075a389a718cdff143e0d8c0cc8a2e9c4f1f2c05082c105a207ac52e81c3119d25fe51581c305820b440f5846508b6114c1d58a27071612ac251897e901320244674a5d88ca114c500803d007600e41d68839149a066453683691012291c52e845308c229a420283f112f5028605081a505820b440f581971c4d02863e58e31014206947298a92814306940508b9d009238d60cb8b149c670e3c19a4e31832e38c403c8e0d05820b440f589889c63068416082d103d626245828e2d86962b3c0858b1281430e3c0504e27949a2624536478f8f1e39f419a4dff9bfe012401e8a0e9bff287c01d8b089bcf394c10f4dcd84ee3b725cbc11f023a043c0818b05159e09dc07b4a65808e2aa2525ca0f1c1a06940bd85131629290e5238103149520e641c8de714e120e60df81c31631204640881f903ea2d12408c46508b6114c2308a7f03ee2a6a407c121023a02e23e5c2c105a207ac232811f08a604843e58b6514aa2044580880f075620e41d6480f9602071408f8121101e0e2c1c78b5916a220e6193802502b22c9c1b28815830a285a408ca5516ca119408f84530242055c3d08025075a2d441c787d88fe7047c09088108f9737fc16082d103d61f2c08f81210fe607040e18a4d02ae2054012482d8766373240ac1c30242047c0e08a4d0f42114c23283ad14a20b441648e530432290c40a81f50aa220b240aca5105a20b0416484530432290c0fa8e5f107120460b58157097a00923f9c2c105a207ac3e58dff1c4e114c23283ad1ca61fca407c11f0242203c4088024901320241c5838714b92026532838f172d1fce168811f0592048408e821910121fcc01288130fe238b440747f3823a205440887f31c5b027c544838f1485389e16082d103d6047c09083270f92009270dce0b06ce38367068181032e284a706cafd0316283a705ce0b0332063457e4e0b962a060459e4dff85820b440f587cb023e04845a08dff004a055c7054dff85820b440f587cb168237fc705c181163137fe25e816a8f97047c0908159004a12f46ff8a710f9605ac58c47cb837e1f2a6ffcdff03821f2a6ffc4bd1bfe070c3e54dff82d62932404c11f0242202440380249bcf07045264dcd9ca6290a2b3c0890251156e2ad856709a536ee1e0846d011204a462f8dba9b9713bc27684029b93127c31e80f5084d371e2378c7281e703c407980249b8b123c23786be9b830f842024dbb88da0e526dac5650ab2134a6d9c4c3096e187a159c37506da144473441d18a520d3c1b541cb83a20acc0e54db18b8e3ca26d4c3df08660fe2223c4c90c410e0627a816a84bb0adc12e4221888e0e041fb421d84420b1c10e4da78a8a397a6d1c56b0749081604f8587040936862408e5e9b3b161c721869c9aef14740bc4d738c06096a6b3c2ef1cbd357e2268426826b12641818631026934ce03681769a630b840b082a104bd34be278816a9a3b0b9c63786030de61edc68e4d2d8376095a694c27700e239ba09ac0ed0d3a38f409a4d278e2a0812692c4f102d11c5637e87148e1f34743da812a8da31c3c368812a9a4706a411581cc9a4315647494d1d8aa211dc3464259856e06ec12c439586ee0e5268cc5690aba134a66fc2f119bd33ce1a2842299db18f42134ce988ae0eaa673c2f109021a4a672c7210df1337e2408c9e999b01b410f4cbd830a374a3aec6f30eb932ee24b809f026932de0f28cb389e205b2657c3e1084932b60b9826c87770ddc1dd4cab80da009264fc56d1cbd325673b83ba99231c4c1014c7b8a2a190a639c0cb024d0e462a2839098e3093439141cf849a073a637c2e108e20224068812a98db144c0bc4c5f8e921bba3b1c7630f85311e27a816897ef0df42334bf58dd61b92588c04502cd262627581688eef262404489d289ab13ac26a46c780d6390210ac3df0429081e1fa8f8c817701b405d4007800e311c0db8de70d8e061410380451b991b1e3bb8d18836f001c62381b70d8e38c2586c0450f0529f616b877d8bde092a0dbc1b70ef913de27b804902d91df60038c47034a37fa20fc41f1cd1075e12584bb02d906de3be8519000e311c5fb8bf5041a05ec0bc8013001229f42e68e31034e067c7058dcd04ea) (ReplayFast.packedGroup 6 0x1d3c1d98a05042e284c2e0887714fe39023a7c5c50b82274a257ca230062048408e8a370b5e0ec42818b6d0fe628143a8874f017239743c881f1095e0cd240cc05105820b440af81e5140200bc0df881114462064532ca370762234240cc2c105a2057c0f28a01005e06fc025897f062620446f3811f024217143ce8ea1064e0cfc40c802492fb065c7a84051805e0c4c408811f024201440cb8a4b14990146017819700a120662e0881c80a30144017831312fe20446f3846505a2047c160845b08a611840908ab903ca3d447068e9902b20d2c7928acf085a2c8c20c881912fa2e5c0128a651d412ae6189881115712c2e29d850d0b8a163a55acdb115692ae6090811f14971e841b647f38b5e0ec41e64051805e06fc0dc831312fe20446f38a4b00aa014c0288b3316162b843f9834b008a2de40878ab8949700bc0df831312fe20446f3818b0342292c5998b0b16f20d2c5868ae102062ae2525c02f046606840c581bf062625fc4088de70096047c0908a4b079a1d3c7518eb709f2140c75883270f422bf458e8e631609292e017818b037e047c09083b107663ac43d08afd163a292c10b8a7a9d630c4c408836c9d1b0d2c57840c99cba1b1406483329bcf28bc08f8121032e2c543d0836e902300bc4bf8de7145e048408f8329102205640128197162a01145618e8d0242047c1948159004a065c58a804515863d740878b829d1b040c57445f78c1617da731c15914fd379e408831308b611841ac8de71eba3c9421382b29bcf0c4c16082c90642114c22d84ab136b04740a34997960a04545894811936a284c1898a2714022044288804b065200bc23282d1023e0b242298461024206247068a1b02ae1e8458683a7143e28242028a2b07120fc453f821b146e07dc4cb4a7f89ca0b3c230853b018e134c33986710bed26d6408802f031638345868aad02222ce24d1c60b0d2520464bf8810862725fc0178313145e268c4da8e8d0652047c0908159004a011471a49b592fe0c4c5178ac302222f3a4d1c97f062626d416882c91762379c4bf8313136a2f94536802f024204745b680b9152520465178e8d005d0c4e4da802f00960b4416084e50ba220440f28a7f1402268c1ae8a23146e140c090811f0f42287c01882d105820b2429a8b6d14562814407821b1e1a09847318a3f04fe19c431e8a0d0642286c20985ad0626273a731c5350c9e10443828a3b1cc61f5450d81131411268e51b8121023e1e8416882c90a261444287814f1426086c02281f7141228fc5118a1f08b6114c2308a2b084610141f88411134529fe0178e53136a3ac4289851114fd3ac60178e5305a226d4164821f06ba05ec53fc18b14a22d145998b6d14fd20464da8e53005e0b44164821f009617447588e8b10213ac6463823311dd3a660cb81a11609398e3398534936b012c29d85c71cea012c4da897f005e398c5174381808a0e02731c1971a4a2c52721c01109a526d6025897f005e26d47318e430a323a360c58b3c9cef171c76b4e639cc6012a73ac50d0b1d398e2868e438b8e39ca4dac02f12fe012c29d85c705820b440f284f10242047c3d0815708a6118450f8a2f0a1a0d745158e63004a134c0228a09080a14d41f88e751426390c5158a2308b611844da4e759456288c22d84611e1a18dc4daca3f0846104406589b49ccf00440b64e63802232ca721c6711c83062450d4e3d8112231a6d8c10315b925fe01781a512fd31d628b858e93c713bc4f14a898766394c54444c9899215fa4bfc97f14552db603f83b718e925fe017811f024225fc5b68a1f0f4234860cc8a0e96db06940174a5d808e188a4f1c39d1b6125fe0178667034a25fa4efc11f008a03524bfc1a309b6280450d8031033206345078a1312fe3cc47748a090faa28ea4bfcf25147e13f422d84610e66397475187870a4a16a451b85190e76283421380951cd2288a444c53b1d6500be01782c105920474190814290e70c9c1948370805f00bc5b0811f023a21cc07c80f704ee09ec593897f08c2116c2118329023e0484012815713bd21ce5ae8ad510e622244f0c11f01a5277e0c38b0090e721cc5ae497f830e064c580803b142d21ce56a8873007222260838aae90e72b540858a1690732c040c38b26814301ec1b7402f94aa119408f8453024202840178025064e2d4441c8b59074e0e245ae8b5908b6114c25584a310e520e6090811f014200bc012814f009613942e8853506d2285c5ae87ad022a2d323d6cb5d06522d541938b5108b6114c23086730ce22db42018b7108460fbc2088888805f00bc5ae43398c261a4a017c339142e00bc1b08b54805f0ce450b8a5502ae2c0401788390e660d9c5a887ad06d22d6241cc159164e018428581571602047c08e8ea3012a3c1c1a68ad516e2103c080827b03062d3219cc157160205640c28b26829f047c0908f008143012c52a814f01420ce450b47018552050a19cc5d106720d745aa8e5300aa2a0c03f8e7315060b441648b69043e3bfc0bd81ff164d0ce616882c90a1a144c2888b69164e086c5aa8053101e2a0c03f81ff1dfd02860508b51029e285c5ae800f0022012c2728a5516b23a841c483390e02171429d80c709a615e432785e50d0e182c5b687cb89c23cca380cb690e022d645ae845b08a612ac25185ab13bd1c065b48b5916ba)))) (q (q (ReplayFast.packedGroup 6 0x28c5a0802914e20efc06481d903162d92051c02914e201041df80a300ce03240ec8b650f0637fc51940c9808211942298121013205bc1d240a3805229c40908041077e114c232811f00971e841d28ec48053021c0148a970146012c5a040a3814628cc0b880c900522a5c4088b0d158e0e04035810315d90e060148e308193028c5198b19019202be0cf8be08097048408e806d0096082c05740b9841602e2064c029152e021c0648b4102fe01b401740c99632028c0c28a32814700a43ce8a9680530efc2328453010e0eac08f8121005228cc0518b4101920ecc5da832900d20d6c5d0836107122f841c087d700490e0601d8818819300a4519845b08c203240348065176a2bb42128da517a503260148a33077e11942298087075603245d081b7871224aa064c08705a2047c160812108721e8443481ed0112204a051c02914660efc2328453010e0eac0ac80670872012c5d08f7107122fb41da892a80530efc2328453010e0eac16882c1101200a401781eb00ea16b45da4029901200a4027807f077e119422980870756028c5c381b717da0ed436e8e5d0dae1b2c4b18ba106460e2443383350116138406481b917e20e045634963823e04843d0807111032f4c416c10b15d91b2e0cd8b18836f028c5c388090f2a01c40848aec81472024014807f12c606dc58c80a3041a1b2c37083251769028e404802900fe2fb40cf8be1095e2ed419280a2895f0d2c289845b08c201d425741b780fe20244b1802908b6118441686cb17da028c070cf5d00ea147c25740a3876a013c5da8eff0ed207c43a08f6f1dbe06dc05180e115da1b16038827702ed038622d846101be1064070842d11021b12365c04f08b6118408e8519041a1cec3708f6f15da10b45da81b70766058c20c874712d6220407086ca92c7013c39f86dd17da1464106873b0dc23dbc5768bb502c606da36ec73f0dba013c1da80a503e21b843b48bb4905b0c8c27b8ba090132d04408818516322c344048ac68b5b0ecc2d64819830e2c62099c499026520465a0819317c1203e7b383348173048408e806d01711fce2928e551b3d1e760318e528f232bc40858bd68eef0ed41d98bb88dc301d437046d59e4a109a2d6c8d1011224aa256c11d02850d0608e8144829f00bc0048a17029e2814036834105820b442568a170daa1ddc2d68a368eef0d04017814f140a01b45098a1703121d4450d46d5868200bc0a78a0500de01b403584e51426288c50b800905a20b24706818902d6286c3a88a37043607dc36a850f0ce214d42e8856d144e0ec46db86a313411d4600b80190a1a29fa1a0c02f029e281450b8341145d1b565068a131446116c16482cf08c228fc145842d083209a44ca434180da0634509414f942e00bc0a78a2300ea284c1a0818d145d0d0650b802f029e288c03a807305a2283400482c1068207945868a2b0b8f041c50444ad83d60d060ea8e0c829f28ac1a2802f08b611840a78a1300e228342128413068212b45134341805e053c5098071141a104c22d8461068a10945008a1705a20b0408e834103e207e451b85c703d628cc0e18963013e26122e3c5191ced164e29d851905920b3c2728e63018e3acc31b8284868300bc0a78a1300e2283422d8461068a10941a085930826280450b82d1058207ac51981c311a9164e168809d0592087c01780711402285c02680090b8e164c0df8d2f141d164e4f18a0d08260d142c9879d06e1171e168802f00120b0465b459386fe0e7450f80311c4e1b5436c8ea30e6e3dcc1a64341805e01c4506841308b611841a2842511d5053e50b802f001205c4706818d0f0628ba028c107155900be0288341007200ec0a78593005e04740d181991c162c145548b131b9a041c567434180f601420a7c051068210e40a743418b2600bc0ab81591c15053e2c98b9d029e00bc02883410096171c168811f0582114c23081211e822f3c2028ac307e225243ef8233004a234c01d81e4829f164c028802f00961d44729859317ca00bc16882c9043e2a4c0fc859317ca29b4028802f05a20b0440786e102f62a4c5d8814f076e00ec0f28b15037e25ba3a8ce0b09e21d3e01d816c8b270d041b48050895f3c942138e68800b0e240024439823e0484193803d00490d0622d8453023a0c4e255814480a30c4c0288a27005e204408f8121032e292c02e405180a220441a08439095e0e244168a60895f2a245c9443980a212bc1a0802f06260dfc4bf88111bce012c23282d1023e0b0422d845308c204843d081e50f3a25f41d88438868312bc4088341005e0c4c4bf8de70316065c0d08a51149a2964586834b14850d062578051005e25fc18988111bce0e241a0818b032e06845978b0916ea2c341a58ab4868312bc017831300a20dfc4bf88111bce012c168811f058204843d081e50f3a0d043bb85af0873065c58e434186fe1e74090811f0f420d040df8b1d0d2e383474c8f2516450d06090811f0f420c9c22d84531026009429983410956262c4c18197130e10e458944af80a20dfc017897f062620446f3804b05a2047c16081211402288c1c48a1f0f420794507879d037e2992028c04b005e25fc18988111bce119408f8453024201445008819141e1e841d38a1f0b2612ba002c031079a31dc3a880050dae022a2c9c50d0b8a14ec0ab8a230b26) (q (ReplayFast.packedGroup 6 0x66c0f0832900ea39a405184271b9a1a5c5c841e1823e116c230811d0846078403880f883c3009c0f08bad02162b820f0c4e50ba6144c29a80270172066c16781e10d2e2a820f0c509076e0474380890c82430784090809700860e7c1b642cf8a26009c1308f0d00e20b3c29b8bdd02162be229bc4e50ba6009c28982611e1a01c40db82990a132b640858b7e859f09842898179041a3c3403880270d2e1e42013c0510ba6139416781b7147e009c284875110110b3e0138051059e2834038827f147e14267828808859f014450d810d1455009e0288a2b0a6e28342e380510a6e28345098a2b0ba6139422d82c9059e118436e879d036e109c1458a3f0a1209a420a89c1004e1b5c3a88a370b0626ea013c0510ba613940db8a3f1456009c0238a1f0e120ab229bc051142614dc304879d0dbb0114057460980a228ac2e984e5023e116c230811d036e2c3451f8a0f0a12182413086dd143e278401a800901f2103c21185110a6a1c2632786730e0a28ea36ec11f008e034a304c45b08c2047473780fb00e6108a29bc051142628ac2e982c108a6118450485370c121e7450786dd1476101c1f98255136e1a4c35089b88dbb014427281b7147e1424515845b08c219cc1ac80c71446108c1b18a3700c210445138f0707621d1c4f689eb0b0a1c2431481748c130124057453780a2282451585d3143e14dc30481131435182602884e5036e19cc51f80c7101114de0288a2b14120fc40198323142605442e984e51476138477487330e721e7c36e81b7147e142475e85e70c12181436082550d0e14dc3d08a0e8dbb01443ce843983b62622189c0290b5a0144408843906261b7221cca1b087228ba408c051015e01144088a1b1412044c515481190222f3c08a8b829023069c558811116fd202634b8a368f3b1e745078a130306286a090c1211d95138e5a28185163912b627184ad145d1e860ed857a8f3b1e740cd818f15f91e76595818516091b765c1819f16090c4e0d3831289c7138c59e81851629138e0c9819f15f912b65098187141d10e60ce81a7141d0c4e517819b1629078e27881e302d5014618984ad00ca014408f845b08a604746bf802f01f203240a284ab087209fc36e44ad80a2138c01c83130959138e18984e28daf047c090885510ae0092189c45b08a604741b4831289c7014436b84e28dbb1b745c18b1503062cf236ec6dd033a064457e46dd960a061c59546d78dae1b743bbcad91562041c5bf46dd80760674567810515511b5e5748ac3020a2e0a271c051095b138c5c184ad01922c540c1840d167912b60288b83095a2d840c48b3c89c7014427184ad0dae2c9c0c88b4c8daf068c0c68b2a895b019c25644e380a20324271819d030e103459544e3960a06442068afc80a30b44164845308c201442d684e300c6019c034806504322b4456a8a7715c206340c081f515d22b3c3a88b0d1d222bc41b38aa515ea102c1db8add0d970fd44cd44e38b5a12b679e802e8873116c230835f084506de3388f46819300ec05740bd8ba613942be405180a200dc00484ad063e00ba028c5ad196602f421c807b00c6019c03481b70192037c22d8461084a27840288181000103263a884e500d2019c031812101921b2c338850f0a6a3b142b78090887332cc36b843902b2138a36bc06709c51b2e22d80df08c210b416482d104322d645418b55164e2da45b8877703fe10644ce41b79c1606da271c3671c3606de41c8b608193119422983a7005e018c0348b59150629545a88b55076606da05ec07b06d20d7c026806300ce278402880c909e202bc0b581e3017a2b0c0838bce817b0544280818d150629545ae8b55017a2aba064c0c9020e2c4c0c38bce81932b0c0c38aa8815f076c697405180a22ce2014c11d00522f140578ba10d962c6401a84e3019228cc1b4835f17a62f845da84ff030e06745a08b870dae2bb404a873f1cba015c563803913c11b5e6e6872681932f4c4168079019202bc1b886cb163206140cd8b4106962e1a064c0c90d972f4c36b803b1466011436546d78dae2f8458686d717c200a45e28bd306d21b2c51946d7815e114c23086dd0806277c0148bc50dae28cc5e980af17420d7c5da84ff09b6055c08f8121158e00cc02b87331d4602545768065004a12f40b646dd8dae3a4451946d782ae047c09086d7176a0ca40128bd300e620b236bc0790a4602bc1a28370815f00a45e2836514662f4c05786cb82222b1a057c0af163201244f040af80522f141b28a3306c602ba2d6c11d058912be464808911f10e0616882c10242024c04b804103cd012e111823e80530e04014804b16320d9c5f085ad0872019c25745ad870200a41b38be100962c640ac84af830e2d021c0ca3300962c641c08b87030a067c5a08be10a261cec4404381870228ca051c11f0242056403a80248053012c0148a71077e0b4416080a3077e114c23283a5005229c409084af006e024a257c11d14660e041628b868703012c36540c9963206140cf819b16822f842578b868147079c23284530242025c04880430749012e0148a71077e119408f84530242010402580c9176a028c5a0802914e20b441648381152e0ecc2d68b6504323aba2d6c041024216b21c0c02914e20104090838116ca16b60ec80908703018c51980a303162d02064c0691466) (ReplayFast.packedGroup 6 0x91c14988388d1b0b943464b4189863bc259ec71904b52ce6149825a849b1c2c15c824d0391268e17889a296670bc416b4b2f83f61c8a595c4f10af129fe1718a7f152d02ce00d801501652c9e78d84b284df0a4c1374b238dd612ca58ece5709651bc612386f096330b8c0658a93952612ca554c2e3152e395c55445f58bea0f941254b158ada29dc3484b1384920a0a36fc67d0dbe19fa584c01b001a024a51fc491147d02b6056869c960b17e43464b01893e3b920b4c2f102d12be618482ad06412bd615483208673121419c4ac7856e09145634a7f81a229fa578c01d001e02422afc4870abd2bb62a28d6695d31214349457185de1a4a2afc5710c221a3a02cc4870d2a1a4c2af857100b12b8628884d295bb184c34749c1801202ca3d5c30d1381118669187ab08c12b5612386f108c1285e50b86ec95a31ba437687230e3634b20ddc1bb0e452b1e141817104052b0e0d58e471573079c0208782956b067c6f44aaf89ce14d4261861a955303446b94aa188f612ca54bc2e308ea0344093453785f614da549c6ed0e36095a544c2391cf12a0e38d86f894ff395c12d4a7b801a005403d46158c2a134a4b1c47b05d6258c0944a7783d6079c538c041055d29b600e800f012529ae16e81c881ab002406a4a6989320c0c0984133860604ca3b3c6f30ecd299651e8689146929861a7837294b30f8452ac33b1cd929460ad8159043529366f58d79038a31fa525cce504d5014610f80510435290e278857a947f18c434e4a3b8d0a3c6251bc3e109060cec2014a3389ca14d4260857a945f087c10c8a2b8a323c32513cf3d006e004c0484a238bf61b0250fc3e508cd286e37c8a178dce046242ac30d10a9284e03980fc941f10f41538cc2873f124c219839e941b11dc2a5868c941312546ce4a058df21b9c08b4a018f861a724fdc7ab039927b614b83148087010c76a49eb893e04fa4f1c5330cfd27861538c4c93bf14cc33e49c1893e03d409f41c78f56071a4ddc19d1ba5258e3798962937330a460c819d1859268622f84510809072e377870d039526761a7842893372fd408d499588ea26524c5c98b1b0632f461b498b9316064c0cf8d62932f11d416f8995819a049a4c5cc1b030e309a4c3c307046a0c82433c4c50996163a011c0110046035233bc8670ced26167a08039002a03524c1c14506120c822c8c5190b2125fe289853492fb004c0bb496f8ada176a381c2eb0e050e7e1ef839e92d7172c1b649638f6e1a32450c89f143a068c518489f94322d3c0d38b6291031e342ab417b8a3a01b40bd43e787ce119a434c71d0dd1219e312869c90af019c786475f88661d7a42ac63d01ea0a1241cc0e504dd20b624c8e9a903300240bb40c19aee03040bb80710851031606280870245205628a864c902718942c0869c9023027410048098ad61a523d6c56f03cd09b62258ce883fb1a140d782d6815b0adc0fe826c815702b405547ab8e1a1bba3d3c07102f51d963b285568aef120c2bb47a18a76079a3cec2cd057e0b4405440ab815600923c8c89f1142134a3b9ccb105fe349a3a8c58b001200f473483728e8f086c304821e8e13010c1ba40a99c9202a416b46dd8082075236bc06d1e4918260368f0c8b8f14cc2f045ad864e0ca41b5412f81da04ba2c9c7851d461da22c5c37506d601a4734458980ce05da2bbc33b0749159e0d787aa841f0104107453781da124c09845098c6e18ec26944458b1616342694221888a0882271c2e71b75096617082588627122c18940af89f602ba259c2e318e501ae0358db880af00cc02b441f85ce1182094c2eb0251081e019820682c7145c20f405f80be058a232c3b70b46140c0fc85390b1102e627980b882df0bbc6d04049809205ba230c4790acd10e623c8e450acd107623f83d709550e865358a6908cd0e7e20e81308733124c0738130862710bc3af42cf86ee11c422441e38436087c0408caa825311ec09441e18822328a0b4c5770d29053e2c085de82430e641d0846680fb136c78a866300f902e602384b2815f135c3b940a38a7631d2028c06d1d8100d600c8eba804f00a4013803500a202bc27880a2815f02bc5b0819f160102be0d28e3480a300d4028814f142e28bc0278d208147013c017800902d900d601a804f005e0024272816c809f01040f1403580a2012c0278a17141e065450d834b006a031c51b80af0d2e28fa01ac051032a286c506845b08c219cc3388427147628fc01a85c5101100d60288a2b082a116c22980350146289a01ac35d06c6288c50f805f02c600d4770404f80a2012c0278b011c5a3a62051c4ab0b82128c4fd404f8336065c5a6804f014602be16882c91ede333479240a3809e2da434b8b70809f144c0ac80c70f5a29fa025ce0d164e2054580402780520c4c027802700a216b43ce4027804e160402781db015e00242e982d10592394c02540278ba61e9c027802709ca028c271404f809e02e45eb802708722c740cd810b1d1a2e2a05cc5130f2a083400c80710b2605e2027c4e5009e028e0ed8168809f13942e98027009e09fc0db85090336265a027c5d30172009c028846508b6114c23081e1162629ec591804f0146108c0908f51149a10441db807f13d6161477f40a388b6144c230811d065201d473480a3084e37344cb41e188b6144c0138461023a))) (q (q (ReplayFast.packedGroup 6 0x1e145328b3109b614942d885bd1686290c5944a658cae141c0c689f70a4a16c4511cb5f14862f52505ca35148628624fbc4db09ae374a3efcea30b2a141c59d806102ea18c43c7479f808a05b232acb89034e28d226ec6570ca22fa21d6c79f09d60eb426e87df1b7619545058b9b17b627dc5868ac093ef081c3998ea300be27da505c4dd0f3e3d0c39f8e5d14163c540888b0d156d282e3cf84dd0c4a1f7c2758dbb1e861cfc72e8ba714162c341f88acc941700ac69683331c1a0dfc691465588be11442018459068a18942118b5316be19545b747df89d61a1434181570fbd27de573818b03422cec1a58b8089bb13ac342868302ae13743efc52b14c913761d6879f09ba0d14341845908be2d4c5d4877503162cc226ec45f08a213ac6dd8403075a1e7c1a286850d0611640ab84dd0a1e1dd426989f70fbe2d240c58b6e93ef2d7c0c58b3a8fbf0fbc3ef44dd88be11442758dbb08061e7c0ab8b7317be2ff41f784dd0d0a1a0c269865f11291376289818b16950eb63cf84eb064a1144340845f1486175c1d68ea50a6a25fc27c850f141636ec2018e0d0a72370426e869717522ff45ef8b4b07de3c540a889f713f2288c39944dd89be13745d34e0d88be11442018459068a108c5f98ba317aa19540034dc189d61e7c52185d71d4a14d4287859f141536ee34186810faa268430c4a0b974a2f645f78bfb0056137c7a1873f1cba3ba402b8bf90faa2b2a1d6c3ad0bae290c27586850d061a040ab852b09a61fa45058dbb0fb31fbc2a587d89b771a146dd43a1871e0e82505c5830fb51e7e1b4879f0ba21a1473a84eb0d0a1a0c0ab8a391416299626980110f05282e287869714811e7e1b48a3509d60d1422c845108be288426f8dc11c1a28f43cf85350a1e100c5168423148219561f78655082227ca3cfca3d144213ac342868308a21a0422f81570f3e290428784d3080628b453283ef11311e7e51e8a210bce1e7c5868a0a8f3f193c51e820707ea1ce43cf8a650c09383627586830d021f5450589a1145a186433981131439370627586850d06114434081570b9628e434b8a410a1e134c70687d51eae19b46e086189c1b1a0451e8a650a6622bc32f8a2c9a471a1434085d10af10eb6705846308a2290c69183ac9c17118c22883a7009e0e926ffc2d30586059c0b684f103d5379e327865317262e9a6efcbfb0ca62fe22abc5390b3a155a6e9cba314862d4a6e6ca15031a2862570c15709d62b826e5c18b16c5371e2e7858e9b77163c5f74bf18d0a1a0c1948bf08a8f151c00187809b7301141c94b938d061a045c94db789b63c8a6d8cbbd0ca62efa052ce8500d5014e02983b701492b86342868306522b826d2c04103b2192a521c5d50d0a1a040ed8a429b4313741f783870661367627f85011669136626d84d9174d203e1c384df101e0f426bfcd7f12be15444994d7f8a9e153449b4d778822141c3194d7391b208c44924d7189320c0465885870dfa2802697c0cd142e265250dc0e51d360a4c50d4d2d8056137c19b41ff86f20eaa052c07f03fe0292693c63d01ed348e0ec86dc8f1f142c75a4289871e00c43c782889a4304246a841cb82c2072a617c47d1eea100a611cd21184631040c18c2e9a4334840cd818f1ae134866cb81851bbd035600a80d499cb04943a684a4999b11fc77e84aa99870bbc3484cbd88fa38fa098c7031e3604c2656c4b31e360e62655c56b15b9328e177880898ff0b8c0934c7580da3a2a4b7c23b12dd00b602d802c8c230bc4308412f85f604ba639c2e31b8d058e039816285a30b440138545058207aa0f1ca5103c51c1632a870488730b9c21c4c4d833206046f14c45834606840ca8c20986b146c32644f389e60d0a5fac013001202425f8c51f09a52fb613f842297cb067c0c28de2836b06d42a145938b2602ba5f0c15717c122860c98b28913f227c45081a1034a2e125f0c15b03cd2f76278857e97af1514013446b88da11ac49649c9887610d44e44bd385ce08c421c44c9897613225e7c4bf099a15fa5e2cdcb0afd2eb6375841e93732eb45e78bc5030e067c4dc4bcf975a069c0c889b8978b30740c98d64975b2eb45e28183033626e25e2cddd030a30fa5d6cd951ade063c610422d845a2eb44714bb985f232b25dacd41186a040c67f4bb1886a10fc21d89f2845b08b411888c6975b089c46646158c1a1852267c4cf097a187a56ec48515b9072e044854f0396107a230c0890a9e1182568c0d115a22a5a576c2ff07312a0e0248d25135a0372525c45315da009a502c24701962a0c525818514092a0e12382e3019620b4541825694970c0c0728a4a97433a942868ece973b10dc0738a1b07312e5e3008a7e9497292c416427185ae09c410c4b9389ea186a5c8c04902d613c41d242af855e05b42788690938300dc763400b80162702058c00b001202c25c5c2af09ea390a5c3c24b05ad18462b986110d212e0e6238d250d1d199e6c086671b052dfe2f9824a96f3121472f4b758e4e347a5b8c187188928fe17e8a3e96db17e453f4b69988e34943484a0585fa12640728a0502612d9631e80f896c3032c6984b5d85de2bd61828af496b3091c53f4b5585de0ce25a8c2db04b52d3e07a8734969b18d431c8d188be3146c2f84839819e36a2390c82d0c521be43908838968b06a417082b89073) (ReplayFast.packedGroup 6 0x1fe019834500ae119470586850d06116422f8157009a2fbc1c385b317ce13ac03f8b6b0b7221dc269850f0a562fec4f286270846277203fc4eb009a2fbc1c384df0d02083c53a8031075a1cdc36c8619147201fc54e817f168e063c5c68b0d1596040c5798137058901fe1d9807f13a627542a6808a8c3313ac1078a7508c61164228845f09aa06e41d48e27153516ce232803300ae382c0268bef070e0d1429185b313a60ecc1b784d987522a72019c05708ca382c1d886190066221c0268be30b4e274c02b8e0b08ca0d1430c83b10066221c026836f071229cc07f83af09b101363428681165500ce02b8e0b08ca18642cd888308ca0ec402780571c162a44342868109e215fc0dc899f00660e2452b81a50e9e280a019c4650762013c02b8e0b0d0a1a04278857f0372267c26d834506de00cc19a8e5d0099267e0028a6e806713c4027803300621e7c524404d8762140c39f8eb7009a03ba441c0571c1611942ec861987621a14341868102ae13ac30c84d310d60e1c1c487970d0a1a042bc888314e616bc1078b668c3313ac1d886850d061a0428985290af2221c5a18d6b0e7e136472e820f14e600c41c48333066a14ac1f484e10c322fca26cc2d30596086c26c4887870e16844e944d996862d9c2d781f7133d119602b8e0b0d0a1a0c3408157173213645cf84eb08ca2e8c2bc85c5174a0ec43b4879793ea221a232c4d9173e015c5cc868508ca166c2d08e751749119602b8b9908ca2e941d88465174a140c51187970e8a3adc026805514c91196232854509b22e7c27580571732382c34282d30d060b0c0ab850d09a600440b58a8b14be07ac1c585cd10ed2a2e26c8b9f09d61a0c342850d01762cc401a820f16a6062c532c0ef1441288e26c8b9f09d6015c5cc8e0b0d0a1a0c0ab87930716297c1078b53144613e42868513174a2cc429c8f2694471a14341868109a6221c44189f58a661a7c442479393a621ac3b4c52909a5119626c8b9f09d6015c5cc815715160ecc3b487410ea611941e68b53041e297a3b4c05b0d0a1a0c75b83490ed213e4283840f174a2ea42c785330c8511961d986850d061a043a98793079e11945d2850d09a61996351888689b3015c5cc8e0b09fe27d45118a8b13e61d043a287530f1213645a98a91174616cc77c864f1bce2ea41e68a5f041e13d45d3866516ee29943238a2103262cc21e6c38b07992a46342868109e2076c2bf4a6581923a445d18ba70cba3be226cc1a3034a06342df8b7714422cc474880671e4a13645d48de70a49288e2918057068a27de1d4836e93eb015c5cc83b107662e9454580bb1662064c1d48a2093e7016c1d98dbe8c0b1a0c34086190ce62f040898b7c8b271a14341868102ae13ac269850f0a5215e400343f389b613845f440ff83b203fa1d6c0311c650e8629985ac83df13d46dd417d93421882075ca35034a2d9a02bc3ad068a0dc474880eb075a114422f840300ae0364562817d020e2baa02bc0eb08be1144201803b09fe13640f78ba700ae02543938af680af1cfc72e805701b22b320f7c4d909fe03ac22f845108060d1422c866303de037c2098095084a1d0c3a2876d0f1214941d085bd0d022d4c1f78f0f13e90e8626c84ff01d602543a287890a4a117c2288403148603642d88107159107be1d081df01d6198c26c845f08a2100c27f803b01d61a141f9817d15a606340f780d9154e3cc472e87870a4a02bc2cd8e5115e50fce3938ade8743077c075845f08a2100c2c983a107de0fcc56f8db9156d0e860ef859308b20d14075845f0846198c228840300760eb43028411074118163938afa8b2711641a280eb08be108c33184ff08a2100c1d68413012a1d0c3b7859307de0e822c9cba91662179c1348d76874319d44f941ef95ae290c57740eb8c0a03ac1d089f717022f7c33281a70322068c5168b3b16be14745218f7103de2f545ec8593152127de1d68bd08eeb173c2c843a1875a2f4407583a109b627dc0d18b76874303ac3ba87871cba2e6c5c08bdb09ea1f545608033066a0e840d18b5e8743118c22c845108be290c1d0477589fe03ac5c08bdb09ea36ec32785250b3616945738bd882eb05d45cf46478d06147413c86448b2b136427f87450f12195a0bac2070e661654751877509f2147428a8b3f17ce01843c78d6b081e05d432347758d06190c322840f04f21e3c59f40eb8c0a0eb41a2868308b2117c5e88b9b17be13fc6918bdb14ca288c0758ac10f3e12dc3218ec90c8903ae1a2868308be11643ba8b3b00c2081c39985951d4635ac3c7840f01d6191c5ec817584c2161c0ba4a239a462f6c22f845108062e6c5e884db0c9e34b456082071cba1e1c29285b10b7a288a696c0d906e1348e3378b9294cb166c5cd8bd109b6114422f83711d22100c5ed80d91582081c72e87870caf197429240d9807629ec06c4605875a0d1432b859b17a229941b84547834a2d4a198c4db0bce194c29287871cba3b0c6db8337066218142a38a3487432f5410783a095cf068c0c88b5f0b222cea532c03b1736136c283845108be3a442018bdb0ca614943c387851cba3a8c103805f15820e4c5734657875a195c5e847df8d122fa232bc6970cae2f621bfc37f03b2025a35cca991746016c26d86b88b231a1410685908caf195c2838685016e163c0f885190fbe)) (q (ReplayFast.packedGroup 6 0x5fc5e14003800a2eac5708bc302fa2f2c019805703722e6426d81d5166e1cf403a8f5d04c209e45718bcd0bce13f40018bc90f2a2d6c2da85250f0a1e8c31984151781000e27e85e709b60c8c29c859d015e1e1c3c2869b0d321e2c72e87810f46155c2aa8153000605543198383071a1a2c10a833683ab00145d5817d1796015c5cc81d502ca2b845e181931ebe28a20eacae1178614040a884db06460ca434284630d060b5422c845102ae17c43cf84d3179a2af428b85e7040e38ec5e4417d8d061a0427a87d502f9015e70589ad14ce017c5e38057188e2f2a0bfc1a3034e06445ad8a291ee22cda02fc6850d022f7202bcb99071e1a242fc8b9908a21a0422f8bc108060fbc4ed40338cc62f02002c0571c1600140198bc303aa017c0bf89ad14cd05fe02b8e0b08ca00140198bc302fe075402f8bc709fe0c9458884db075a39743c38e7d071e2f2c228868108be2af420583f512f621b44ed8549096a15342fd852483ab013c5488b5b034a28a401d8dfe80bf06e42328057000a00cc5e184db178e017c5e485390b3a0754533838f0eca0eb20eac00500ae00cc5e1804103b22d6c0d2818d1452103459b405f800a015c5e38e0b08ca00cc5e1817f1796136c27f81d514ce07645ad81a5034606342da8a2916fa2cdc7388519179a1cec3298ae30a4a3bb402f41d5800a015c0198bc30d0a0b4c16184590596021c0f5820d166e064c0c88a2916fa00ec1d48727027e0b120bfc4db0d0a13d40ea8b5b1522083c5e38a67071e0eb439b878d188e06e42ab8bc9041a2cdc0c9817e83ab06940bfce91145100ce002805709d600cc3ea8abd13421812019c4eb0d0a1a0c0ab80330a26399c2694033800a015c5e58e0b09d600cc0bf8bc915222d6c2a2846505a60b2c228845f166e086c0fb8b0d157a102c1fa88310d2e164a019c4eb000a119402b868505a61a0c165845108be055c5e380331792140c29c81d509a6143c2898bcd166e084453386dd03b22d6c10d81f7031628a41d48e91161a2a3c5e58abd08160edc365421182a2137c19283ad0e663a8c360862d0f1d07560028057178e00cc5e4853908ca137c2758e0b002207540dc8211041e299c1c783ad10d61cdc2c188808423001402b8bc70022075416982c3042100ce0028057178e13ac34282d30d060b0c0ab850d09a600440ea80330b9a08460f5800508ca015c228868108be2c345388abd08162f2c1fa80358d122262019c6851ce9001623280571c161a143418157000a00cc275850d006a134c00881d502fe163c16982c30d0217340f58211070e128a108c5cd16ce084405d8b4303163cf451a42118d022a641d9879682ff1a1434085c50af100ce2328033070e0e240bf8be3009e29ba0bfc211000a119401983890d0a1a0c34085b302fe013c2788a5709b22914759802d076619920bfc0050422119401983890b6613fc1c3817f0b362d9c0758619034606341d98b8916861ae47388e91000e194c5f94211800a11940198387071205fc2cd80571c162a445f18a73041e369427a8a9917e616544f9417f80ae382c0268be314e60f24725820e8067001423280571c160d143408033009a05fc5f1821116c616e44f3836f1d221f7a108c04d17c60fcc10880b687e7164459f84df152a392c6c8820f0e7e29bc72e83ac82ff015c1a2836f00761cac02b80331c1616ec00283f31c96274c10783b302fe29121f9c033000a0f262d9868505a60b2c2c780b70a320862019c00508ca015c705859b00660fcc0278a9114de0f242d98a448c3313fc54c807f150a14640d281a3140e2a1c7388e910e762a8c54f8a790ca63bdc02f45b3817616cc59481a5075228522d9c193031a0ea450c44d994ae063452943f38066166c002846500ae382c34285e3041a0fcc1e484d91b4a294c0c983a9140513665408a45032603fc50343c989b613fc1d989f30e821d143a9878907921aa429243f38d022f8c537804103b2083c32584f5152a2fa41d9868913a900ce2cd846500ae0d1404580330bc605fc4fb8a9482ff1a14002820d08ca022c6cf817f1cba1e1c1f9420d841a14642cc43f389b2064c327846509b613fc5c983f30752195c51e43f38cba2a7a019c4650b36022c018800500ae382c2788a91006605fc5b183f3152a02ec59f43f388ca015c70584510d02117c0c58a311d221e7c1f98be908162b1419a83f50e6e276c3a986a307a105fe27f817589b61fca019c0571c162a442788005006613640ba81931b9505d626c817f031a05d451844d98c9e2cfc32e8b93169105d6327818d03122e14748879f17d21374562817517d505fe5b18a190cba3a445b7408b80b60ecc63b407f952a2a140c68a8080671a0c34088890d3e21fa002c46500ae382c342868102ae00cc03f859b01162fbc02784f10afe2a4453a81b916d60e2400283b3153a05fc51c84d917ce13fc26d8d9f0346063472e8b8d168e1e1c7488e711bbe149226cc6830d02128c2948d18894721fc299869f10f505fe1a2868308b2117c0d281a103162f9c5c68b470696144c36b842d15e634645fd841910e1022e03f803308ca022c51c802b0b36203c2518bd8811711941c384df0a8a01fc01980571c16118c22c845108be022c5f385dd07522a6c4f9873f1cba0eb407f8a748117166c342868302ae13ac3c983b309b1) (ReplayFast.packedGroup 6 0xefc705868502ae2a441078bb714c6137c1c383ad0e6e1e3401a859b0b42054a01ac6850d063cb45dd850d0b9a21dc2694033800a00cc5128bb30076017c531807b000a00d45db80671b3a02ba02fc07f00bd02be0018005172a367c72e87871df205f432e8bbc80bf00145d98b5703be05fa02bc3b5151900d60028b9509b6000c1df8e0b009e2a44026805f14c62d5c2cd81b900620e246cf87371cba1b643c38e27151a05fc05d8bbb09f614940d18b7b02fa39c46d8403380060efc70581570066015c01a8a3509e22a445f88dcc806b01a40708151006a036203fc003077e382c07f403581c203ac0a88bd502ae1a0c342832917de145c26984f517e60fbc057807f09b6000c1df8e0b0712367c72e87870f52055c34186850652145c26984f517e601a4292850116863dc401a41518652000c1df8e0b0d0a1a0c0ab84f115222fc4269851716d606345a340eb86521a14341815717462e94278851709a5038600183bf1c16055c0708ba309e22a445f88b53031a2cc2070c4fb0006169c26d80af0a4a1e1c72e8d9f00d20efc705815701b2013c2788a9117e2136206ccf3d14e502be1948003077e382c34181570c9e07bc05786630cb62fcc5fe804d00be146c68c40af86521a1423182d508b211440ab8bd517b613c432985f117bd01fe228845f13421f54201405780660ca400183bf1c161a1416986830596055c5f18b9f009e13c45488a6f17e2134c5b18389167e145c5f3821b03ee2392019c07d006500d60ab8bf109ea1cf428f8e69006a015c331867b13b1015e5af81a3170100d622c845f1eba1b52019c0330652000c342868302ae28c451c8a210a2e134c27a8a3d006a015c77c87871cba368451640579462140427e8a15148201d43ca8f25113d00d63318a2c8067000c29c85a100fa28c451084d709f60e1c02b8a190066280c6cf87330e6e39743c687530f0e154c77c8035140e01fc50a820b0dc101fe510832302a21b042fd817d147900d62d080348067000c510820f09ea28f40198a2c80af000c03e8a21070e0c8c51884fb0b4216042a283bf1c160b4c1658681044a07542ee899913ce015c10d889f00de3c940be8a41147a0cc430189b280fb00ec7af4057844a160416982cb043e1b844cc81f900fd00d61da83cc806702bc6d04003800a000c019803500ae03ac5d9405795c20da451240358066000c02b80050d0a1a0c228868108be055c03e8b9517660c8c26f84eb161a05f455d840b177a081c1fa873301b200d426940d989f21434287851317762efc59a85390bce0544360407d8006015c570803300fa2f9c29c8b9f09be05f45f48bd11e2a1cdc3c6859f0d12154c2aa838f037226b4537407d80662b845cf800300ae0ca4342868308a21a0422f81570a2e134c27a8be908062f441f78689129900ce001800502aa00cc5ca8ba506be07c42a38a2080670554001807d00ae16c42918005006603645dd8b7b034606440ec40d986be28e40f8889e806703641af8a3903e22864070803281b305f402b84d7000a28945de80d91cba1e1c5d786630a4a13f46ce8e71177d01f60aa8003000a01f45dd81a5032607665ab8775166901f60aa800300ae07640be820d17f216c403e8193168d01f639e827917f613f403e8bd8841b07c407081a5114107660aa800303b207c40d38b8c83e31a1428b8dc683b3148c03c889e82ab000c291815503e2084444f800300ae055410682110b3a13ec0f881d9042a39740d3805709ae2ddc01583ad1d3e0dfc52d421589f6167426b81570f0e14940c981a7165a2fc427a8b8f0cc62e020ecc05709ae28740ec87870a4a19ac51641d99442015c26b8e5d03b1084610681f109f6015c2ce84d704221e1c72e821501c20a2451081d9875a076450142899cba015c26b819316620eb40ec8a52842b286407088a08423015c26b85250c9e2e4c108865d147a2ff40c98647169108463278b930a461372106c1f109f6015c2ce84d7000a2e545ab8a250422083472e87870326149459a864f0c8e2e4c6d84211834e2dea0f8c00506be07c45d7420d875a298c0ecc1d9135907c602b80051d2203645de80af9cba198c3c380ae82ab000c0aa835f03e2069451040e188b2117c07041f18006055402b859d09ae151414481f1034a280c5388a3d064613ec51683ef066229040c68e5b142907c61128523113d07560f881f70dc2285206cc005172a114422f8e91177a081c55d840301b10556002805709ae2e541448a63031a069459a83af1449015e0028057176e13c40aa874f144905fe0c68b3482ab05545d98a43034a2d5a0aaca4316ae13c4342868302ae17441b48a2503162cd428984d310ce1f6c3f485831775054e73a8bba80af055c570805717c613c45218bf116c62cfc0c580eb86be28c202bc3290d0a1a0c0ab80570a2e134c2c784f10b9e03aa02bc05714862e8c5f784fb14860d7c51a802b0d0a1a0c0ab865503262d0c28f873d0e762e2c130827915de2fcc0038bd5082a1c1202bc15700ae2fc427880eb86be03aa02bc0331652064c1af8a0a806706340d2835f1429000e00281571c162eac5708bc300062f1c2788a9117e22d6c0c68b368007015c5cc800517562b845e184db02fa2f2c019800316fa054c5e480af0f0e39741d68a6703b2068c5ad415380062df40028bab15c2))))) (q (q (q (ReplayFast.packedGroup 6 0x51e17180cb048e096c53f871710be1bd4184882d0ff904f600b802110ca0c2407b81f91009048e17982e30196091c0ad81570d4a1ac4357813d0dd21c5c39684b302462d4418a8469010e17e411281bf0d260794411413d8d4a0c4417982e30196091c37a8723105a04f437686eb0e361cbc5a883150bf207cc0de86930902051c1878832837b20141878836827b0b8c06584b3152e048c2348479037a04f419c8e5f10de205c2b7888e827b2014452887d115604f420e44d582821a8c422426385260a5c41e424f801e005c010811d01a6135407b84dd049e1fdc0728ad9154a044c572424f8042005c08e84d501ee1ddc0ac815709be093c567826315f9137e5568263154913760108017023a135407b800f01a620ec0658ab1154a043455f44d5859204740ac80170042057426a44db903e136640585ff1045135e065880a89ab0a045b2828284df091c137428f851e2d62269cd7f119e23642a588dc88cb087c2328218899f087c52880aa8733004c0048092852b03b414a862b05f6165a078c3e501e2109a126c24d0d1902066d480810731100e2038a5d080509e623a80d104f10e7e073839e81031d6c37c4011810200fc00844cb85e2268c3088e5f0ac20952262c53b0a2e0952260c5330ce912f624d86488023004436344b580221852254c0111699016600880588157004405540a9802202a2251c0110f39078e00881e288cb0044444446380223462222c01108891186008850881e700440794451802236d221fc0110ab5102e0088ebe87f3004475943f58022185a1f9c0111d25095600884d2804b004401242538ba63da2128c00304a22c1c590825315550946753825104aa2aca1bfc00306fe2c0c52b81c516cd0f3628988568793000c0cc818d15fd0e860cc8181167d0e360018a11038228d21bfc003071a0dfc58d438d838206fc539437f8386293a198c181032e2852193c00316522c0c0c28a1884eb0f8420141d9819a04920eac68101d7292c16b40e185d602243874029801a3b6a00fc5eb16250046014814d002200a41e44019860e08d472740118032004401487e5003e14cc4b780e0803300a43f283f5071a00460758019002209d401483a101d6328c17781d900521f940ea83bf074203ac651846f064e12943bd86eb06620dfa193c48f0fc907663f2843f0876225419384851b4d03ae01487e503b200a43f2846f074207541df8b5501d610ec35683f910910e8601480e10fc90ca6173899484430c0c1cc40a18f3602840ca819903023772050c0a1030626ea0ecc6a90d5a22a20b5c2d3079905460cb8181033230b205dcd651af2062c60e40a19b9e061c6f4401f803e00a43f2402387be03341108724803f1b0c25081450d5202ec0ec80a110ce004400f811d01260544340816b06521dfc2428023074238e41f98894874307641d088668653112c6b3854507420c9e43d882109c622120b5c8670ada359c225816a82a30e840a8416b83b2219c340877f090a05ac2e285ac82d70bbc0ec84a110ce330c0b5823b1306178c339838c82d70764250886702d6260c2f18673099d05ae43384bd003200442e6807b0f2a0c7c0b589b88177076405088670d520e8405d40d9887603620ecc8670b96076213ac07b04e9038635187ee8143219c1ea886706520064008832701c21aa40a8853301410fe6247833087eb1aa40a843f3819a315a1e6c00303cd0f263f286ad0fd10ede1738460875f000c16982c3046a079a0bec23502f9043e0878cda875b11bc19843a98196091c58c8cd3030233421cac995019a266a1c6c2f1058215b45bc84ce870f0c443614383887612943a6899486ff210420f880c866f033c50d4331894a1d34639432d85fe32b2195c0e91a5d0c9614c8161048e2c62191c0cb02310b56069840a85830bc42b6869085130bc464f40e1890e038213cca970eba0fe213ac53310e508560d4809f0ee508461e18394841b1214103c56d1acd07e60728cd483ef36246ba818b184907c6182828083df14cc2f140d9819a3392014c0d90051038619583271b4500a601481d5090203841608bd71cbd038634080e083bf08d472c402980520756194832703aa0db2014c4cb097a00a41e985788053077c070802907a61f643f441df87a6132c262858f0fb61fa43ec858317dd0766193832906e2075600c801100f5068e24d842280ff01fc6f6417f893610920bec3071d5105562408153893612aa0a8c6a3115d03fe243869281d72244356888c81c30cac19684a9094e119a06cc3290032004419383d900f60db205dc87b07822212057c0370e1101fe6fc84191a81019e13a8dbc80bf12dc260857c80af25ac752404d890215c201ac9f90d4a272a019c639084500161a78422800713dc0198079000a2b8400183bf06e900160028003077e00cc03c836e800b00cc0028b950056000c1df8e0b02ae13ac0268bb709be0e1c19a87370f1a26240dc8035177616dc02f40358b423cb2019c003077e382c00286850d06055c01984eb15c22e545128035009a2edc1c3805f17761e4c1d4805680bf1a14341850d09a621dc34084a2809b00145708b9509d6000c1df8e0b0d0a1a0c3408157009e0134531838909461da201ac00500662b8401a8b5700060efc705859b0b7201345db4035806600145708a2509aa06e45ca84eb0006) (q (ReplayFast.packedGroup 6 0x34404486e918a206ec6294093848e0b840d487230dd22a5a003c007005e1fac2fc804d05761aa42fc88450c022ba444540078bf200bc183830506120bcc26d824f000e2f3c04988ad109a201442e8837048e2d1438f86a9052a033c06e889c8127001c182830706121a7c04980a1049e134426386450bf20bcc0ac80170042212c41a8247168a1bdc35180cf01ba040444d80ed0c6204bc69c81f51a89037624182cb05920f8413a849b0241001e00381f10d421a9c456400786120c1418382f3000d028642d85ff1075024e40185ff0fed001e003824f08fa024a003c24f0bf2001c1ea82d4800f001c1ec8093819e1a8c049400789a2131c32280a101ba1544003814f10b618c444d86a302a6033a0a7c5ff0c5220ea06ec1c5107d0286456884d100a217441b82e10932091c31481a90e521f140a7869c81271aa4456402f805e024c050869f0fd5028634087ec812700bc340804b074a00bc0ac801702ae024c2a2837f1e7a0c9c198838d03162bfa049c02f00960374049867101421a040ab81f3114a2134356869702c2063c45541f3805e012c06e80930ce2028426684c7097e13440ab86a30d421a5c422879102c2063e58d85c5163d037601782c3064102860ac815716e62c940c08b4a812705640ab809316c62c0c0c38b28812705640ab83c907422c5a017c00f02b6005c0ae801d01260bbc16b8027005e151434a80988127024c0ad801702ba0c6c0f9409381ba028440e88230126207c02586b51035024e25f84d10c9e136430d80928143028425f84d10a66186c40f84db012502860ac81570141024e405809309ae0a8c68440dd831e07dc0ac815701ba02820e2c5ff10f103762a28af1038a0d9c1b4853301ba0ea4455854f10f90ea62a8854d10e907ce16b8af1005d071625f84d102ae186c0f981c508ba07041d48c6a88bb15140ab83a9149907160ab81c5038635e41d4c6890cc222b20f9c1f3038a070c6c441f398f20704640418f83ee07cc18d83a9031e12fc268861b02b2055c26d80ac87530c6c025818f074b208c351881a831f003c00e818f01220e920c7c15902ae07140e1818e874b05640ab83a5038202ec0c48c66874b05640ab8c7d17fe061463441f382b605740f982d6849f093c456884d0c02225a16ac00f0042120c19d83a508ba0b52127c24f108617f442541f7804e0ea472440ad83ee02b46ea8185187113560a8898a880f058467844059b2e37ac0df8c84875307ec18d87cf02ae056405084cd097e056c611857b0b8a086c3e487cd02c2089c0c7cc1b0176063c6b14251817630cc0c28dce849f17fc301889283f7003c00b807a83e7003c00b801d012200ba0f8c847114e17fc45540cf914621142ff88a4815b065c0c08c308127003c01080d28097024c25f800f02b60084268815d019e050406980ad0c42012c18f831d0632093c16b8251108621343fb83030932033409880df01ca07ec41d404b8f9e008400780cf01a6005c0f88317063601ec065815902b605740ab804b05ae0c9c1988aaa83e3008400780d3001e005c03d80cb02b2055c14f80bb19f6060467b40ad8042003c06780d30282024c0ac801702ba07cc07c87cf080a20143ff847b015a0ea43fc82a903e10ea60ac829301d20ea2056c31f063a07ec05687f8880b05040f987ed0fc20d5e23d832b860632b2131c3d90b8d07ee0ac815d03e107ce23e849b07c207cc2558357080907ce24d8017004232bc69384bc828f18c413740cf81261fb406786a510be11f40a1849d09560f643508862827b10cc19540cf8126033c0a1813d0d4a024c3f6413d87d220f4432813d08ea180c376875b1b5221840a3884f04c6091c554414782b2057418680f50c7a0a2a067c093019e051c41e40938f9e003c01080d303f607cc04987dc873b0a7c5024093825a1a040ad815d01a2024c55f814305de0b5c1828317015a1f42049c1f9025a1204340843302860bbc0b787e1093612ac0a184cd097e056c0ab83d307b215f40f280930632093c72441f38902184c20381f31ee907ee24087c7093a050425587d307b21abc3f341f383f61204309840703e61154134c3d90955099e1e984aa83f72b74309839d081107e6007801d012205a453641f3899a12fc19c8add05e215f2071c481083a0f5c2b58ce8814f029c0718dac837b037c534413d952e217a049c00f02b6055c00e814301260c7c0f2413b809a050a091c35d0cf902b612780ad024620f409d8e490d02051a09dc13d015a048c41e82990042003c069830f104a0bd416f8159027204ec0de8843019a265c67b8cd5192e1ba41338b2e837b0ce40a3c6a5109904f60a18123815a0a64010824f02b2056c00b815d02460b5c184830701ee1fdc41280e502e634d2091c1230d0213544264123802e008407b87f701ca2b6a056c0cb0042003c069829902b6093c0ae8ab305ae0bcc0ac8cf702ae338c1718247098e134409180ad027a2aa438186a30dd21bb437a87230e3620b412d85f9028e1ff44008cbd0c9a19e20a3c159037a33da056c2990042003c06980cb02ae338c0ac8cf702b6093c0ae8ab305ae048c17982e3048e0ce40a385f90d2611a424084b30dd21bd43dc871d0e4620b405681bd86120c3c09d882903f6325a056c2f302b233dc00b802101ee1fec4008cd5060e123c13480ad0fe9) (ReplayFast.packedGroup 6 0x3a1c07c425d8476097222ec545004e139417681f703563a5400c855d0a26182406e868300cd10fe176843e88a311cc301868c84ab0bb42b781ab04aa2ae42f1443987b207ba1e4c2fb01ca0a6e066813084d70dac132c51b0b1509762b78e96845305cc13541c988d6255422e81c919be2544353895311fe1abc4908b55128a2a5c37486f50452097411a88ea84bb11ac4aa845d0392337c4a886af1242050445f86a712a62d544a288ff152e1ba437a8a690f721264181848105e21a4c2fc85850d3a0974488824704ca29fa12ec46b12aa11740e48cdf12a21abc4908141117e0c0c353895316aa251447f8a970dd21ee424c85850d3a189437a8229044a1c4424082f10d2617e4154830503aa0a7c53f422988d6255422e81c919be25443578921028222fc24c86a712a62d7423141c988d6255446a81c912421aac17b86af12a6254411488eb04ba23fc16e822505362f4c18a892f0e5e32ac375845084bb117447f88d505362f4c49783d7079108a649088ff0d5e254417b82290872097445f443988ba127414e8439083a24ba12ec00f12750726235895508ba01342fc81c912a61a9c4a88ca3125e107c376871b16c223fa0e4c46b12aa117424088ff04ba254411981c884bb11ac4aa8b55128a117447f8a970dd21bd40a088bf08c223ac11c825c88d7117434f86a50d42254c490895108d62354176823b15ea244423b87030dd21bd44168141117d11de06588fe88d71a844a886a512421a7c4a9847b08ee22fc181849908d623ac11c830711fe032c25981310dd2037c07286f50f72244409982a915ea027415e82bf050a204c10f447782821172235c93b0b0e089c10a445d88ee25544a786b10d5a1aa4490895112a62d544a2845d11aa08ec16088ff16ba17e414f8b59122111764a786a912a61ac449086ad12a211dc4aa8ca316aa11ac4a2892f091e022422e80d88953123c1e084a386ee32c404f8587192911de351894e88c73a6c4884461996224ea22ec3c11275114654b8944888b277c29985e30f76178428a8158808b059c623804484bb0bbc57a839d1221072617782e316aa359c34989450a8a17e40688a9702c21bbc376870d0e3609740e4443f84762bd2062c2e30189102629785e287fb09242fb438d871a1bba1fdc6390c6a0372079c49f01e604fa1fac5fd01c10fce24d8ee4879315ac2af8f9d0bbe182c0ab43a987860ee21d2c2df053a391425943a184b212aa1cbc60104f10e363a4839686ff1204255433197ea0aca193cca302850bce0348f3c84cf11fc13342d5893e32ba169c3fb08860ff2055c0ab027d0b2e49b83c112850b0e0d5823714ed09be259886904dd09a6339850f04f63c7212ac56f03bd09062b685de83f72d5406b41f989da14f406e4007800e0b0a008c0070021065600384c48313001c265415d800e12d20adc0070951016600380588157001c0554159800e118a0abc0070889052e003846081e7001c0794135800e1142097c007087d048600383f48203001c1f940dd800e0952012c0070049005e7858692800f005c09a80070fcd005e3e980dd002d003e2c38214800f07ec00780170242001c0ac81570202262c29982ca8203003c00387d304621f22076c19919f103ae0c481951831038e08381111821012e24d8e68805f126c20e401d88fa09a2007c00f002f1fb4351869f025d003e00e80e309020b4c0ac800f002e055c0178e5f0ba601ec4dc402f803a03ac071804b005d038e00e80eb0d02038c4da814b04820c3c72440eb8d0203aa071c01d02b60574076801d0d0226d4724810102950076169800f02ae007418e82f10fa6090c3e480910f9e0a6c0b08c6b01121f5c07186b10fc50406187823d03f20402169c31f05a6012c0a642d3863e0b2e3e986ab0fd500be3f5802f0fa50116024804508110b2639e8bec85870bbc02c42958bc214ec2f142758c6e092414240c588ae115474e80c514a909c623b83770891096624e814281fb003400480fc849f340c0818c3c83b311d40ec40e188f203820a9c47d02a503c624f80f083ef0bb44c3403f807e188a0c7c2c7031d05ae161816a83eb05645f841f38ac6159a0f8c2e715a107b6185827083ab0ad456341c585f61c820ddc3011411063e16984a283031b84143412185e204820a7c681166502ee05d8181032e30a209ac6bd0d7604be3f1804b0fd504862b68be08203056c0ab82f10ada07b2076c31903a903ae18c8a4b1c9103760fc868102b6057417780dd063203aa06ec15b02ae0bbc0f2800681b7357c25540cf88fa0f640a940a183da17540f2409987be09e2017c6bb0fcd008621e8d2e800f00bc1848007060e1fd43f887f7060a1fe40ac8157044e05cc0b08d62800f001c017830701320084403409981321f240ac8157044e05cc6b181610f9d026601783050fa100861828307104e20941848017004203dc07280990dee29a204cc305060e209c149824705c20bcc38c82b904b20c5c69d40938b0e027c09a400781261fb43518007009600bc183830506120bcc40d880110b220cc4228247168a1bdc41640938bf2001c007801d005e0aec349848701322d54183830505e61f24010800f01b61f3c1708093105e214c43781a915a9024e17081570126209c42881a918de022406886e918e23142049c2e102ae091c049882b152e))) (q (q (ReplayFast.packedGroup 6 0xf0422483dd01b10b4e096814485930e2416942af896625ca139c63d04930aa44ef4203800a23420c0c63d0552060477541df83be0df2100c5290bc107ee151832283d3107c46c41e3883e23420efc54105ad076e1e0824883af16e427841b585c614920a3c2fd028d05ee00281c882ef18dc1fe414781d2051a0b6c30f099d059600288ce82b3032c09840ed878203b20a7c203076a0802079c2e70de102ce23680b281db1a8c4e340d98602161c34e83b90c4a33ca061c2e7070502ce04480d8814724fc2c288e68143107c463407792561544468406d92360f0448e401386f606d2002c01302d21b0c00284a1028a05b426c40138d86001411a82ed035601dc009843f162a1362009c6c3000a08d4176830706420ab400280770d8612841a082ed060e06ac22f80130e6201b474280b10aae3b0403780a102b610a2050c307046a06ac17683af03ce075c16b406d893e0b240ad80408027001403b86c305860bb42508341046a0c1c19081ab1d2a05f4517858d0026005400480a10aae03cc225845906aa0b5c3be8e3f00d901de3618005046a0bb403b8af503a501de361800509420d040e98235060e06ac1fc80a31d0a02c403b855703c6392c726853b0496053c2bc40a1860e117c39d873d084901de183823503560bb40ef83af08d6014200dc02707020b42002c0050ea9002e2f185df0a4e0592002c6c300ee08ec17683090642127c002811d07c2128400d80b301ea155421382d5001618fc320827306a2034c0508ec702b2030a059c6c3000a01dc11d80b305da2be2002c4a1000a0512036c48f00da1a8c4628907129a0cdc48c406d8d4614e2002c4a106821b0c03b82ed01ae001426c81690ada152c16084b904760bb4184832106820ab407a85550b3201b2002c6c300ee08ec1768309093e2bd400d81770a661b0c176807704762bd4190828d01da081c2b684c5089a00142b340ed86de11bc361807704761a8c47989071232091c0b98b1901da33d20bbcd3307f503c6478809f128103064788cb1128101de36182ed01e21b8426b816900ee0f842428e5f0d261584090851d0182076c05a8e7b1e5d030606080f080ef135c0b484a107b603c437081e900ee076c1e38e7b02f6127c1dd40778dc234cc2c48177001201c403b41e989ae05a407886e10d860f1c18483fb026e3bac69940f181e2074a0edc7ab078d074e35486ad12b906b60f4805c81e31b0c17684a101e202dc26b8b5502d21d541ed817906120c840fd836f098a344c34b8d0e81e31b0c17684a106320c7c05b84d702d2074c1e383db02f214240d680f10cda13d20e9c34103b6074c1578691029e00342ae814487f71eac4be83fa835b0d3c29581ac878f102c1e386ad127e12a4499440b8d5a23021e3c6ad11dd06b631c852082cb16643c185708143034c52c406d85da0c241908af902ca006c0058ec700da176c3c181ac80db15a4659827301420b34205806d051505962f085df18ea1394294827302ca0562139c63f0c8209ca1ddc3c70859092624683ba83d331342b9416584920a2a061c1e503d2059406145758a2e12d22b9cdd1030e37c22b8c1af0f41118e18284628a97397c34884851b65010611a81ab05da01021c0c545070109ce139854a81870b34061840a8ab70dcc1b684e91d490fee3d5881901e50b26398842682db0bb40d5823515ea0c1c08e845f093e028c0b68731084e09740ad804183be01040f3416d893e0c1c0be82c9027d028e17681ab060e047422f849f046a156c3988427084a18e43a38e4b01460fec0f3800d02d915765a7877c898b18d426243e39e3631fa059c3e10a660bb457a811d093e0c2400d83e30aba159a00dc01b001a02cc079456789f2176a0f5cab903d515762ae815b02ba19d22b1c55f0cfd13d634884f50cf1131631c866f0989157e1b58373007a13ca284c05d0a1206740c18de28a1338140c38dd8898b131434840f18a5606242268dc9023a19e4078860b0efa14222adc2350f560fe22abc23503560bb465b81de8aab1eac0a245539be613c471085a91c4913c62d185b51c4512d62f082950b310fe618382ed1d2a05f425a8e4d1c9628ec1fc44b5860e06ac5178e95002a12d2081cd0d1886040c6a841e583d613c40f2401f8cf219f427386210986007c3d3827488bf117c2fa82d68a9707f406e43fb87f62dfc0fe454985c60e0a2a3c5330bb5149612380cb16710e0e23783828a1f0dac01e837289bf146c287837287c70d3c01943c785e211341f1869309be397a020c0411d8d0f1675685251295047e08f8a1e86df033406588fc82f305e41e283c1126505e649f83c7125501de03b836f02f212dc1a144f9968213e42cc453d8496130c786453988762532298c3c1128114964b08603120914662ba856301b914260fe85008a071e0c27b837086df01dc636836e8a0314ac29880dc81570c3c05544fd87c6109a105c20b0e6913e612581fc89eb18d426243e580360f945fb44df8ae6187a26ec1ab046e079226dc159075d136635186a912c1135e35186ad12bd086e35886a31251019e033846302ae086a268c6ad13e1133635486ad13f9132e0ab85de898f0f4c19d836c86730bc419c42c385e215b416182c0898b15cc2b080dc897f1ac435689ce896b3934125447787323b02235ce4d170d118e3418e8288c3) (ReplayFast.packedGroup 6 0xb96356890285b7328c0054117856e045a16ac3d508110b4e3138631122d0b2e17f8cba858f126418186510d3903ce170847901e60adc58c41938326329a126c2e50f620932161c47906590abe3a884f2853313b4223857e851338546fb8e29199200b470e428380461d8c51f40e3976a038c669810b181109be28a80dc81a703f431140098012034a12bcb271059008e248802284830c0c313839e82330b9c174409b8932128a006c0cb0232003404d420586020812118c3e10805003600686e2845318040688a971cae34c2108c6591b15082e14f8d06840732443e041b3836639420f4c4331a5d07966d98e8883b70bac3018a970f6a2832028c3df08620e5a001c23b003606ac18382ed0006118c23b805103da163426d41c785fa12541dc8a3f0d3a0d140e48625084505e60bc853681633a5402880b082f706ac11d82ed162903ce04481c7083d03b623c854f0112107c62f8210802f01340b784ed05de12043408307046a06ac00d80170282119423b80b18162155a06cc63d14d2037c1f940c381ce026a059c29f01350276149809b81b212ca006c4430da5002e006800b0d5a24ca006c46f013612840a6800b06460b4c21a800b0942027400686e90e3a23e40a3890a801b2d5406b82ef096600344d889a504760b040668631130619bc68b409d96aa035c177800b087e0aa45b488f9019603b4467400d813a0aba005c3870d86001400580f302f6074c3568b5501860724245846d06aa25240f4800d016505ee002800b01e61ab40bd80c303a62d54245846d1206252463983ad001b1ba400686ec81e7002c26b40d98196285a061c435087612fc2668b5509a101b61238116804703a4318875e801b1d6c011400b80160034361806d012e026c5aa82ef16d2030c06b80d906de1c7c3b080f30c6203a40a3831311f903ce46582d511e9030e5aa82a9018503b60b0829f19c5030e06b843506de030c0448c5118aa06742998c5a81872324469853305c60a7c1ca8d05033e338a04dc005039101b600281c9086a122c351846d03ca1bac3bd809a801b001400581c9086a1aa4247846d01e61bac3bd85310949002e006846d000a03b419c800b091e27240bd806d094a1dec0ed80c31355076e3758c7280170b0419c82f108da128411d843f001605ec4c183bf091610d433984a512de1de43bd85810f721bac51f8c730186269a0c0c603107103b6002800d0302076c24786a3135e10d407683ac83b71a8c4e84181887e072423686a3120e0b4417e863101d209ba006c17b09b21aa40028289090a2ec416085f912960264482400b887e08ec161828908a60bc42b682410bc62c54005850d058e003427c41798dfa1f0c51f409b813612920b2c0e901ce22da08bc2f9022d047616d823102c229ac15b8256822f0a6411440d98dd611b420f811c81871d64375843508da0f7c06681d91b8a020e1c283f6803f19f414282830a4e1e9a002c6c3003e020c06c8005091e1ab4351898113ce2d544eb81790185036600f80830d521ab44f2401f81b211bc00f823901061d541bd816481b3020c191409d89660ca44d84083813a020c358806c813b007c3aa8083078211b4101809b013a045c47d83251219027604186a90a61026e35182ca81071b0c00f87550136027408b8083000a2d54236848f0d5a036208bc7ab01ea2d74154820a8167123c35680b31291027604184d68137074c041c6c303021d5400f8239091e1aa404d8083013a0dec23680b3121e0c9447e409d8166252a04dc23909b21a8c20f86e90e96026c04e894309c6076c2a285810a8d026e236848f083e1bac3bd84a50dda1c6c37386ef0e921ba4044823909b20dec351830f13d6037c4a1837701361c9435486a305a2241c0658293036a045c2f487ca830300143aa848f0d460df4041818086fb001446e42038782080a08ec4b31191020e340849f023a12140418d670ab20f921bdc2a915ea0af442a43558d5a236219bc6a3120d0b463518918854b022445842018b1a0802119c29f05490796259841f12f1072e11981ca81e712cc20f897680cf039417d8158800706ac26e82d103ca000c03340a1823e009200fc01f11ca0cdc1aa801f01e6123c3618b5501421d52079c3c111cd0286002846d003e1b0c07980a1094a10ec4b88993064a2642050c77b0dd602821aac01f06831a8c4794337803e1aa4478401f88de007a174c41f011227ea0e7c2e90aa2107c04486e90dde258c391870d039d007e00f833702cb059447c832512150cde3618337094203cc0a24337803e0c8e354893485a71a8c49b40d981b210ec05983ad12e903664df89b7064a263a00fc6c3003e0bbc169800516d22d5406b809701b20f04468836f11f60b56044816118a10366361801f05a61d54002849f16aa123c06c818191a6152446440f381ea060206cc48f083e02cc37486f30f721d2c06c8938803f0b5416986c306461a8c184800501e618f4154801e86470b5416986a307c2372400280f38602237448c8907035203cc20f42d585a61b0c3518005118a0c04254898d0352107c17386e90dea1c8c4168a69048a26f406f83050c7a0aa4142408385de1a0424f8309023a0f842428e5f0d26119c2ac837d010602143d58a7c85a71aa4250800511b6107c37486f30f721d2c16988c3093e250406cc48f06ee)) (q (ReplayFast.packedGroup 6 0x1d7c1dc8b55070a11ec1da80cb049a1a241704173844e06a412d817304060be62c383ac84070c04101869c85bb2a5c3da8450810711e43ac80cd08660f7c04186be858301bc6c6429d9b0a1a246c441e782c203ca0afc1ab060e0bb411d815f03ce13741fc838316120e6400d8a2f13820d0416b853d09a9096e24a83ac838706e40a64085810a0b5a0dcc1b9070906d658e81b48373003465183e5079e0ed4123829301960b8c23c8c7f0dda1c6c12d85f905820c941d7401992fe00620d9cc491b05059e10c81b3043900ee0dc8d2513122c444d68167007631540e18cfa83830704526403b9bd638240cc81a51b2e00ec620428f8712367c7b383c684f30f64299836b0cfa1eec61a42738a660f6428b85150abe13020e2c00d0d5e07120f8c00d033e1abc49341cd8196240a0e2c6a11251067e353800c832711e40d48089080a07320c4c9050d3e241a0c3cd471876042c701414f88ae12aa098c131180a32fc0c28cb4826304c46018187180104c60cf819282470ecc36d83f2823b01745f28b711855045e0b982f90e221c7408b814e81eb10442098d5c81cb126c154863d06fe048c775402185462e72006c3db001a2304072895f00420504492811d129211d417b83df120610cc1d282790bf2339c6b9402180420f6c00688c1028224940e480e512be1204355895d01ea062431c899c81eb04744a483db001a230423a8141124a0bdc4818d73074900861ed800d11820504492811d1292265c375872f05be0724072895f01ea245414b82f5062a240c14782470bf207c4010411d823a0f6c00688c101ca257c0a089250d560ce44ae411d87b6003446080e512be050449286ab12ba240c065829d15ba151446c82dd05ee35cc18a872f0e161c6408e40e5884a003420588c08043339c46c400d80420724006895f06ae240a010c021122a039417d800d12be240c065849902610086010892507b6126c006895f12060c1424c83030d3e257431e82a90cfa19e427380cb0262037c772827280430034352895e801b33bc48184990042072407381c516aa25741518627086e00320e2c3db009a17e44a4809988660262010c3db09361264481802112ba2d544a4837f152e1ba437a8a691d36037c48a8eeb055218f4091402192060f6c0e2891500422524525804d0c1e0f8424d84811ace1a0423381f90c820d3c25e40218546193c17183db093601342408d6709da0bbc1f480210972187c6d980df020213f2212c6a51249102e0a083da87eb03341fa440383a60a7c201831f081608d41d783b502c2365c11c83ad07b61a9c2c183ab1b3239cc28685150cf9108e35383da880708d41d7823907b61514201854d070a0bbc34a41cd85ce1b440e6440b846a311c692823907b6330c204c6a10709101664281131919038606680e0853f0a7c1da410f880a043c08a8113180d10166098d4902223352196ce730659100e269816f079e0ebc2a783da87fb039c074896487f71a841ed43f985da08ec3d643f387660f2a14dc4e909de178a0ebc1d70aa616bc2df8e2e831735bc0c58c208513124c073829a800b0014144402d800a00b21f2c00512250f2e00283ca87b700144ab43d5800a27fa1e8c00512450f3e0028930878f00141e843c1800a0f3a1ddc00508810ee60028946876b001448043af800a235a1d6c00512790eae0028958870b00144ad435586aa0e141d581871a96104c70043ab9bae104c69a43859c0e061c6ed43559b2632e46c74341868206640cf8a18868328c40cb8b62866f0a8c00642c9831e087a163c2c705910b9637e849914010b6e341868501b90b4616f8e45132d078e0f1892a852312040c441c1844a10140e081c318d506f637a81bc84e709d431041eb8b8a07aa0ddc0050376248a10dc0050d3e25620e9c00511d906ee35789568127234404988ca82bb06a40dd40b38b0624e2058c1ab046a02c204ec09f11f50016361800505ca0b6c0028336801704bc1ea83aa800b12840a680b3000a2d54177836f001631cc0b484870dda0274349871b070d001600284d6816700140e9409d86aa001636182db0436001423784d904e608e418382e30016057405980df04ba0b5404e82a904e9027623783af05a20344123829115522a4c0b088dc800b086c04e81c904e608e400284d905aa183451b409d80161a8c20784d9013a246415481d187aa0742139c00b04e61284651814c84e7057410d848f0682136463980cb0dda1b9c38d83ad077e14cc1c281c904e60b4414981b5023617e403c86750cfe137c18f84b4870b1364247815d075a14cc1df8c730dd21ee4005821b081e027416882a903a20ebc1c28099128617e418085870ced0746299833b04d6277a0aec00b0876057424183ae82bb136421d8435075e07241ea8a3706760744306830f02b90ebe351894c85e30bc447943978a5619f207cc06501f10e1e2fc82e185c2058414f825e813b11bc04e43858c060e1204ec43501390e162178098813b03a404e418188e606021c1c5c508b90a861778a88849705841508d928153092c05443818a363d521becd551c3e104c70840a38146161c2c188ee86f73d741a58370865b38dc2c742d587aa080409782d509950ca66a884191c1d0c8e1b9850f0e550c4e25d84b70c99043e0878c16861f04bc71b42f1813e250a174c41f11c9) (ReplayFast.packedGroup 6 0x234446388dd01ce0b2c17f809f0b0e1bec37e86ff0d9e1f0c0e0869c801f011401d8077093a08ec11c8225001e02f2070c8f31286061c0ae400f8076126c0e482210dee1bac0f1800f05d102f645988c5117206a42a88118808b004c01d80770936072424e823b0472011445888db11a2075c4634045802600ec03b849b039208ec11c80bd008a0c7c0708145126a23c41618904828b025c21b82a7049612bc64140e18076126c0e4849d118622d421b824a817b00ec0b7854500ee126c0e4849d047608e411280bd01c222ca05ec03b002601dc24d81c9047608e411280bd0076126c0e488e9048223c203bc03b07b20dfc03b40e1835202f408c88b8817b06a457686f70df61bac389820503c501de11c803b028202d418f81e9003a08ec11280e103f6051403b88b111b62344469809f141d01de11c823b028a025c11281a900ee064c0078587118602f464386610416080a0c9c2250b02172410a88b90aa2064a0a2c8e911e223941fa88c681c314cc4f1867d0bf21894101814511ca23cc07088c6828b082c0a288b0841706a403b800f118a038445c40779256250c03b81188407234c49c88bd001e23a20fdc09712c224dc46e8187011227820f4c41d0075079e24c83c883bf00a45fa846083af189c6b841d581ce05620e9c961126a252c68e88da82ef098c4f184390a7605dc4ef41cf84b200ea0e1c3d31d3907061bb8271082e0ef20bbc5eb04dd03d607a8176836736ac0d941bb8d3e27120dcc6ab0d4a27ba004c0150011061e17888c4821304240c3418f8c6a13f203fc07f082610446a240f581ea355c20c8e2a830b0f4c01d417b9a7a01fc20a8dee82ef353c70984151c3105c60ef8466820b0414383817102ee0dc41b983d3017105de05f8e8f00e619f4154814101ed05c633f82a902e10416082866d02e218f43118141005105c606b80d308fa08c2082c141020a035c0a9835d09790416014862281ff177407f800c80eb04140b8404b8a3e01d4025410f8936047a082c105021d03c607888c282e3043c12781070216302a084c171022a3482081c1030212041c0888c148213343466c810b18190416082810d0212303a0b9c479071a04920b8cc43021a30520b0c43703f5057e16981c8829f053c4b086ab1251053e34f86a5124d05362b783d71999052e0658020827703a414b81e881e711347ba40db8936036a05ec2a51171004e343859b0026070c07980bd02760c7c131413b817a004c15540bd8d0e166c00981c307b21a1c2cd80130386055424084ab093a0c9c13c86870b36004c0e18155090212ac24e80fb027602f405c89e282770d9c1ad867f0c26158a05ec10f02ca0722009c0130aca156405e813b02961c0433e40bd8276004c2ac856d0ad602f45ae8142827700ec0798263002600ec24e84810baa12aa009c01319be04ea009c0131cbe007e240803a802703cc00985d905de0f640a6401382be004c079852d0bae149c06e801f047a05340c78481029e150a00fc52d0a4e057c06e801301e6359c661823906320aa4227866d003e0b342a1415f8c1605dc226868e80272d740a680f30bb6149c29684811f3a397c30586730cda0af415d82bf01ba0a1400f821f00261eca09dc43f029903ce079803a826b0abc2c540f382be15ac07984810956127409d86130c1609cc09a415f890205bc07983a0805b334c66c8cdd19ae00b464940f38d0e166c07983d9038503ce1ec80f2828b35c446840f38b9e2d740a6406984ee01c478680f300d20d2c53040ff8aa6075c2dd85b71bf503ce7ae834b0f5d01b6496843d126901a679b834b06e609dc587405180f601a41b54019846a0bb456180c709ca006201dc145029a00ec1d5869f070a01b4146803b07560ed4079859b0386032c65183cf08f20b8c17781270dda1c6c02883b9041a12141d783870d2501460658ca3079e11e417181270dda1c6c37487110c0208a421e8051172e097c1d7839503920adc15a817b030a065c3d5881103a503ce21183aa80db0c2401d83ab00da0e141778321076a0a8c3538225070a0034651823b079e079c1d7406d843600ee0a683b5007601b407983e50526091c00686a1070a05a45aa83cf077211e454b8a7f075a096c37786f30bf20b3c1e183770e92330c1f6839080db03cc1f2803b028a166c0e1847b029a0ed414f824715422c6455486e902be0ee438e81d3177201b431280df01d22c040e440f3829a00ec21f800d081200ec21f82a916ba2d541da823501ae0dbc05180b7041500ee07f8171070a00ec0b0840316b900ee0a280ff02e20e1401d800d075e03cc2c28301045606a418682e705522d541dc83b7132a0f3c37480070e221c8c31d81d482e300ec1fd40ff80760ebc1f283b502c2091c00683ad01da0f3c350838516aa0bbc1dc80ff05262db20b0c03b037503ce35783d08077053401d862502e20ed415483af053e05840b9838519462d741e7822501e505ce0658aa10dda1c6c17085f90cf105c61d783e50b3606e423d8325076900ee1d7859b02e2100c1da803b03720f9423d832480770ed406583af05522d7414f838502c200ec23d8b1919c6366c15b82b50ee218ec31b81cf038204bc1e74171875e0c040d481450612096c173822702e60f9415482f90d3a080c3de87bf02e21c6415c86cd048a215414081c901be)))) (q (q (ReplayFast.packedGroup 6 0x1abc0064031886611d406683df09220c0c1108cad073e020437b862d0dd61d640ec83f70106138401883350d92181a03fc303051101c6219843712950186030817080db01fc0bd406b8d662502031c0e7092610dc0a580cb0546058419b82b50dca194459e4061810a119a011c0cd00461d9c095405d852e0b4202bc44b089a33b202ac0470b8d014e18380b0808f0f6401d404185da05ac0fb81ab008207b201fc37d065210542088d4c807300e401f84150832331201fc1e1194100e66638ccb08263292015c29b02ad00960d881ab01210046350800c800300446c082110056000460d8d81022a35e40888ce1002200946c183710cc6018a012c0011836360408a8d790216347c01282691b1100ae6c080011836042c68f811119c202fc08a8d790056362c210827b142500ae6c0865900210096008865f1b0100460008c1b0022347c0858d808023000460d8d81022204546708d7900560094008402b808e35f4207815d01a500960238d7d004a360c1a58d630a16000460d80551b020d343a1876d07760fa406a40119b02000460d80471afa00946c1834b1ac6142c05f8055007235ec01f8c6900220e3c6c284e5005603dc73f8137081e32a41a6873f0e82397476f8f1500a636246c3867300ad00ae0238d7d004a360c1a58d630a16000460d80551b0200e46bd826102ba09ec1a68d8b0e7e1d0c72e876d0ede3c541dd86331b120fa42f286730c3d004600880471afa00946c1834b1ac6142c0008c1b00aa00e46bd802b04c2057413d834d1b161cfc3a18e5d0ede12c419a40118002360460d80391af6011c1b68185005600946c18e7f081e00441f483ef1b1219cc03640479b02000460d80391af600946c1835d00ba0444670803f18d20e240008039004a360c1ae80730566000460d8d810222338401c8d7b0056103c00883e901ad00e60128d8309d2000460d8d8100720d641b18d7d022204546708d79017e02e402380690686358c1f483ff0a1601840db8d8b1e8610443a1876d077501860008c1b00aa01740128d830b3614cc03083b3076232a46c3806b018e054c347829d07a901860c08eb680730cec0008c1b1b02044479f8ce0804b00940008c1b0a46262c0d3837b1af100960008c1b1b02148c088811519c235e402380bf131601c413b86c51a5228ac01281b102d9000601c803d1b020004670810716e90006030803906ce360c6c080010cc6196c6c48f3b1b15000601c803d0c4600e41ad8d7d06ce360c27f80011b02347c04a87430eda075a031cf3b1b11018601c835b1afa0d9c6c184ff000236046bc810d0cd6044c68f8ce100c202fc3a1876d07760fa4740403980c600e41b086668073018c6be80391b02141c2858d8b1ac639c47cc4039807235f40318d7b00ba36040458c6900620e2408c8d1f017a025208ccd7b0072017463483890062018c6c08061017b1cfc72e843d06650186000803900ba0d1c1a683b3076201846548d871ac6085c73d408b806e2dd43348d8080c735ec0008d8100c631a41798d7d011602f43a1876d07760fa41f8898519c102f6000803900ba360404a83471a3e0ecc3d28ca88117018c63482f31afa00dc285840d1ac5018e6bd8001007201746c080310712022c654806300220fc47a08ce0802300441dd408b807201741c48001011602f46be8361028902f602d83b3017a0d22045c03900ba022c1478d7d06c2360a008c76b066500060d48039002235e40ba8d1f00d2358c2078001032604646be85050582361a0d4c1751a3e00446bc8039081e00041ad8d7d02ba3b9a08cc1a90072103c000805d1af6046463481931afa0d8416081c11b05046601c840f023105d66c084131afa0d841ad8f830072103c13240118072103c000805d1b02064c6be836106b60b046c18d7b1b0e06cc335811309f605d46708c690022347c1358f82832700e420780010326360201ccd8106d2360c01c8d790322358c0898f1319c100e61af8d7d06d20744333835f1afa07ec6708039081a358c03083691b0613fc1a687430eda075c6c041fb86d2360c1af8d7d06ca35ec6c083f11e621ce43b6866703a20eea0ebc3bb07d226120e8cd81081e104c0e8815d9b021044209815d1b1507465878d1e838306cc0ba41a9886e36020c9c4130412347a0bfc0f302fd060675583c082bb09ec68f41458b76360a08cc149000103861e1800c817b3aac1e5409f8d42259a049c3d902a901de0a0803a808b1a7c461400f807608e403b84570912126c24e81c9001e328c04f80931166231445d88bd0602161c14188b7017a1d5c3dc869f0d3a011446140bd8076127446288bd093607240c088b4813f0f642bb81c30676174c057805180a20dd2049c03b00ee126c0e480e70126003c651803b00ee127411c8225017a038405e83030126003c01d8077093607241128119013e1a7c4a0831f073e074449c4119817a0c0c11c81190d3e23c208cc2390076003c03b849b03920c7c1cf81d111d102f6049803b00ee126c0e48239044a18943138631017a027c478824911c1027e0d4809e817b2504124890c813f0b2c38a82048127003c651803b00ee126c0e4849d091208ec11c88b111a2231c46e80e701260b2c17f85870dfa1f0c34f869d11b601163128248801f00ec03b849b03921274244823b0472011400788b1119e) (q (ReplayFast.packedGroup 6 0x35403b811900aa24a448c894d05be0bdc14b813b05a207241128067088a056c05e80db03021cc409c80691d510156015802d0d4a03540f48021008e046403b812d1212247c17589950dd21bcc3dc874b0f6e043404285810b0e015411b88e2810b12541bb82fd008e034c23480f30d3a071c312838b160a1302016c14304ba017a015c013005600b402f8142805b02e403b817b010900ae01580870a66011c01781e908ae03540728e9d01f60d6c01e81c902860594007836f130a1cac016402b8a66011c1ba80130056063c023802f067a03f2015c533008e0dcc1ba802b0392064c06781e906760cfc22b80d50286059400781611b1a0dbc5c88009199e33740cc80e28327004c0c7c021010a063c007817b8d4a05ea0c7c533008e0dcc1ba801300ce015414d84c9032900ae299804706ea004c06c802f031e298401080850d4a05ec0078161005612d207ec0fd01f603ac06a80d2830314cc023857500a905fe48486a5123105ee04488cc82ef1a7c0c34175923e1a944a6410d917601dc48e40e1812a01342fc805f003e081c05881e30dda1c6c02f894116c223ea04ac01b128501ae01080e1001a250c35b809500be01aa00cc18502d22abc00c833b0219006600c8ba102d2061455780d706de00341e28d110b56346a0b8c0d901a505be1b3852b02db1464087409d813a0032022c0e7008905ae6518207012d059e00d896082c3003c2f0415d803623120acc1b90376271a0aac30b02cd018e4b489a900c627120a9c0df01b50536067814b874e115c0694095804200341e1891c809308b4024403b812a00ea0a3c17f007505160a6803a8127024c01d414182ee00ea09bc1c30075012e025803a820b041401d402f805e00ea095ce610075049e133803a81e703cc01d40db81b600ea08ccf63007504560aa803a82270dfc01d4111852200ea00bc0170075007600e803a821f333401d410d985e00ea026c04d0075042e0b7803a820f339c01d40f799be00ea075cecd007503a676c803a81cb399401d40d9893600ea06ac49d0075034e255803a81a3129c01d40cf88fe00ea060c153007502fe01d847f0a1a0cb205ec1a3007502ee67f8d01082233f2054c03f0b7e003204fc355033a060c69b4099898e00ea048c0990002024412840998176068407540918306066c613404986ea01244c54067808e07ba022c0e9013e0ff2020cd3f0b76350a00dc01b00be010434f803b00be0242020c4990d3e245c033890480371a840068077008a0c0c34f803b008e003c02f802108f224145508cad0dd2072437a81531296074c16e801b0a8a0104060404580be0112048c1411185017e02f8b550152003401084790076024404c83030d42241c0658c7f195a1ba40e486f501b1026601d8b5502820272048c05f16aa02f202fc0a9001a017c01d802108f2026448788f505c603440a0812703b622dc37489190dea08840e48091002e072c4654091807605541df809081330aa4054800d007600841b7814101322d7405f409986de0aa401d80a9001a193c0108479028202fc343804d0bf2033c0e4809900620cac47e4099917a026445a40cf80760084054800d05520dbc0a080bf0902359c2a2822508f218f40aa80e50cfa0efc06f8523019e22d463f86ef0f32170c2c188ba819f0dbc0108479019e23f41f18a68819f148c01d8155077e12046b385450152003401d8a690dee1bec375879903b22a5c2e184af0b0a005c46f40bf8076193c23c809d018e02fc0e486a1093618f448386790cfa31fc27386210dd206f40c740c78d42253205fc6a1006102f6054800d00be1a8448c40a98152003c009805f007614cc21c8545017a0aa421f82990cfd02f648788f505ba2462054c03b001e004c02f802108f211f40a0801d008e14cc21c845509360a540e48bc5087e23d419588b680bf008423c80770152017c05e803b116a12cc374871d028e033c0e440bd807602a402f8077004211e417d80471ec6054c24481c91d3632b437b86eb083e23ec464863102f235c42c0805311bd02a602f8b55001a01dc010809d08f21a8412b890680bf01dc02f802108f222f441686f7164623f202fc03b0282017a04ec6a11189017e05e80bf07d2035c06682610076008423c86810902004c6b3804d05de13b42fc860b013a0c1c00b809700be07e40638c59148e10cc054810f0391031e0da84ae813b004c05180b5193606d445a809d11bd02fe01d80bd0902004c6b3804d0a7613b42be8017016d02f605f802108f202f40da40bf916a079c48340bd8c060e7446240578866336a010c8f900ae067c01d80b91172015c06580bd126e0c0c01081c919be011c4678153045224b205ec69f00af02fc485824700ae24dc01d80bd009a17e449a8b55125a0a4c53f40bf80ae24dc49a80bd16aa24b401d80b9117200c454b81c90dd206f407240bd926a015c49b8013001a1abc48d4057926a02e445c83030932015c0ea81c880af02e445c86a1001a011c24c83030076126c255806702b2242c06f8056817300ec0a0891b0d4a24dc35786ab001a004c49a40b1807602e446e80b10392236c3538093001902e634f88da8163236c05888cd11920b8c01d8063028222c2058c6ab11b5000e00181f6812b337c0098e388123243404d88e0811723c404d8940810b24dc04488dc8107) (ReplayFast.packedGroup 6 0x140c06b80a700ea0c7c022806d0b82065c0e68c0680330aa4182850301ae188403a867904fe09f4048831d147607f411f40118002001400a818501320db419f8025024e00440f28019009a28cc0ef826c80230db4274853509be25fc2ad8011063e0794281807880230a1c00881088073031c0064015800a00040c28372802300340e4815f02ca16ac6b0400580ce009400281c914f603e400a8c1f0046018c0c28001002231ec01bc03f007203c41d9804b086e385a008c005002202540a14011830a0d9c01b4005804a00540c28001007a0dac287833b001a29ec60f840d01f2050c05b801100e608bc05181c911d210cc0024011863e072427b80108097189c078403d86ce0614067814b144e06140b78019028500de01185290a5e023a012c0d9024d00560c280cf02e2019c00a8185006e0d9c012814d04a6043a012c367002a08d405e8024806f000400a803714f603e40c2836b0a1e103419e81c90022032410780ac806f005418f8048804b289c0724015804a00f40008015030a103403d872b067a08740328157009e072401b804b00d9013e0678170806f08740e480370097055440a4037815203d2012c001030a0dac00ac18506ce009400a8037043a0f34289830b059100de0a4814c804b1394087401582ae02fa008c355002206740c88d6d03ba35a2008c011013e060c6f284131bc100466e18daf082634aa000c011067a000400a8025009e0614028807d06b6012c0c2806f06b600da025c185024e012c06989b880a300441ad8001002a009402781850a3e26e4069804980ce050a012c51106b2039407483790a023caa00ac001030a00541ac814c802b0004008833d0016147c00a400b819e03741bc800a802b008c050801106b6013c15889b88023000405e80e480030bcc0008011011a00540c28025047a0dd419e83a302ae1762021c023029d00960008011011a00540c28375067a0e8c2ee81570dc20122000c185011a013c00a8011004a0dd41cd833d015e090c00080cf006e012c79b851f0dc207d439d811f0156050a01bc243010900960c2835b006e0142008c2f3011a028400a804f030a033c03b8375015e049c0b883a317ea010c025810b1b1a04c4012801081a70c7c04240a1830a0584007851705aa12d2046c015030a033c1b083590119023e06780dd061e14d2046c171066101be0258126802b061400a806f0a2205b2037c2f3002a06141ba401586b6013c1ac80cf030a023c046833d0736028479b84ad0676034c037835301ba00540d781f3039e05f41fc80b681a70d6c02783a306b2033c0c2808f011a0cf41cd80a11e6e26e46c6812701aa0b1407f40a181b229841a882db014101f606780dd0a3207fa027c07d030a033c288835909d603741bc8e37009e04aa05ec457024d01f603e818509ee0dd2056c26d024d02560238160810b003408e898b02a216fc0c54001810a3114000819b033a30da042c085183a00040d28d94810b021461f8199186502160cb8ab480f301341e280ac808301042e085bd1aa5005606782db1cd2037400a837907cd01ce03985ab0b7637f2039cdf10b4a37d2012c307004a088a034c01b120d0046008818680c701a40238073022a193c0ac804700c601cc08a809480e7011c039811301aa018c042407380c601a4039801d01aa0212039c1c9017a01dc039406380f2011c03480cf03d20cec0b880d500c6328c0e480bd817a1a7c4f440bd8d3e09044b6406383d2035402380cf02e201a4327815910120b643558063138501e603c80b9808e033c0f4814502e2115c0728bf5010f3cf4159407980f20216070814280f3011c034864f01aa01dc089815880e7193c0ac406980462502033c0d5024d00be03b80fa805b05dc07840238046019c02380f302860c346e4802d13c6130413d802e805b01a4023802300ce050c06a8119005901a629980470046019c0a180d503d204640798dc9096e04d2033c00f0552019c4f184ed028101760e7811880ab0c0c1728220805f14cc02380d5027e0e04191402d808e03cc299801301aa3724069802d0ea2130c31d8621098100b607580508057012c73480730515008e29980470056008c017805f005a151403385d90b02004c0bf82250182004c02a8929129a0bd402e4055844a00bc01080d901e60bac09485510dd21bac3dc874b0e5e015448e88cd05fa12541bb82370d3a071c471862502a6045a02ac2f513d900b6011802f008e030402f801302fe00b40668174805b011c011817108d200ac009802f0042030402f81250dda1b9c3748533005a24a44a68943052e12541bb872502e60fac197811b00f20dd2016c047004605c4234802b005e0084060805f024a1ba44b186a5123e247424a83770e4a0fb40b940238056004c02381c900aa00b40f4811901a611a402f89091252247c1758022805b011c0e4802d062600ac299845908b603540e780fb02ca003c0b081410a2a2054779831706361d442f982d7004a084c6328c61031a318a02ac311002607240168533008e050c06a81e90232015414686df0a36158a016c5330026011c33e828d005a035403b8119039201544848929123e0bac09e40558d4a24644a682df027900b626085f9005607240a185330026011c007816100ce16042a28963123205e4462402b808e03cc009802b005a))) (q (q (ReplayFast.packedGroup 5 0x541ef8433073e02046868c99083618bc2388006802b073c5aa82ef001a02cc02a805f0c4a0e5c02c40098c9e073c068805f0022002401c4013801a1a9c2154005839e036406a82a90cde19cc07d80048013036422b845514aa04dc19d8009010d004603f8030801f35442d585bb0b6e356c6ab8b0b1ab10016008867c8007011c0098015001e000c12a8023003200540018ca30c3a011c54180d701620dbc1e284070311000e00a80770006008400c8023003602c406b836f000a18741e2808918b90016001801900260054007800506de035c011801b01620c1c340801f0216013417785650ab22e0c2a28db30c3e009c08085ef0bda018406c802b039202ec0388c59037e33aa002c01b002600540118063000a0a8401182ac800b02c4010815d000a125c74d8bad0ded006e00980150046006a001c013002a0c1c0078097073206ac03b800300a628ac7608218803707dc00182ac8033008c00a801d00360a9c00c401d802a011c0078013021601342ac82010241006e00a80470182072400d8437003300640b3401b802a011c06080770032008423c81c902ba030c03440158286035401180470226053a009c0150026035402381130036193c0a7401b802a006c07b804280370054116801500260354011801d124e252c17b823305a1005603b80138286004c0498023008e0304031802502ba059c00a80210266006c37b86fd11e6253437587590f86026c2c3843d019a0b1c0ec40158036061a009c0150216156400f816b05de328c00980f7001e02d40318047039202c4010802d086e00bc02580891916323c1d981010a363222017ccc1189e089c71e402d81ee004c058801f02d6328c00780b5007603c44788227189500560e480630046005400c815d02ce189c6b8869f11e5006619d80b8802b02d406b861d078a0dbc0168c9c8023008c0088015063e006408a8025018201ac06b810280330dcc1ba80230032038c08185c10019006606b8009080239ac33a40158286008c00c401180220aa401180150033035408981c4802b1c04008c011022a044c06a82ab0392059401740118032072400a802f009201740118011086601ac6a8402f80460c7c020800c8033008c0a380db06a20094738806b00320c7c07781ac8033008c0e240158046072402280770389004601a86af0d422732005c3770751001e02d8122800b006c48c40018092001400080cf002a06141b684e900ee001c03180230a52003c097800b01ba05c416a81c90bbe190c05a853f006e077c17681ea800f00940028001030a0db419f801509d20264093845b00221404295800703920064017864d007e) (ReplayFast.packedGroup 3 0x3640e48003039e03540078005000222f45aa809c8003003c0e780d5000a017c00688bb0b06001c14188b7060a0aa413a8000800b003c00381cf01a2039c004804d16aa001406b836f00ae0052007c00701a2003406a848900261a9c4a088c30442004407380550dee1bec4a5800f0dd61b3c208800b120a03140104007801a036406a84550052001c35388c300220c0c4a58623120a32b423c8a550041001e0e780d901aa0294068800d08aa001c45d858300be041452a88bd086603346868c991a2a0ecc0b18d0a800f002406c81cf04421be4366830301aa03ec15480a50052037c0688489009a2d542fc839306de)) (q (ReplayFast.packedGroup 2 0xd1419c8111020e00cc48f85f910720722002c003001a001403b86a70012230c00980070391004e181800f004211e40028cad1209001e00288c3001e008408a83bf1282022c0038003001e008400680ed016100460018082801f000409340098006003435086a712c1001e0b48016800b0004093805e8003) (ReplayFast.packedGroup 1 0x14008891d00060004008800503e2071447b800f004211e40658c7f0dda1d6c374874b001a0ddc2c1849501da1c9400588cd07ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26022 : (runProg 6 (evenMask 217) (s26022,get4 s26022 0) p26022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h14 h20 h63 h64 h72 h76 h78 h80 h84 h90 h100 h103 h108 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26022 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4234,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1169,Z5954,Z1169,Z1169⟩,⟨Z2182,Z6734,Z2182,Z2182⟩,⟨Z2962,Z7699,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z221 65),(R Z4625 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,Z6120,Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z6979,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z564,(R (R (R Z4833 u8 8) u72 72) u90 90),Z564,Z564⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6354,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2579 49),Z7236,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩,⟨⟨(R u20 Z990 20),Z5477,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1925,(R Z6508 u108 108),Z1925,Z1925⟩,⟨Z2787,(R Z7505 u108 108),Z2787,Z2787⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4360,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1199,Z5992,Z1199,Z1199⟩,⟨Z2235,Z6800,Z2235,Z2235⟩,⟨(R Z2997 u90 90),Z7803,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z321 u8 8),Z4696,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1428 20),Z6162,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2435,Z7059,Z2435,Z2435⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4853 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u128 128),Z6392,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2626,Z7309,Z2626,Z2626⟩,Z3575⟩,⟨⟨(R u20 Z1006 20),(R Z5564 u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1967,Z6550,Z1967,Z1967⟩,⟨Z2843,(R Z7524 u108 108),Z2843,Z2843⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4436 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6024,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2263 u36 36),Z6834,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3045⟩,⟨⟨(R u65 Z446 65),(R (R Z4780 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),(R Z6208 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z7111 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u100 Z1753 100),Z6430,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2726 113),(R Z7336 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3645⟩,⟨⟨Z1108,Z5694,Z1108,Z1108⟩,⟨Z2032,(R Z6604 u108 108),Z2032,Z2032⟩,⟨(R u64 Z2860 64),Z7544,(R u64 Z2860 64),(R u64 Z2860 64)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4530,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z6919,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u12 Z513 12),(R (R Z4814 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1505 29),Z6258,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z7203,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3427⟩,⟨⟨(R u20 Z894 20),(R (R Z4901 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1854 100),Z6470,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2769,Z7393,Z2769,Z2769⟩,Z3718⟩,⟨⟨Z1137,Z5808,Z1137,Z1137⟩,⟨(R u109 Z2110 109),Z6654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2891 u128 128),Z7599,(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4316,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1179,Z5962,Z1179,Z1179⟩,⟨(R Z2186 u108 108),Z6752,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2970,Z7718,Z2970,Z2970⟩⟩,⟨⟨(R u14 Z267 14),Z4652,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1411,Z6130,Z1411,Z1411⟩,⟨Z2382,(R Z7002 u108 108),Z2382,Z2382⟩,(R u64 Z3169 64)⟩,⟨⟨(R u12 Z573 12),(R (R Z4838 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1582 93),Z6362,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2590 49),Z7245,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩,⟨⟨(R u20 Z994 20),(R Z5484 u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1937,Z6516,Z1937,Z1937⟩,⟨Z2810,Z7509,Z2810,Z2810⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,Z6000,Z1203,Z1203⟩,⟨(R Z2239 u108 108),Z6807,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 Z3006 63),(R Z7819 u108 108),(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z325 u8 8),Z4712,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1446,Z6178,Z1446,Z1446⟩,⟨(R u80 Z2476 80),Z7083,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4857 u8 8) u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2660 100),(R Z7313 u108 108),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3596⟩,⟨⟨(R u29 Z1044 29),(R (R Z5600 u90 90) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,Z6564,Z1973,Z1973⟩,⟨Z2847,Z7529,Z2847,Z2847⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4456 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),Z6036,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6887,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3049⟩,⟨⟨(R u14 Z466 14),(R (R (R Z4800 u8 8) u72 72) u90 90),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1491 93),Z6216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z7154 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4885 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1787 u36 36),Z6440,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2743,(R Z7346 u108 108),Z2743,Z2743⟩,Z3675⟩,⟨⟨Z1117,Z5732,Z1117,Z1117⟩,⟨(R Z2051 u36 36),Z6616,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2870,(R Z7550 u108 108),Z2870,Z2870⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4590 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1380,(R Z6074 u108 108),Z1380,Z1380⟩,⟨Z2329,Z6947,Z2329,Z2329⟩,(R u64 Z3071 64)⟩,⟨⟨(R u12 Z522 12),(R (R Z4819 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1509 29),Z6270,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z7207,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3451⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z5260 u103 103),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u100 Z1863 100),Z6478,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2773,Z7492,Z2773,Z2773⟩,Z3725⟩,⟨⟨Z1144,(R Z5821 u103 103),Z1144,Z1144⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨(R u49 Z2901 49),Z7637,(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R (R Z4036 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4336,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,Z5976,Z1184,Z1184⟩,⟨Z2197,Z6767,Z2197,Z2197⟩,⟨Z2983,Z7774,Z2983,Z2983⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4660,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u20 Z1415 20),(R Z6144 u108 108),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7029,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z580 12),(R (R Z4843 u8 8) u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1606,Z6372,Z1606,Z1606⟩,⟨(R u113 Z2604 113),Z7269,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3536⟩,⟨⟨(R u20 Z998 20),(R Z5514 u90 90),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1945,Z6526,Z1945,Z1945⟩,⟨(R Z2835 u127 127),Z7514,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1212 20),Z6008,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2245,Z6815,Z2245,Z2245⟩,⟨(R u63 Z3018 63),Z7835,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4769 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u90 90),Z6190,(R (R (R Z1465 u76 76) u84 84) u90 90),(R (R (R Z1465 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2492 49),Z7087,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4871 u8 8) u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1733 u36 36),Z6412,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2668 100),Z7317,(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3620⟩,⟨⟨(R u93 Z1082 93),(R Z5618 u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,Z6578,Z1983,Z1983⟩,⟨(R u64 Z2851 64),Z7534,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4478,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1322,Z6050,Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z6903,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1496 93),Z6242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2519 113),Z7175,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4890 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1800 100),Z6454,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2754,(R Z7370 u108 108),Z2754,Z2754⟩,Z3690⟩,⟨⟨Z1121,Z5741,Z1121,Z1121⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6632 u108 108),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2878,Z7570,Z2878,Z2878⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4600,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,Z6082,Z1388,Z1388⟩,⟨(R u45 Z2334 45),Z6951,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3087⟩,⟨⟨Z551,(R (R Z4823 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1535 93),Z6278,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z7212,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩,⟨⟨Z936,Z5424,Z936,Z936⟩,⟨(R (R u100 Z1868 100) u108 108),Z6486,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2777,Z7496,Z2777,Z2777⟩,Z3735⟩,⟨⟨Z1148,Z5839,Z1148,Z1148⟩,⟨Z2151,Z6678,Z2151,Z2151⟩,⟨(R u113 Z2933 113),Z7661,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4348,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,Z5984,Z1195,Z1195⟩,⟨Z2209,Z6793,Z2209,Z2209⟩,⟨Z2993,Z7785,Z2993,Z2993⟩⟩,⟨⟨(R Z298 u78 78),Z4668,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z6152,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7046 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R u63 Z3228 63)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4847 u8 8) u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u80 Z1640 80),Z6382,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3564⟩,⟨⟨(R u20 Z1002 20),Z5555,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1956,Z6540,Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),Z7518,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4416,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1236,Z6016,Z1236,Z1236⟩,⟨Z2254,Z6826,Z2254,Z2254⟩,Z3033⟩,⟨⟨(R Z352 u103 103),(R (R Z4775 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6198,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2507 113),Z7091,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1737,(R Z6422 u108 108),Z1737,Z1737⟩,⟨(R u49 Z2682 49),Z7330,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3637⟩,⟨⟨Z1095,(R Z5636 u90 90),Z1095,Z1095⟩,⟨Z1998,Z6586,Z1998,Z1998⟩,⟨Z2856,Z7540,Z2856,Z2856⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4494,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1329,Z6058,Z1329,Z1329⟩,⟨(R u109 Z2320 109),(R Z6910 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3058 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4809 u8 8) u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1500,Z6250,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7180,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4895 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1847 100),Z6462,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2762,(R Z7378 u108 108),Z2762,Z2762⟩,Z3708⟩,⟨⟨Z1133,Z5799,Z1133,Z1133⟩,⟨(R u100 Z2073 100),(R Z6640 u108 108),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2887 u128 128),Z7580,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4610,Z141,Z141⟩,⟨Z1395,Z6108,Z1395,Z1395⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6956,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4829 u8 8) u72 72) u90 90),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z6286,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7221,Z2575,Z2575⟩,Z3463⟩,⟨⟨(R Z984 u84 84),(R Z5441 u90 90),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1905 109),Z6498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z7501,Z2781,Z2781⟩,Z3758⟩,⟨⟨Z1158,Z5848,Z1158,Z1158⟩,⟨Z2159,Z6692,Z2159,Z2159⟩,⟨Z2946,(R Z7671 u108 108),Z2946,Z2946⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1170,Z5956,Z1170,Z1170⟩,⟨(R Z2183 u108 108),Z6735,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,(R Z7705 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),(R Z4636 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,Z6122,Z1408,Z1408⟩,⟨(R u109 Z2360 109),(R Z6985 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4834 u8 8) u72 72) u90 90),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6356,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2587 49),(R Z7241 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3498⟩,⟨⟨(R u20 Z991 20),(R Z5481 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1930,Z6510,Z1930,Z1930⟩,⟨(R u63 Z2795 63),Z7506,(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,Z5994,Z1200,Z1200⟩,⟨(R Z2236 u108 108),Z6801,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2998 u90 90),Z7804,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z322 u8 8),Z4698,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u12 Z1429 12),Z6164,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u64 Z2452 64),(R Z7061 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4854 u8 8) u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6394,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z7310,Z2628,Z2628⟩,Z3589⟩,⟨⟨(R u20 Z1007 20),Z5566,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨Z2844,Z7525,Z2844,Z2844⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4442 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6030,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u45 Z2298 45),(R Z6856 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3046 u127 127)⟩,⟨⟨Z455,(R (R Z4781 u8 8) u72 72),Z455,Z455⟩,⟨(R u93 Z1488 93),Z6210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R Z7121 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨Z1763,Z6432,Z1763,Z1763⟩,⟨Z2731,Z7337,Z2731,Z2731⟩,Z3647⟩,⟨⟨Z1111,(R Z5726 u103 103),Z1111,Z1111⟩,⟨Z2033,Z6608,Z2033,Z2033⟩,⟨Z2863,(R Z7546 u108 108),Z2863,Z2863⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4538,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1368,Z6068,Z1368,Z1368⟩,⟨(R u109 Z2325 109),Z6920,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3066⟩,⟨⟨(R u12 Z516 12),(R (R Z4815 u8 8) u72 72),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6264,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2532 49),Z7204,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3432⟩,⟨⟨Z908,Z5216,Z908,Z908⟩,⟨(R u100 Z1856 100),Z6472,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2770,Z7489,Z2770,Z2770⟩,Z3719⟩,⟨⟨Z1140,Z5809,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z6656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u128 128),Z7606,(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (R Z4030 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4318 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1180,Z5964,Z1180,Z1180⟩,⟨Z2187,Z6753,Z2187,Z2187⟩,⟨Z2973,Z7725,Z2973,Z2973⟩⟩,⟨⟨(R Z270 u8 8),Z4654,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z6132,Z1412,Z1412⟩,⟨(R u45 Z2383 45),(R Z7009 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3176⟩,⟨⟨(R u12 Z574 12),(R (R Z4840 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1590 93),Z6366,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z7258 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3528⟩,⟨⟨(R u20 Z995 20),(R Z5485 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1940,Z6518,Z1940,Z1940⟩,⟨Z2817,Z7510,Z2817,Z2817⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4386,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1205,(R Z6002 u108 108),Z1205,Z1205⟩,⟨(R Z2240 u108 108),Z6810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,(R Z7821 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z340,Z4714,Z340,Z340⟩,⟨(R (R (R Z1460 u76 76) u84 84) u90 90),Z6180,(R (R (R Z1460 u76 76) u84 84) u90 90),(R (R (R Z1460 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7084,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6406,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2662 100),Z7314,(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3613⟩,⟨⟨(R u93 Z1070 93),(R Z5601 u90 90),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1974,Z6572,Z1974,Z1974⟩,⟨(R u64 Z2848 64),Z7531,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R Z4458 u90 90),Z87,Z87⟩,⟨(R Z1304 u90 90),Z6038,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2313 109),Z6889,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4801 u8 8) u72 72),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1492 93),Z6220,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z7156 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3327⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4886 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2748,Z7347,Z2748,Z2748⟩,Z3680⟩,⟨⟨Z1118,Z5734,Z1118,Z1118⟩,⟨(R (R Z2052 u8 8) u36 36),Z6620,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2872,Z7553,Z2872,Z2872⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4592 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1381,(R Z6076 u108 108),Z1381,Z1381⟩,⟨(R u45 Z2330 45),Z6948,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3072⟩,⟨⟨Z524,(R (R Z4820 u8 8) u72 72),Z524,Z524⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6272,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2552 113),(R Z7208 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3452⟩,⟨⟨(R Z932 u84 84),(R Z5286 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z6480,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2774,Z7493,Z2774,Z2774⟩,Z3726⟩,⟨⟨Z1145,(R Z5824 u103 103),Z1145,Z1145⟩,⟨Z2138,Z6668,Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z7638,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4338 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z5978,Z1187,Z1187⟩,⟨Z2198,Z6768,Z2198,Z2198⟩,⟨Z2984,(R Z7776 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4662,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u12 Z1416 12),Z6146,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2395 45),Z7037,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u12 Z581 12),(R (R Z4844 u8 8) u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u64 Z1624 64),(R Z6374 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2605 113),Z7270,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3540⟩,⟨⟨(R u20 Z999 20),Z5525,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1946,Z6534,Z1946,Z1946⟩,⟨(R Z2836 u103 103),(R Z7515 u108 108),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4402,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1214 20),Z6010,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u12 Z2246 12),Z6818,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3023,Z7844,Z3023,Z3023⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4770 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z6192,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2498 49),(R Z7088 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R u64 Z3275 64)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4872 u8 8) u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1734 u36 36),Z6414,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2671 100),Z7318,(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3632⟩,⟨⟨(R u93 Z1083 93),(R Z5621 u90 90),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,Z6580,Z1984,Z1984⟩,⟨Z2852,Z7535,Z2852,Z2852⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4486,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,Z6052,Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z6905,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3054⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4806 u8 8) u72 72),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1497 93),Z6244,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2521 113),Z7176,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4891 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1801 100),Z6456,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2755,Z7371,Z2755,Z2755⟩,Z3691⟩,⟨⟨Z1122,(R Z5792 u103 103),Z1122,Z1122⟩,⟨(R u100 Z2067 100),(R Z6634 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2879,Z7572,Z2879,Z2879⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4604,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1390,Z6084,Z1390,Z1390⟩,⟨(R u45 Z2335 45),(R Z6952 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3093⟩,⟨⟨Z556,(R (R Z4824 u8 8) u72 72),Z556,Z556⟩,⟨Z1553,Z6280,Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z7213,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3458⟩,⟨⟨(R u20 Z941 20),(R Z5434 u90 90),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6488,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2778,Z7497,Z2778,Z2778⟩,Z3739⟩,⟨⟨Z1149,Z5840,Z1149,Z1149⟩,⟨Z2152,Z6680,Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z7662,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1196,Z5986,Z1196,Z1196⟩,⟨Z2211,Z6794,Z2211,Z2211⟩,⟨(R Z2994 u90 90),Z7789,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4682,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u20 Z1424 20),Z6154,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2409 109),Z7049,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u63 Z3229 63)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4850 u8 8) u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u80 Z1644 80),Z6384,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2615 113),Z7287,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3566⟩,⟨⟨(R u20 Z1003 20),(R Z5559 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1957,(R Z6544 u108 108),Z1957,Z1957⟩,⟨Z2840,Z7520,Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4422 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1242,Z6018,Z1242,Z1242⟩,⟨(R u12 Z2255 12),Z6831,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3034⟩,⟨⟨Z406,(R (R (R Z4776 u8 8) u72 72) u103 103),Z406,Z406⟩,⟨(R u93 Z1484 93),Z6200,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z7092,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u100 Z1749 100),(R Z6424 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2708 113),Z7332,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩,⟨⟨Z1096,(R Z5681 u103 103),Z1096,Z1096⟩,⟨Z2001,Z6588,Z2001,Z2001⟩,⟨(R u64 Z2857 64),Z7541,(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4502,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z6060,Z1330,Z1330⟩,⟨(R u109 Z2321 109),Z6911,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3060⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4810 u8 8) u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u29 Z1501 29),Z6252,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R Z7181 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4896 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1848 100),Z6464,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2763,(R Z7379 u108 108),Z2763,Z2763⟩,Z3710⟩,⟨⟨Z1134,Z5800,Z1134,Z1134⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6644 u108 108),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2888 u128 128),(R Z7581 u108 108),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R (R (R Z4020 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4612,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1396,Z6114,Z1396,Z1396⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6957,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z4830 u8 8) u72 72) u90 90) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),Z6288,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),Z7227,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩,⟨⟨(R Z985 u84 84),Z5474,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1917 109),Z6500,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z7502,Z2782,Z2782⟩,Z3759⟩,⟨⟨Z1160,Z5853,Z1160,Z1160⟩,⟨Z2160,Z6696,Z2160,Z2160⟩,⟨Z2947,Z7673,Z2947,Z2947⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4246,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1172,Z5958,Z1172,Z1172⟩,⟨(R Z2184 u108 108),Z6742,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2967,Z7706,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z239 65),(R Z4640 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1409,Z6124,Z1409,Z1409⟩,⟨(R u109 Z2361 109),Z6987,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4835 u8 8) u72 72) u90 90),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1580 93),Z6358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2588 49),Z7242,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3501⟩,⟨⟨(R u20 Z992 20),(R Z5482 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1931,Z6512,Z1931,Z1931⟩,⟨(R u63 Z2796 63),Z7507,(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4370 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,Z5996,Z1201,Z1201⟩,⟨(R Z2237 u108 108),Z6803,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,Z7808,Z2999,Z2999⟩⟩,⟨⟨(R Z323 u8 8),Z4702,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z6170,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R Z2457 u16 16),Z7066,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4855 u8 8) u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6396,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2649 u36 36),Z7311,(R Z2649 u36 36),(R Z2649 u36 36)⟩,Z3591⟩,⟨⟨(R u20 Z1008 20),(R Z5589 u90 90),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1971,Z6556,Z1971,Z1971⟩,⟨(R u64 Z2845 64),Z7526,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4450 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z6032,Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z6857,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3047 u127 127)⟩,⟨⟨Z459,(R (R Z4782 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1489 93),Z6212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R Z7138 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4883 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨Z1765,Z6434,Z1765,Z1765⟩,⟨Z2734,Z7341,Z2734,Z2734⟩,Z3649⟩,⟨⟨Z1114,(R Z5729 u103 103),Z1114,Z1114⟩,⟨Z2038,Z6610,Z2038,Z2038⟩,⟨Z2867,(R Z7547 u108 108),Z2867,Z2867⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1370,Z6070,Z1370,Z1370⟩,⟨(R u109 Z2326 109),Z6926,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3067⟩,⟨⟨(R u12 Z518 12),(R (R Z4817 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z6266 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z7205,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3433⟩,⟨⟨Z928,Z5254,Z928,Z928⟩,⟨(R u100 Z1857 100),Z6474,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2771,Z7490,Z2771,Z2771⟩,Z3722⟩,⟨⟨Z1142,Z5811,Z1142,Z1142⟩,⟨(R u109 Z2122 109),Z6658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z7612 u108 108),Z2893,Z2893⟩,(R (R Z4032 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4320 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,⟨(R Z2188 u108 108),Z6756,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2975,Z7761,Z2975,Z2975⟩⟩,⟨⟨Z283,Z4656,Z283,Z283⟩,⟨Z1413,Z6136,Z1413,Z1413⟩,⟨(R u45 Z2384 45),(R Z7017 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1591 93),Z6368,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R Z7265 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3531⟩,⟨⟨(R u20 Z996 20),(R Z5486 u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1941,Z6520,Z1941,Z1941⟩,⟨Z2820,Z7512,Z2820,Z2820⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4388,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1206 20),(R Z6004 u108 108),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2241,Z6812,Z2241,Z2241⟩,⟨(R u63 Z3011 63),(R Z7825 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z343,Z4722,Z343,Z343⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),Z6182,(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2490 49),Z7085,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z724,(R (R Z4869 u8 8) u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6408,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z7315,Z2665,Z2665⟩,Z3614⟩,⟨⟨(R u93 Z1076 93),(R Z5605 u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R Z6574 u108 108),Z1975,Z1975⟩,⟨(R u64 Z2849 64),(R Z7532 u108 108),(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4462 u90 90),Z88,Z88⟩,⟨Z1316,Z6046,Z1316,Z1316⟩,⟨(R u109 Z2314 109),Z6890,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4802 u8 8) u72 72),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1493 93),Z6224,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z7165,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3333⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4887 u8 8) u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1789 u36 36),Z6450,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2749,Z7362,Z2749,Z2749⟩,Z3684⟩,⟨⟨Z1119,Z5736,Z1119,Z1119⟩,⟨(R (R Z2053 u8 8) u36 36),Z6624,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2873,Z7559,Z2873,Z2873⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,Z6078,Z1382,Z1382⟩,⟨(R u45 Z2331 45),Z6949,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3080⟩,⟨⟨Z531,(R (R Z4821 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1528 93),Z6274,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z7209,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3454⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5290 u103 103),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6482,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2775,(R Z7494 u108 108),Z2775,Z2775⟩,Z3729⟩,⟨⟨Z1146,(R Z5825 u103 103),Z1146,Z1146⟩,⟨Z2144,Z6674,Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R Z7653 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4340 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z5980,Z1192,Z1192⟩,⟨Z2199,Z6771,Z2199,Z2199⟩,⟨Z2986,(R Z7778 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z296 u72 72),Z4664,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1417,Z6148,Z1417,Z1417⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7039,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u12 Z585 12),(R (R Z4845 u8 8) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1627 u16 16),Z6378,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2612 113),(R Z7274 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3542⟩,⟨⟨(R u20 Z1000 20),Z5526,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1948,Z6536,Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u127 127),Z7516,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4410,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,Z6012,Z1229,Z1229⟩,⟨(R u12 Z2249 12),(R Z6822 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3028,Z7846,Z3028,Z3028⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4771 u8 8) u72 72) u90 90),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1473 29),Z6194,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z7089,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z750 u13 13),(R (R Z4873 u8 8) u72 72),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1735 u36 36),Z6416,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2676 u84 84),Z7321,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3633⟩,⟨⟨(R u93 Z1088 93),(R Z5632 u90 90),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1987,Z6582,Z1987,Z1987⟩,⟨Z2853,Z7537,Z2853,Z2853⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4490,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1327,Z6054,Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z6906,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3055⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4807 u8 8) u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1498 93),Z6246,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2522,Z7177,Z2522,Z2522⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4892 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1817 u103 103),Z6458,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2756,Z7375,Z2756,Z2756⟩,Z3694⟩,⟨⟨Z1124,(R Z5794 u103 103),Z1124,Z1124⟩,⟨(R u100 Z2068 100),(R Z6636 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2882,Z7575,Z2882,Z2882⟩,(R (R Z4013 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4606,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1391,Z6088,Z1391,Z1391⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6953,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z557,(R (R (R Z4826 u8 8) u72 72) u90 90),Z557,Z557⟩,⟨(R u29 Z1554 29),Z6282,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z7215,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩,⟨⟨Z962,(R Z5439 u90 90),Z962,Z962⟩,⟨(R (R u100 Z1870 100) u108 108),Z6494,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2779,Z7498,Z2779,Z2779⟩,Z3741⟩,⟨⟨Z1154,Z5841,Z1154,Z1154⟩,⟨Z2156,Z6682,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z7663,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4354,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,Z5988,Z1197,Z1197⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,⟨(R Z2995 u90 90),(R Z7799 u108 108),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z300,Z4686,Z300,Z300⟩,⟨(R u12 Z1425 12),Z6156,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2412 109),Z7050,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1646 80),Z6386,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2616 113),Z7307,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨(R u20 Z1004 20),(R Z5560 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1962,Z6546,Z1962,Z1962⟩,⟨Z2841,Z7522,Z2841,Z2841⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4426 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6020,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u12 Z2258 12),(R Z6832 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3035⟩,⟨⟨(R u1 Z408 1),(R (R Z4777 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z6204,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z7093,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u80 Z760 80),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u100 Z1750 100),Z6426,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2713 113),Z7334,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3642⟩,⟨⟨Z1101,(R Z5685 u103 103),Z1101,Z1101⟩,⟨Z2003,Z6592,Z2003,Z2003⟩,⟨(R u64 Z2858 64),Z7542,(R u64 Z2858 64),(R u64 Z2858 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4506,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1332,Z6062,Z1332,Z1332⟩,⟨(R u109 Z2322 109),Z6914,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3063 64)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4811 u8 8) u72 72),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u29 Z1502 29),Z6254,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),Z7182,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4898 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1850 100),(R Z6466 u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2764,Z7386,Z2764,Z2764⟩,Z3715⟩,⟨⟨Z1135,Z5803,Z1135,Z1135⟩,⟨Z2083,(R Z6646 u108 108),Z2083,Z2083⟩,⟨Z2889,Z7582,Z2889,Z2889⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z4614,Z194,Z194⟩,⟨Z1402,Z6116,Z1402,Z1402⟩,⟨(R u109 Z2356 109),Z6959,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4831 u8 8) u72 72) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6350,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2577 49),Z7229,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3465⟩,⟨⟨(R Z986 u84 84),Z5475,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1920 u103 103),Z6504,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,Z7503,Z2783,Z2783⟩,Z3763⟩,⟨⟨Z1161,Z5857,Z1161,Z1161⟩,⟨Z2162,Z6704,Z2162,Z2162⟩,⟨Z2958,Z7674,Z2958,Z2958⟩,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1175,Z5960,Z1175,Z1175⟩,⟨(R Z2185 u108 108),Z6748,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2968,(R Z7712 u108 108),Z2968,Z2968⟩⟩,⟨⟨Z247,(R Z4644 u103 103),Z247,Z247⟩,⟨Z1410,Z6128,Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z6988,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩,⟨⟨(R u12 Z569 12),(R (R (R Z4836 u8 8) u72 72) u90 90),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1581 93),Z6360,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2589 49),Z7244,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩,⟨⟨(R u20 Z993 20),(R Z5483 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1936,Z6514,Z1936,Z1936⟩,⟨(R u63 Z2807 63),Z7508,(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3794⟩⟩,⟨⟨⟨Z35,Z4374,Z35,Z35⟩,⟨(R u20 Z1202 20),Z5998,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2238 u108 108),Z6806,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3005 63),Z7810,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z324 u8 8),Z4710,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z6172,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u80 Z2470 80),Z7082,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4856 u8 8) u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6402,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2659,Z7312,Z2659,Z2659⟩,Z3595⟩,⟨⟨(R u20 Z1009 20),(R Z5591 u90 90),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1972,Z6560,Z1972,Z1972⟩,⟨Z2846,Z7527,Z2846,Z2846⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4454 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),Z6034,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2306 45),Z6876,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4799 u8 8) u72 72),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1490 93),Z6214,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z7143,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4884 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1786 u36 36),Z6436,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2742,Z7345,Z2742,Z2742⟩,Z3651⟩,⟨⟨Z1116,(R Z5730 u103 103),Z1116,Z1116⟩,⟨Z2044,Z6612,Z2044,Z2044⟩,⟨Z2869,(R Z7548 u108 108),Z2869,Z2869⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4589 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1374,Z6072,Z1374,Z1374⟩,⟨(R u109 Z2328 109),Z6946,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6268 u108 108),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2550 113),Z7206,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5256,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u100 Z1860 100),Z6476,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2772,Z7491,Z2772,Z2772⟩,Z3724⟩,⟨⟨Z1143,Z5812,Z1143,Z1143⟩,⟨Z2133,Z6660,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z7625,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4034 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1183,Z5974,Z1183,Z1183⟩,⟨Z2189,(R Z6757 u108 108),Z2189,Z2189⟩,⟨Z2978,(R Z7769 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z292,Z4658,Z292,Z292⟩,⟨Z1414,Z6140,Z1414,Z1414⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7020 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u12 Z579 12),(R (R Z4842 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1593 93),Z6370,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z7268,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3533⟩,⟨⟨(R u20 Z997 20),Z5490,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1943,Z6524,Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),Z7513,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4394,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1208 20),Z6006,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2243,Z6813,Z2243,Z2243⟩,⟨(R u63 Z3016 63),Z7833,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4724,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6186,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u49 Z2491 49),Z7086,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4870 u8 8) u72 72),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u100 Z2666 100),Z7316,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3615⟩,⟨⟨(R u93 Z1077 93),(R Z5606 u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R Z6576 u108 108),Z1976,Z1976⟩,⟨Z2850,Z7533,Z2850,Z2850⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1321,Z6048,Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R Z6894 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3052⟩,⟨⟨(R u12 Z475 12),(R (R Z4804 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1494 93),Z6238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z7174,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4889 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1799 100),Z6452,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,Z7364,Z2750,Z2750⟩,Z3689⟩,⟨⟨Z1120,Z5739,Z1120,Z1120⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6630 u108 108),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2876,Z7567,Z2876,Z2876⟩,(R (R (R Z3998 u8 8) u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1383,Z6080,Z1383,Z1383⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6950,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3082⟩,⟨⟨Z538,(R (R Z4822 u8 8) u72 72),Z538,Z538⟩,⟨(R u93 Z1530 93),Z6276,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2554 113),Z7211,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3455⟩,⟨⟨(R Z934 u90 90),(R Z5423 u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u100 Z1867 100),Z6484,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2776,Z7495,Z2776,Z2776⟩,Z3733⟩,⟨⟨Z1147,(R Z5835 u103 103),Z1147,Z1147⟩,⟨Z2150,Z6676,Z2150,Z2150⟩,⟨(R u113 Z2928 113),Z7658,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z5982,Z1193,Z1193⟩,⟨Z2203,(R Z6772 u108 108),Z2203,Z2203⟩,⟨Z2989,(R Z7780 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4666,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u12 Z1419 12),Z6150,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2397 45),Z7042,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4846 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u80 Z1638 80),Z6380,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2613 113),(R Z7276 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3563⟩,⟨⟨(R u20 Z1001 20),Z5552,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,⟨(R (R Z2838 u103 103) u127 127),Z7517,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4414,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1231,Z6014,Z1231,Z1231⟩,⟨(R u12 Z2252 12),Z6823,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3029⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4772 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z6196,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z7090,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z4874 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1736 u36 36),Z6420,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2681,Z7326,Z2681,Z2681⟩,Z3635⟩,⟨⟨Z1091,(R Z5634 u90 90),Z1091,Z1091⟩,⟨Z1996,Z6584,Z1996,Z1996⟩,⟨(R u64 Z2854 64),(R Z7539 u108 108),(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4492,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1328,Z6056,Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z6909,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4808 u8 8) u72 72),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1499 93),Z6248,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),Z7179,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4894 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1845 100),Z6460,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2757,(R Z7377 u108 108),Z2757,Z2757⟩,Z3707⟩,⟨⟨Z1132,Z5798,Z1132,Z1132⟩,⟨Z2070,(R Z6638 u108 108),Z2070,Z2070⟩,⟨Z2885,Z7579,Z2885,Z2885⟩,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4608,Z139,Z139⟩,⟨Z1394,Z6106,Z1394,Z1394⟩,⟨(R u45 Z2337 45),Z6955,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4827 u8 8) u72 72) u90 90),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6284,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),Z7216,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩,⟨⟨(R Z983 u84 84),(R Z5440 u90 90),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 Z1873 45),Z6496,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,Z7499,Z2780,Z2780⟩,Z3756⟩,⟨⟨Z1155,Z5847,Z1155,Z1155⟩,⟨Z2158,Z6684,Z2158,Z2158⟩,⟨Z2942,(R Z7669 u108 108),Z2942,Z2942⟩,(R Z4202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4358,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,Z5990,Z1198,Z1198⟩,⟨Z2233,Z6798,Z2233,Z2233⟩,⟨(R Z2996 u90 90),(R Z7801 u108 108),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z320,Z4694,Z320,Z320⟩,⟨(R u20 (R u12 Z1427 12) 20),Z6160,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2421 109),Z7054,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4852 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1649 80),Z6388,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2617 113),Z7308,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3574⟩,⟨⟨(R u20 Z1005 20),(R Z5562 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1966,Z6548,Z1966,Z1966⟩,⟨(R u64 Z2842 64),Z7523,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4434 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6022,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u12 Z2261 12),Z6833,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3041⟩,⟨⟨(R u65 Z434 65),(R (R Z4778 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z6206 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z7101,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩,⟨⟨Z776,(R (R (R Z4879 u8 8) u72 72) u103 103),Z776,Z776⟩,⟨(R u100 Z1751 100),Z6428,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2720 113),Z7335,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3644⟩,⟨⟨Z1107,Z5689,Z1107,Z1107⟩,⟨Z2030,Z6596,Z2030,Z2030⟩,⟨Z2859,Z7543,Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4526,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1333,Z6064,Z1333,Z1333⟩,⟨(R u109 Z2323 109),Z6918,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3064 64)⟩,⟨⟨Z512,(R (R (R Z4813 u8 8) u72 72) u90 90),Z512,Z512⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6256,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2528 49),Z7202,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3385⟩,⟨⟨Z883,(R (R Z4899 u8 8) u72 72),Z883,Z883⟩,⟨(R u100 Z1851 100),(R Z6468 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2768,Z7390,Z2768,Z2768⟩,Z3716⟩,⟨⟨Z1136,Z5807,Z1136,Z1136⟩,⟨(R u45 Z2084 45),(R Z6648 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2890 u128 128),Z7583,(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,Z6118,Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z6971,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4832 u8 8) u72 72) u90 90),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z6352,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),(R Z7231 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3467⟩,⟨⟨Z988,Z5476,Z988,Z988⟩,⟨Z1924,(R Z6506 u108 108),Z1924,Z1924⟩,⟨Z2785,Z7504,Z2785,Z2785⟩,Z3765⟩,⟨⟨Z1167,Z5866,Z1167,Z1167⟩,⟨Z2180,Z6719,Z2180,Z2180⟩,⟨Z2959,Z7680,Z2959,Z2959⟩,Z4230⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26022 ok26022)
