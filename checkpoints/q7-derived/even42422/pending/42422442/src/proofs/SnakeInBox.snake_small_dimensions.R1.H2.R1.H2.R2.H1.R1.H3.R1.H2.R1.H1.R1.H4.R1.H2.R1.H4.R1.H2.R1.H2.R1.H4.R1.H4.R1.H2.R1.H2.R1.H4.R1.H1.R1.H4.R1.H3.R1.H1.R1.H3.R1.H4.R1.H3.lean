import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s33784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 7896071249239915102252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 137998104920076) (lf 1761491) (lf 1761491)) (node (lf 1153054011731837160) (lf 738668407435853838) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 900812293645844612) (lf 1134999476013858856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443154597) (lf 9150548926545760272430) (lf 16443154597) (lf 16443154597)) (node (lf 761933) (lf 1062934734277804054) (lf 761933) (lf 761933)) (node (lf 135805189939383) (lf 8560036937906308562980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117659959222418) (lf 1135007172595253302) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362575917) (lf 9371864823832450269238) (lf 4362575917) (lf 4362575917)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535)) (node (lf 141304358904001) (lf 140753461166128) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8486322024707362447522) (lf 1117015860944044067) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 132507057873101) (lf 7305649318299359805448) (lf 132507057873101) (lf 132507057873101)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 9150503889449974857772) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 9076861011850404134926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11610988677) (lf 1080958479508570156) (lf 11610988677) (lf 11610988677)) (node (lf 16577388723) (lf 7379562419573154644020) (lf 16577388723) (lf 16577388723)) (node (lf 1843423) (lf 1130533259848810532) (lf 1843423) (lf 1843423)) (node (lf 141303956300009) (lf 8707755005684329529380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 157236471185422) (lf 1116998268757737507) (lf 157236471185422) (lf 157236471185422)) (node (lf 4362592311) (lf 8265042170506912530496) (lf 4362592311) (lf 4362592311)) (node (lf 15503777959) (lf 138004682096720) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1108015258624950352) (lf 3162371) (lf 3162371))) (node (node (lf 10920940888539839889416) (lf 1144052854756982908) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7047028745) (lf 9372026971011221946454) (lf 7047028745) (lf 7047028745)) (node (lf 9298240007368016167084) (lf 1098953083654111240) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244337))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 62126769446957) (lf 9372062976718496792620) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885321) (lf 1098963530759962638) (lf 8120885321) (lf 8120885321)) (node (lf 139104664461493) (lf 8707754996888236507156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171597) (lf 1008901984982138926) (lf 1171597) (lf 1171597)) (node (lf 12953493673) (lf 8265060178308352278580) (lf 12953493673) (lf 12953493673)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347516) (lf 9076870031144286797860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 24741763391493) (lf 1080973869248479299) (lf 24741763391493) (lf 24741763391493)) (node (lf 1144019871287656622) (lf 9298167925027583557696) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108608430249) (lf 1130537662727225452) (lf 128108608430249) (lf 128108608430249)) (lf 3293449)) (node (node (lf 11745468587) (lf 9150485872852442087464) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 1130480481410842632) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 1153051256106614792) (lf 140203907735783) (lf 140203907735783)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 774711505823563816) (lf 10134610055) (lf 10134610055)) (node (lf 16308920467) (lf 8855301942174068244526) (lf 16308920467) (lf 16308920467)) (node (lf 1810587) (lf 1062934734143586324) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 82468741185558) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3556941829) (lf 1080962877555081268) (lf 3556941829) (lf 3556941829)) (node (lf 1548467) (lf 7379562420672666271798) (lf 1548467) (lf 1548467)) (node (lf 7315693605) (lf 138004279394352) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953199) (lf 1107994367903711280) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526037914533249156) (lf 1135019267223158860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609417) (lf 9298122893429356281928) (lf 15369609417) (lf 15369609417)) (node (lf 16040960235) (lf 7305550239107557474312) (lf 16040960235) (lf 16040960235)) (lf 3490077)) (node (node (lf 90673421238059478307651620) (lf 8855220876281263800364) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845455) (lf 1130533257969762312) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946257) (lf 1062926485121531916) (lf 62129856946257) (lf 62129856946257)) (lf 3408201)))) (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 9298023798844391161900) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 137998105182220) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 8707601871202370748430) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11476770955) (lf 819749701120606252) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 9150593962542034059310) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 140754333909014) (lf 16980386013) (lf 16980386013)) (node (lf 9150697582724241866934) (lf 9076545771971115532324) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 188437) (lf 900825483422752832) (lf 188437) (lf 188437)) (node (lf 499765) (lf 9298122883533751631926) (lf 499765) (lf 499765)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663)) (node (lf 141304224751809) (lf 1071965570347958342) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1384489) (lf 1135030259721961539) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 9150666036628746534988) (lf 14430036103) (lf 14430036103)) (node (lf 130307900154029) (lf 747672308155727880) (lf 130307900154029) (lf 130307900154029)) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1071952929991475342) (lf 8855401020266358947884) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804653068487) (lf 85221681004558) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 738671705970737172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 1135001675037114412) (lf 1171471) (lf 1171471)) (node (lf 12282290327) (lf 8855301945472603127860) (lf 12282290327) (lf 12282290327)) (node (lf 2089183) (lf 1130537657895387172) (lf 2089183) (lf 2089183)) (node (lf 17249018101) (lf 1044925280483409956) (lf 17249018101) (lf 17249018101))) (node (node (lf 1835200) (lf 1135012667535679552) (lf 1835200) (lf 1835200)) (node (lf 4228309039) (lf 9371846814931498893376) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642281) (lf 17181925456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227907) (lf 1153051262549065832) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402149) (lf 7527046293573482151976) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 9150666047623862812768) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007367613317292) (lf 8707754990291166740488) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375413))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914795126824) (lf 7896017207143898185774) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 794697) (lf 140754333843470) (lf 794697) (lf 794697)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1144009973803499566) (lf 1204243) (lf 1204243)) (node (lf 105565331554472) (lf 8265105214304626065460) (lf 105565331554472) (lf 105565331554472)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 140748628820006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 9298276011418640646208) (lf 175926223028284) (lf 175926223028284)) (node (lf 128108474212521) (lf 140754334613612) (lf 128108474212521) (lf 128108474212521)) (lf 3244301)) (node (node (lf 15772016811) (lf 9298077839840896450600) (lf 15772016811) (lf 15772016811)) (node (lf 15906480331) (lf 1130493675550572552) (lf 15906480331) (lf 15906480331)) (node (lf 140203907735727) (lf 6051207673089068548108) (lf 140203907735727) (lf 140203907735727)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 864783498371137576) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 7527172397661583638574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826971) (lf 140754333892628) (lf 1826971) (lf 1826971)) (node (lf 140204444672231) (lf 891795194960723990) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 9371810780636921724982) (lf 1564843) (lf 1564843)) (node (lf 1908965) (lf 138004682096688) (lf 1908965) (lf 1908965)) (node (lf 9445881521099734106302) (lf 130849266335792) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88858040197222780681601030) (lf 1008923970718318659) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1876173) (lf 9298167929425630068808) (lf 1876173) (lf 1876173)) (node (lf 16040943787) (lf 7305577260705321746440) (lf 16040943787) (lf 16040943787)) (lf 3440927)) (node (node (lf 90673421238059478307602444) (lf 7379508371979579588652) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130856783528078) (lf 1130537656016338952) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856716849) (lf 1062926485121794060) (lf 62129856716849) (lf 62129856716849)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 8265042159511796252716) (lf 61026049810447) (lf 61026049810447)) (node (lf 2007261) (lf 1130533258238197772) (lf 2007261) (lf 2007261)) (node (lf 16577880275) (lf 747675608838094862) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020005387) (lf 900814488306475052) (lf 3020005387) (lf 3020005387)) (node (lf 65424633159703) (lf 9298239972726016966702) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 137999715532836) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 1044925280483147812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 963875879145439267) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 9298167919530025418806) (lf 1024061) (lf 1024061)) (node (lf 16577798375) (lf 140750777180230) (lf 16577798375) (lf 16577798375)) (node (lf 141303956250849) (lf 1153051260267364422) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 26940786663433) (lf 1117024657037197379) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874311) (lf 9372062994310682837068) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104396091597) (lf 8707610875103090622472) (lf 139104396091597) (lf 139104396091597)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 26941189365801) (lf 8855446056262632734764) (lf 26941189365801) (lf 26941189365801)) (node (lf 999917328870719638) (lf 85221681266702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576181) (lf 9076536755975767752724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 810743601377476654) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 7527172400960118521908) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821471) (lf 140754334023716) (lf 17248821471) (lf 17248821471)) (node (lf 2056315) (lf 1107975676206120996) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 918844280247222307) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 9298077853035035983936) (lf 8523341871) (lf 8523341871)) (node (lf 108807751488355205487820840) (lf 1130534363923857512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3457285)) (node (node (lf 11342749833) (lf 7379481348182792060968) (lf 11342749833) (lf 11342749833)) (node (lf 1679563) (lf 9372063005305799114848) (lf 1679563) (lf 1679563)) (node (lf 69826572574767) (lf 1062924286098538504) (lf 69826572574767) (lf 69826572574767)) (lf 3506485))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 3691405331) (lf 7379517380278345973806) (lf 3691405331) (lf 3691405331)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 69827109511255) (lf 8560027923010472411158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12013723795) (lf 900818892459933748) (lf 12013723795) (lf 12013723795)) (node (lf 136352328220840) (lf 9371909858729212428340) (lf 136352328220840) (lf 136352328220840)) (node (lf 1925283) (lf 140748629696550) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345000124) (lf 1098969576328790054) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 963882481382768716) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 8265060189303468556360) (lf 1581247) (lf 1581247)) (node (lf 136904835670185) (lf 1130538762373087342) (lf 136904835670185) (lf 136904835670185)) (lf 3260687)) (node (node (lf 24741897609229) (lf 9298122875837170237480) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480269) (lf 137997836484616) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 7305649320498383061004) (lf 16040943791) (lf 16040943791)) (lf 3522881))) (node (node (node (lf 4899020807) (lf 918826693899681832) (lf 4899020807) (lf 4899020807)) (node (lf 11363716799950764785684) (lf 9150485876150976970798) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056395) (lf 85222217875478) (lf 2056395) (lf 2056395)) (node (lf 136905775440055) (lf 1107967979624726550) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 712727) (lf 864791194952532022) (lf 712727) (lf 712727)) (node (lf 1466523) (lf 8855337975369133785142) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 138005219033136) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002361) (lf 1062977062656868400) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88859811120685952352403462) (lf 1117010366271782998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 6124994647185017716744) (lf 68726792478797) (lf 68726792478797)) (lf 3178789)) (node (node (lf 103915460010125) (lf 9371756731943835041836) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 698136016963354636) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 666610815545278478) (lf 62129454063665) (lf 62129454063665)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 9371846803936382615596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1130537656284774412) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 891790796914212878) (lf 2007157) (lf 2007157))) (node (node (lf 5167751181) (lf 963864889196724268) (lf 5167751181) (lf 5167751181)) (node (lf 11437512780695877238806) (lf 9372080992216517935150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604055) (lf 137999715794980) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264583272) (lf 1107975676205858852) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156136825651220) (lf 1008911876090257472) (lf 156136825651220) (lf 156136825651220)) (node (lf 12685058221) (lf 9372026953419035902006) (lf 12685058221) (lf 12685058221)) (node (lf 16040911047) (lf 138004279394384) (lf 16040911047) (lf 16040911047)) (node (lf 9482770506747171700960) (lf 1071984262045827152) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 57727649128485) (lf 1135043456478969976) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 9298167937122211463254) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 74772159791112) (lf 139104127590573) (lf 139104127590573)) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 62125695688745) (lf 9150666019036560490540) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1062934733740933134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028021) (lf 81369229557780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1433743) (lf 900815587818102830) (lf 1433743) (lf 1433743)) (node (lf 16711606453) (lf 9150485879449511854132) (lf 16711606453) (lf 16711606453)) (node (lf 876645) (lf 91269867634726) (lf 876645) (lf 876645)) (node (lf 2089211) (lf 9076843009546522525732) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 963880277192015939) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 9298122889031309770816) (lf 17114341567) (lf 17114341567)) (node (lf 108807751488355205353373736) (lf 140753058881640) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3383707)) (node (node (lf 1044928033423917192) (lf 7896071247040891846696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 9372081028500401651824) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 140746615816200) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473719))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 9297978763947629002798) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 747680006884605974) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 172051) (lf 963869282075574307) (lf 172051) (lf 172051)) (node (lf 516147) (lf 9371954894725486215220) (lf 516147) (lf 516147)) (node (lf 7315726437) (lf 10402529328) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529086) (lf 1153049059096592422) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229502117) (lf 1080976071694614604) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9371864833728054919240) (lf 581699) (lf 581699)) (node (lf 9150634525732254580904) (lf 140754334679156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375389)) (node (node (lf 59926672416805) (lf 9371954888128416448552) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040681615) (lf 137997836746760) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 747674509326467084) (lf 17114718383) (lf 17114718383)) (lf 3227975))) (node (node (node (lf 13490004103) (lf 1008898686447255592) (lf 13490004103) (lf 13490004103)) (node (lf 12685058213) (lf 9150503890549486485550) (lf 12685058213) (lf 12685058213)) (node (lf 6510321741) (lf 85222218137622) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 1153051257046138902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 1008906378532012067) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 7896125297933001785398) (lf 2056347) (lf 2056347)) (node (lf 1892455) (lf 108859906195526) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 1071986461069115440) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 127005875314855) (lf 1144031964036055126) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792429645) (lf 8559964864919107715080) (lf 68726792429645) (lf 68726792429645)) (lf 3309861)) (node (node (lf 846771849111306380) (lf 9150404810258172526636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271052884082760) (lf 1130493675819008012) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363565) (lf 675618014800035854) (lf 141303419363565) (lf 141303419363565)) (lf 3539291))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 1062952877763625100) (lf 8265006130714777223212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1990867) (lf 891797947766325260) (lf 1990867) (lf 1990867)) (node (lf 132507124990184) (lf 7305649321597894688782) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1138699) (lf 1144006675268616232) (lf 1138699) (lf 1138699)) (node (lf 16443154581) (lf 9298122879135705120814) (lf 16443154581) (lf 16443154581)) (node (lf 1024093) (lf 1071941933532561430) (lf 1024093) (lf 1024093)) (node (lf 9372063017957968363734) (lf 8707610890496253411364) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870385950048390) (lf 1135007169977540662) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532541) (lf 8265105215404137693238) (lf 532541) (lf 532541)) (node (lf 7986864231) (lf 1130533262130511942) (lf 7986864231) (lf 7986864231)) (node (lf 141304358772929) (lf 140753998102576) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8486285992611741450374) (lf 1117015863829921888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 9150593979034708475980) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873069) (lf 738665111048454152) (lf 132507057873069) (lf 132507057873069)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9298077842039919706156) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 1130493675953225742) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329300533) (lf 675621311187435540) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13758472325) (lf 1080958476085649452) (lf 13758472325) (lf 13758472325)) (node (lf 12819292327) (lf 7527136372163099492404) (lf 12819292327) (lf 12819292327)) (node (lf 17114603743) (lf 1071946881670430756) (lf 17114603743) (lf 17114603743)) (node (lf 17249018103) (lf 9002902910864219226148) (lf 17249018103) (lf 17249018103))) (node (node (lf 157236471513110) (lf 1116998271643877440) (lf 157236471513110) (lf 157236471513110)) (node (lf 4362592303) (lf 8855337980866691924032) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 138005084799056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 140753326932048) (lf 3187075) (lf 3187075))) (node (node (lf 10920940892388331913224) (lf 1144052852273938499) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12101532530700077023240) (lf 9298276023513268551766) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8855504637150434525356) (lf 140746615554056) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277107))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 9372080991117006307372) (lf 62126769446953) (lf 62126769446953)) (node (lf 712777) (lf 1107970730014720014) (lf 712777) (lf 712777)) (node (lf 16980549813) (lf 1044916484390387732) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171593) (lf 1008901980485607470) (lf 1171593) (lf 1171593)) (node (lf 16711688373) (lf 8855355988668131672116) (lf 16711688373) (lf 16711688373)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675216444) (lf 91264834207782) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 55528357437477) (lf 1117002669690388552) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 1108015261108060268) (lf 136905372803301) (lf 136905372803301)) (lf 3326217)) (node (node (lf 11611234443) (lf 9298059825442386935848) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802504266) (lf 698136016694919176) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175194343) (lf 6051171644292049518604) (lf 16175194343) (lf 16175194343)) (lf 3473723))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 9150449847353957941294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 1044917583901753366) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147925139) (lf 1080962874132160564) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 7896071254737473241142) (lf 1548459) (lf 1548459)) (node (lf 7852564517) (lf 129752774836272) (lf 7852564517) (lf 7852564517)) (node (lf 141304358953151) (lf 140750776483888) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963845) (lf 9371909869724328706120) (lf 13758963845) (lf 13758963845)) (node (lf 15906726091) (lf 639585919246123016) (lf 15906726091) (lf 15906726091)) (lf 3522845)) (node (node (lf 90673421184014633310388236) (lf 9297942734051098345516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130856783528134) (lf 1071941932593037320) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946225) (lf 891789697402585100) (lf 62129856946225) (lf 62129856946225)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 9371810775139363586092) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1044920335097200652) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 8781388847497343172622) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 9298167915131978907694) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810637) (lf 747687708499165220) (lf 1810637) (lf 1810637)) (node (lf 9372063017957162926262) (lf 1153012775078117412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 188425) (lf 918839882200645667) (lf 188425) (lf 188425)) (node (lf 8389107765) (lf 9371909859828724056118) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631)) (node (lf 141304224686305) (lf 1098987168514834502) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 26940786663461) (lf 1144037461594194016) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789254) (lf 9298239989218691383372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091621) (lf 7305658325498614562824) (lf 139104396091621) (lf 139104396091621)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 9150548925446248644652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976533143) (lf 137998239137806) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114419) (lf 7305649324896429572116) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239499) (lf 1135001672419401772) (lf 3154239499) (lf 3154239499)) (node (lf 16577388711) (lf 9150449850652492824628) (lf 16577388711) (lf 16577388711)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297)) (node (lf 16712114409) (lf 1062939679261327396) (lf 16712114409) (lf 16712114409))) (node (node (lf 1335331) (lf 1144019866924613667) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 7896125303430559924288) (lf 516151) (lf 516151)) (node (lf 62129453998121) (lf 1062977065811017832) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293443) (lf 9076870070726705397868) (lf 3293443) (lf 3293443))) (node (node (lf 11342766217) (lf 7895981175048344272936) (lf 11342766217) (lf 11342766217)) (node (lf 15638012041) (lf 9298240000213807661152) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678120) (lf 8264952088618760306734) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 991329) (lf 698140415546802196) (lf 991329) (lf 991329)) (node (lf 69827109511283) (lf 738672805482364950) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1543675923) (lf 819754099167117364) (lf 1543675923) (lf 1543675923)) (node (lf 136352328237236) (lf 8855401024664405458996) (lf 136352328237236) (lf 136352328237236)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (node (lf 141304224719037) (lf 891803991053746214) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 1144024267454660680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 9372062987713613070400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136905372803273) (lf 1099009161364930670) (lf 136905372803273) (lf 136905372803273)) (lf 3162383)) (node (node (lf 8633859947400709554314) (lf 8265105207707556298792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 747682759421771784) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 675616915288408076) (lf 16175194287) (lf 16175194287)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 864783491928686632) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 7896107279136445759534) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 8781541974282720559126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 188435) (lf 1135006070465912884) (lf 188435) (lf 188435)) (node (lf 1564827) (lf 7527172402059630149686) (lf 1564827) (lf 1564827)) (node (lf 15638241445) (lf 134150821412912) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099733975230) (lf 134148203872304) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120685952419553314) (lf 1080981569252753494) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679493) (lf 9371954905720602493000) (lf 1679493) (lf 1679493)) (node (lf 15772246187) (lf 666607517010395144) (lf 15772246187) (lf 15772246187)) (lf 3473695)) (node (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783495310) (lf 1130538755527983112) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 8855337969871575646252) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810581) (lf 1071941932861472780) (lf 1810581) (lf 1810581)) (node (lf 16577880243) (lf 1153012773601722382) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167489035) (lf 918828892922937388) (lf 5167489035) (lf 5167489035)) (node (lf 11437260579116744491030) (lf 9372026949020989390894) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135)) (node (lf 8121147509) (lf 1062939679261065252) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269899) (lf 963875884313002048) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 140754334302278) (lf 15638257863) (lf 15638257863)) (node (lf 141303956250817) (lf 1153052359779008582) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 57727649128487) (lf 1135039058432458864) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453641) (lf 9372081008709192351820) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091565) (lf 8781397851398063046664) (lf 139104396091565) (lf 139104396091565)) (lf 3506477))) (node (node (node (lf 11074084997) (lf 3309943) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951382) (lf 137998239399950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662517) (lf 747678905225494548) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171595) (lf 819750800632234030) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 7896107282434980642868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 91269867372582) (lf 17248821469) (lf 17248821469)) (node (lf 1024123) (lf 140748494864420) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 918844280247222339) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 9371864829330008408128) (lf 1040447) (lf 1040447)) (node (lf 108807456308923179341512744) (lf 1099005862830047336) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3482023)) (node (node (lf 15637749925) (lf 8264925063722461151272) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 9372081019704308629600) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 1071931485487497224) (lf 69826438324271) (lf 69826438324271)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 7717969971) (lf 8264961095818015064110) (lf 7717969971) (lf 7717969971)) (node (lf 1007709) (lf 85222083657748) (lf 1007709) (lf 1007709)) (node (lf 69827109511223) (lf 8781388851895389683734) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161207443) (lf 900818886352986164) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 8855446060660679245876) (lf 516157) (lf 516157)) (node (lf 1990819) (lf 140754334040102) (lf 1990819) (lf 1990819)) (node (lf 9445872513899808129212) (lf 1107976775717748774) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692598437) (lf 963882476215304259) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581245) (lf 8855355999663247949896) (lf 1581245) (lf 1581245)) (node (lf 9150666052579048063176) (lf 140754334629998) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293455)) (node (node (lf 59926403964941) (lf 8855446054063609479208) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 891797947497889800) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439)) (lf 3547567))) (node (node (node (lf 4899282953) (lf 918826688061136936) (lf 4899282953) (lf 4899282953)) (node (lf 11363716799950764670996) (lf 9298059828740921819182) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1663131) (lf 137998776008726) (lf 1663131) (lf 1663131)) (node (lf 136905775308983) (lf 140747555340310) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5838921751) (lf 900819985864613942) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 9150485880549023481910) (lf 2056371) (lf 2056371)) (node (lf 2007269) (lf 17181138992) (lf 2007269) (lf 2007269)) (node (lf 141304359002353) (lf 1071984262045827120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100617059377319) (lf 1117010363385823299) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 9298276015816687157320) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68727060930637) (lf 675614714117668872) (lf 68727060930637) (lf 68727060930637)) (lf 3195173)) (node (node (lf 130304812884133) (lf 7896026213243641315372) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 698139315498287116) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 6051207674188580175886) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 7896125292435443646508) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667591) (lf 1107970729880502284) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867123) (lf 1044913185855504398) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797121270128132100) (lf 1008900880973791267) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503480342) (lf 7379517383576880857140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778327) (lf 1044925283906158628) (lf 778327) (lf 778327)) (node (lf 141303956300021) (lf 140748494602276) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 156136825651212) (lf 1080969471201902627) (lf 156136825651212) (lf 156136825651212)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 16040911015) (lf 129752774836304) (lf 16040911015) (lf 16040911015)) (node (lf 9482770506747171700928) (lf 1099005860212703312) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 57727112224777) (lf 1135043453861691459) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047094345) (lf 9371954913417183887446) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 1044909887320358920) (lf 130307497500845) (lf 130307497500845)) (lf 3506479))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 62126769446959) (lf 9298239971626505338924) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272585) (lf 1130533258372415502) (lf 6510272585) (lf 6510272585)) (node (lf 16712114405) (lf 1098959680723877908) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 918829992434565166) (lf 11745222795) (lf 11745222795)) (node (lf 12953510057) (lf 9298059832039456702516) (lf 12953510057) (lf 12953510057)) (node (lf 942181) (lf 137999850012710) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 1153049058962374692) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 1008916274136809507) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 9371909865326282195008) (lf 12819292335) (lf 12819292335)) (node (lf 136905372803303) (lf 140754334580840) (lf 136905372803303) (lf 136905372803303)) (lf 3178761)) (node (node (lf 1400875) (lf 7896107275837910876200) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 9372081032898448162936) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735787) (lf 1153049057083326472) (lf 140203907735787) (lf 140203907735787)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 7379562416274619760686) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 85222083919892) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 8781397859094644441110) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3556941843) (lf 963869287243235380) (lf 3556941843) (lf 3556941843)) (node (lf 417835) (lf 9298239976024551850036) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 8255045680) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 9076861025044543668262) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641602578041397330052) (lf 1080976068271767619) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 8265105225299742343240) (lf 614467) (lf 614467)) (node (lf 9150666052579047833768) (lf 140754334695542) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391773)) (node (node (lf 59926672416781) (lf 9372080988917983051816) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845511) (lf 1044920334828765192) (lf 16040845511) (lf 16040845511)) (node (lf 9372026984762366017710) (lf 891789696731316236) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260743))) (node (node (node (lf 11342520453) (lf 1008898681950724136) (lf 11342520453) (lf 11342520453)) (node (lf 12685058197) (lf 9371864819434403758126) (lf 12685058197) (lf 12685058197)) (node (lf 8389402717) (lf 82471627128854) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 747687701318516772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 1008906383028650038) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 8265060179407863906358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449944167) (lf 138001997496390) (lf 7449944167) (lf 7449944167)) (node (lf 141304358969569) (lf 1108015258624950320) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 9150548943038434689100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792233005) (lf 8707538817509052563464) (lf 68726792233005) (lf 68726792233005)) (lf 3162407)) (node (node (lf 1062952877763674276) (lf 9297978762848117375020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271053890756680) (lf 747682759690207244) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363561) (lf 8781325797102559870990) (lf 141303419363561) (lf 141303419363561)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1130512367516958732) (lf 1728659) (lf 1728659)) (node (lf 140753663541484) (lf 738668409583337486) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 9371909855430677545006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843421) (lf 1130534358420930582) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 8781397866791225835556) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117659959222406) (lf 1144014371850010678) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389140541) (lf 8855401025763917086774) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751857) (lf 1044943972181082182) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8486322021408760414342) (lf 1117015860944044099) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007083520135) (lf 9298167931624653324364) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639757) (lf 8707601867903835865096) (lf 139104127639757) (lf 139104127639757)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 9371864818334892130348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087124272316468) (lf 675621313334919188) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758734477) (lf 1116987276527599660) (lf 13758734477) (lf 13758734477)) (node (lf 12819292311) (lf 7896071253637961613364) (lf 12819292311) (lf 12819292311)) (node (lf 1827031) (lf 1130534359360454692) (lf 1827031) (lf 1827031)) (node (lf 16712130793) (lf 9076689887159191650340) (lf 16712130793) (lf 16712130793))) (node (node (lf 157236471513102) (lf 1116998268757762112) (lf 157236471513102) (lf 157236471513102)) (node (lf 532543) (lf 9150485886046581620800) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 138005219033168) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 11342766245) (lf 6420241649148895789096) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9372062999808240975958) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007368015970476) (lf 891787498379329544) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309875))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 11215908654132681343016) (lf 7084360467899201519662) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 991319) (lf 1130538755930636302) (lf 991319) (lf 991319)) (node (lf 16443547829) (lf 1098959680724140052) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155209) (lf 1116988376039227438) (lf 1155209) (lf 1155209)) (node (lf 16711590057) (lf 9150503893848021368884) (lf 16711590057) (lf 16711590057)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885)) (node (lf 14020088513050138345532) (lf 1044926379994775590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88253503491431971867082756) (lf 1117002666804314179) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702576) (lf 9298239982621621616704) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388489) (lf 1130538762238869612) (lf 132506789388489) (lf 132506789388489)) (lf 3178765)) (node (node (lf 15772000427) (lf 9371846801737359360040) (lf 15772000427) (lf 15772000427)) (node (lf 12249052440094493458444) (lf 1130481580922486792) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192058031) (lf 639588118269378572) (lf 132507192058031) (lf 132507192058031)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 810740302842593320) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 9298023799943902789678) (lf 1482805) (lf 1482805)) (node (lf 1827019) (lf 1130534358286712852) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 1071939182068629526) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12147925125) (lf 1116991674574110772) (lf 12147925125) (lf 12147925125)) (node (lf 1548443) (lf 8855301946572114755638) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 138004547862576) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887647) (lf 127550328799280) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 1144026466477916236) (lf 1368103) (lf 1368103)) (node (lf 1876169) (lf 8855446071655795523656) (lf 1876169) (lf 1876169)) (node (lf 15906726059) (lf 8707502788712033533960) (lf 15906726059) (lf 15906726059)) (lf 3359007)) (node (node (lf 90673421238059478307651596) (lf 9371729710346070769708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122059348295822) (lf 1130534357481406472) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856913489) (lf 8707754992490189996044) (lf 62129856913489) (lf 62129856913489)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 7527172396562072010796) (lf 25841409253391) (lf 25841409253391)) (node (lf 2007251) (lf 1130531059214909452) (lf 2007251) (lf 2007251)) (node (lf 7986913395) (lf 9076536752677232869390) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 864785690951942188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258007) (lf 9371954891426951331886) (lf 65424633258007) (lf 65424633258007)) (node (lf 2072797) (lf 1130494776941264932) (lf 2072797) (lf 2072797)) (node (lf 9372058511608756486326) (lf 891802890870849572) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 172041) (lf 918839888039215168) (lf 172041) (lf 172041)) (node (lf 499757) (lf 8855446061760190873654) (lf 499757) (lf 499757)) (node (lf 6912794663) (lf 1107994370387132486) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686273) (lf 1107994367903793222) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 22542605918217) (lf 1144037459110920259) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 747672310303211528) (lf 132507057823949) (lf 132507057823949)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 9298122878036193493036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 738671708118220820) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154239495) (lf 1144008874291871788) (lf 3154239495) (lf 3154239495)) (node (lf 16577388695) (lf 9298023803242437673012) (lf 16577388695) (lf 16577388695)) (node (lf 6510338129) (lf 1130538757407031332) (lf 6510338129) (lf 6510338129)) (node (lf 17249018089) (lf 1071946878650286116) (lf 17249018089) (lf 17249018089))) (node (node (lf 303139) (lf 1144019869408149568) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 8855355995265201438784) (lf 8523341879) (lf 8523341879)) (node (lf 66527500509225) (lf 1130533264412213352) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 9076897092324469669996) (lf 3326211) (lf 3326211))) (node (node (lf 15637749927) (lf 8264916056523206393896) (lf 15637749927) (lf 15637749927)) (node (lf 127556839325832) (lf 9372026976508780085344) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129856929839) (lf 9002902895471056437256) (lf 62129856929839) (lf 62129856929839)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9150395804158429397038) (lf 1466419) (lf 1466419)) (node (lf 991305) (lf 738675560972320788) (lf 991305) (lf 991305)) (node (lf 66528440377399) (lf 7305649325995941199894) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 136351657132200) (lf 9150548929844295155764) (lf 136351657132200) (lf 136351657132200)) (node (lf 1892515) (lf 1107976778201088038) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 9002902911963730853926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028272) (lf 9372081002112122585152) (lf 175926223028272) (lf 175926223028272)) (node (lf 136905372803241) (lf 1130537662861443182) (lf 136905372803241) (lf 136905372803241)) (lf 3211535)) (node (node (lf 1417261) (lf 8855401018067335692328) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 1130494775062216712) (lf 15906611405) (lf 15906611405)) (node (lf 17114718443) (lf 6125057699778824273932) (lf 17114718443) (lf 17114718443)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 900812295390167080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363464594523139899412) (lf 8265042160611307880494) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 140204444672183) (lf 1044917583902015510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 188423) (lf 1144013272338382900) (lf 188423) (lf 188423)) (node (lf 2056383) (lf 7896107283534492270646) (lf 2056383) (lf 2056383)) (node (lf 16443613413) (lf 138005084799024) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099197104318) (lf 135247849717808) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 1080981565829988419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1876101) (lf 9150666034429723279432) (lf 1876101) (lf 1876101)) (node (lf 9224444023324234301610) (lf 8559955857719852957704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490079)) (node (node (lf 130303739125925) (lf 9150395803058917769260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770662473870) (lf 140747891343368) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695729) (lf 9076861010750892507148) (lf 62129722695729) (lf 62129722695729)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 9150485875051465343020) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 2007189) (lf 1130534357749841932) (lf 2007189) (lf 2007189)) (node (lf 16309182643) (lf 78070694674446) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020005381) (lf 918828887084392492) (lf 3020005381) (lf 3020005381)) (node (lf 11437512784544503578662) (lf 9298276001523035996206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523620447) (lf 1130512369127571492) (lf 8523620447) (lf 8523620447)) (node (lf 8121147497) (lf 1071946878650023972) (lf 8121147497) (lf 8121147497))) (node (node (lf 156134677839884) (lf 963875879145463872) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 9150666024534118629430) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 127553751547984) (lf 15638257831) (lf 15638257831)) (node (lf 141303956119745) (lf 1153056757825585222) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 57727112241161) (lf 1135039055815114819) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 8855446079352376918102) (lf 7047028807) (lf 7047028807)) (node (lf 132507057627309) (lf 1153012773199069192) (lf 132507057627309) (lf 132507057627309)) (lf 3359023))) (node (node (node (lf 1122437) (lf 3342711) (lf 1122437) (lf 1122437)) (node (lf 62125695688749) (lf 9298167914032467279916) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108003719927611542) (lf 1044920335231418382) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028069) (lf 747678907372978196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 12953510069) (lf 8265042163909842763828) (lf 12953510069) (lf 12953510069)) (node (lf 140752589668572) (lf 137999849750566) (lf 140752589668572) (lf 140752589668572)) (node (lf 1040507) (lf 8707908128071660404772) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 963880277192015907) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 108807751456828358694338600) (lf 1108013062084804712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3514795)) (node (node (lf 128104447385737) (lf 8264952085320225423400) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 9298276037806919712880) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 1098953083654373384) (lf 69826438291503) (lf 69826438291503)) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 8855256906177794457646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1007711) (lf 137998641790996) (lf 1007711) (lf 1007711)) (node (lf 66528440148023) (lf 9076536757075279380502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7748434236364146507923) (lf 918833290969448500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 9150593965840568942644) (lf 499763) (lf 499763)) (node (lf 1089999768121016482) (lf 108862053597232) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 9335178535360133824700) (lf 140748629082150) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130181) (lf 1008918477656555596) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559293) (lf 9150503904843137646664) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063144) (lf 1130538762775740532) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408153)) (node (node (lf 33538393350181) (lf 9150593959243499175976) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040681671) (lf 1130512367248523272) (lf 16040681671) (lf 16040681671)) (node (lf 140203773452463) (lf 8560027917512914272268) (lf 140203773452463) (lf 140203773452463)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 963862690173468712) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170917) (lf 9371846805035894243374) (lf 12148170917) (lf 12148170917)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 1153049058022850582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3691175955) (lf 918834384642531382) (lf 3691175955) (lf 3691175955)) (node (lf 1400987) (lf 9298059833138968330294) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 17181925424) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002337) (lf 1099005860212703280) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 96218610196615) (lf 1135024764781297750) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664485213765386246) (lf 9372062992111659581512) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930605) (lf 7305586267904576503816) (lf 68727060930605) (lf 68727060930605)) (lf 3227941)) (node (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 698140415009931276) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 6124994650483552600078) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3473755)))) (node (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 131403384971431) (lf 8265060173910305767468) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839052823) (lf 1130538755796418572) (lf 5839052823) (lf 5839052823)) (node (lf 68727329415221) (lf 1098956382189256718) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11610988683) (lf 1008900885470511148) (lf 11610988683) (lf 11610988683)) (node (lf 12282388647) (lf 8264961099116549947444) (lf 12282388647) (lf 12282388647)) (node (lf 1040479) (lf 1130531060825522212) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 891802891542118436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072875734794252) (lf 1080969474624847936) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 7527172407557188288576) (lf 16980091053) (lf 16980091053)) (node (lf 16577781959) (lf 138004547862608) (lf 16577781959) (lf 16577781959)) (node (lf 9482770506747171569856) (lf 1108013059601662032) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 57727649128457) (lf 1144050655733727352) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436416009) (lf 9150666042126304673878) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 1062924286098276360) (lf 139104127393965) (lf 139104127393965)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 9372026947921477763116) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 1071941932995690510) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 140747420860436) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222791) (lf 918829986596020270) (lf 11745222791) (lf 11745222791)) (node (lf 16711688375) (lf 9371846808334429126708) (lf 16711688375) (lf 16711688375)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843)) (node (lf 2056427) (lf 9076861023945032040484) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 1008916278633300040) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 8855446067257749012544) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404873) (lf 1071986464089030764) (lf 132506789404873) (lf 132506789404873)) (lf 3211529)) (node (node (lf 3154485291) (lf 8265042157312772997160) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 129752774959212) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 8781713103371979554824) (lf 16175194347) (lf 16175194347)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 109962102112323) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 7527136368864564609070) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 1044920335634071572) (lf 1810635) (lf 1810635)) (node (lf 69826975162423) (lf 1153012774138593302) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 172037) (lf 1008905283517022260) (lf 172037) (lf 172037)) (node (lf 11585104751533025017898) (lf 9372026952319524274228) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7047258149) (lf 16844980272) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 108857020432432) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855906) (lf 1117004868713644108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 8855401035659521736776) (lf 680003) (lf 680003)) (node (lf 9150666052578913616040) (lf 630578717843881992) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440925)) (node (node (lf 59926403915789) (lf 7379481350381815316524) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 1130531058946473992) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 76971183046668) (lf 1974385) (lf 1974385)) (lf 3293511))) (node (node (node (lf 13490004101) (lf 1080956280485314600) (lf 13490004101) (lf 13490004101)) (node (lf 16443220149) (lf 8265105211006091182126) (lf 16443220149) (lf 16443220149)) (node (lf 794717) (lf 1044920335768289302) (lf 794717) (lf 794717)) (node (lf 140204310323383) (lf 7305658340891777351716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100065692762246) (lf 1008906378532118582) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548349) (lf 8855355989767643299894) (lf 1548349) (lf 1548349)) (node (lf 7986815079) (lf 1044943975603830854) (lf 7986815079) (lf 7986815079)) (node (lf 141304358969537) (lf 140753326932016) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005875364007) (lf 1080987066810892384) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 9298122895628379537484) (lf 14430052551) (lf 14430052551)) (node (lf 110016382146554406048989228) (lf 1153003977105915912) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211559)) (node (node (lf 1062944631225090188) (lf 7379562415175108132908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078755400) (lf 1130494775330652172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347177) (lf 1153003977508569102) (lf 141303419347177) (lf 141303419347177)) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 26941189316623) (lf 9150449846254446313516) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 85221547048972) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541480) (lf 8560027918612425900046) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1130538756467507222) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968232630) (lf 9002758795676143108132) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1543675913) (lf 900825489529700416) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 9150548930943806783542) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751841) (lf 1062958370958999622) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 9371954907919625748556) (lf 15503909063) (lf 15503909063)) (node (lf 139104127639725) (lf 1153011673687425032) (lf 139104127639725) (lf 139104127639725)) (lf 3375401))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 8265105209906579554348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164759) (lf 1130494775464869902) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724936101522781798452) (lf 6125057704176870785044) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918828891447050372) (lf 1116987273641484332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454263) (lf 8265006135112823734324) (lf 16577454263) (lf 16577454263)) (node (lf 17114587351) (lf 1098968479434702884) (lf 17114587351) (lf 17114587351)) (node (lf 141303956283625) (lf 1153030367264423972) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1843393) (lf 1135012670153392192) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 9298059838636526469184) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642313) (lf 17181139024) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 9076861061328427384936) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 7379472340983537303592) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 9372081014206750490710) (lf 13490512009) (lf 13490512009)) (node (lf 9298226494919463764140) (lf 8560181037701221892104) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3326259))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 91882494649641645491191848) (lf 7379508373079091216430) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120967241) (lf 140747891392526) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040563618513076) (lf 9076861015148939018260) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9530605704) (lf 1135002774548742190) (lf 9530605704) (lf 9530605704)) (node (lf 16711688361) (lf 9371864822732938641460) (lf 16711688361) (lf 16711688361)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (node (lf 114852565098911132447113276) (lf 1062940778772693030) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608610) (lf 1135017068199903304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702576) (lf 9372026958916594040896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388457) (lf 140753327317100) (lf 132506789388457) (lf 132506789388457)) (lf 3195149)) (node (node (lf 11745452171) (lf 8265060171711282511912) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 738675560167014408) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114734831) (lf 666609716033650700) (lf 17114734831) (lf 17114734831)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 819747502097350696) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 9371810776238875213870) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 140747555078166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 98966046916740) (lf 1116991671687995444) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056381) (lf 9298023804341949300790) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 130852286480432) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106334) (lf 129749620490288) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 1144026463994478659) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646725) (lf 9150593976835685220424) (lf 1646725) (lf 1646725)) (node (lf 16040943819) (lf 666607514862911496) (lf 16040943819) (lf 16040943819)) (lf 3408159)) (node (node (lf 90673421238057828838834188) (lf 6715425585324827770924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855441318030) (lf 1098963530357309448) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913457) (lf 1044912086343876620) (lf 62129856913457) (lf 62129856913457)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 7896107278036934131756) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728661) (lf 1062934733606715404) (lf 1728661) (lf 1728661)) (node (lf 16577896691) (lf 1153011674090078222) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 65425170161703) (lf 9150666020136072118318) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980353229) (lf 90170355744804) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 90165322580004) (lf 2039929) (lf 2039929))) (node (node (lf 153933104447496) (lf 918839882200670272) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107757) (lf 9150593966940080570422) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463)) (node (lf 141304224555201) (lf 9076861042636729712710) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57727112241189) (lf 1117024659922944112) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416071) (lf 9298276018015710412876) (lf 5436416071) (lf 5436416071)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917)) (lf 3440941))) (node (node (node (lf 9592469058911473827845) (lf 3252619) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 8781505959233624260750) (lf 9371909854331165917228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 1130512367651176462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549875) (lf 8707601874500905631764) (lf 16980549875) (lf 16980549875))) (node (node (lf 1215997189164187654) (lf 1144008871808360492) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 9371810779537410097204) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348688) (lf 140748495478820) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153058410315284712) (lf 1098968476817162276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 516143) (lf 9150503900445091135552) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 1071984265065775208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3449251) (lf 1153056760375722092) (lf 3449251) (lf 3449251))) (node (node (lf 128104447402121) (lf 8855211866882985787432) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 1044909887320621064) (lf 62129856897071) (lf 62129856897071)) (lf 3473717))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 9371756733043346669614) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956272712) (lf 747682760227078164) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 69827109511271) (lf 738672807629848598) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 136352328237224) (lf 9298122882434240004148) (lf 136352328237224) (lf 136352328237224)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 1044926379995037734) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 963882476215304227) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223011888) (lf 7896125307828606435400) (lf 175926223011888) (lf 175926223011888)) (node (lf 132506789159081) (lf 1108016360619688046) (lf 132506789159081) (lf 132506789159081)) (lf 3244303)) (node (node (lf 26941055131685) (lf 9150548923247225389096) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 85221278351368) (lf 14832738445) (lf 14832738445)) (node (lf 140203773485231) (lf 738667307924226060) (lf 140203773485231) (lf 140203773485231)) (lf 3473729))) (node (node (node (lf 1122313) (lf 900812289283219496) (lf 1122313) (lf 1122313)) (node (lf 11363716799950764785700) (lf 8855337970971087274030) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728667) (lf 1130494776001740822) (lf 1728667) (lf 1728667)) (node (lf 136905775440087) (lf 1098960780235767830) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 450583) (lf 1144013269854871604) (lf 450583) (lf 450583)) (node (lf 1466539) (lf 8265042165009354391606) (lf 1466539) (lf 1466539)) (node (lf 1941733) (lf 135250333057072) (lf 1941733) (lf 1941733)) (node (lf 9408965512754617893054) (lf 17180524592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 1117010363385823267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125358017413252) (lf 9298239987019668127816) (lf 125358017413252) (lf 125358017413252)) (node (lf 1941613) (lf 8707529810309797806088) (lf 1941613) (lf 1941613)) (lf 3522847)) (node (node (lf 130303739125901) (lf 9297969755648862617644) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 140754333794312) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 6051198666989325418510) (lf 62129722499121) (lf 62129722499121)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 9298059827641410191404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184259220) (lf 1098963530625744908) (lf 134155184259220) (lf 134155184259220)) (node (lf 9224480056519836713138) (lf 140747018207246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167489029) (lf 963864884028997667) (lf 5167489029) (lf 5167489029)) (node (lf 11437512784544503578646) (lf 9372062977818008420398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794719) (lf 90170356006948) (lf 794719) (lf 794719)) (node (lf 8121131113) (lf 1098968476816900132) (lf 8121131113) (lf 8121131113))) (node (node (lf 156136825323532) (lf 1008911880586788928) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980123837) (lf 9298239977124063477814) (lf 16980123837) (lf 16980123837)) (node (lf 16577847527) (lf 127551604064336) (lf 16577847527) (lf 16577847527)) (node (lf 141303419248833) (lf 1062977062656868432) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 26940786647049) (lf 1144046255204073539) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528713) (lf 9150593984532266614870) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590605) (lf 891787497708060680) (lf 139104127590605) (lf 139104127590605)) (lf 3408175))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 9371954890327439704108) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553853078) (lf 1130531059349127182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 1153012774004375572) (lf 16980582645) (lf 16980582645))) (node (node (lf 1171591) (lf 900815593925050414) (lf 1171591) (lf 1171591)) (node (lf 12282405033) (lf 8855337974269622157364) (lf 12282405033) (lf 12282405033)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (node (lf 2072827) (lf 8781695104366632828964) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 963880282359513160) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9150548936441364922432) (lf 12953575599) (lf 12953575599)) (node (lf 108807751488355205487591464) (lf 1130538761970434152) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3547567)) (node (node (lf 15637749897) (lf 8264961092519480180776) (lf 15637749897) (lf 15637749897)) (node (lf 1925323) (lf 9372063014101892137072) (lf 1925323) (lf 1925323)) (node (lf 110621361578709332567834670) (lf 1107960283043332104) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 9150404811357684154414) (lf 12282405043) (lf 12282405043)) (node (lf 12765696389844770111562) (lf 891797948303196180) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69826975260759) (lf 747680004737122326) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220629) (lf 918833285130903604) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9298167918430513791028) (lf 499755) (lf 499755)) (node (lf 1876069) (lf 138001997414448) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8707908129171172032550) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105537) (lf 9298077857433082495048) (lf 2105537) (lf 2105537)) (node (lf 8855486620552901755048) (lf 140753864188020) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424537)) (node (node (lf 26941055082509) (lf 9298167911833444024360) (lf 26941055082509) (lf 26941055082509)) (node (lf 13624729743) (lf 85221278613512) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 9076536751577721241612) (lf 16040911023) (lf 16040911023)) (lf 3211591))) (node (node (node (lf 11342520455) (lf 1008898681950502947) (lf 11342520455) (lf 11342520455)) (node (lf 12148170901) (lf 8265060175009817395246) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 1130512368188047382) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 9076861016248450646038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838921751) (lf 963870386754863158) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 9371846809433940754486) (lf 2056363) (lf 2056363)) (node (lf 1876133) (lf 108862053679174) (lf 1876133) (lf 1876133)) (node (lf 141304359002305) (lf 140753058463792) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005338443943) (lf 1135024762163740739) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736542807803314182) (lf 9372081006510169096264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129722466349) (lf 675614716265152520) (lf 62129722466349) (lf 62129722466349)) (lf 3260709)) (node (node (lf 130304812884109) (lf 8855256905078282829868) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513262256791060552) (lf 738675560435449868) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107241) (lf 675618012652552206) (lf 132507192107241) (lf 132507192107241)) (lf 3490139)))) (node (node (node (node (lf 729663413244969092) (lf 3162479) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 131403384971407) (lf 8855355984270085161004) (lf 131403384971407) (lf 131403384971407)) (node (lf 7986667543) (lf 140754333827084) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867109) (lf 140747018469390) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13758472331) (lf 1008900880973979692) (lf 13758472331) (lf 13758472331)) (node (lf 12282388631) (lf 9150404814656219037748) (lf 12282388631) (lf 12282388631)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (node (lf 16712130805) (lf 8560181053094384680996) (lf 16712130805) (lf 16712130805))) (node (node (lf 157234323701774) (lf 1080969471201927232) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564735) (lf 7896107289032050409536) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 130852286480464) (lf 16577781927) (lf 16577781927)) (node (lf 9482761497348356702400) (lf 1071986461069115472) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10920688686960707141640) (lf 1144050653250650179) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729796874249) (lf 9298239994716249522262) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167116) (lf 1071931485487235080) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211569))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 62125695672361) (lf 9298276000423524368428) (lf 62125695672361) (lf 62125695672361)) (node (lf 794711) (lf 1130534357884059662) (lf 794711) (lf 794711)) (node (lf 16980549861) (lf 891794095449096212) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722761) (lf 963865988708352046) (lf 9597722761) (lf 9597722761)) (node (lf 16711606441) (lf 7896125296833490157620) (lf 16711606441) (lf 16711606441)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 1153051257985663012) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1008916274136809539) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9150593972437638709312) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404841) (lf 1130534364192292972) (lf 132506789404841) (lf 132506789404841)) (lf 3227913)) (node (node (lf 7181033515) (lf 8855337967672552390696) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710733) (lf 698134917183275016) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192090799) (lf 9076861008551869251592) (lf 132507192090799) (lf 132507192090799)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 136350381572163) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 7896071250339426730030) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 891795194289455126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 434197) (lf 1008905279020490804) (lf 434197) (lf 434197)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 7852630117) (lf 127553751547952) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 1062958370958917680) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 1117004865827602499) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679561) (lf 9150548940839411433544) (lf 1679561) (lf 1679561)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939)) (lf 3473693)) (node (node (lf 90671650296583557193433100) (lf 8264925065921484406828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040648847) (lf 1062934733338279944) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 1044912086343614476) (lf 62129856946281) (lf 62129856946281)) (lf 3342663))) (node (node (node (lf 13490266249) (lf 1116985077504344104) (lf 13490266249) (lf 13490266249)) (node (lf 12148056213) (lf 8855401021365870575662) (lf 12148056213) (lf 12148056213)) (node (lf 8389369933) (lf 1130531059885998102) (lf 8389369933) (lf 8389369933)) (node (lf 140204310192311) (lf 747687703466000420) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117657878806662) (lf 1116992774085738550) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362575925) (lf 9150503894947532996662) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)) (node (lf 141304358904033) (lf 1099009158747635760) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 6715398561535624495238) (lf 1080987063388209219) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 9371909871923351961676) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091627) (lf 738665108900970504) (lf 139104396091627) (lf 139104396091627)) (lf 3227943)) (node (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12470512451469747699730) (lf 85221546786828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153054011731837160) (lf 6125057700878335901710) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42be75683df1c0942b61d28552a1570aac0c2509788320a1c08150918a1a3ff2833cea9212e424473f804920ce1d043fd8783074a0124097851307163a3c8568eb10a1605b485582091d5942b6216908ea0cf144c64c8c9700ea042c086802120ce393c71683a509d20dbc1c5840108260f2c2158474a1570f7c70282071d1d42462899090a1531ab475950a78eb61d9a852c1c905f5428e097850b052205ba84bd0971d514286097850d02dd3f3628a8fcca13f14247fe509d804a3ff284dc5fb1d654266103816ca12f423c8498e7f212e0ab484ac10d2129425e74e850d025e012c758908d0fba1fec3c1816f050e0a440868e4f212b3e6c71650938a2a42467e6908f8216393a846c3590a12106c1bc508ba0d205b2844c60d0cc141a68348784a10f0434716508581e60de2841c7fb0f054206097816f20a205b41438eb1040a41fe28b86e1204e41f626785daa0f7136429a5079800e14d283bd017000f3fb4408400580ce39fc0348e9d0a1a01847028001000a001c103816d0f0a1f1c3ef83790832106c08082ad1d6141d615680fca0e708240b650718e8610de3e387df202d0dd61ac8374886b10d42318436a0df1004219506d8c1e41ae27984d4a0a30a4482850698f8e206c2985067804e008c6e950658a1210841bc50638ff61d02830c05b0101417e28e905d80be0e2a82dc4e70d561562828c12f20a141663bf9057905e1d3a82ac00f001a03f2829c00d01fd4146280805302dd1a26307869f0d11413e335866d0201413635a849506661b6c825cf3f02454126252837d085d3e260358f889f2b12a42e386e6820b0cfc7ca4101820a00540804fc78cda3f1a823c3b107c916a606680e68b4b16a426185a4a08b21243c8c8290f21410e27f8534a08313dc0b1503f881e11d281ec60f0c8d0a9e15382a105f540ee06680fea073130426185da9e93086435a8f48a06f1f1c40d503589de3df2819c83d0faa405a818c4ff0a023b2a0a4c12d005607740a4468b8c1e409a343c68709961a2a2efcee71dd2177c7724ff385ba3fcc42041878a3e061a817c3371f2d40b6775902b8d2e3b92814c29710ab21543dbc83b0f6d409e28b86e10d0940963428683056210c2811c4030c2d20ae41f882aa04309dc073501f8272070c00f501d8dc2176a7fec04b1ff9406e00b84d4a033143480bc35906ed1dde1ac805706f10536271814d0c4e1ddc416c8231059405612b82faa02704dc28d84d4a023201c39d500f89420f92806c1ab0a3601740c1500b80ea1dce3b9883f0e79402640a87a1905e1e82803c533200b05b4801c8071021400641e879c9fff3fb43f34ffd86b20ddc03a87d5107a1cea7fdc39f07222f527fcc1c10449184626a86bb0c2211d27fbc50f0aa93fd616e87c91fe721443de4ff186460d1a41cc30306911cbe39788389fdf0d641b94fed907a1f527f5c12d02911b0635986c09fd31d243ba46e58dca103423a4fe78c861b427f2c6b9094e19fc3754fe38dd20aac1164fe1865603bc0914fdf8a9618227dec3231f793f7631f862f09a93f6e187857b0d893f6619c86ec8da7123c3694fd78d6e1b44369860f09da1352393c135006613d414081b102c11c9600587270e493f5635c86630dd6118c30b4fd3895e1b747e8c84f0ff91d5e41d87569f9f0cfc3774fcd826e0aa40d681849f97179c27d85369f9313740a44fc7867a1ba27e2c40d082211d27e1c661097614d27e0c25f05f53efe24583d29f7b0c141a54fbb803203fa7dcc83d10213ede06681028ddf1ae43774fb5826a010400f4fb3891611d240fc83d103d30f661f8c3d08e93ec67d688129f5f13dc020836e9f5b20fc3b94fab84ca0b2a046c11301191fbe41187ee9f33120c23e8a348ecb3e643b24fa98b5608aa39cc7650e723e9e3fe84ae9f4b0d5c7334fa38d72061c28d851f0ddd3e8628f81849f3f04dc0c34f9d81a203f27cdc0cd01f93e6642887fc9f2f07041154f879f0e12ba7cac6b9095217643764f93826e14840c34749905e1d227c8c6f70dfa2e3a7c7cf8f0dea1bfc5c54f8f97021bcc5c2481d905e20727c6c6f70b3a280a7c5c6b70da53e2629081848f1b21143c64f8790861ffa7c2c3151ee13e0e3d6883b0eb91ba635c86e89f03188418586c29eff14a409f8e909efb15842d04f7b8f5a20ec423455d8382089a2adc55b098215727bcc34f10953dde047856f1ee1209e28b86848e671ccc4134f59861a3d627bac84f10813dae1848f6a845f0acc177822e9ee704e409d82fa9ee307040ff4f6f876a11d27b6c6b7063a167436a45f58a5217d27a6c6b31e993dae35984830c421b0a7b4cf5106913d9e3e5875b908a1d6a7b2cf51068d3d8e0a78f61863207e27afc3050602285a7aec7cb0f5721143d54f5b81ae186420b4f59890615d43624f5784ae3d560e0831905f53d4e24181189ea3210c3e54a5186460c845284f4f849e0a5a7a6c4830d853d2e3b88807907a1dea3e8c73506991cde39b87d08e471c8c40384be9e931b7442b879990521e623cac8510f293d1e066801e9e8b100420b4843908a210a7a1c7c91e8321443b24f3f90b21db6402876c909f21444274f3d863207ea79dc34b0e6b213c42887c8869f1cd43b0434d869e0b4c1a64f3988fa0c0c08c4f37892e0c940914f3586420d32799c56d05ea11d2798c3b707c5) (ReplayFast.packedGroup 6 0xd648218811107a1dec3ea908502dd20ce19d8f56830b206c73f805d030a0e343e2c0350ec306ac04043558ec20b7440287c4830b206c73f80051d3a13fc0c28e2d224243a475887dd0ff62064419841b06aa3a3c40d91211d6206ac02e8137000a3acc3548eaf09b6183429786610bce0a1c8948eac86ab206c0d58c99192e3acc1aa8fc31036030c1f34fc38356017409b900d0a3608741108fc286ab0d5486a4185903639fc02e8137000a3a7427f81ab21d21f743fd881921f2061428d8ead1d660d5c16786a91d5e3a3c26d85e70a5d43a640d91211d62001474e84ff06b20de4832841921d1448602e81ab2155420600284ff0326401c2998ead0bba4484840512d8f8e1e12895c6e10d0d425e09783590ef61f540b7909706f144a628d8184a00b064c7474fc3830a209614e82fa8b6f00148138ead1d1e04bc27f83590326179c104900702da12e43c287c70fbe20941bc8fc30b6d3f2e0c9812f1f9608248024fc388323f0a893c3b107a54496061881a9fa7145c7e95007825e08242f39006a007400c29951238ac23cc2890c005086f13fc21b511f8ef61f540b78379050e43aa87cc2a921f144761ab82ce9f43400c29a42b1826e0ac47d0511b800e14ca88cc46b0871445e10280aea22b198425d852ea22704dc155851f030144461d883e2a15704dc855510b9ece0d12879c359221540fe209903ea12b04bc109816ca12704bc0b7437786b20a1c1bb90a0a11f13fc83843778f0a1f1c1bb481b90363a3a7e9c6e10d053f0e36b868686ef1f7c1bb418780ce04dc15881869b071f7c002883589fe405a40dcd83000a06741d08fd30832424c74e909521e6423c73f810b1c9e01a42168eb10d2a0434716881b050e3e6a40dc501025e05bc3c287c7103620d47e1508f9f12423a84acd831fa610648498e9d000a14940dc806b0216393c1549094a1a712e42995093800a0e840ce835909fe012c1bc87dd0faa1fec41e88190e76421c8498eaea10f136c34b90429fa700146c183a1033a434c84390f30216393c0348f891cfe14047e987850f8e206c0868e2d1f6e0ab475886950a6a443626d84151d5d3e2609b8f889fa70014280812f033a05b48778fd2a10f434c0028d830a4a06e4035810b1c9e0aa47db9086817702ec00f50d3800a360c2928e9d075a44340dc8005033a0e844dd841b1d6210748698e4ea21f121425a510da10e042c727806705523eda885c41d06f1442629085191cfe3ab4839c12f20e543ce02490f3026e39fa87ec0050d223abc759828306ae0b42879c049008e39fc7278f8985523e22877c501213141de27f9076a157147c85550e99c9e42a61548100a06f009403a47418ff61d0403a4ea98d92167a410c743206e14ca214d0370e850dee2ec8fce800b3aa485480051b060dec8798ea8884710a421140059d5213a4754837b0a2600141c68c99192e042c7278069071612942128821210d0f761ee8474a15f01a4216838aa137122c20b4fd3841242ba410c03f06de104c1f54421892a3f4a1bdcea91d3a0d64877804306f61a3c8858d8300b601747278e7f0a1a1a943558eb11d5e1074148860d0cc24424418437ba1de010c74e83591d52442c6c1805b00ba01647278e7f1c0a04bc286837b0a1e14447568eb10426108414890fc86f73a3c8858d831d52001474e81b7071a15642728eab0ab643bc02c8e0500ba39fc02d8e4f0086426c103850d025e0d648868821105e1f643bf90e906f544362af85e30b71442e74e8397000943f687e817087d70ec423a43e787ce11941f550ef9d3a00141c68ea9072e43bc6c1510990461f6c1bd474b907a1d2a883c82f1041440e8008248a1fb1e143e387df06f5437609790dca17300c404050678b72374e3c287c710491d3e103816d0efe20bc3a780af010a374a3dec8510f7a0b72002d067000a017c6c18069211d42b628990ac800b419c0218ea91d3a001402d805d1c9e39fc87e850d0d1e1a943558eb11d5e1074846860d052242e287ec05d1cfe01647028e8f040e010c02d8e4f0a1a04bc0db8359083a0de43ee87fb0f0605c41488eb10a2242ca6e9c0c51ba500168338e9d21fa39fc2868d832206001474751058c1a1a4c330400580c23814021819121321dec41e873b000a01d284cc12f03224262881d08f1b05440625084b4a1ff183c34150fd9b06019c84750fb89ca15842fb85a2a1f3042472750f7826e3e2287ad059015d43ce0db90b4a1e30c540fc5067a0ce360c75483ab21df06dc876c035010143ae20c8100a1d303dc0b850e7815e415c3ec50e588d6119421750e385de0892870c55509aa07242df822aa1bf030c70250dd82da092c800d0010ef5436e1718224a137426c75650b3875642ca86cc2ad0205435e235842ea18f00ec86350b98fba42e433050d584f60b42869c2ad020109de13d827705f543461d883e8a19f106434350cd899a007a865c359052241948509083a1061f72864c4e500760e94863c3d106dd0f3e1e783cb08e942b627490ac8847108c23a50c5894a11d2861c505202d10de21b8784a183012c84650bf89521bba85ec4b71ff9424e03a810b021a00847278e2d050616a2833cea92126419a85dc3a50aad202641f8809097d42e63fd8832a16f04dc0c250b58a260e94859c4e90ab142c600180aea127424c73f81911d1d)) (q (ReplayFast.packedGroup 6 0x3f36849872b0f0506160c28dff201a3a3c28687d90fbe1fac89683f9047205c26e1c05b1b86003c07f4e279d3e39f40c98e8c9b87016c04081b700b6001404080c5200a40840d581891f9a370c73d9065201a389c1438fb69b87409422590691c0e17c46e15069830a41a47e58dc31d0141960c283591c0239ec6e7812f1d1e403404280290fbe0a1c39680c902054086002838b1c0a214483384f9098206247e48eb720f6408470390651c1941ee7408e8920cb1a5429b88150fd60dbc821c3bd07f140860c48fc9040e040415282bf045a29ac2228a709f93380473d8e951b9e013c7e4500580b602040c480c5000a40840d5906520863f341c881851d0240146ea5021800a016c0628081031221441c584f9203340648119021009e081c0b6877f20ae02bc042839b1ba9409683d8e071c0637fc2f890251d1d41ee83483fb0fce201c7f6907b1d3e3a3c740507ba0f239f40c28834a0f3013c103850102d941a67c685f11d023db480650678a320e2a832ce070722380a82cc6910a61410e74683911d21410627f85f1202e40967ff83faa0470e6c703502187363a0275bc5f10bd23ada80cc39b1d2140367479007a1063d32802c207010a14347dc4fcd9c0637440428e7d1d1a081c0278fcd015e033482b81030efe0a1c0b44fe780a23f2a7d0cfa11d1d370e27f8537102220547f687eb202e0fe402883bd1b860f047048fe589de0dba7f1c0290e493f6e2f885ef1d693f66231846b07c93f367468e031cfa38ac6e8812f040e013c0148085015e1d3482b877f02d205b414384bd020603243924e27830a38a46f78e271f973a3c28682071f413f2604282131f7302bc82c816c9f47106c74c4fa18fbe44b40b64f958a36060a41fc459107d3e4e87a81709f1b3a342f88e9e9f0312848234f6d850e04027acd1070b713cce1cd838f1d3d2146290838a908b144c1c5483f88ba0f9241ec51f20490536096814c90770cf47f148318dea3e322dbc5010b6d20be09b8fa290531af47994823872a421a407c04521dd203602490989017015c865480586b24192401c0cf20411fee0968fc88ff31acc7ed47f78d6e3f9a363c6b30d8d051e0968146828b04b40a2414b825a052a0b8c12f02e105a6097816886f30d641bc416d825e05b20b5c12f02d51b6635a86d88dbf1ad436f46db8d6a1b6a3fac6b31eb11f4e3598f808d871acc36146c58d661b1236ec6b50db91dbe3e9876e8ec71f4c3b147bf900a1efa3f2c80510051f1e40287e48e631f1c398472d8f8e1cb23a1c7c70e851cae3fd872a8fbb1fec3ee47538ff61d4a017c829005d1f8e41487e28f1320a43c447ad90761eb23d3c8450f4d1e8e42287a28f8321443e047b390a21eca394c8230e511fce41188308fd720bc3f54747907e1d1a390c83d0e4112fe40784be8fe3203425f47ed901612fa22bc7f908ad1f0e3fa84568f831fc422b47bf8fee115a3d3c7f308ad0ffe3f683fe85bb1f0416e47a58f860b723d1c7bf05b909563d282548e631e9c12a47298f460952017c731005d002e394800a8e431c84005472b8e56002a396c72d00153d5e02890c29e9b015c8504eb3872e4302758c13520813abe09b900c9d5b1aec811414989c2052274ec6b91f293a3e02b90188da71adc3694e7f8d723f6206ac11101a9185e35d8616839704e40e546e78d721b9a375c6b90dd51bb635c86ec830704dc0c14181826e06020b1c13502c5058609a816082bb04d40ae415f826a057a0bfc13702fd15b635e856c8da31adc36846cf8d6e1b3a366c6b70d99098e09d826282b704d40ad46d58d6e1b52716c3111e990ac603382b086f712a41bd4e058a3a42ba64cc0671f991d3e19e8fe4885701ac7c94411891e3db20c2c05100ae37fa002c81b000a3a740c2805121bd0dce27f835920f20dca101c401085d0016101881b0e9e1a2440d83a71cfe001480291250e9e381464c84250856104264cce05009e0014280881b0e9e016c1c58c990a323a3c25c8ead040e179c83391088823013c20880050a0204bc74782071c5a422a64cc81b0e9e016c1c585191d5a00142808e05009e3a3c0c985e720d2442264bc4b90b71104664b881b000a326426d84111d5d1a260d58f8884071d3c00286950d2e3ac4757842d0a3a0ab4344416f8a0204bc7d0816e83fb07f417182029d5711741f44411806a13cc1b78411081a0faa727c5cb0c0538b640d8035192e001464c85ed0bce3aac75684ef07aa3ecc1b7474f9036393c3a7804d21bd1d3e40d874f035601747278185021238b41d390b88e9f393c73f8e8f224a381400281931036014c280812f0e9d1e161d380808b6f064c8034185800a3a741ca8785030a1a3c74e881b000a1a5434b8eb11d5e3acc89082ad0c1e16dc73f4d838ac2167a3c2ce4f0f0a042471647859d1e3a7400283951c9e00147ab8e7f221a3a740028193030a1a3c27f83591b061f1c3c290a101e60de43ee87fb103242047594f57830a1a3c40d81ab224243f475846e589fe425c7dc9042830b001474e8395030a13fc64c8c971d1e064c7e58ead1eae20f440885350a6e41ec8438eb309ae17747558eaf0d920d5c2b086a90b3e1c6c1e683c90dc93d5e0c280051d1e064c7ab8e4f1d3a0e5409784ff06b2447a7abc0051d3a0e540c281090ef6443471647d589de431a3bdc12f09fe) (ReplayFast.packedGroup 6 0x56a75cc41d071e0de275bc50f21313abe28a84eb216e060c0b0883302bd3aa627b81609d4b04247234e8185d207fa005c7490015394e27b815e9c9b00cc0ad4e0d894a43426f9c4a5085d37be280819502d9375e3da82969bab143402b82091f41372629080b903051d4627f83911eb2405a330c2230a363e7a0c2c2231f2905c602a90f2819305c40648185071a3a0470186611be601540d5841d2242383440287db0fde0f9c6118c211f8604246f7827b06a60b4434790ed089d1986064905f1d0201741f3851b09770aa485b417182e20eac0c24171819206141c6875106e2014489080c502e23ae46ea8509010a405c3ec9057015e081475783e682e31d440c280c921520014028838d09fe405c3ec9057035603148908e4d02e212ec6e480851d0e02bc33082051d5d372634a8dd68cc31a5476044bb80a213fc80b8fed10221f6c3f987d9220e415c89081ab00ba14bc25c84bb0b72394c28d8eaf216e081414380af010a375c6e486609ca7014480b87db0fe63b04729841b01de19820b8c05109fe405c7f688110fb61fcc3ec905700ba05c47d18e991b9e14bc04284bb015e1984102828702fd39362f88e4d1b9e3abc04291169d3f0ef42cf4e89897216e2743c0511eae082c8734e4d8be2179474a4751800a3a0474f8f8d019203146e88085030a0e341f391211d4a1a5427e81ab00ba146c75790b7040a0a1c1548e4d009a421405787510e961fcc40891149d030e9c0c24e4984be3ab2713c1c909a9383e231846b07d1382e20f86609c0f11a423983e48b73082c2dc4dff8992167a0b8c69522423a62064c0c91bfe00140c2905f074e380c70081710756381a704c44b1d6d05c61c6817103263a3c8068fed050e204470785390d1e44720b8c5f10bde17a47038e091c1e382c35690e8819306141d58185071a389c00280c906e23a0474581710d2a1a5c7448e491d0d05c673d8e8102e202140628dcc82e3014427f85f1202e1f647f690570fd6204405783f9212e14bc10583bd1d06135c26d8e851d16158474385f91d5103260c283ab030a0e347138e8f0fbe44b4286805106e2032410381711eda03bc85040c9830a0e347138e9106e2032485090190d2a1a5c74c8e971c923a6a80cc41d071a3a3c3ed87ef089e3a6c7f1c35721d9032674787d7025e01441ac805b018a373c042903b01fe38a40648fe29c4f061471383a71cf93ade21f8b9c9c4f00140c2905f074e0eac7468207009e0e3474f8e271f1a406486a907921ba1a3c4038343102214cc26d8ea30d2a0b441678eb705060ab47158109214143b625581289edb3db40b850e98a1e13942fb8554a1bf13942aa50d59c4e4352753c1931d4d43567468ea71d3d434e19e82faa1970a0c35482d0a15f20fc880509789b217ac29750898f821d6283dc0c901fd417e03f81849c9339241f34f338d4644aa75bc04f1d4a3f2c74c4ea7a0f217c4403907a9ca3405c2f2911a9c93183c34d8fd29b873fb474745378ac241b20c2c7c50309035607180d4830b3924700853720ca380c6e18df31e66001484b8185050e3ada724c5371e66370c00281b71d4e417c7248e7b1ca203146e6808500a203c41ba87d920ae1fac05782392086409282fcea7000a3ccc29b81b720ca3a3c3ec87eb07ce143c27490250aae0ef42ee83f89d4f14dc8328e7d1d1a081c6e18e4d009a001479981b7018a37440429097015e1d2c3f383f90bba3a9c356855a9d6f03c40778aec8a6f3ccc6e185371be637fc7038e010326394429b8dc31bfe3ccc7038e011d6e00127e4c0f306f13ade0c985f10a0237cc03d80771d6e380c7478f598fb23fb43f58811215d3ade0c9850100a6417c8338e0d1c16414410485b70efe12e47ac45379e66370c00285371d6e0314850804d1ca2389c7e48e811b9a39ec27f80850be2405c3ec90570fd602bc1fc80f104620ef41e08b5d141e00d4741858f06dd3f261ac804d025e406474787d70fb61f7c07780eb01e21fcc8968171040e02ac7488dcf0e4a00a471484151d2e1a5c5af8e9b0d46422474c4eb78a6e3ccc6e18005214201340c4807b018a3adc20e83750fb23fb43f588111f923a0473d84ff0be242be1fc8533077a42ba7e4c0ef20193ade74f8e7d1d1a374428090208a6f017c29b90ec9ca303c44dd4537831200146e18f3300be419c1c584f91ca20134260905f006a0dbc1de80c51f923adc1fc87e70fd6201c40a90c71d023a2434a8536a18f081c0b64e519ca23924729804f042617940b6877f100e441c40890d30b711f1602e87c4a1830b7c1595087a10e02ba84bc3bd204b00d4811c4e906dd40860428fb8a03314042868e9e9f73081c7dc4f93858e04a2799c0051e663e4c8119065071e380a799c03500ba214404081af1e653e4e0028dc320323ccc81081b7018a425c8128085071e13a4861804d1cfa081c8608ea505223e4a861c5110d4a1562860c4f90a1615643528ea4a03300d402f88450716020427c8189018a4062857c4d706dd4286724804f1c9a394472581931f9542662fd8552a12f0e3c746469d8a221a7487f508b826e007a843d0570015421620e841f1d49420e1b7908189e6105a83dc8110a7314e425b85369b9310746e4506989de449a72ac65f1ca9419602f8844a04b0e3c6e85021871e3932802cc93192a11d2117c33b045d))) (q (q (ReplayFast.packedGroup 6 0x1d483188191d8239420e5c1a721fe36fa0adc1a71b7e3884022815b2236072a84ed09d1c8d446e89481890bba069c6df911b20c62064728c5390d2e3cb420a8e50a23706240d38dbf00ea43fe01381a51d793cae26e8ea48397072c041415b9c423bec041815b03973c9c2fd8f2e82b7069c6df819d0bba020c28d80451a8a350c0ad818121ee42dc110821d1e1e005400684c31d7a072c17d827504c613140b0415b834e36fc0ce85dd0106172c0ad41f18f4209220e5c1a71b7e01142618ebd03e2072c6f644c389fe0e64261415b853a0a8c041851b034e36fc0228183002600340358f0f073213fc0ad8ebd0987009c26e882082b735146a1815b039637b40f8911a839713fc0d38dbf073243fa0adc15b02be09e426181cb05f53a26013807481073cac82f80831e4e44ac88f8ebd1d12137427d91249d1344bc73b81a71b7e20648318e889357137427d85e713563a92899c023008a01d288fd1330e76201c795905f034e36fc88f8edb0092410477d511f81063c9c795911f2266418c40c912b1e56020c79384fb20be14cc26b84db00823cb414081a502c144ce8978e77034e36fc744ce890086012476d81a71b7e043472382a91f353a2689581a71b7e3a246f680232263417c03a512fa256069c6df8e891bda008c82f804700ea44c475e80831e4e3a246f68f210082069c6df8f2b20be44ac023912f09b63cb426b873b100e0a040b081a51df6410476d5131834e36fc023912b1d1237b479580831e4e417c26e8f21225f008c27d85e51043208403a512b81063c9c894c1a7225236fa744c0831e4e069c6df8e8922530e7c79051258a66447e2f28f20a12f417c0d380751b7d3a2684b905f034e36fc0608e21008a01d40608e211e56020c79384fb20be1cec831881f10323bec2f38e890a6544761098deea23707ac17d50978042069c6df80271d7a0094723810b1cee41ce0668f5984fe039a757c41510463cb2728c10d1c8d375627d8e508107069c6df8f591e1e425c7958f591e1e3bec82f80831baa3b6a041cf2b1eb23c3c28281a71b7e020c82f8d451a86018c7578ebd004e3ff2757c0411d5d3d660d38dbf20e6011c0248f591ced41ce83990f2a21b138c752507381063c8403281a71b7e35146a190fd20e6009c0118ebd1bda0e947d7884508260f2c7d150739df63cac79085e920be069c6df80750e7e1fac01f907307f13abe0d48eaea0e70ef427490a087bb0f5c1ee50418a0e41ca041cefb20be3cac0d38dbf1c420114105911b223a201c7f6874b221a3b6c28a81ad015e020c0428ded20823c3c03590f703060a8c11581c1223e00dc05383bd1e4217a487e807507f21fac39f511f9c42069c6df8f2b1df64474403910d1db63264804511da236069c6df804520be1cec03a90d5834e43546df511b834e36fc0108027004a3af47239117836613ac88ac27f02c141068208f56a21b141c406510989ce1a9c2a951078a0a43fe0118ffca1fb069c1ce8dbea1e743cc72350f98a0e0124109807521eb40440b650c58a0a3ff282fd05f218a3c9c0d38dbf1df606440cb8edb1d7a326401e9009a01239da879c1a7021a36fa877d0971e1d43561ce8f20a10b06240d38dbf1a8a350c2758161204239dc84280671d5d40860d390211b7d43160d38dbf033a3bea850c3a506dd42662908182a0bf069c6df905f1d7a065c77d509787263c8282fc1a71b7e417c842cedb03223bea82fc189034e36fc77d819d1e4e13ac64c81611cee408613f9009820e391a0f8c27903e13f0e2f883910a651d16390874501353db602790209d4b00ac0eb8fea936313d40b041af8492402429c41a7834e0e9c0d3805f136206bc75e803301013a1e18c8f70936306bc0d88ebc834f06bc75e8f0f1d0e3c9c1ca80c5136206240d38edb1eda3f9c77d49b19f8606bc75e80331d4a058418c89b09d4b06bc27b8ebc93633f0c7b88f0f1d0e3c9c1ca8ea5035e3af40198efb20863b6c4d88f6ca087017404049b18326081c4d84e879e1e3a1c820c38f1e413a1e7b681af1d7a06d401984eb02c23f0c7528f0f026a031418c8efb1bda07fc04282ef038a3a1c795850f0ab2135431e8eac9f873a9478781af1d7a00cc77d80c31c423c84028838f1f863c9c0da901989d6057a7e1c4ff0be2405c3ec87eb20863eba752cea51e1d3db60618e209d4b01fc1c681af1d7a00cc77d8d451a8613dc1d5816102be3c9c18c84ff0186388402890170fba20640628ea51bda064c0428edb1d0e3f0c7954ea5835e3af441187271e5926ae7d688130a6506be0618f211df626ac73b8f6d1c423a9480c8f0f071e3f9c76d81af075641020d7cefb1eda016c01a8081035e410621f844b1e4e13741b95019818a3bec1d3844908961a2476d8ea71e4e3e348124ea59d4a013c0288edb0d123c3a752cea52082406479350419df60e6c2f8904107f63c3c3f3880720f21a2476d5019a04a122c1d880c507a53e8e20090c4935703144d54ea59df60e341d383ab1e1e410479349ab9c4204f477d8ded03fa075c4d58ea51e423e8c02f80351df610547968081036e06ac7938edb07361a5c7534fa381d23c3c21a841d071e283a4d5cefb1bda075c09e81fd01d20e9c1d5807f1e1e10d4793841d033226aa7c6c48b224d3db60cc818b1e4e3d6664c8eda9d8317c479041f183e2) (ReplayFast.packedGroup 6 0x11848d983d306dd46ce1d383a5037146c603f81b8a35f0444089908aa35b04440898885003d46ae0ec8bf68fef123418d87f6a3530a040ae458d8132046a0aac54f037204d400f815509a916062c0858d09a9469e1908293069246963db87cca3471af48d0c56708e9467e09c81370449467623e905ea337125435a847d0f4d46660bc81b88c63071c11544938c62190426a42d78926125459d41e988d6119421941e383d20b5c0f15197909e3d04199916d024a16ac05483eca233129488c83eca09b1004252837d209210c432480e9209946560b98228a32702dc1c483e6a26f1acc89b5187860208cc8c35191867e08b633584a70dd508a611682e90451463e05c85cb0455463637c866b1d39462e335837aa31301941c55187837a07928c2c6ff230717248bf5137a26e1b128c0c73708ad45fe19f86eca2a7194c57046c18c420c3c2ba86c1108e21243d6879122a545f639a86da8303147c0c0517b8712411a8bcc3171f1545de031817ea2eb02640f25173837a059c10b5171a1ee0f9a8b7c5b122db0ccc24e86dca2d7093c14951698a5208fc77b5167894e39fa8b2c307027e09ca8b1c4830aea4544362507d899641f28b0c47f0d893dfe11f8f7ea2bf05d40bd82cca2bb0aa40338f9a9f5302a47d4515b895239fa8acce9b1dfa455e278815ca2ab19b4375479b8eda1e6a10ac1670429454e11f813f03c20b6c1375151837a210442487950f221ccc10b81e1031e17ca08ec793069e04723c7c78f04e5453e0de823503c91fe623f87f88f1f1eb43c7514d8b9602e41f4514b8e0e18e436851498b561b728a3c3b9016602328a2c6770cfa450e2c7858309a943f624c90fca2830c9c36d50ff863a43fa89dc0a1227544fe0e080b90bb20cfc115513d8b621b7289dc09d003d44a631b9128a27311941e951378f7e212a7b2cf650d8544d624e8f46a2630d1c897cf510d8944ae20b846b07a544a618e870709121b423e3c7c707853dee1858f7b0d85449614b911f8f6e1da287fc48921fd446e28d81809d8b0634762511782f602d411250ff8e16425a87ec6510db543ce2788160a1df100421850d5870e135285dc167052936fe2628dbea13b1e643dc50978b263e2a822c5750fea41140f047a5849e059c3d28799042d421619986db20e33cfc0925065909e1b6a82fc0df02313dee7bd8270a0430a1417781faa0131efc42c4fab8cbe1b6a7a3c32d0ca61b6a797c24f0f79079e13481e69e4314540c047558eaa043a3e3c7c710953c3e27a815c8eab1d6c3aa4edb83f207142cf4eaf882e391e01f8fe49b7f133c2cf4d4582e60892209c4eb02b90f86275803302bd0f6e1d4906486ef13a485d41a789ce0f6a0adc0611e8d020e0ad8083034e36fc6a28d4307c20f641bb8025207e391a1bbc3770106056c1ef8f0f034e36fc7908393082644c21bbc08302b60f7c78781a71b7e3c841c98eaf06ee1cec7f68e8f035a3b6a796c0611e4f03347da4efb8a1a05b275ed00b1d49104e041815b034e104c6df4eaf82b6020c0d38dbf1d5e104e02584129d5f056c04184131e4e13fc0d38dbf07323af40128e47202e3c9c3ee881920be3aba75ec1a71b7e3c9c1cc84ff20e2425a73bc68f0a71388603186609bdb009c8058f2a843314040248def0432424a1bbc15b01060f7c1bb4219849e0ca410c87990f491a9e28084dd0be214ca1bbc3771e1d0f6e28785fb0d4e15521bbc08302b6061476d850d21aa069c6df83771d7a009c1ed437782b6020c0d38dbf06ee0f7c87743778106056c1bb841387be3c3a1bbc1a71b7e0ddc72380250106056c0c28edb0a1a0f6e82f8ffc86ef0ddc7288f2686ef020c0ad81851db614340d38dbf20be0ddc13f909c86ef0f6c73b808302b6061476d850d034e36fc024905f09ee05841bb905487b7069c6df808302b6061476d804920be041c723803d02c2135c3bd868f05a20d5c797418580c606120add0f3007e0f6c879815b1db6069c6df818d032a3af488b8f2687b73c8487e83db21e600fc0d38dbf1c42011403a810b004e39dc8398ebc87b7056c76d81a71b7e388439d880707b63c9c4078efa87b71cec7f684131bda43cc01f815b1db6020c6a28d4309d23c8487e8e8f1e1e42841e583db207d104e879815b1db638840d38dbf08263c9c0ca8501082a3cb426d83a10d2e44cc21485348827069c6df802321e600fc0ad8edb08263c3c28683971ffa06348428ebc882713a4879803f21420ec487984e9007e104c850808f07a53b062758ff68e833eac0a544bb8f060e343a0415b82b63c9c64c84ba9ca300f488b44bb9cee069c0858dbe839700e4063415b8396020c28d8221034e36fc80481cb0106146c0ad822180ce12ea0add1290396069c6df8e211df6011473b82211ca2056c01080271d523af20adc1a71b7e38840228efb02b6072c8948e77044239440ce80750e7a3eb47608ebd007e3cac3fd8ded039a069c6df819d01ce006479080a70be20d7c4df4ec1a252069c6df8e21008a3bec0e58e770442394401e8ea89ca33cb426d81a71b7e067413290210e7a3eb4760814b1ca13b060d38ec11b7d40860d38dbf00ea3b060138e51a0423af2110c283007e039c0e580830a3635146a18015019e060c110821d05f60a0c1a982d10d523cba0e5c1a71b7e388477d80452252069c6df819d0396)) (q (ReplayFast.packedGroup 6 0x3312614c04b06f121766038d1f22660f7c618477b8be22f5a0aac5612025014e0aa8cdf0222014c07e828705520ab46598cef0ef6475c8e991cd0d2a05bc02491d48ef733bc34a81110226476400f8135191e13740c7816f0092013c5e780c31851014e0888113239e014c00f81371965014e638805302aa337c28091cf23b22ffc17a811105ca044c7da801f03f2323c01584dd031e21740858109179e314c1d3841519aa33ac34b877a90bb014c097885d111e024407580ef1f9947661cd8cd8a3af0e848eac035179d474e0c78195191e00cc5e751cf98e2473c018810918a5473e8e78c70a3a313f434a8534a39f042c5e751cd89ba010464750d982ae07e2630c18903364454647455786ae04a20aac1110226318400f8bff026a323c015813718c243340388557031205541c691b3075633545e7804b21b21cec03a51b98c6e1b420aac13505ca0bd40fc84d109ca11840aa85a12357154c31b86ad0da1155e2ab8bcf18c24334230846f21660eac35590b9082d436609b8cb300ae14340888fed02e242341bc8c7119de106486c455797fe04d4647802b026e32cc63090cd00e206340248557071a01d439d8fed074a3a3c66a50cd8222044c86650e18992169a2abc4e50aae05562fe8cf280e305540388c61807e314c01a810d179d26be0548e06830711a41f2407180e2055401a803f17be0434630407182aa00d40aa8071030643844d751a9810a026a870c1db05ca0bd40ff847308c20f4c5eb83c1018e0d9c50683df071e2f4a4d7c035177d060e4d78183180601bc8d78070830726bc0388155004246e44108c0b0a1e060c8708393180d4386010804b00ea1cf47d691c317ee13848d541839816055400882e505ea07fc17581890322065c5fd8bf72352060c85b84eb02ba133c15c90e0a37300844108c0b180e0e4c8dc8189032206145fd51b9809601d47fe873d096e14347d68bfb030a06a48d5d1ab1fd62fda410c04b0bda13640ce839909fe20824d7c06f00e246e44d783c119ee46be1ef80c6935f46e4239846107a626bc037807102aa0b9417a81ff018e46bc0ed91cb23930e7c1ef8cfca37311cc23083d3135e076c0aa82e505ea07fc8dc91c90726472e1b38a0ca393012c08881131a2a17b40ce84c31f6a00128dcc04b0782345402085ed033a130c00249af80e205544d7819709c23a943ba874903b600848dc809b00123af403780c707be47161cb839d19ed46e601f83c1021a316a8d7c3df19ed26be03889af0366076c17282f503fe46bc239846107a600142f78a1f0bf632ba4d7d1b903b601bc03882e505ea07fc8e191bd195e17ec4d785ef000946e60d68071030a01bc06351a985e211bc5fb8c0b09d6145485584d52352185a038c2f505d601c405c822aa11704440838c6b11470aa407e407182aa470c8d591b90bc647140388bc71146422c8008c8aa117470c8e2807111462f1c0aa91b90bc600848458f9f178e0aa46358107238f00fc62651af87820012845c4f90a4214546498c9b009613641cc882091472f1c0c491bd033a060c28a8c9a80e347148e18071031246f40cb8199030614545ed407189c2422c8e28155238646e42f1855f235605243ba881d0afa0f045eb908b02aa470c8dc855f2356178c27081490eea20742be83c10f421de41248209197204b48d5815500420b9417a81ff08e611a401f8c5b07c614840c191af012601c41c683a513563452038c8a314260364038872aa35f06b4301508ba38a05548e191b90bc646ac0108bf7177e13840cb8feb0ee2201c84591af17f6012482051af8bc62fdc2708021032e3fac7d68813235e06b460551af89f60e84299508b85ca0bd40ff908b135e46bc5fd51c5806a05528dcc035007e2f8c0868c62a36f14540c151af83061454301508b841206444d250018412141c0248249200205b20aac11102263ed40aa82e505ea07fc08882eb022646bc8db91b92116089a8dcd1ab0222044c8d691b9238a34f4104908b198147168d688930222044c1e08d1f0412422c65c51b9a35a04440898c130412422c5fd51aba37246ac60751b983ae076c64f51b5a36a082c1038cc4a36b11cc234846108de309461ec209187946be17282f503fe11cc2308ce3235e2ffa0aac2e505ea07fc239846102aa338c5ff91c3235f0f4c64781dd11260f0466c41558222044c7da82eb05ca0bd40ff91af02aa08948dc8111022647148da801ea38b2fec5f88bf7040e07648d651b5a372076c17282f503fe46e40aa91af238a2184263847308d246d41f251c5a35e11cc23091c707a647128e3c189238d05568dc82e505ea07fc8d7847308c20f4c0aa8189238a471e5fd818b03262fdc80c8c0aa38b044408981db11260f047da8cb9031600120aac3df0222044c0aa81db11260f047da8cb919ee007c002850d00ae131c0a4836f0ee240ce1c6903282ab04440898c070bde470c5fb81d9003e134c26384cd09a22184450836f00fe05528e1c11102263ed28e0d01100e946fe1928348912704440898893003d46f68de818b032e2f2a8decc8b03222f1a8ddd1bb0332064c64551bb9936062c65e51b985ca0bd40ff91af0222044c6078cc1003e04d42638c9f03ae062c43091b51a0214346078135193e075c430802b098e46dc1b7838d1ffa01fc5ef51b788e611841e951b588e6) (q (ReplayFast.packedGroup 6 0x14e0d48053026e2fc20f8c85d03e21dd2048c5fd0aa9014e5f1881f05ca0bd44d481f9112606a4029807105d608941b18091236a2fdc8dd8c4b0056075c62b885d0eea1d24277803506ee01fc1b783bd235230b401a90cd17e213bc1d3888f106217e46234c57986a081c65e48318ac216842ed88a10be208ec1fa88311a71312e645820718412fde2b0847305ca11a423084e50bee143c2d085db07ca312c856409180a60d8c17582f5044a207c17289a903f201c4239846908c22fdc26384cd09a222140eb80911926322c610804f07d202bc3a9878318ae322c8dd907919352fde0d48bf18222044c5f8436383520444089836317e300d400f436380e211a423981a911260bac17a8225103e300c4d48bf700a62fec0c58bf1040e0fa42b0836305ca07e423084c710c601fc45b839b1816315e2fb90ad0b42176c625c6370de21b42621c5cb044d060e2398371030526a60d48111022626a25f1c0c30351224e0d481110226224c4d4c1350066007a449ccb9180e06a402982f505ca0bac0fc800503ae062c06182251862081c4d2807b2359207e1b881a90cc311cc23484f981860f921bbc1110226218400f4363835200d486641a986c62f5c1bb8cf7009613e40298c070cc22f8c239846907c60f94449877b197206140d48189103e0012449c37706c647145eb477b8322424227cc11102263ed45f3436386c60ef4029866106ee2f8c038847305ea0444172846902263ed40fc8c4286c70444089836309f23ed45e341a9835206123a3c74701351a8605c80c689f30ddc239846907c60b9417a813d03f2014c038866106ee2f8c27285610bee143c87d85a106be0b9423091aa86c70ddc8e280530cc20ddc5f18111022613e46018363032e1a821b1c11102260d8c350cfb517ed0d8e025807109ca014c17a82e5027a009c0fc80750e761cfc7f687eb189e304c2b085f721f616841b18e8f17f513e627c80530d42065c17282f5027a07e43bd89a92396224a4d4c2e505ea04f40fc805300e219841bb8be309ca0444089836b003e04dc268888f0a9e16844d48197004632dc68880490d923af42718d089353065c011804b103d1dee088811310c226a43bd89a68d43014c330837717c601c423982f502220b94234846108de044c8e181f9200a1a848de81372116471c00f46a18096008c272910700ea328c39d85610bee43ec7f68c4a89f3014c330837717c6075c27c873b1fda470c3504c4f8bd20fe2350c47308d21184237900500961a840d68c99215631ac4028caa989716841b186a19d1e322a1b1c50f02220b9423082f108de044c09b9013003e0d8c3508552988743ec1f144f980a619841bb8be309f2012c0248047196e326463a44f980a6075c011866106ee2f8c03a819109f232dc6498c991ca231d40838c5689f3014c11f819103ae19841bb8be300e2044408983f90fce3fb480b84f90a0a3ed46458c4319452f8e6058bdb1a2a33f40258393004604440898fb51936065c40fd0bd1d790dde330881f06ee2f6c0898111026e007c01f810d18b90dde0898111103e04dc00f807105ea0b94178846f09ca2f8c2b085f720260ddc0d481f90b4616841b190ad10a21994314861686ef17dc2908376988704dc0d68c4a97c7207c17a82eb035a42646e4822a977f1274842481f80a604440898c43177e2f5c5e58c4f235e2f8c10485070bd23ed45e3802b03ae09243cf879d1f5a207c64b8fea989f014c08881131f6a46f2625c4e505e211bc2b090e909aa1aac35286169887310c0298c4b032246f4728810d189d312e6318c4b17f60124029811102263ed48d78be71826332603a90112081318e625839d180d312e6258c63073a32e2631cc4b235e318c1ce8d1e98c7012417282f5022604447da81f90046014c17585ab04124104113877d1f5a0e7408981111f6a00140eb8145235a037c01f8c5a8d4318a430b86a10da1312e0298c430a2601c417a811105ca044c7da83a503f246bc625804918c5312e08981111f6a13946258c639972331464585e903ae284c2fe8cd09897008c03a873f0fd61cec403873d1f5a044c0888fb5025e410465181d71d7a0514448888f09c6007c6a5803f0d56318c2a980db0bba1c9404983f91a3d310e330805318162f6c68a8cbd188646bc6974c438092064408881130bd20824820877f0f4209240eb8fb519352f9e013802317ed198633083a107362f5a267c4cf0b4d130e02584c29147015c2db485d83323caa3bdc363003d1986029807105ea044417281130cc22efc2778fb503f22f1c0cc8f2b13563eb45f188130ac21dec34b8be717da1b242fc85a08ef7044c0888fb5178e06643bd85388cc31984029819d00e20bd408882e502263ed40fc885d17ee137401388a310263eb40a58265021604345fa8bf3188300fc2d448a38a7217c4603485d89de217408981111f6a06744519063103214e42f880049147008c08880750216012463588a319152176011819d03ae3cac6f689ab0eea1de47d6800900961d248318813013614e41de85dd0be2168c42e85611a091986029819d0222044c34b86951f6a310c6258c17194e37b44d58049008a352c6648c4105561982621c19d183632ac6f689ab009601146a78d0d07be310a625c4150222042c086907518953336675851b0a2e3332675cd4f0a3e) (ReplayFast.packedGroup 6 0x33ba603c50f19e62fee2398469188e2fd605e83e491470e4c66c481b914601a440d48a386ee01c486480529037042c638480f801a00ec029480d8182014a402c50d1f4114de06f811486ef01c41bb8537071a1f522dbc1350072007a29bc5b706ee337c08380710222044c01d83d10faa029c0e681f51936009c4068cbd026e34ac00f8cfd0086018c0338075186a31f439e873b1f5a3fb47f58f57100a138c6978d35199a14da406c02700de012403a873d0e763eb44038feb208212dc697880d186a0f7c1d645b786ee01bc0388113114616dc010802707a2206a2dbc8a317f60ddc2db880f17e916de1bb8bfb0b6e203e01d8d2a8b6f2fec451880f0222044c7da80051a3e336465c84dd0b6d203e083804300d6019466c880f19712fd665c804919b2041c1ef880f9862470440745b7809216da451c37700760ddc03883d117f634ac4518377020e044c05381cd17ea1fec3bc906300ea012402280c118492fd60388113014e07d40e68d2b020e323c64585f1009220c403a8ca30e76201c4078bf491472fec1bb810700e2044c0008021004e00945f68d2b0be20f4405381cd03ea313464584151062329c45186971d4e2fd61ef8bf497f72fec1bb481b814e07d440d4bfb80de01c45fbc3ad0fa92fb60898bec9147044c4518ca297eb044c4518c2097db00840138c8f11470f440fa80a686ef041c0298bc717da018c1bb8bf711462fec65b91071989228e083805317da018c1bb8bc717ee2fd46038023004a2ffc6018c1317e6228c26d8415182d301e28080530086041c03a873b100e37bc60382091ffa3352603c05300c2320a5fac0530086337c6058cbd1a5e008c664437780a62fb40318bc7185a0ddc66f8cfd181632f4011877a86ef2f1c5f68c2d00a60184021810706ee1e0c83187dd00ea008c6018bf509fe05c21bbc107178e2fb41bb8c2d18a601c42b0805300c2018c021801705ca118463084ff1ffa405c01187d909de2ffc6038c1b0fd617c428b8c471fae3a7c1fc4c61820e2f1c5f68c5300e2014c0308063196e31d48288d0d0a2e311c6884c53816a014a616cc971a2a0e6467b4c1b98162fd45fd8c1b0732202a1bbc053001a30b40118376985b014c5e38bed00c601c42fc8d1118a6337c616877b1979317623482eb05e211bc30b86c90dd5314e27f8399020e3ff2623c5610dc217e42ed45378a6e34ca5fbcbf7073230b61c98d1497ef33f41cf8cf697db381c5e3c06f00a60ff603280c681eb30c463c8c0719720ff40118085040e03d21fec07522660dda1f6cf870d89041e038818917da0ff461683ed17ee014c035818917da0ff41f68bf700a630b4031810687db0fb466f819b191d0fb60ce81971935041e1fe847308d2041c1f643fd97da0ff40c4881f179e2f6c5fb8199178d041e5f68189185a146c1108c47033a065c63e8c9b09e22fdc029800d02c209fc0838c5c988f2fb40c48c7119be066c64784f117ee014c0068c61020e314a5f6c18917da2fdc6234cab857204025fbc03917ed2fb61fe8189193e1454655809117d932ae1fe8c9f031232ac28a8caf012313940484cab8a2a13940c4819719e602463568090993f46f46598c8f031a2f3a640c3d1014d303e61c8c0f17b530e661c8cbd031a326a61cc1950336322a607cbcb031e2f1a5fbc4f103ea057a5efc3a9085d2ef60be82b286c7044408983628e43044408984d1003d0ff61fe84bd818a014a1fec47308d2092e02c8bf681eb03d439d41699e963faa038cd1b02d201c40628c0e82d32f7c1ce811300e2303c01d82f50e420b940fd80a7077a327c6718197097a30e40228027177a01d439e873b0e7e3eb440387a10fd632046808cab07fa34ac66090c7040e12dc0b4824b0492052c12783010642073c3de847d0eb2046a695c111022604dc035801e99d70e9475b4cab8bba17c46958d470d5a42b2640c721193e009c6718197097a30e402280750e763fb47e58ffd1eae0dd466085091a7a10646a18d4705563cca4d7d00b1fd51c8608881131f6a01c46078721135e030461c472180d2320402f810b17bd12f603880c1181d01c60478721187233ac6a58cab17be12f46558bdf0e4230e404780710046012403a873b1fda201c03280611a0232042868fc91e99352e660806300a533ae6558bdf011e33aa69cc18d00e932ae3908c39011e32aa390c473011e1c845ef846901520f9402f80708e4302a4239808f08d21c84029806b07c9342603382a902fd1c8666084bd011e1c84675c47308c20f4c1c9839f1a0234ac27490a1001a01c2390c085008a33043908c81004644cc39d80f5040e338a390ccc1008a1c841ce91330e763fb47478d011a12201c849828719d53426280850b1a56350c1d28e0499d71cec7f681111d1e340403480fc8e43330425ec19119c503d6097880702da05a425e80f50e41334624e8124995701640384c9787264722649c4d9032a14ca641c10b190531ae24183110d89318e7a1834898af01ac84c4c4b8f960d12623c47308d2014c6238bf7018d311e05b8052985b30b4659819d197930b60c8819519bd2fde02f83e497e3127489a8f3f1fc12f8e05b80c69353081c4d248938726441a40fc053103e02dc5e148318412440c820481f8152031a3a4c281082d0dde088802517ce3d645f94363898e007a0d4c04f1f71))))) (q (q (q (ReplayFast.packedGroup 6 0x3cfe1998f3e9b7736546d181931b75474e7a090fa97970c442418bcaa39f213436351cd83da0bea8e5c5fb07cd47263b38122a38f016c07e51c59fee155428886eea3830df48dec4a507c542fe17781f89d73129475c485590aa42fa8ddc167161946d62aa8ff70a221ba28d6c5110d0946ae3b68859185945f6254866907921bb28bbc49b0666309407b904a8eab0c443aa8f52a2c31ecc3ac513d8c921b7a88dc8590eda43ea79fc1c1044a157405485ab1e7e33420c0d11b03021ba2899c38d0a693cfe79f916ca23b03bc14b46d9894a0cf433f86d8a20f0cf483c50c7a236431a87dc49d1fc1433623f83c10d8943267ec843082ff0604215817f00ce10d2863c42b22ee0f9a862c321069142fe079865f0531428e245912aa1430bbc142509f860a1b0a84cc67f0ddd1b662e386ee8c73164c3828638817b02f436c5091894a2142845c14f03f917562ea8fcea10b16540fe4eb99d7210c283cc5c7202141d62c886d29a03340442d505f86fa0f9a300c54d0c01411609d8ebc9d4f070419f85c905b23a9c28f855c9f5345b47d48cd0a04b1af40e282faa03319b47d0501189521bb27e3c6f91f8d402e0dd81faa007120c36240bd85b6083c14a40bb817a02ea7aac11104b23d527fec483062204647e6cf791c593f2e8c38fc98f221d7a6a1c3251a862ffa7e1c32518c62ffa7dccf4302493eae19e90be9f4312a43754f8785de0b8c17a8e269eb303c45814f4b84b6185a795c57514393bee1db856c9d7b096400f4d0d8cfa343275cc46b07c53a9e1138ea70455389e7b98e2705f53ac601c90189d4f018c85b4e9f9ece0d32729c5c709520cf48a286ee9bdf447c14c4ded859e053c0dc4dd584b60bea6e4c25b0509207640e87749a9f0bec7b981c509a934ce18c8d329a97019c4174d4782b207f26a2cc631fc1350e7a183449a7b0b6c10b4d3582ae07f2699c1fb1a5f09d417d4d1f8c4a20b43f64d1b8baa1352688c2750401343633b84d49a0b0c847b44d018e6e0d2267ec325024933be2e4860099d703dc24d812297db0c640a78bed0509339e2b991608ce3070479e46678cce19c426a4ce38b7a170c26a4cdf894a0fa22dfc5bf0b8a135266ac3112089108635a8420999b128460143fd87220ff2649c501192533261cb909e8d4f06643534cc587223752660c4ff1f8532f6198913c8e7f136c39f466189c6198265cc4e919d532de184905e935706644d54ca780aa3ae2261c19b0985328e03080fe9937012488e4c97809e431a1ffc35d07fd095609982548e6304cc398472982661ca2645c30d0b1930b624e8c2c984b0cb46124c838942434263ec4a1181518e618d863897cf0c445f34669895219a263cc487224d31d602b8efa98e3064c83c416389e2058a1f0c0411ca506d60da83e098db0eac812485180d62142630c0411d61314e1998f41109e127461681230c9203a42194c4f867e17540bb855c989b11e41f984ae8b1b12042c64c478902442c2c64c3589020d247b3858c98633ebc3ea81f8985b0ccc36d4c2589323eaa610c499064e19448be834c9837128c19e86ea982f042c7304c138c7a105a38fd18b0e3e0412605c4870969301e17482df03f5300e1f4845d09692ffe24d80f102452fee11d8ff097ef125c35a84af08421ff42d58f41205e02a40924bf59fa21b6a5f9c33b1a8918e631c86ce97db0bbc170814f03f52f9e241811a8cd3174c33486e697a703bc08f4bcb82361d8c42686c4879b167436943c98b9a135216cc33f0b921ba20b1c03903ea058a14dc3c9079a11d214cc29b05b20a625e3c0491bdd0f6e1ed84a507524094245840107d52f0e245881f87623e8a40dc44d089611145ad473f89fa1a4429a466184d6052a1fec0571ba9060e801816c81eb03d4330818317a6206c39f881e83070ff40c1481b8cc203d440f807117ee03d43308bd717b62f3c2f883fd1786207c08380710226206c6958bcb040e41e43bf83d10f42029c451c1cd0491206e01d881e87fb03d41fe86618cc2017c25e480f814a167a330c66101ea304c40f480580b20f92239c05710090ff6060881e86ef04440898863003d03d607a91c5101e0ddc038847305ea11a41758d2b1036014c032822507fa0fa240dc0f5071a1f5403840f59036304c07a481b81ea0ddc39fd0c900e10ff600b851309ca15842fb85db09aa0e045f6855281eb2f1c083880f10362f9c02980f507fa010c00b807106ee1394601802300ea1cec4038e0700c632dc8208d050ac217dc287859f1146135207ac04319ee34ac034806501e90ff61de805300de2fec1fe805300862f9c40d8377020e01c46018bf5004601d439f87eb17e52fee1de805300862f9c40d8377020e01c41d28c03004601d439d873f100e1fac5f9850f1c0e018c0308cb718ea34445fd90a31a192fce6278d0497cf0ddc5ff8023004a301c5f38e5117e52ffe5ff8c0786e2304a451c8a30ac20b942308c5d0dc23f5a5ffc05306e2381c03080630096041c03a873b1fda206c025877b06ea10746364bf5802e13942b085f70a1e13542a988a317db11a417582f108de198c37591090c2d228e239846917ea176a40dc377020e01c440d8cd511462fb45ff8ce7182e014c6038c0a97ff01c45f6881b19aa228c08390c497db008c5f68bfe982f206c609c47308d203041f24c0ba13e) (ReplayFast.packedGroup 6 0xdf42268aeea60b12745298cbd10a621643ad876d260633441d886d30152411c1f485850a32176a97ec7590f524bf2981cafb2603120465b52ffa1f61d9c3ad87ab25fb0c2406f8cb704e211dc30c86d0a5f7488487d47978b621274127832d0d6a08d491d81bd10a61d9c3cb52f98802314a97bcf531ef21fd297acf750d894b6624192450fe91e5e3cb86df25b2085a979cad5027e28ca978c1c125df0bec14e8224a5db292c52992e914f93d660778f58a59b0cac9664f7d89ca3df227ac4f50c8d46ee54391bb13a54bae2f58eee855f0e3480640d1855e034231acd5f021a371a0b0c9b102c213c436746138276007400b80ff0565098e2cc86350d9d0346068861304c54ba61278f5d86563d7293cc0f724f14b9e0ca8ec8a1d343a47fb84e70d9d4b9607789b6a4370cb490d52e393a604fc51852e1a4b628d2787cf0f22ae1b3a901c32d093a03bc9018122a5bf0c5c8dc52dd84263b2289acb11226a2eba96dc4a518a54b661488122817b1ad405e52d7871201b296ac2ff06954b4e3328407085d4b46332866f2285184628e8610a59f43ec32992cd8ed21edc88e52cb86560ccc589523b837a0c1c3d1511d849e4472892cad3161a2ea491d824f0666194c0779124a5930edc2d151ff866647fa916d2ad15b146963c687a304d20782795cf2b170a28d42bb8baa9e5746942b98f2aa34b48b451843cd863a0f3214ac24f064243148d28294a58f0c7431486d0a58b3dcc18e8986a5870c7417d52c181a611d295fc33d09524acc2e686eea57b2ea42228b94a57719ac83752b98f6a1d6c65b52b78ade07f2797c3291e5d0b7606f8309223e09b422982dca56b3e0c65b4355849e0d5288fc30901be447c65b52b38952135468685d30ddd18567bb87ca881318542048262a4cb0cdc18a9264a563194c8fe5231866648c2957c17306763cfa755c4591d55489619392248817102c30b51a7849e469a956cad517e22a72955cf41109e3ea2178c2f11d594aa618a85930e1a12347c5529b86124a6c5d54537861214da94bd297161d4a9e17f9294a437126490d481f903e2c0a952c4e11f5a3faa951c37d075949f67a98e2d01ae49f2137c24f04dd4a861858ce6a53f3b1465b529d8c3a20228dcc48d2371499e26085daa48f2ecc9239266a537037c7a9527781be49da94cd25915154a5e92d8b10a4ef0c245d992771f063d4a934d2690f914a561938348a5271f2442790fca513123c944529189362e6a947c56f0be54a362b79178a5171ecc3de82930376059411252898b2e18d43665099867a4262943c51309a94a162478591224d3f2631b86cc8b1b453c7e4858ca50712347eb42dd8f5a0b728f5d1eb14a60cb454652818ade15dc3698ac084cf15bc246917883bf0c343ad878d0f46045413381de845f05cc117527f867a19b437e86eaa4fb18647a25019867a406293dc32b0f663d04149811f02ca02a41124fa1867a19b437e8fa0a32b172c8ca525ba4b6495293cc32d0cbe40a4612527796262ec4127862124eb037c1385273864a0d12938c25d05f549be0fd803924db13ac0b0526b8c563ab2934cf4119a1499e56c8f6b176149960e08f7710a61d9c7d452638906495c5d4475581be1d52930c4eb03f9497e5e18ac8a4bb1784362525b8ec621347b5525989062a2492bd2451ed549562418cb6a4a71f2c8625251880249427bbc31109061d6c4218f769f530ccc7d452518c9210ca927c759196d33ae1958cea9eef2f9c7bb86c49d530104754511f8eba1eb41364f5d81ee126c14b911f024509be1a28f5d04dd49363d68768a497139c32352499f0609c2923c483248b212c1a78cb69ef7120c7bd52438c7613528e7c4830622473c5f3524183fe07ec01c89b0a47f43ec91ed0a7191548ee87d8baca3fb47f43e452398602078268dc5cf1a3548de24e8333024548d618d86432467123436a4cd186663342918c3491e8643ea917c5cb21a148b62bd8b80a4570ec42ec83e8a4530df4864c4a52191489e2d580a9045145c68b88228a44b340436e4631827204dc11340bb817618c2911c3b71f45488688f8292a43f45b4199849d20e148764fa8a3717e228ca90dc65f0dbd429635e90a4a43317442eb84d4a42f2f0c2d2428d909e476c35a832b1e82213c668828d01521ef40dd822aa42b484c03382248c6308a4318817b003d0a36196849d185a0a3409151e9a3d245b26eac6bb1ba9484e11582252423146c85b520f86ae1fda906c40908e9482e180834aa1ab0fa41f383b721a925564aa801ea41321043625155867a4552903c649087148160348102a4071da43ab810ea4030cac52951ffa1fa21643b68bfea3fb213c61651fb8e1a1fda8fccfc903c947de047856f1f7d47d6193834aa3e7018407e40bd8652213c3d980bd0f7947c67a88e2ca3df315c1f351ed8a3a1a128f5c32906622c4a8f4c34f10b1479e7e481dea39f1d8c8e751e386721c0483c41e38ebe1e440f14ec59ece0d226cdd1e31d223b146cd51e3a3c606540cd8e7a80b3016402e8224a3cb03148e6cda31d92063474d4275863209d48e651e39afe063c6c451e18dee1fda8efc51b0bb5477618c86410b321b3a8edc5ab22d947661888f52a3af0dfc1f351d5951a294c5f88a889bfb03bc6fe462d880e19943168f4a9df7450c77d84d4a0970ccc24e904b22d9)) (q (ReplayFast.packedGroup 6 0x3fe214fc0df06121ed43d9875b25fa3d4c5d941a193b228dc09f8b13049e4b2c18481a1066e02e406f80ef04da447c3d48453251500e6033843080170a7c07082dd041a05840ef829f00160f3418a8afb260612043ac8f4119a202a429b8337038240bc01c822503f60b3487b859902aa20fc963453782c24b2c16e81df053e002c1e693030eb23d045ff8b03094a0c54982400b81c2073447c88fd1622002c9328a5285bb0a7c0ef8161041a0b7418b91b905990b760708b1113ea15d409f823f22b106860d08239047e277a14fc161041a0a7c18a89b7049e0c2406f90fb0ece3d043ad92fd1ea6275a14fc20d02c2077c4db824f25960c2435a829f25ca23ec19b80b925160c5c97e41df82c208340ef41a1a3d606844ec8a37151a2c4c09f81bd049e0b720d0c29f034214dc35a85b10bae03844fa45d7820e1adc184813f037a1e946e1856f03c21e2c3c98f41069e2ffc981848f103d06860d0853781c2294a0d0c1a1146a226c44f800a834316c418486b5034206f43d28b10853f26b44d98797136d077e5d689d301c22c320b0c20d066a05845698ad9136a077c35b8317057a041c56a852910ae292c05c85d7130627ac11f928122d2437c77e41df95a62b5c24e8333041a26d40ef9265057a292c56a85b1047232f42948f0110a63bdc760900283bf2b5c56989eb047e15d43fa8cf519e63bf442085a51e822ffc92f41a18b620c348b141618342077c1e68335062e1adc0b0820d0a6e041c7b989830f0e2e1c5468481065e32dc01c87591e822ffc5cd829f038a129488d84010d020e1c217429f9ee60bec0fc829f018248023c3c33503421adc18b81df041a058415e83cd0a6e041c4c187870a52215c3c7498381724bc2083c461251a041a3c7c3cd066a0c5c35b88c114ee0ccc24e91ff090229f465b80390eb23d044278cd102461b7436d80a901d216ac324920122320bbc62b82b28f0f083419a816103420af418b81df079a14dc35b898317060ccc24e8481196e00e43ac8f4117fe33440918b97015203a490b453793b2271c199849d090232dc3ac8f41109e334465e86dd015226cc2d58f9683bf08340d083171e1e0cd415e81610612077c3c38537146e04fc7bf80df1b861e3c2728a8d0aaa02e42eb45378a52215c4be889d13be02e42eb8537113a08ac2e8911a92fb04fc11f8e9a90af16c411c8f0121d23bda3c3c309066a0c5c15e86b7130628cc97980df047e1e3c6478a89017244720efcf0f0d6e276443c89ad13aa0ccc24e91ff1396077c4d980b90bae215c4be8caf0f0d25f643c86b703b203d43c348578d6e33cc3c3d2ef0a6f072488d41df8d6a32f411a81bd10a633cc0ef80991786271a0d0c161041a068418a82bd12f906860b08335041a0af47cc91d5248e215c09e922d253202e493281c11e7e2ebc95581650a521d643c381a10a6e01bc04780c6a45b12741998309047232f467a8cf310a621643ad876d17fe037c65b8f5309022e645e18b8490af127442b9299038207e4955808f0eb214da42bc5b1047232f442988570eb6400c3998537175e023c294928f03f947560e689d910f621dc4eb800b24ca26ca7ccc2bd02c208344bec8fb12fa475411f8f98a3ab0f8474d4f99946a3e6492b8a3292fb04fc97092f291f70c244d689d701be4bda0b0c335041a2eb4199849d11f647541e68b81090232dc3ac8f4117fe33440918b95015203a44be8039862e1adc09e81610072370c88f800d03da093402982fa92fb0cd418b86b7041a274c4be9217a4020714252911b08021a041c38438a40307e40fd80c50ade041c17d825d053a4b5c89d51d5866a0c5c35b80df061208344e9897d25c628c43c78a870172370c2b78107223b4bbc0e485d7223712347ee86d08baf05f42eb82289b870c5c06f83090d9e45e430c8477256a09ca3c7c317046206f424691790da215bc30c878f03c123ee5d582bd24c5038612780df01b6026c0c6920281b7093c18480df21f64934136409b866603bc97d400b8b620c248b6885310b21d6c421876d17ce3d4c6738cd1010a038406d809b015a002a106c20d09520ce43758e7f0ba6173447d88dd05760b1c56a911b153a03bc0828a4b065e237432485d30b9a1ae40c48ad7223a07348ea867509aa135c0a990030ece1ed408f8299040e370a801c3110eb6210c5f39003011e4ada6e1ce671d36061c21681471d923b8c3b8844d1b8547562228ac8a23b2b5c54e80ef15a627ac11a85751cce33cc77e9217020123ee10684a906721bac73f85d30b9a041415d82c723aa0c5c47d832f240123ee32488fb049e44743d992fc91f723ec94151d58c9248b45888a8b065244748ea87bb08a21db47f0522da4b20cbc3248483252e475695c911ca26b11145cc5125890632dc3ac87631e8221345ff8f6b172d446e18b9282841b0aec163820d24593dee65e8f7519cd11563108f7a841b0aec163911b1626093c96580ef061249dc18b92fd1e821ecc7f0811f052611543de81bb041a2a3419b927aa2370aec1639125058e0aec983911b062e093c97f511b893a446c65e913523aa0c2c2418337051a493a983c2c705762c3c965929723fe0c5c58184a5260a02e498380b911f64c0c1d8848f0da6165c66f86d10c5e4862983cb0f23fe2c0c24e87591e82213c091916d185a03a42d586492232) (ReplayFast.packedGroup 6 0x350460c83d10b4d30be38e8189009241dc3bf4c1d80924a5c1438c451a4a30742f88075004a319c13f81630106324c4088fed0eee10640799305190d1dfe97085170a3231c435d86b7185e343c67d90510be231dc3bf906310321cfc29c8d0b0d1e202e14084f48eff0184024929700ea301401280871e4e31623bdc5ed19251c767f3880b036606c45ee8cbf009233840c486bb0d723464979871d1a620f7c67f900d0ef60a1c0118025104e303462f8d37010e0a447968c7e8e3b1adc35c8507041241042f490dd0efe0d0c3f583fb09561c7469d52f388e2119c89292f307c93f9e0d981b117ba4c240d98cbf03622f740c4845f08da4c1c630828104fe105a405c1b3197e06c45ee8189058a3f9c63f880b18c24c1c984ccff07263462405c2c5036606c45ee818918c24c1c67f880b261234da7f3c2bf058a06cc0d88bdd03123f9c63053098d4634ea7f3ccbf260e33fc0248ce11fce303468c8393252e1cec7f690eb0eed3f9e9838cff008204d46708d1907263f9c61b8061010e007c0668c5f004a1dea983d2e10a3234c40e6804919c220c42f48d18a60b01847db53038d761ae4341868508320a1c97e52ff8ca2356a97ed0070eed4a1e35e86bb250d4bde1ef8be4a5e7146497052f19fda20d2976ca39151e08cc5a14e8f9d1e335a974cce925cb179466e52e38bca335c28c8ce8a5c31af435d813509ee135296fc19300ae060a96bc1d91fd54b1e0278193040e060a962c4f324f50fb61f9857307d94af628085348afb17842af81dd0af9060e2808182a57316c4210529b861e15d41f6514b863612248a54fb387623eca6e9c05b217116e66e985b8a52f008c94b4d39804e34e294cc049252f064403a47778a1a1dda0f1c13f03c54a3e8858f389a0334048a0528da5c62b4a7e8c497095e3f44616528b893e43ba941c46309692fd624a8bf4a50302940fe527b890a3d12688c31905de344293bd1d9214e048a934ccb7214e2ffa931d2690699482e120920aa25f0c141208575225e482a92fc591249d496618b870d20e9495e38492dea49f1c14106524d8b2e18fc36a5247866643f2921c2ff069146de37b874ea33b0c2408c406380c646da86bd0d707cd098e18e82628d171a6c3454661805a1982205c30923390986130840aa45b0bd407a856f05ca07fa90cc027000908660ca82188dcb015c3724bf786662fda8a8c23922a144de1829136a32f12748cb521780c240ea1f6c47b07d9480615281e8a3eb0d9c06a801ea2c70c0c8b151eb8332062c76748f9894a23e27a9c1371ea54756225843f145546ee2ca8536a2e7004c00680a6a2c73b1408d51599b32063476151559ef21fe28a4c32517fd20e61928838a26b21441f3512588ce11c41f4511d894a10c288cc06907151d963b284aea1d3148426a50e1889611245ba50d799be0e2a158c2b1085d3bee26a81c51df5434e235845d082d42ee18d86d497eb2fd4257504f8316065c6c64fb9826a3ee2810c46708e20f8a75ec39f1355035620280d484b7096c75e4c35861a30d27e4c30302353ee609c81fa9f530c148fa4f9997a23dfe0858c729ecb15bc07a4f538a4216026efc0991bbd37a60ec81d71bd1311e2258b548f170c3411e8c468e7311643c544cf898a133a0c3c187085d048624b873902413cee1b7801109a93c3e58f8447166d096667589128147028c00f40d584b20352760c4c121c13af63198eac9b87112c21f844916bd353e18c8d4e9a7b2cbc6458a069a5f007407e4c178eb6322a4c1c2371b3523ee18c902091f3435c1f1485785be0a123b2c765024520de1928fb884f309e4697481f8d72095c86947b385de0b8c14247a589de169a3cbc47b213d1e4e7b98ebd05f51e3e24b84ae8f1711741f14787860a3d923b5cc171b311b0621f844b166d175e4278f4103820cec7d4458d8c56490a29bc3b1014a3efa16ec3e908ea100c90c429f99163d9c905420d891a3f220f1c0990aee078c64541df9e7632f20b0c0990aee1632005c20d0016041425483390dd605844da8ad3149608e488981df059a1d3c1568ac901e2399a0efc339057a08b48278a9d1eb2059c72b416180160414106833903be058425486eb0c920b34827822d1eb20a7c97682391ccd0a7e4db92e91395077e00584a922aa1d3c0b0820d020a39fc2e685d306721bac32486b9053e0c540ef82dd0d7e041c962928285bb0b7429491350c421a6441b88431ed50f361978bfe85bb2a2419782dc853f0584106800b020a12a48aa829f0a6e0c5c3a783cc8a6f08340058105095239fc2e685d302c2455419c86eb053e1d3c35c83cd020e3dcc94143cd879a0cbc4ef8a8b0d822a221e6c2dd224a44d216ed125175d0a7e3a781df939611144ea416180160414543820d095239fc19789d306721bac32485ab02c22c348dd824f21761ed43dc87b30eb61e640d08a31062a4bf494d41a1846206820b0c00b09521d3c8aa92bc8017002c0ef89eb15a62b6410689b502c22a74965849d21f61db442c829f149602e48a4902e853f43ec3b587990b6208e40b38d3d0135077e0058ad315b208344da8161153a4b2c24e90fb0ed61db43cc885903be292c05c914922e1077e11f85b122e506860de82168017058410681df0016276458992cb03420c5416e824f01de0a7c14942dd82ca059c54683370172))) (q (q (ReplayFast.packedGroup 6 0x334c67a8c7110ba312405f8c1ea03724f498f8d3a927b4c6435e86bb08ce11b4274901b09aa3cec1c58c7d086624f499090b5036e34a41ce8beea643007407e82bf089221e249ec01d10da24f42258943057e03f298cce0519124c6469d86a5216a06dc0858beea6334c6498fc39b1a514c6698f8bef2242334c0798cb1031e137499092bd10263eb498c8cf4a643381464486971ab2042498e531f9c0a042c644531d882a31a28d6c6bb0d7246b298cc85d26314c6e27484d4a633031460f5317871e34a298ac5170d761ae4413868d08320de41ca86a51a75017667a818901e632c40cb818b17de017466941f18332075c0f840a3813e028a989c4f102a9414e0079052a6230c0c862530f8f9246fa986c737237d4c2e25186e6a6130c0c94a5307892a32f296ec3312571385e70b92dd1e014c162a68606a5ef035c08c52f58dee39fa979c33317fd4bc619c86e8a5c702e411452e18a96181a96bc1dd03ae3b9a8acc0f3000a076466e511585ee4452827c005209e45626c7c197031606646c75297864e458a949ce9b1d773aec0c98e8aa4cf02a490f51eda5ea45b28d4c325241517d611c85f4a2ab495c094511581e607ea883c30d03b6046a0b0c30d02c143a61828ce6a1bb3d0c8df50cf868604a2400c7e3100142e660b87fea1431bcc8835097865e49a2847c13f049e447a83bc31d0b261b3a839c31d212d40f637b800aa06f1c342c991789eeb31ac7ba916c99ab06f411a8cd49ff73d448df4ff985fe3f0a7aec3271eb93fa61828fc29fcf171c3024f5d85fe4a4c94a4655849e19547ae4f679ece04627dac30521893de60d590b69ed303a479b4f2d846e442a793c48124d13b7e23484b49cef122425186f50969376e7f68eb2935703cc6508d2d1a7e30444d58ce49aab127c2184d519dbe3a340ee8dda9a6f0cdc7fc4d0b89c24b5a683c49f0969331625384748ecb125c195876499370a1c3424c93858204a2643c319029e42847b14825904a4762642d155191531fe09881330f4531de11d8fbc8f8f120c3e38c6a98df18647fe4c6781ae4762632c3110eb6210c62fd0cd17cd20967bc8c6a8b731aac32342a3854620922b2c5610aca08aa264c4c10992168a25cc4fb258e31c425c85b880bb017485c4c59808a0e7c03a49af8096009c4d74c5189ba14ca622c30f0aea11ec3624c3f8d3613b4364903c985f075c01583c102923fa48d44c1d8c0607f45094c1989ba06646604beb8ac2499c2cf48a3914627545d4852b16cd228e45189d30a4e26f2451c5290a5a2d9238ecf8b091204a2079c0f31d5213dc22f846d05021c72405c66f085d20161888f6918d51dee66b841b19e11cfe02b908c8e3b00f420b4163832a14042f881628c2311c423388048a471ab42aa44f58322012487a929887a3014441a43998d761ae428f82ab0d0900f601e911487073fec5ec839919f5069635e86bb21d103ce0d280f2836317c42f28ce881e706c40798bcd0082042c0868c6f20e63142079c71d036203cc1c1873f01e606c438e83d110220e0c5ea805725e10e0e07981b117a21c741e88811100e31c45e283df01e606c45f281b101e62f440c483d104121c742f38383058a20543d088a318c10e0e0c481b10e3a14040798bd107a220444038c71178a148c14384f51fda1dec5ea843725c20a1c3bf8beb17a20bdc1768519044e2f943088209070629c23bfc6bb0d7247b23bdc6b900ae0e548468777219e2faa308cbd105ee0bb435c822717ca082454b865f1501148e0b58f4d04124bdc5ea44f5836203cc38e868f0a461a5c5f443d1836203cc5e8871d0a02062435e847105f2119c22f813509ee13d434783d10a462fa426d86910a662fac308873f9ff62f62291c6bb0d6e202a27ac0f303622f4438e818909ea0f4429c44f581e606c438e843787362f621e8c5f117b103ce38e80f307a20e64024843687a303cc40388110e3a14040c486bb0d6e0f4414084f5082a1aa40868c6887a34b8427b86bd08e20be4233845f026a148c26d83d119da342c1cf85f10c2214e434a8d548a47148c1cf85330be24b8a291c6bd08e20be4233845f19ba33ec69186110a32349469086910bce14c2079c0490e3a0624079839f073210a666e8c712082348467d83df18650f4626d8d2281e71c740c486bd08e21aec17c846708be1adc09a84f701e60f44214861119e21cfc676828109ea1aa467a442987a24b840248cd70a4610a4676452389b61cfc678851719d2331466e4429882a043462a43d1a5c201244088fed07a233a428c883519ad0f4664d8c2b1032418c02480750046030460040f380921c7428081b3031241041e88d210be203cc140827f1a9a319426d802502c714cc214929881e701248208c71187e13dc2809093050e1af423882f908ce117c35c81350a4635443088d070efe4a5c60a81631a7e324c4088fed0eee03cc64280610ef51dfe39d90631fda20643bb853908321a3c3434523809241046388c3f25c21aec35b864920a2148c64280650ef6305494b906310321cfc29c8d4d0d1e13d23bdc04902c6021c69f8fb51926033440c8c6520c640da1e8c71d18e24b840c485010092424c35d86b70a2e1dfc8479297183a30bc3bd873f07a231640b18c09188a306262cc6bb0d6e34746a08c458be239dc27a43d189ee1af435b8281029e) (ReplayFast.packedGroup 6 0x65c1c989ae83ab20f435e86b709de16842fc9020835f20f407986bd0d6e06bc27787d50b4217742fc81d5000a32745e48c9517f232940ce889283ab075c6068bc1098630120d7c0f305e607540d78ca11a5a340c2f884c2835f0754273803b01e607642f78c9d192a0674025875082c705c402e80f309ea06bc0ea8163193a076469641d581e62f240ec8be082c701740b884f5035e0bcc2f881f101e606741cf83711942137401381d502c6330c1fc80c1073e26fc66180f31942009c26e805d0d7a0bdc35c91251876477c62c835717e61cf48318b2315e23eb440c91d1052a052a1fcc52110a201ac233846d0ef2180a1b8c2f3073e06742f880f309b207641b881b9191a26fc963860307be308a1b8c2f301e61adc09b806b0a4206942798ca906e21a3c348839919590dc629c88150fd60fe42bd8b6f13862dcc72786e485e7456468e41af89ea0dc407982f3035e001468e8bd90332137401385ed0ff61dc47d68807102610a465d8137034a13cc69186970a6213f43c041af85e620f427a85f1035e0f7c301839b142506be17980f3107a13d44478bc903321a7c428852100d606ba34fcbc501e60bdc17681b9044a26a45e641afa24a1af435d901309e62fa434b81af0d3e3e7a0d7c0f3179206642f88205073606ba34fc46708da1a7a447c5f101e6119c236839f033a269c50981b90c0601ac42885210ef3172c7cf869f85560aa421942f383e213d40798c9d1a3234b45ee84e1032e009c7f5877920c60bcc0608c3685e703cc64e8027032e01141ce807483e313d441e847108be0f4c27381f11a3234b460685ef0782287c8d7860283e313d40f885f109ce03cc1cd82f289cf03cc34f84e719411a7e0ec81d718210bce8d78c1c83e30dc407980051a3a2f6460484e1033217b442e81f10ee23eb41028807102610a465d813700d6148462b8f9f034a0afc27982f31a4613f482c4429809210a227ac83d01e61af435d86b709de1f542d085a70bba17e47a981b9111e13d40028c091a4224f465d44f585ee0bb4113869f032613d234fc0f3179a32346638ebd17f913d60798501116e1a7c5e48ca517f20e7c104802309e91a7e26e81d70d3e2f0245bc9a7134a0e7c1048be4911f03cc64e8bdd181a34c465f8d8f03ae400241ec0f305ee0b9c0fc87d522291e0669286a305e5184602f86108dcb0afc7cf469f873e009c0b142f39a4a0e6465d417180ba1ab40b881ad0ab60bcc031847108ce4532273c1db17f10bce02e8171035a1ab42ad85fb224905c602e86bd05ee0bb435c817105e6144c1ef85fb044a176a179c6ad216a1ab407982f705ce0bb435b86b9036e0bcc11381fb09ce1b945f28d211a7e0dcc1ce85ef111e1a7c50946e58dca03cc0028cbb1a3a076410485e30f011b9607985e90dca2f345e48be1041207643c0c9e1110a1a7a372c18901e60e743728cc319420824283804921ea34e2372c6e509d24a1a372c0f3111e22dc0ec82091919139e0db818901e61ae465a8cdd192233a45e88ce50a0e01241ce80270abe13842f090f91856019442284191efe381467886e50f0220f4349865319da252c2739286907b250c34f8b6c8f0304bc84988f315ee2bcc3be864b10111b960db8bd10092062435d86b7050e0adc849924b0f0233b43f991048d3f151c94343fd81e632d4648818d17a105c602e86ad0d6e1ae481085fb02e10dce0798ca503b234fa179c6ad0bfa05c61ab871a8207062c67a405d85e6344c0818d3b02e2062427490c31ab6017463480f319621af435d846708da10bc20d8373126e135428a8cd3031a2fbc01a9061021232220b8c17106e70bcc98b8d1282e30bcc68981031a7605c434f86bd0d761ae41b98d530a1e13a426a83fd12951a7e352841b1ab50ff620c86bb0d721a0c97f894286e70bcc2d5902082e30bcc81081031a760bcc68986bd0d76143c0b8886d263505c60798cb1035a06dc6698bef19ea1ddc01387df0e864a62081c2f31a2603cc65884dd072a040c6ad841b0d2a406c1b9410381e632c4081818f0336334c8908bee820720f46a982f31a26040c1cc8cd305e6344c41e8d5301e632c426e83fc82070e5427f80f319621374347869f0a6a356440988111f5a3fb433081711eae31a46448c49019a0ab403086e50206334c20c912118522fba41ec2f31a260e5427f80f319621aec23386b908da416c669851b211a20f415591210d3e1a345f78d590832066c61480071045423635e82f31a26416c669851b026e0e54292846708da356c217841b0d2a2d7c2c686aea0b70e540798cb109ba063c02b905b1ab64744003908ca0b7015c0798cb1031e0e5427f84dd0a2e4c0c34792bd02de20441438fed262934a610489e087fb0ff4694501b81e6416c65842f381e632c4179901b1a76416e0cc8cf4a0370bcc02e81890a26416c22f846d082d24f610481f085e724f42898d3b263e4c6449e85210a260bcc0798cb11a7613749908d5a85e7356c69d869519a6119c17682f308da322421982b3083e0a445838109263a1aba49ed3191ab603cc658846708da24f469d84dd20364744408880726463224219905110a2334a991d3191ab624f469d80f31962137480d9321a3a2204440388131f5a4c845f780f31962356c69d84dd23a2204c7d68027029609940868c4118d14c860798cb10d12)) (q (ReplayFast.packedGroup 6 0x102a0b1c0f309ce324460081dd19c900c601885a8817f17f42d0405d804e3322010c0491a710026079819903263232000c0f30002058c00484dd192100260c1805d000200840b880bf0012058c0ca8185196a0a1c07986b102d6066c40988111f5a201c7f68bc706520d5c0b78cad004e052c3fd824f24761ed4085829682df03cc35c86a302de1a1c20c8777192a009c3a0419b8a024ba4299416b82c6000401081710012060c0ca8185196a05ac07986b90336204c95e86530349066e0d881af02c600040108cb50a0204bc7d6819b101106c601081710012058c0c1819502d603cc0dc886e835f0174000802102e202fc0048163030606540c28cb505160a3c28086b10d6e1ae4306864d0cb214d45ba8b77138a204435482c7100e35345948bc7041e0c147fa834683370174000802102e202fc0048163030606540c28cb502d603cc35c819b034b06e44e2419b8a0203cc35886530a6a204440c880720c62f1c2d981bf1a423294013814b0ff631641838218832b03cc0ca819b1919061602e81710002008405f8ce90306058c004800101e606140108001196906160248c9109f6424c403881125ca31420c1c16b00022f420b7c6a30efd05ae0b1800900ba05c40008021017e030c0798cb519ba32446748c2b036213740c78213009e060a0b1c00102e23382004c171000233840008008817f338466e839b19c203cc6488cb5031e337435d80bf02c605ac66b816f25fa10647e9877a82df338466e80bf02c61aec35c8287104e1a54678416b81e6324465a818f0a021af417b86bb05da1ae41ef8519044a30ac2ed804f0bba31444088695100e33c464d909282c702fc67080f31922137465a818f0a021af435d86b913822dd429a8943037220444038fed02c633b40b58cd70a3241aa0b5c6bb00ae0de47a684190cbe3f4c678416381e6324426e818f0a0214d44088fed02c60f7c747416381e632440c784dd0a0214d44098fad0cc201bc35c8b751856013c901816e817f33840798c9109ba32d40c785010b561a3c35486a30a6a33b4678881310223eb4403866120a2315463980bf0062374c16285a8817f20648318811100e204c7d68ce101e6324426e8cb5031e1ac435b8bd10372009c5e389c318b21fec0a581bd061e0862035c3a1086d008600081710042338405f86bb0d7a404c26b806b030a38840d582a91f3101ae66e847108ce30ac0b1806b07c9058e1cd80f3192206240d58bd1004e316483188190a724744347839919e102fe66e86bb0d7a404c2f584ef19c90086000817100424ba4670402182e2000481080f3192204b46748ce109f6137401081370d6e06940358189035631445e888131f5a009c0a584f309de33b467286030abe2dbc4a0929c80d701ac428846708da3e24855843280433384004c39b19b900060b8805d0d7a1adc41e8001006a00842b784ef0faa3f942d083bd0bba17e40b180bf001230341cd8c0880130bdc176822701e606bc004800507363272004c2950056075c0b58cbf041220c412480090e8e1e7a0b5c6b703aa21743ba87a10ee2201c27d81d70412278c0b58247064220120d7cd31073634820b1c17100421f5402e86bd107a1adc27785a10bf2000401a80bf02c60bdc17682270bba030c12581af13ba075c02e835714b61ae453a86b714e60ccc2419162835f082c0d78c26849703cc64e8c8d0972308a0f8cf9b056e16a20b1c0f31a6234846528c15198e21747d886a6817f06ac8214021800200d41b8876102c605c40008021107a0bdc17686b9017e081411382250b5602a41ef837305e607646968d03198613742f892de817f05c40008021052a058c41e86bd0d720e0c05f912503e216ac28c84dd0bb6177412581d918764b1c661424b89ba0a5435c8a1922da21643b68cd104964b1c6618c2f018a2ff205fc47108be1adc1ef80bf0c060f4c27389ab142628342b98a168707058c000883d08e2119c35c83e307ca16ac05480bf09ce0dce90f8a1886e3184400042958332062c65f424b9a32347465d84dd0bda4b1a0b1c00108e2119c12581710002058c238846709f1058e01a8081004220f417b82ed031206ac0b18d191a5a32fc0ec85ef03e20f7c3018d31044e34a20f8cd191a5a17bc27081d9197e30dc103804f04921e7c3ce8fad0e9642c47f541638356058c0eac39b1975058e0d58189107a1af417b82ed0d72058c11291250a32176c2ee81d503e2081c14a41f183e20a561cd8c3283e3440c63841d587360bca0d7c47108ce117c23682071879058e17b82ed07be180c11380bf02c606c42f68d1c82c711c422f83d309ce287c4f082091a7e34841e08c14804300d441e80f3000a32741cd846d08e203cc233845f193a058c802805f194213640028fdb05ee0bb404081ab191a4b1c61183df0042180c1b98227041229ba0b1c0f302c606240c990431919058e07980050722328426c8cc110223fb41e88c23004202fc273402181e63284002847108be02fc1e98bf907822832000c83d02e201740798163035e075400080051fb632746508bc9192a0674025882100421d42000c0f30d7207c41c181991432269c0dc8295102620447d68fed0ff60004013883517a90a560cc82951a3a33ec2f684ff18a10a560cc85f1183214e4628868f0c9e0e6468741f19a3234b45ee8cff09c2) (q (ReplayFast.packedGroup 6 0x190c1654289834a1f22081c80906aa02fc1928103114a0c040948289133220f437a91bf186a26743e481a512b920f62448301064a04dc09c81350d9a1b4416f831b059620c41a282410466263c4628bf3044e030c2fb81b890631f247a091490ea225c2144c4830d660c041928137002e007409a929f237e20148b188e50f92076c0ee81d3056e39ec3de80fd11fe0a2472545b9854e4802081c0bf09a2131c0088139002e006c09485b9056e121441886b7063642ec3fb856f0e161bd407a85a3088a1e4c08188f717e225e2418c80906063f0c8df87c90f963d043ad8831104120d606b927a906320241928827113230d40d88950904f319c93d4821920225d47f0927b08a24bda2dcc809003a004407380bf02520d5493d846d24f60c9422285b906be30d44a848158eb61d1a404c355017e004400e892321da245c40482b701ce49ec4004809802e007407e8923026e04d4400849f21de46cc2268906900311144894355858a0d523cfc2ff0602221a369c40b11a91ac64ae844512a118461b78001178516e64b8844d126d11b645284451131119e19f81370272310a1fed1fd26110d5605f830b8cc204a2176c0171a5d02fe1a880be852b03bc72e41cf8b56385c10582091c2505c60de8ff282070bb41758401093e0a6a05fc355017e0d5c0088135003632c467a81d703b2307c6408d48817f02fc26384d306aa1adc081864709a218446768d5902e21c5c2d088a11a8217bc6914171826a02fc26384d306aa1adc08186470c2232a467681371996062c43088a511521ae44568887113a11ec24a87d310820aec4278f471111040e1aa82c706ae05c4081886082e30d541ab80bf0cc20b1c15e8171020704dc09a8cd3020632c20b8c6b10d6e1ae409a88651102220c43c8867061611ec127832d196233d40e781d90f7a482205fc2c3058216e426684c70ab215541aa84670d7211b409b84d3056a1a1414a86d3017e22944ce88ff0cbe25c40b88bdf07f905c609b81390462231411282270bee05c2369c137026a33c4656818b199d02fe1aa80bf0d72241445684cd098e155409b8139002e007436982311192089c2fd80fd01de322205fc4d30d72133434284c70aaa04dc09a86d3017e334c0c58cb0817f1adc26884c7026e04e409a85fb017e089c3cf8ca5191a32b4104865311651e7e09b818b199e330c32981d911111b4e266813721660ff22dcc2c106aa0b0c0048295856a21fc43384d30d72133434288830ca60d5c6ad4009826e04d40048ce11922063c65a4009826e04d4004829519390d5609c813b06aa0c5c17d80f50ade004400d801700a6029c1ab86d286ab0d5409c801702760d4c25e82fa86ab0d4c1aa45399b0e0644745435586ae1e7c2638137002204e400b84d3027604d417d8053193e14e4093808f06aa0ddc0dc82c10b7204d46798caf1aae0764308437790fe112c43c43558022005c16382bd05862204430837710ce219418686b317ce06f419783548f3f03d41a98f728f3b04dc09a92928f0304dc09a8eb51dae062c778477f89064914635477b827204ec18a8fb91eca0bea3bcc59d063a3ee23bbc8cd123a4a8448646e789421b9a3bac011003a039a3a5d00324a506fe3ad8843037d1b9e38884b48cc3198409386e701be23343a8830311b645247a087c90e964c24476474b919a083c86288ca8dcf198409386fb0e22037c46688ed11c20c0c373916d261a216a373c1370b5616c497188b08cc3049c00e801101ce1b9c3a58661124e120c8ec84850eb23d043ba86fb1ffa24b430c83331e8a49a448947758ea20964489820f17fe0ccc496466186120c943ba86fb096246fc3488fc30f92120c33092f912e91dd619287750ea225d49348481088625841af89468eeb0c941c9848324d21d444bc87618946443a3a8c49f221d1d2e37388cd11d212148ec87591e82452446d8c6f1e891d1e3e591be8e6b1c1c1b946e7803a00440738707091218dc372d283082d1aa63838c7c8d4f122460585912271096612c88f08d3f18dc7a2469186124a7a330c47d0906262c38389a08c9b129c95d4611914a221c31088a88adb25444ae890d1842259222ec67f06f50b8e2bf845d0dda11642328f8b05c615b222ec2df05d23e2c22e856c8bf319ec1cc45398222044c00f880d233d05561158155044914d663181228a630c8c28cc233053d13ee94a84f998a61f2227ad0c907ce139e07485ab209513661198ff089af176481744c384321baa25cc67b0cea1352238c32708bf43f439a9308886f0c14898442986fa44721fcc1c11f2e08947b8931303f10f461818f6726110f263ad884324f90e7e40083c28733129c3734393864e0e4617f838389064a7a1b9c48922010dc63ad884323b23d6c36142f38dea0c6c36842978946122437582190dd907ce2e983c882d3009c0c6804902d2424a0f6c1ed03e60bea147c485096a118c145cc41082d092e28886a50aa509267ec9048848f06448204087810e00dc0ad42198a2e3e2c2b08fd6841f19b460d42038ac2146426a41a5893a06920eac759108206fa0d8c48322c606c440241bf97ce31ac0d8c08f035f15bc63c41a586663d044278cd10dba02a42d58c828337127c101419589520edc2e683e8830b00d402f83a70716060e5e1836e82e303040b1416f9a0a38b20b5c84b069e) (ReplayFast.packedGroup 6 0x133426385228ef71dec05f461d847618723cbc5931f711e3e19b877a8f0b11ac1ea842e8eeb04dc09a91e484930df4124475785060b2a341c33b0565196e8a586608c470c0c24081188c3b12743e88cbc897f16c48254459821e261a095c12b11990f26311861d097d068e08790ce8257043c46e88e902560f240d187fd0ffe3d043ad88431e721e5c06b861908b1068e3ba81a30c32196c3cb41a3879211f418181a30d06046a0d1c3c903461a0e3ac8f4108b3116421f88da88b310047a2867308b23da421941a38606196c0d18c6a8cb7217c42641a388fa10fc46d927d0916068c36943c991960c0c86287cb0cb62354245835f0792234421d88da8cb70c0c09a8c850e96221a0d1c3c10f1d04ae08788dd08962392087c10f03461924341812a821f04ac2638011003a134c32d88210256068c324849f099a131c00b801d0802066c447843301d203f415b82a50aaa0c9415b86b9060604dc09c813506921f2c3e6875b0eae1e1406b827723b2043c61c88808f0b0adc1818137002204e400b813524f6186413e85b9103e22043c28c0e904304ac181832506921f2c3ad8821134216e440a91d8904304ac18183490f92127c97c46838cc20ae4330849f002e1214200863d1e8a3e6c21941a38256068c176c325060609ee1a485b90f9618643ad8826834709ec09584c7002200742698683064a196c24f830306921f243e5875b080210cc07482ed056e314c29a89a108a2068c08c88158c3220d2176c49f08020bb421946838606198415c890106420d24330812b08320c0c3e487cb1e821d6c31e882084f709ec35184f9890a440213dc12b09f209ec4cc849f06861a0c38d87508d07005c00e867f01fa43bc1be844d128d09ee09584c700220074269865b060604ec09a827b064a0d242dc87cb0c321d6c633828484f709ec13e927a89f304ac24f8303111e1a0c30c840109f20c942dc44f9934213e49844683825649ec06b868313420c9c98483d10f9211448324683860620548ec465b8c8e039c93d41a38dae0c0c1a485b90f9a2664440872f0d3214a44c9830b0606268444081a310620c644638f2d0d0514b637d822c825704ac32d852d0dfe14b44548303027604d419291bf0b721f2c30c875b23b2035c42b90788a5b14b4454c48306060c947e1929f11b5217e181930c8a5b04e409a885f17ce023c7b0852c90bf1d8c4268c6b0ade04e409a8f3d0a5b0c9418183490f96210c7e1852c8d4f1bec3b0468392c212041818139026a046c04781f88cb725d432bc3031f8514b644c87f512d5117e40281db22c504ae1818fc30255068e45488810f162582095c12b0cc20ae418188f7246225e2095c303025622c40d1832708be217c4cc897109320e4c98488050b721f2426f884f0dba45042af865b0cae347a22fc1a3064e14b422f89748a5b068c19384d3099a1a0c1818137027604d424184710b720f4430c862101ae236c14282df0c25068e4d0899d090604e409a81a3115a0d343ad884317ce31ac3e9808f0ade1a9c476434d86061d1a0d1c3030e8e120c3ad884317ce322c63587d303b607744b288ed069a0d7c15b87cf1296220c3c4852d00e6068a458c8b112f2241498887c91e8233aa458c303027604d419393090f921f2c427875b108622c487e8975100a16e48ec8be71ed615bc30c80d7011e236c1428c790632254404c8898916325c461288fe8617128c185489d8cfe10ca447c4850946216e37f84b49063128c8c2480988021e7e33990488e3b1f247a0884f10c91ac618291be8d4f0c641004355860a3fec3e9430b8dfe302a12cce6705223c0a0b7c4971fc1040e08180bf04b205bc1aa88a50c86248c18082cb02520c2c19284b10dea3f0c1a4899d12e211b697c87c8861723944918301027204a419288310ea20d144b88241046649a44c788c509021ac45f980c10d4d05be081816f098e134c15b82bf0c8d05be05f81030c320964236830306160b144cc816f11fd16e68f88348861702fc08184c709a60c2c323446d9246222c49382c5057e0c3424188cd11e232dc06f824f249109660818619017e131c00b801d09a61a3c2368647056e04a407e871d1116249c4788bf1125a128c71688f101de0cac420884b1e820d3c12c811f191610043a880a9121a16e4219471d86060c941a48fc30f921f2c7a08843064a186471688a9120225d461a80ef0802127c3a88961023e10cc05485b98d16320a236c85b10120adc3cf85b9003a005c07f80bf02521a3c266813709a604ec192846d0e3a1c2c37a83491f861a0c3e4897912d60acc427849d197a0cec45f471d864a007400880e7002e03fc094888f05be0cf419d871d0ade227411983450f921f2c7a0878d2292461c4bc8099034a254244ec8c923fe22fa447c68f099a04dc269813b05661a0c25186ed111e2274119844512d6172445f489d864a0d143e48f41229241e44b5488f848221be71e81091ccd2026081868f017e20222dcc0bf02521d4408186430b712196668922722d91b2e4448bf1115916e642d80bf02061a3c09483250e161b2c24f84890d6e186409b8139002e04d43cf82cb069210043e6872f10ca06e406280531ee616e423a48658d1e149485686990c92066a42dc0bf111604a4222844d1226241c24f84011cee24b41af8c53121a20f63ac8c8a9013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2332148c9270cc22394466416b82d61adc1488869017e1dec3c7877903ee0c7c19c8863024e21c443e888310f211e41f992b8852304dc181829111060a5c09582330e3a218a14bc291110612740b58303064a04dc1a587c91e82213c6688865185a1b7405488630c9216ac0e785b110fa1c2c382887910fe383c87e844710ea4124436429182d60c0c192813711020d2c3e48f4106ee196c378829710f23b244338f37052233ac781866b10e922060958233126e218c233887c86ef22041bb4937848204aa440ce7702d50a5e19e829682d705ac434810f025105ae4408139026a05ac05f490d827204d487880be920b249c2bd890c92033f847a18f3491ff196c08742978e9e19b414b446985d611a437648f781323f2c64548f38ae62012476c88b01322432474c47f086d239692d892291c30c6440f48dd81d2481a405c49f24a10db62a58000856340fc1b68362817702ec2e5880b094a02e4200822911ba43dc15890ee91bb08a4339822120dd202e20084a5070e202a2c6c4850dcd02ee2a685cb01761a8c30340bb894a02ec1db914c817712948378401085e0e242c685cb003a004405d80fc8b1b1004252842f070e15342c686af058e236e3888128856343dc15848d58c0e158430448d18e22341a465c04d010a421a01ec4f70079232624686370e0a493c2c5857f0da21abc170853b1d5a135242dc4031f652076251848510b61552140c281136115f61e084e1029220742be48c7822244ec91643f986760704112817b0d6e0c741fc913b022249c21fcc31d0d6e0cec0e0922d1f820fe2462c3030f921f2c7a0875b1e6e042408c415586760bbc12f81548f0b4b5c6ee426f85fe09ba05dc33b01751196232878483db03cc0f648c188c23b7a123c049048d0b8e37982e2917f17dc7be469f891a1a7a2d4c0370b5122ee247924c85ef0ba417b420f8df6083a173c2e7222922de0798c8c916703cc5e448b181e63242456c307234918c619d92ee84df0c8413740bb8c6202ea452c4a521a922666718efa910b0bfc8d3485f86564b3a42bc33d256509d6079827484f303cc13c42f785ee3e1a3f2cbc31c0e044c088838906d6007a3e9c4a709721baa3cbc4a70eef0c5c19c84c28da7097c30b4683880210a2261c6f709864bd2309c4a5245d116637891b886831bcc83a42d386721bf41164297826e184a14ac6f5052d07de18e879683470294842412b8d0604e409d888502560c547dc856f01ea068c1a88382834704e409a831503f2023c7dc856f034607dc5e588c683ef0c547dc856f027204d40fc808f179604e409a831503f2023c052896109020b0c14a811b05a60b5416082b511020d043dd876d0fca07da1a0c90102ce03bc14942958eb21d6c7a087ff03ed068e0d188c711d20c2409c8135062a07e404781370022007440780a512c2120408d87590eb63d043ff81f7058e1c4c44080e7057a037c48081671c6d07de09c8135062a07e40528961133207dc093898683ef10f44ba832f092e12bc092812307de02a40749229128d068e09c813502d70c540fc808f1f7215bc5e5412b8d0605ac7dc831d034604d40fe808f1f720c744938be70ec6213409c8f3d014a1ddc09584830fa6248c330891709a2133426384d3087e244c2008f3b0a961824351904882d722143418139026a15bc0fb834105be0c7c0fc808f052a05ac3bc8857104222ea14ac139026a07e4047856f0b2616544108294868315bc07a813902760e0c1a0816a87071adc961416b901e0bf418c812b02d60c8c11d8383132505ae08788c7118205ac63543418ade04e409a85930b2a043c14a8341118e23045e58c6b011e212c0fc834f06321b4a1a0c59302720c0c19182370682116444088210692023c3e58f630eb61b4e205812a86830c8c2b78804852b04e40878011002e007400d8961117625545e58c6b046e023c4258871069e3d8c36941f78ade22143418899011e07dc5e5892683ef07dc45a856f01ea04dc09a8593123a08e406080c510d206e409c813b0d6e0bec18f88b5099a131c00b801d0252196c2a9829510be0cf437a88f101fa37f214ac65b124604e409d86b705f622d426884cd040e0a5449685db068247fc70782a72092244a14ac137002e007419e86f511e203f414a48998ade1a0c09c813503f20c7418c89270efe2332442c8850d0604dc09c813511320c54450c8611a6d226609a88a1124e222444c8763121a213405292b718d5228609c813b0d6e0c747dc856f01ea0bec19d833f11e224b40948bf10cb6248a44cc137026a0c44801888910a61d9c3b18865109a24b46738467123922262418139026a2f9c65b808f1ec22332442c683026a04dc18183250e3a46fc3e487cb1e821d6c801888508b23cdc0848f38910b04e409d81350d6e0c743bc8fb903f215bc04780f510420bec19f896490c303040fc4683817e222c0818861048608dc450868311091c7638e91be8d9704dc09c88888d0702fc4458467064a22b409b81390d062294365833b1113089c11285ab24cd1a0e32b8899093a04dc09d8303246214d444480e90ce61a0a454ccd1041645b2407c4d1098e04e409a81f9101e3ee2443c24f24f1217e48e892d093a41c48b74857847620844ac4827804e0532410c48122c51e7609b879d0fa23b240c78ef68fa3062c0cc8ed88a47) (ReplayFast.packedGroup 6 0x1c3c4368871093a1ad41ae835b122a4c24240918090e3127419986b501e21204433c35d06b6115c3b781228c8b13e44338645134621c44bb844513361c544948ff922ee23ac15c890290e3219c32289a310db127419984f589ea02a442bc125177e1db4324885923b60df4381d0e5238111b623693088c8b219c37d899b088a25dc200848510ce1c0c49484a3060646fc3e5875b0a6a114408c80d70c8a105a29ad1bf0f923d0419285351fc203a444e89028c8b100419284510d2223ac82488630c8a215a433c12710ce21c424e849b12f62224497832510d922261888717125e09ee192827a90e3219c438488386ba0d6c440c7c110ff1f24358487d860a21e619285349017259c4a9880b228121c6359835d06b6120c18887c10f4e1d643e488410ece476436180d70c320d5c43880f1237e49ec48a4871a46e048c192892e90cf1acc1ae835b0dfe120c188886710e221d63e0930e90e30c9424d886d862216e41a488050c321f2c3ad835f23b2035c93d896d0ae6254a433c6fb0e0624942228703122a10044339049076e0d9425c4869a10212e2433c703122a218e8e086e12091200624e880090af0edc25c481f8ae631aa407c5730f8d2006359835d06b6115c3df91370e6e21647d485e30db91f9605484f586fa13d22dbc4a30df612d20cfc13f033d07ae0f5827884bb0704170825d03f616dc7b8471d82e61c723e9c2a9055607a23cecf41109e22a2300c1c1026e18049204797996e45847a7478f86b60d743d3478585fe037c76281148f030194422477b89121b523bccde90f091dde246856c8eeb442c08d44c386720c5c24784c28d971bf4978468d8df64c2a333c57311d1198625091108cb718343498e0a8b7f3b8c78a85e70bda183c7898f11234613b400e45a18332052a004c00911910fe600483f88b2b002446344c38012130a2c0c0090eed15b600487968a7300243e9452380121f92043c009010d080e004820283e700240f944b9801212e210cc00904310a56004829481470024051415b8012056a26ac009250d134600491f4899b002444c44c78012446a16ec00905b9124e004885688cf0024968443180124afa1c1c0091a350a9e00488a48523002467141f7801245f20b5c0091a19057e00491448277002472941398012450a09bc0090b7d04d60048666825700242c0410f8012124a081c009227502fe004906c812300247ee401f80123f5a00ec00909a9006e004801e802f07b40af401180820a02004c0bf0252002409d81030312148c38584cd012204d409c80bf0d5a0b4479e84c70ab204ac00d4009825602fc09d8103031204dc0088017026a366c040816b07060b440fb870b00120c6400dc10f06be006a004c16b027607dc38586ff020602fc1c18135025604dc6cd8009003a04e400b810f125a248c06284b123fe014c4898f73054e0a9483741f78206062405f816b07060b4400e813903ee04ac00b8011026a04dc6cd808102760314029881f0e3648d405f838302060624168829109a2131c1af85a283ef040c0c480bf07060b4409584d1098e0c6418d810f0b42222c48e89270aea07da1c1c01d05721982148c139026a3d820b5c0bf025104ae00e80bf0ada05ac095833b08ce1b2c496401d817e040c0c482cf0276236c00e41f7820604dc09a87811d26063c763412b83ee04aa00ec103031202fc167829102560e0c00e42918206062405f82cf05220e0e05f88ff02510a460fb801d817e23c409d810303120b3c3568137002e007409a80fd01de392c72b818f1cc507de05f81030ada08fc48e416b8ada0e0a05fc13b0206062426680bf062a05ac7dc8091001104ee09d84cd03ee040c0c484c70f3a155432d8291025107de2188103031204ec0fb80bf0fee0b42218c4310206062400880170102152c3ce4431820604dc09a91cd020604dc218818b09a7065c6ca4431820604dc09a853886ef06446c342258182089209dc13b052302fc0e6890d020604ac3ba413b85220ddc2ca813b122e040c3ce812b047e24742a58449120d04ee2ca843106ee0a4408184cd098e134c09d86610d1a1ae4233833f123a08fc4608d4f11151a36148859506ee198415c892711e224b41968661099a005c00e84d3026a03f4077849d21f649dc3b380d70eb622245f3863d24f6222c0eb89130d1a39522cac2910adb15b408144318522040c218856d847a04aa218c2910707040c45a823102550dde14883770206062426684c702561e7411e82310aaa119c45a43778522040c095823d046224b445a810303120b3c19d86ca8037134426380110036169c05388ed111624146f04297821204346b942918206062409b8011002e04d43ce91cd07560202081c10306ae040c4008cf502d70d443bd4103825204d409c816b02060a4418e81f91f72196c0fb81370022005c06281b909f212c4364829724f6100485681f108610a5e14884f90dea04d40b5813902060c740fc87790cb6049c09d8fb90ade03d41c1831f011e20043c788210ad90a4609384c709a60a4433086471002043c49388cd052e004400e80e701be38ea148c16b02060a4409a81391e7a1654263801106ee0dba148c80f024e0a42407c16b02060c644074291821e0a42400c16b02060734095433186623d223c7c80112450dde09b81350a9e46c214bc9230c42)) (q (ReplayFast.packedGroup 6 0x30d444f831d086e024425c85990da910de1db858710510d66185835912320c4424186bf0d720c9421b89850b7e126c4b483490b7220148b187cb0c3218842b7875b11be476406b888312ae321438f83c1113e1b645f6913f11fa21ec86388c3046e059c761443786160d6448c832509061afc2df849b12d246348c5897f118608ec63b871f086e1f2c4ab856f0eb63f240478f8c8b7f120c1ad835d0d661f043e4830b06b21ac448c435989061acc185835d06b60d644c282d312d2126c3d3876706160b4c4b486fd203223221acc30b06b211144b443598616129c35c83590c32188446f85bf23b2035c15a88fd0d8621047a091e312fe220c34c8957117203bc195893f023e0df405490d307c91b0e18884830d8a1a6635c830b1106478c46689568b7f0c2c18884830d721d8c42691e30d8a25fc2b9888312ad0d667e6830b094e120c18886c310823d048f1897f17ce023c8ec80d7108e1cbc200868f0d720d6444189571916202c44f83f1227e48b449f88c306fa0cbc82490ef0c9219fc33d867501d2047c054869907ca0f9c41f90d3204e16fa423c8471c59233e1be83b123790dee1bd88c28e3f0c2c4bf8919131215cc21b823b0e3e230a466c57312fd232667588fc91030d741ad86b5110107a60f48cde8e070df436e86db0b56192438148a78dc208621cfc35b08f20fcc1cf8c4c9123112c4cd488f887e25ca446c977087a266a20fc35d06b64024199841e86c34b4c1b082909117100482445278a4e412449f486b8cfe42641ea8438902b2f0c4ab47e192ee0b4c49447c38e121bc449746a98172148a322d1e3132916062468580898712a4261452b92122504499925912910f1602f90668747059c14c430b87460c2c09389150c8a110c48443c38dea04121d1c12706160e8c49783c3024e0c2c1d1892f1cee24a4448890f1016049c18583a3125e1ae424f83c50d52243a1e2c12706160e8c497864512120fc41e1c88f123d0e8e1858645024e24241ae835b0d6a22444878815024e0c2c448890f0d6a1914484835d06b20d6c240849d0f4e1f0c3e087e10fc61d641e183c5191632dc2b7808f111a233c845886b00e60e8c226852b124a247c24288d0902b0fc448f8481093a1f043ac88411916223487f89290622317a354c4010a461aa47d943b38766007227dd1d909064222220c10923b10c2e185864508820c942228303069224e43e487cb093e100429a8c5309f6252229ac8430eb6476440a8e2c89f739dc4a6447f893e41ba1b5c36b003507560d281d485130a248d44441889a0c2a208c32503610c2e220864509f625144af8411133e1ae473b830b13362644192888b090644bc46488a688230c9c22084fb12be19144a2888b0a6a127c4cd847f132206943e492432352239c4538643082113ee22084fb090a16dc4b3848709f619144a68325088625ec3a888d10e0e265c00089a3090644bc45788c99786029491648bd8e0e1d42448c64511130004441cbc30a461aa605b880c89f713ec236c49f08d913ee220864509f614d435489770886252229ac49d0906220a27dc9330886254a20fc867083e30b223fc95f13361c2c60544418a6a11fc220830309f61bd44ca83251f8616e44b691bf0c321f2c93d875b01ae188a27dc4850882128c25a447f88821bfc3a884410c8a1bfc25185c71d3a300c25a87390a3a4622220c535090a11fc2208891132d110623f8535077a191445e894111121c1c4c8844112da1004464923511c6127c17f84fa91931b24723927a9113222445ec47f112b1214448c70b2201222629a847f0fee238c193887389021a4223fc4850a6a128444a86e7096a11fc4d1899f088a22244bd447f8c8a1ad4439847f129121ce448887291071ad44414895932e2654448c6b508ff127423f488b888611344b94881893a1f0223fc35d06b611fc4404535877a14d2407c7072371202e1ad880e9003090474f8c8a8f0f0c0c8858cb68a6b1e1c40085dd0c8a14d473b888b0e0e224440586b5129a267c1f8852706b233e48568d1691231c1c322849d129a11344cf488b864a120424287f71116202c24884b491171ad434888ee8a6b1214445853510161ad44d1453589460c0c7e18977080214d2445c645129212744d185b710e711344cd480b89020c0c1ae835b10e920063c389630606200424e8e7712cd2006192880106961f247a0884f064a048c0748e77101610644454801847622f4121824110e6225418e880112ce4abc91888f490030cfc14a478789060c9432288910ae61e1c40089668f0f23241928645112215cc18286b306ba0d6c11d878718ed2326192912f0c8a22442b988c88f0f1e1c3e487cb0c321f043ad849b023220d44a94891864a44bc1ae835b226e10dc24e823b112222e44b388c9917a44fc44a48b986b60fc43e348919172253489f889091831f2c98448718fc60f1a322c64510e223042448e77125e1c3c88048c18c8a39dc46048c781d243ba460c8710c8a128419288c117fe0c0c4bd834906fa1f2c3ad90ef01d2048c08f8451015232dc08c83e511de035c32190d291830c0c86e48998f920d22438c64511321c1c3878871124a21b4222891490e32264322870710e221b4452895f08e2254a45ac59d0a6d22960d2889d8f924c2244cc3730c89222e5ff895290e3191424491010c8a) (ReplayFast.packedGroup 6 0x1896312882d0a5518ae35d8fc08bf31aec42d413b8276232a1e4c13b079116fe09d872c8b2f04ec3f8452b82761fb2293c13b0e45133609d872a88b304ec3924457867a1bfc83c4447821a38e221bca2b190a2dea1aec6f906b910c615a8a48883f1fd47a8920a84bb04e412e4295863a0a521f1c57b11ed0e7e9668fe083bf0c9c11d81de87331d6c4218be723ee31aa1aece9d0b8e198c3348139099a150c2ff404d809a02ac3ad884302760c4424191d90236339c06580290e890d6e0e0833b10663cfc6ea82e702fa04e2185d0b9189908063ac87fd10822f9c86684ae83ef13a40f9413b83ee080409d86b306b622440fb897706161ae410084970c9a1f8407485971e6e3d043fe8883189a258a1adc43f040104ee18581f70402125c23e835d06b6115c3df876f10960e6409d86191c5a0e7c20c8ceb111a240c336863b0c5610c21cfc35b06ba080423e849708ae1cdc41c81f706b60d74100847d092e1efc425839902761864716878f0ffe0c2c49487e11336111c4a4835f12c6313432243998402125c23e835b06ba115c3b1830b03ee035c21b8f39087e112c3f0899a8277080423e849706b60d7422b876f03ee04ec1818309062224a447582b51fc2240a09dc35b06ba080423e84970f7e212c0fb83990ade31ac09d896306be426c4a48401087625da09dc35b06ba080423e84970f7e212c2b78c6b0f1e1ffc22b87630e6e0c2c0fb8c8b189a22ac4ca813b23c6240c98889288733080423e849706b60d7422b87630236023c869878f0ffe12bc3df884b061607dc7df839918d6258c1f78c4d1292265425485c70c060e941f14399840211f424b835b06ba115c3b1811b0f1e1ffc25783c10732243c1cf832b11ea0ad420588d6873f080423e849706b60d7422b876302320424433439986b60d74100847d092e21d2185c1f70402125c20f847d06ba0d6c4d186b3062210dc22b87bf0f1e035c3b1884b0ffe046c71686c5095e023c86686190ade428c4b341f783ee1004246830b073e129c22c84ef0a4e1b44317852b073217e42df452b8432080c2174527894e0b7c17286ed234614e222cc4a70802123435b86cd1f1618fc16f82e50a724684376439f861612341008497083e11644cf8447129a0d7c4b3839f22f23e2c497831d06f622ba1cfc41f040215bc337839f132d116620f87f711de0c240fb86bf0402495c34f8527237224bc06b831d064a4a3c12088ae86170c2c20f87c30a56249437b899e86170c2c86741f78a5608044478201087e18dc20f897b0de2116410682e105be13bc7ea81f68a57112c100441f840212541ae835b2336214c21f844b0892107c4b9894506661c0a20fc333040211f41ae835b0d6a1254224841f23361ffc25787bf1096214c36e852b0d32250492b85e118d6252234cc52b0db20d741ad82012336214c24a86dd08fa1ad43ff843f083e12bc3df884b0d321784635871f24ae25da38fc20106ba0d6c8cd849510a61c0a34cc35f12b514ae36c835d06b608048cd8853092a1b6c324847d0d6a112420f83430f7e212c2ee86990c3238b438f852a8db30d741ad82012336214c24a86db0c9211f435a8449083e1efc42586d90d321864716871f24ae252238fc41f0e260d741ad82012336214c24a86dd0b564b8236cc201092a0d741ad919b0ffe3134224843f10a625b438189408d33080423e84490d321d8c65b841f0e261abc161854b11a5107e1ae835b0402466c3e593090402125423e835d06b6466c35a876710a645b420f8cd1246e30b42d58915015203a432481e88b9b173429c466f840211f41ad856f0b2619ba263c317098d1b0e24680910d991a66100847d06ba0d6c35a849508ad19be4578099191621c43af4597a31a2652293c9a3132e0834004858b0afe13ee337866500390806185820102510d6620092da84030c2c100898d0d6a1274199835912d203c443384450906261492b898886b30c2c1ac8483090226244ab86b711050d661858201131a0ccc24e86b506b2219c3ac80ef196e23f415a88de886f0d741ad84fa86b30c2c1008881131908061858359131212a42c08919060608047e1896886f7120404c826f864a458a100c30b06b2262435c84a7086e1a6437986f712fe2464181837b1f9e1bbc84c832511860b7c17482eb11fa08ec5fd87cb0eb612347d18bc312ae14c43118821113e035c04790d30c321b24321820111be04f4137437b86160d644c4837b0c7e0dec0f9830b06b218bc4c4437b8b560c2c1ac89890d321bdc48c8303086e1b0c1bd81f3080e185c12f88fd0a4e43121bdc30b0d861a641ac89890dee2464379897f086e0dec181830b17f648cc3e5856f0b32165c3c6889f12ae02648a745278f9e1ccc185835913121a6437b89190de625fc3788985086e123436a856f0a4e08ec1bd452788020c2c29385f28d870c2c1ac89890d321bdc48c86f312fe1ae4172831d113e0904192829f10291a661858437094e1bac17582df07320d644c486b9080212343688f8b08ea18fc317820321c916fe35c86ed08d20b7c00f84750ac63e2a171c5bb05c510de185867f11fa0d644c484a70b022464190866b091a100433a867b086e229c81382e5063a468c44f8091097230d4366859712ad10de185867f11fa0d644c484a70b022464190848d080219ec35c888312ae))) (q (q (ReplayFast.packedGroup 6 0x43b41d488c905a6232c5b88bb90f8202a424b832f024a31943b348cb875200e41f983ef003e23d48268b6e91930ea401c83f3003e21c421ac32f11ba125c21a487188962ed21d4c03907de007c87683a905a61c4c464887116ee1f0c521487185a60fbc43888ed143121c638982d3057a1f0c632876710e12326876801f00720fbc1d484ad119223b450b48c98e260af43e18af501de07a4825875b0b56102c3b7862d157512b647a803887530fbc1d484ad1157478c404c44b177512b6826844b16e50ea647a844b075110d63418c6501d247221d4c4ad07de31943b391e30e562dd212ec44916ed00e601c825d115611e424b84af0ffe210c3fe8f410752007c4048fe114aa207c52c425d915611e424b84af0ffa3d041d4803904ba11e4464867f0e9e0df446888cb0869232623c8497095e1ff47a086d919a223bc91b48c786fa11aa455c8ab00710ea601c801f21da11e424b84af0ffa1ffc427884311560ea416987131fbe4b842b785ab22da31ac54c43a991560ea48f186d988962a5a1d4c479092e12bc3fe884f1e8248dc61680e90c920ea421a425d892e112c12e43a98ffa213c7a0923701d245b42d583570c0e0ea436c48ab88f2125c25787fd1e821cae19788f7024500e6876803911560b4c395844914e91cae23c872a915743b401c82d308f2125c19784af0ffa3d0409180e90e561294837867310e3125c2248870907f163c6a343879f5e400a01cd0ed1fc611e444788c90802129c19c8e7f0e9e00e41c388c707be234a1c3c44b08921d94579401fa1da007c38683170d6e12347c586d10ade15fc2c5862f098e03d47d18291070e20fc303401fa1da495c00f88ab08f2232446ec3ef07e6112c5b648c9a1c21cae24a872a84330fbc1f98b70803f007c090d25721d9007e876831702421c3424684011f1641242bf8219003e231629e860688d7213c7a084a5232e48dc2358c2c90af125425787fd1e8212948cb8fd1246e11ae23588dc824322ac09087c101520ccc24a8856824343b44558121118a349c3e0848d0802230c06190490e8a131a090c8ab024223161f9844b176d04861be84790d0603a441480a90241043e0878f4a8ad715ac17d48ab8eee43b2320c6f70ada20b41be85cd0dee0b4c8db80c30c8222ac166464189de190236ac449188d13c601f86d4802f13c400b47e588fa2312101d07d040505fe464817e8eeb17bc3f245cd8b9a456a381c3090ee918e623587028b4313742d042638c72098a482c1c117e516e618185b892072d641fa8b8c91ff16ac0548e0f18a523f65aa83f517111f0682f87c10a2e092244ec359113923de074868291eb31940f4c8530ece30b48b6923719a219242d580e9015207a221cc333087121a61be84a50d0601847cd8869085d23c606f927688730df42528f41109e049409180a901d2417c7ec85ab227a10e2477c0e9015220ca476c401094a0df482492d306ca13ec1488f308af338b4306857197ce31ac04b80930ae215e42cb48eb9916282a474c291054d20ce1be8e071065239e065813a91c7238c80148e58dc2477425c48e3829e0b3a46fca41190a2e4246dc0a11f5e07f246bca0b190a2cca469ce1f1daa081c77746cf996e2a82320c31b0c821b3a26cc30109b123461be8828919f19240044203a072080a219c6a3086505ee0e0817a885712940c3c42b030e4472466c31107d9232e05480e90241232662b9113055210d20c7c18f0009061e215818691871af491147c186fa381c3e048b99f5e30c40fd47c186fa129482f882d1fb21f02457c19d03223b62455c5490759227e09c82e69123181c30283e709ca0df41c38558911f11242258a70911b151c00e48818ac2143c2fb85da831f47ac0c7487b89da0a1243ac2e71a6514e619c8538831f3b0c0c78ee48b9b0ce42e6425d9fc2295a0bdc17b04ba470c17d48719fc22bda12fc0611f39097612f817d04b921ae13c81f890cf1ae4662485b89ca4982423c3ad09d23fda41fc51121c90a6e203829a8dab3f9420a86d480b7016c02f90ee8d9b129484c867f0d9a07ca369c4070da520ce252882d07ce0f947ec84390e061a043e0482f83fe1efc2cf482d86fa20fa414c4a507ce0f9487283b710511b4e33c86d29053145c80e4815886a101c8134039894e20bc2158038901749bc0ff47f19d923bdc0c78e9a881311bc20447ed898237fa2efc7ed0bbd159619b81c1062a3e143df85650b3d1fb63f28f170bce3c7a3f2c5e30bda3c623f0cedb03f91f0e252854b06fa181c30492d30b8604e23e0d1a30bb51efe0ff84f103f11e3e31585888813101c204902500391dd612792748edf181c302853b02711d1628e851107591cbe1be8eb88e5b112c5c8472b86b23e9a1b0c4a506fa0d844674725806a3f92391c111241907de1be91c103ee0eb238fc0611f351c0e253886a81f303ec07c801a8de31f945df459b84ae0aca2c4c59b0b12007236ec40708651b66739810b1b711b3620390488d3f07040fc44d389a63a2a314c40b15991806151862b026e089a2c9c5c30c0d098e382831d0b2641dc13186290c011a661db80908cdf0c0c3ba466d81de2be2331c5990b0e00722a6cc4f0b920cfc2a686f919de1ba433181388cd31e0439c464d8e02460a2cbc4cd0b2d19162b98575143518fe3438eac84ab09543de463b89be) (ReplayFast.packedGroup 6 0x2ce442788cf18590866131843f05ae2cec59c82011e82175c87d8ae2824300bc2558129087e007c090870d095a370a0cfcc8b23a90486300844b04d100be017801f0242067a004d24f0012162c2bf8134833f125c0cf8219087e125c58583c9174d086621f82bd1675067e21f819f04322ce457191d30401086623c8449043212bc389842110a61d9c8b68fe10b564b84576442188f21d6c6328cb705862b3a10cc7ff0eb61ff47a08fe1246e1104584419f89560af4094402f805e007c0cf844b092e10fc5838b371fc21d9c3ad91fb0c51067e2258219087e2a0459b82b505762b3431489cf0eb21d7c7a0884f0f3a1e2491b8cd122da042c10992a9033e4752017c01f005e125c225843f160e2e8c1e4cfe11e820802134c437174500be00f8497005e112c10cc43f174902ee15a8ad0805f112c05d8333087e1ad45408b3712de2e8c10c82010622214c3b382b5185a45b491b8125159a18a428185b301d603b40558211021604243af87630f7a3ff442682690792433401785be817711e4199843f095e2fd421087fd0ffe140c7a0875b108648dc65b80eb01da086432580bb056a24442bc8b3884331d6c31482b5166d02ee56788d90ae100e61928d44803f43b405d801f043200e426b82d308fa125c36c84af1206100432090490ba20d9427d46d9892e1ff47a08fe1057a2c0226bc01f043200e405c84d7057a1b641fa879f0b560b1c8b8479fa09603a4077922915d51b6615e833308fa215c21085ab04520b1c87b44d78072125405d821909ae1d6420582c31585135e7a08fe1057a2bf201cc2190072007c05d844b01722e4408285d909ae125c32088fd17222e247c8929b144100e610c803882f71c4c15e817a895b123436c40bb81760d5c256801e8eef15dc5a2429f84820a7a36cc6d922f215fc263472d86764052395c70d23f6131c0bbc17d02ee0b320bdc5cb260a05ea36cc5c5118905ee05c917081e703cc0bd4219843243b236ac3030fca46fa339c5d90c81193605c91948c8302e482f43a9996e322c4f742198752086400f864105a6193424b925708f22ee462687ff05861d6c65b8ade8c9b495c24b83370c9a3d049558fe103820af4339464d892e11e43ac87fd196e31341618ada8c8302ec1d445658172172c8b844ad8172172c2568229035a181a0f1c23f03c512b605c85cb11210fb62d592e287530fb410c801f0aca12b432686410896125c3bb83a88ce727ec1858b168c9b125c32091b7089629041858bb68c83125c2258a3f06162ed2256c01f0c9a19cc22584790daa32dc25680ef0eca0fcc46e8641176d12b658d8a9f0dee12b236ac4970eb21d6c7a087ff1fc2313458a4673803e44fc404464d8c9a02e41fc464d88ba20222b2c497066e11e42b287fd0ffe3d04955875b1fc2070465b8c8b0c9a0ad422589f88c9b112c4f64565892e11e4257904d11b90fb600f864d07da438405c85cb20bd0fb600f82190c02125c23c85651e820fb47f081e90eb632dc64589e723f627ea2b2c75919161124225904d14290fb600f82bb066e3d0442792ab19a22194054821d06ae224210cc6730aca007c1888c8505a60cdc24b83ed043228f4100828d057a27da100c31108f2080210cc311092e0fb41698479062a3ddc93287670ffe3f84257840116321e7c10c469f81de0cac47846738aca02ee05d801e8acb007c3398565089644fc24b869e8acb19cc00f844b0aca237c24a869f990a0c441f68a388acb1afc05c8565011e2f2c2b99265176d1936253864c8ce7112c00f86010172172c82f8c8508922852300c3370382463a2b6c1c10d3e48b43df80f30c0106861948167034112b625383390dd619ec33a856d08c239fc4728663038a21d21d4cb1b0752290221ac2910c090fbe645809923f1079e187857b0d66322c04c87590ebe473c3de879103cd0ea691e8fe0803f007c87683a9086a29ec16983ee886b007c1d4904d089229a21d4c497086a43b4252801f07520b4c2248b5906fa100421786490ce62c041cf82c3158d0ea6876801f075210d4256832f092e1294396844b0daa1ae419c837d08021604341842f171e03a4324867f0cea19ec0918aff0ece0e7c4218ac5188a288436c80b704be16541b28d4e8db312941be84010a9710bc33a905f06ca07ca256cb8d05a612b221ac47d0752007c87686d90a961cac96e83f508691cae2a5925717151b661d4801f0db24c1c2d8885320961d6c22046d9889241345a9454b895a4b74225904d11f912b62258b8887df112c53c43a9a1da478c00f83a90e5a11244768b58875343b41f783a9003e112421ad257209a2d5a1f7c01f00710ea6876801f007207a43ad884308921c4c1618c6b081615bc7ef8ab08073413436a401f875200e41f983ef003e43b4256843514de2a441be87f9108211ac36c4435803e0ea4256803907e643b42a5843517720b4c438443587e60fbc3fc88411e8210d4169872b16e112b687683a9039a00e41f7801f0a96478c3e18713095a32145bb47c3990a22aa395c4970e55152e1d48c1703d112b62a58fdf11aa1e921d4c03907e60fbc87683a9095a29bc82686d995260b4c2258a8e895b0ea401c83ef21da12b48f189e514ea1b6438987c2895b43b41d4803907de007c4648713095a278c3e18a72919323d42258a94875300e41f983ef003e)) (q (ReplayFast.packedGroup 6 0x322c5c34155820e04a40aa870d062e0af424691790da213b42bf862f0e5604dc9714155820e04a415e925902aa27ac4ef8a33143a120465b90970eb2289c8db8a37093a10e419841558e1a0aec92c8155136a292c56081bd04620c3413383ee82ab1c3418b9259060e055409f848d22f21b442b7861901be09cc3d787b10f220d3c64581e114ed055638682bb24b20af44ea879f0eb211147a089cb236e276466880a9112216f42e184c6820f07443408bad219e2cf40838b0d24ae2fc45d44107820e074486782b51679041e0e890cf167a041c3ce8ba8820f041c0e88b0d15a61a0442f8bac820f433c0e88b3d066a1a3494689d315a628c41838681175a0c5c35b80df066612742228b95091a1aa45438357020e1b448bc861909da18bc8b287a91e82048c09280e9015218c40aa864105ed1aa611881bd09ae220c5c0468d83a22b4c3408bad0d1a217c586468da19e074415d8b3c8d0307448678b3d0dee1fdc0e890cf207a2cf232fc9b5049e26da2e8c4c921bd03de19980f70cbe40a490d4529951a2c4c0b389d883a3433c39481d11406495c29490cf14060ad490e4529946e433c50189eb0a520af416389f501c226b2294c529146e1adc51991ff144e17443548a1c8c831a045de45d1946647fc51389eb090232dc3ac884f22da16ac32083308a53433c501879d146e277c2d88a3323fe48748b7904b144e2164074876d19a202a44198331889a2842138c35712f90746094920f0f8604a439482710f3a0cc429492ad25960c1c2e88b0f21f6036c06f87670eb61d940e845d18d6e47fc5f886a9160514a61988337255a0c1c294885f051a20f45c1452995f62c3c64591ff0eb22c0c7a0846b06fa113434643318d6e2c4c56c83310a52495c5d845298caa1aa45cd439f9fc20e7c3b386930e590cc63ce8b8715b22c4c07792cb1762322c240875d0f2e1eb4349870284e31f0c09486b704e214a43ce849d0ba208d40de85b10662412c05485231eb114a613887c30a5204a22e8ca531496217c544452980161c242e88bf10a522bea138c72904e204a23e1c129056a1e223cfcc8b138d1e76384800a8f1304a41ab800a84e31adc5468161170e002c1d8848f0e122ec42228b9b094a1c8c138836b816602dc1b5476583ae0452394c72923c204a22e8c5d117051cb63d587028e5340f409446c186420c0436041d1961e074456a46f9888611145b341d181be093c0e846c181be4b5412781d10f950f4e1d883d288a7127494843d38e4609c62528e0d208e080c1c486c083a31eac3ad8119022a09b4138845303ba07444564195894e123c35b83b121a2411c39181950712028c1e9906903e612e42038c5d10cd0bc645d84a9091e43440ca85d3114e07cc04882f10bf11bb625486d9817248aa360c0a3224d1a6617d821d05651a3657790fb16d519be87182b28cdb04fc4db4629816e006a30ac4810cdd032e18183270d6a4c243e58c7f093a0c0c24083272612458c43c83d10f92025c0658f4102760492300d09d074517d601f815a8be7070c8a3452993ea058452944938a52124a2e8c161151104ce202801a826304c409987bc8b7316c48f6458b8202395a2c0c1011ccd15c624284168a9b1854358435b86320d6a1b8c31106e1057e19e8c1b0dda057c33b867d0b762234304452b8f3a1d6226bc09923ce322a257d2b1254d12b60b586ee850b095c14244ab89023f22249c5f3078217d223cc6b70d323f12220c48107a110de168872d059d10c63f082ef10f50fce31085b887931bec8c8435d8cd61a32185c0e908fd00be21f83c9005e0b0c185402f803e00bc1ae430b8616007c01784ab22aa0d7621f844b16f50c2e1ae802f003e10fc5be8af906162afa1aed0ed003e00bc1ae843f07e5108638085c910750fce2258fa116f50f26017801f0daa2caa1d4c4950eb21d6c3b1884f0ffe21348b6925d095d0d7636a843f003e125c0178b7f1656007c017844b16f60d7492b8b7c86bb0d741618abe86bb0ccc06f9277057a19b2185c4970d3d07860de823103c100be36a802e85af1be42e4854d1f8e3a9a134c633092508661ab8e7284031bcc3fb402fa1da10fc16b8269005e4784017801f23c60804254927f0432125c185844b14550b5e255812904d2007c01791e3087e0f2423c8219092e31343ff875b1086207c1d4426985ae09a4876843f005e007c8f191e1040109a616b801f06ba10fc23c8ae304d21d647a0816e86bb0b5c00f802f087e0d741e4c4a90b010d768f18201892e080216bd0ed056a00bc00f843f05ae125c62683c9057a0d7459a43c98d82478c70442d788f21ffc3ad8269057a112c3144269996e2a92017c6d5005d098e394852a833f0bfc11e813f24720b6c13640bb84d22a0a017c02f0956067c094801f087e125c23c8ba1189a1ff43ff8f410eb63f8465b80bb1615067e017801f095604a421f849508f2067c225826307e6313496e830b0ffa3d0416b8bf71fc227ca16bc2690401098e1318200833f12541e482d7189a1ff43ff85d70eb60af40cf43c9892a11e416b83f3189a4b743ff875b196e10c216bc2bd1c11080623c82d701de3f843b28f4107e608045cf42d7961223345824269a4ae2a02131d2571c1108665cf8c851451048605b8079018d00be00f802f024205ec10c843f167628046458c850eb2) (q (ReplayFast.packedGroup 6 0x45a17ac01307720ac2146c67b0ba909ce00f8b41051a09cc242875108020df482486490de22d34178c8630ce619fc1db872d10510a3659c828d003e2d0424285b7088a2d22146c01f169a0a3442c8b4109420ccc1398b4523fe2d248b685ab0b62299405c90d116621204394926905722ab2146c76d25e509ce00f8b4109f2007c5a087110dfe2d245a691ff093a0ccc27a8b3884c313946c1425d89121c1c25a41e98d761af400e41d185be3a020b7c261003504de8d592368233128423a402f803e00ba05dc5750ae627fa017c66d13e9007e34680bb005e007c2ce8137003e10fc87680bb02f611ea00fc1d102de00bc09b80bb087e007c932811905f22b2a08cc31108fa00bc09b80bb040a04641d480dd01b22f9c2fc8841188a11241af89e8803f007c21f816f026e0d8456741d1803e0ed409b843f15a105be01781370daa10fc17c8aa4826f04dc01780bb0b3a00bc1af8273017504de09b802f087e11241af82f908160c2423e83b516c60ea45ae4137826e00bc21f844902de0be45b0416f86be00ba09bd0ed24ae43b401780bb062e0cdc184843f0816112c3ac82f9005e22ec05d83b5174a125409b828d160d04de19986b706763d0442792ab0db6219417782f5039219240be8e270123024472440f383820cec315813703820cec315855d02fa03cc09c81fa817705bc12e80bb066617fc01782f903a102ee12e816f0bfe1b5421f840b08961d6c0f480ba84bb05bc1da802f087e0be4542416f8d1a05bc21f832f005e0be431481d1887e1b5424b80df089649dc077844906be2bb45af82bd163d05be346825d05e21b5421f802f03a205bc1fa8ace82df1b5421f840b08961d643ad8f4103d205bc59c8ba3057a2c220e8c02f24b2497c0e8835f08750fd6826888885e310fc23e868d05e2122c65b8acf15b6413496e83f51575122e3ac875b109e07a48b78b9e85e31b54346802f032a0bc45528361a4ae11ea178c6d508161d64427916f1c12495c59a425d805e0ed4245843f05e22e9c2258bbb06c20972178c43f065e1a3401781d105e1122e01783b5087e122c1af825c89170cbc346802f032a0bc623e83b515a21a442258b3b24ae2e920cac5c3032a04441b542e58952122c178836b05ca4342178c48b06d60bc21dac3b521d9130e0e083151f0a48b43c743b5876a130c01743b58d1a0ed4017861305a610fc314c44906be2aca309c02f087e1a0423dc44b15990ed623d82d30dfa102c3ac8f41087e00bc80c816f08920ed223dc47b005e478c2058763109a31ac2b7925b0c261fd4340853723a9184e224861288f710fc20587591e8211ec37e82d3203205bc584447b805e0d7c23d461386be2db2247ce270c0a139430340c9818603220e8c48f0d6e4a141d8864103a1167605c861284e7172c13980b9226913c60958604899702942ce831d1ee1123624684f1082d0ca62f9862880db02d40364215865208520d1c1a318c1043e265810e8917122c39546c381421b0a320c0b70c81114e24b84528ecb17fc52545f3813a17ca396c40110d11be63bc80048d5312a41d8848b0e560dac354457b8af61dda101ce0f04063f6216ec46308de0b722fccf410d6a0ccc09886f885cb0b942fc836903e5079e0de81e6817702ec52f472b822210141f54729969a45dc57346459452191451646f9a46e04ec668451ba1ca146c8de46f391d62cca374cf770ecd11ee225844916e50ed61af8aec823311ec1888118838f3d0c8d441a9832606a20bac0b51019027e0e380b1076a027c04640a38146014a03bc7f11d761f443f8406d80ee05d403641cb9b7622bc9738ef6806700cc0e546d184b600722a4c5410a920072361c1c1063243621f5c6b909520faa346d0ed003e00bc161868c8d53164c1f4468d86be370a08cc3a90231007e17c801e8d031ae444145c78b8e181a166c7cb059a3ef210ac1bd046208522dcc79b03410f4e2ba830f0b710be62e182f91105065625286b7091e06541e94641894a45ea2ffc5ff0c8210fc52446418d0217fc32082d3149e11248268a468d0317fc2258a4c8c8317fc36a8a448bff17fc16190ec8bff00bc1af888e86370c6c83a443d89161d6c42191d917ce38b463580d7011e18642b7912a88773c3c21e843b1649170e5e1835f0001068e75481a289af093c194923b1bad0ece09583b285b70c1c24084d705b6447a2c4c5370bf216222c9c3b1206a3efa29fc3251f7a1f243e58f41024a013409144c7864a107a1d9cfbf06d20eca249c2e1218110e66d783951b490fbe01f836e868301a407f407d80fa01e400d43358df2206c5cb4297852e388c0858d668663028469a4107820e155c3fb42e38a2e0072083c10702524aa43c441558472124a083c155020e47ec09442cd90a61d9c45442738b964b8a056c5910de60b8c1a086c305be170437485110bfd02ae05680ab0b2d099e18683ee83a3129439180a282ab04a492b8107025207440aa89f513d628cc133885f146d0746094925703a10786853923683a30784083812924b20c5c3868155091a1b4430c826703a22b0491f8ad883a3074438191d30f5107460e88f830e05099e386848d22f215fc18b86d101221704166853f0c0d0786083812902aa2a7492c8afb062e1c3406f8c8b0eba1eb424691790da215fc30c809122ca26dc29f859283a3) (ReplayFast.packedGroup 6 0x58c15d877682c7041c15a87fd01f606240ba82ab01e61f840ae816306d223240f188ae81e703ec19b8315038234dc2ae80c10162145c7c287bf098603cc6c1417581f60aac08381750fc20c540e088a082eb0ad408387fd02c609c44644163856a041c3fe813f01be0c2407d82bd1176058c11484210b56145c2c791e9022a322c222808f115e21a433c83b282c7041c15e88bb06a60d5c07d82a1066e030c0ba816305f6087c302860709ca144417b8679088a21a20b1c8b71162064445940fb824e0ad407d8357001503ee09382bd020e0e0c45d82bb056a1ff419b835706a60b6406f83090b1e111443480fb02fa1f840d182a902ee0a74111822b0b5608748f481151916023c457805302c618ac095416380a6058c34c422b8456072430281070c0e13942ac822586be169a111c33702ea088c10d90a50c0a181c31584e50039068e083877705b2163c11280a9018633443b3875b191622bc0d18376844b19bc273822882fb0d4c19b81c102fa08942b640fb81f6249a2e2cef10bc23bca278c489020d05f60be833b03820c542ca862b113e0a8a1c1c3830d7e0aec15e82b5040a24a41ab892f0ade13c43f89265122e0d7c30286090b8a23942ac44f1857a0e0c494835701be496c92a8ffd09ea1d6430c92651e82213c72487af22da219464285ab02fa13c4456492f89060c443628bcb104a210406f80dd01b217e43f8492d85760af485944d38396104c1bbc4d3239a062c1bb4929856a0af435f86318e32002a1c1c3570d7e0aec15e82b525e20b641c187290c621ffc31492d90f5d18c6318925b066918c635f925b107608fc2ba9169117e3bf21c1c1c1062a0cec48e85950c561ae49788631070603043df4927857a0ad48af80b50cdd24962c78923a4b613d248fd04b0929046624383b10231247619d91169233496c3d747298eee1e3c3ce92d90e51245e3fe883b190a20d2337c33b0cdd245601f836e9227141c84a403f807e49ea487c4851f4524264848b24921b35e40848d6c9213454c5944907889211f43298890865b11f4205832d0f7a0c5480544d389a63b22218c319086207f2417c3190662055c218c43103f10496188882f0249032e30e80ca92071bec8874285859e190c142404d8b6245bc825921f009a214a092c49d0d6a049247ec3b50ab5234658f849b01e249da21cc439073a0e6c1c78da6887310e41d083971e09166e14282d082d70cf40b5859b05a10a1618c8284895b0cf4256482f893a3dea1ddcc5700c60eb204ec4f30ef50246048801c811b070c04e808d077620ba33dc67b11a2049c59648d1860623445c6889d1f862de2468c67b11fa121425184b505da234247ec65716f123de08388c88ca3194438ac3271a010bce24482f28c7b18f493d47098e2a215c46487090c511c5638a8b430e0e2d1238ac7150e1e2ed247acefd25d63bda477c239046a1e3a092c573024908be32485ab045d23b608387e091d728649798a0e83cb1ebc09f87fe823b0c3408e81e491cf1fd45e588251082025406c85f884db093c06f826c91cb13a4277860891bf15cc41248dd87ba031a092c311103e20945e5884100523d04098812311ce04923bac7750bbe17a42f88f24901318a411c868c876b15547fb91d685c30b8485f418d872e009c0c6802109c633244d7873d0e763eb4403814b18ea135c7a6433590120cd41da4809866a2aa418188091f862b2a404c75110110cd60938808803f007c19a465f803e197a294c01f0a51041e00f81069147007c45148d9803e3d62005c01f0015235600f92ca91a7007c79548d1803e3e3a467c01f1605226e00f889a919b007c4ef48cb803e2a2a1fbc01f07ed232600f8baa918b007c4c048bb803e2eba457c01f170922b600f8b8287f7007c1fd444f803e113a455c01f14a522a600f8a9c914f007c57d4891803e2bba447c01f161d223600f8b109113007c5894883803e289a43dc01f16b521de00f8b9690e3007c5ca4869803e2e62433c01f1735218e00f8b2090af007c59e483d803e2cfa41dc01f13d520d600f8ac09067007c564481b803e2a9a404c01f15a51ffe00f8ad48ffb007c56b47f1803e2b623f2c01f13e91f8600f8a348fa3007c50e47c3803e280a3d8c01f14611ebe00f8a328f53007c43b479f803e272a3cec01f13691e6e00f89b28f1f007c4d64789803e26da3bbc01f13ad1cb600f89d88e57007c4e34729803e274a378c01f13791b5600f89d48d7b007c53b46bb803e29f2346c01f151119ee00f8b808cdb007c5864629803e2ea2309c01f16d117fe00f8bac8bab007c5c3458f803e2eca27ac01f1761125e00f8a8c892b007c51b448b803e2d9223ec01f16d511ee00f893a8897007c5a84449803e2d9a21fc01f156910ee00f8a6c8817007c50843f58666127429a88530ece30b4091830b8c920c2a1dac01f15522b4c1818fc3237e2b2c3e487cb093e1004629853515ba1bd456d43a9893a13d21b0c64309190c5e385875084e7127419280ef24623f8416a922081e715bc2c780f501e5045e1398b2708862ce400f8b41090a09cc593844d1692100424f85b7169a314c3ac811705f2007c5a0848504e62cc47d78481191632dc5048aad0c7a3abc0fe4117803e10045a0849f090a09cc593844d169216dc5a68c530eb2023c01d82f916620dbc24084f3106a))))) (q (q (q (ReplayFast.packedGroup 6 0x19344e0422f83aa1122106cb5d0a6a2dba0cfc343026b452c3838009225204d419a89e91542200463e8ab0826b22f424487072296083431b8e7705260b540cf8b1f23720ccc9348887090201ac58e92890b0a0a3c09a809109261454357419f9cee22f41498009033e2d7401c8887137e0afc035419f8e0e39dc45e8293064e46e417e912906921f247a088eb0e0e39dc45e829323720bf419383490f961eac3c6820d0ade09040cf86c1045e01aa16ac0d70dc900e601c82d505f60a3418283019f862d7a01cc0390602041c383914b060620e47e187cb15661e343d5820d2252037c2b7819f141d00e624e830500723f0c035839305722aca180c65716c10bee16a828d16e50b5608382d5060620e47e187c916ba032c0d28b4e85ab0d0c0c483330e1643fc15483030f163f0c5a7831b05a108be199849d0602482c0ef87c91e82213c668923725e630b48b680a901d226ec1178a6a8553283c8ff8a14853312141398c1285272d8c149865716510a4e093847c851b11c45b0893504f70c1419383490f92213c8b6849d1e8233f443c87cb10861d6c8ec8c6b1c5a2f9c26f861b00520ff407680eb010a193c2af859684e7116c9414225a20219a466640098d7e177400481a30e0a0dca10ec9e90a322ac210dc4890d6e1004321923517863aba0d8c70b1a0d06be24c865082330c9418281af02320d2a0d7c4c70f961d6c4218be721d231ac04781af141904662638243134e08ec4ee83051f6a01ac08c871d08ba286208cc119030f1f2c3584119864a0c1442190e91f8603460d88b4e80d70344570806b15ea0c14448811904f62bb208cc0d115c201ac7f48af480d701ac73b889080d70344570889106062bdc24e806a81a3049c448406b9f861c5443c830b15d900660c390a919324a8c14682a900ce3e7c0c390a91932034421c9091084a046482a8f9b01fa34ac00c806b04360dbc27990d301721a8486b80a7043a04a41a988b884370f3c350406b80d634641ce8bdc8233061c64c80d1087242a421282a900ce41547cd8d2b02ca000408c4165a58a0dba09bc3d5121d03460748165055242a40688067051a42dc09b821b085a424482a8f9b1a56089457b8273058a0b1c55e8885165109ce14c84851186096c93d84f30039089610d8225052609cc14cc2cb06ae1d42139c2c1246e1da43db829904e62422149c333093a48dc7a087c905260b049848ae085270b2c54d88f1090a2bd438784b4844b0ccc45e82c5058e08945708af5093a21f2112d2fb05aa093c1128aa0843711f4448829311aa48dc4838769058a1edc8b5843e826f0aa4033828d216e0344854816501d2086c32482fb026e2bda17dc2990f761edc3b687cd065648dc09184510f2e2af4160883916510a4e23e8891093a37bc7f0428da152148428f851a843703a407e80d3085e124424f847d112223547f087690f6e0a641498907049e10fc161827310c5061e15480670356484434490a9224223e2068d0a90552019c2538187051a3de40684187894e019c0c380d301f9034606882a900ce42a419f82210d7241547cd80fd0032044406982fb04361e4c13e927b02510bee35c833f1eaa044400c81290d72031c08c80a68443129c15483390582352c146822081a342a419084a705520ce46a586b900ce0d5c1a9917f0dd608742e780d109720bec82a8362864342a415482cb094e019c07e80d3030e0f2409442f78d4e047a16dc91910750b66306855f0cba18ea150c5dd057a068a14ec6fd001509c624183d3009908ae32187b2844f12744804225893a21e2111c10910f1087e46587e1115e1ddc118813f05b500be01788a883934ad438141a3823e068c0948107111a07243fe91e30b1e217c45d82c701c21dda0e4c107111a072410f81070656127487d876d10b2088c32982c31175088e36f85ab0c0d072608382c305821ddc1a881c9043f478c2c741c9820e22ec44680ef0656127487d86530ed21db43db8859089a0e8c14c86df0c26232c0b285ab0a8a15741138605039208920f1c7f117e21ffa0e9c3032461068e094811f0e021c34389817b8b1e22345f888ba823f078c0bd866d01de0cac0d18343023e074c2ff849d17e223c438441d383c6068c0e9811e83c7068c08f82650015074e06f817b0cda093c37e86f70c52115446441a390ae23dc0bd866d06420e4408fc335023e04a20d0c339094e459c37585ab0c9218040d0411f83460b0c08f41a382f603bc336411f834621c4314811f062223da08fc17b0cda2fc42ff84a7065623dc200844d09160d7c33d8c850f62074c3b3811f01520df42a541d391ee120c20083390eb6210c1b8900317ce1b140e9846103d60ce4189922d204a05641ab853883a715bc047817b0cda0cac47b86b3049a34443d181d30f61068e222862882fb0ee407c863882f704a415e8629020e0ad419a925b119105de09380f282c730b45db40fb9dea179477f40f382ee05ec079816301f6192415a81a30ffe1fc461688531086078c932817c83c70ad41af844d087d068e0798163124603ec3248c2d10a61d6c92a816282fb20ec3fc883482ef0af407982b5020e18c2079c33706ae03ec33e86770d720a8407985c906a611a424740f3820e0d5c07d82ab01e619f415d82b50556041c39484d31c9a24b403b41758f5e15d43144163820e) (ReplayFast.packedGroup 6 0x156c0e5415f8582228c2ad8e7481e7041c3098483023e11ec079843b065e09c423e81870e9e21ec934815e830f047c23d81070c2603cc21d827108fa1bf40e9925b02bf0ad421f4119a4b2112a068d1e308f900e60048b1d0ae62c9a004c0090606433c01c80d10dea04647e18751169d046601c82e501a1002618190cf0072034437a80090232057c40089dd064a08ec1a587cb0eb6188c06f87f713d1057e068831d077a433c01c829505d222e2068c00902be0344874884d0e6e1ac2068c15f090603440048119219e29a4192893104763ef4897853f0f96126c29a8b4e82bf002408c8a7301a22d5c11d83250bba0c0c0b084810c2a0d2c50b808f0f961d6c31180d70f0e2aec7d7843081a30024867830301a20c8c11d834b0f9606fc3e48f4105f22ffc5b040d18232433c2088a728073002408c8039052629d4192823b01a22ddc33382f916b103468678039023229d4192829301a22d642988a1910e6208455e808f245a086a068c0090072046414985dd032902b607a85c2801300e4867820103a6433c068815f0dea0c94004875106060d143e48f41015a2ffc5ae40ada19e1bd43fb811921fe02b4850806b057e1b0410e8a4682bf433c2448039052606c45b840d1801208340af8f5f00120464192818701a229bc50983e30cf6350c3408b5c81a3433c37f87510232433c7f48a6b141e14c40684187a19e00245b786ff0519057e0048187034a433c181820d0dfe057c146c7511a862d82106c3030072083486741a5a19e0c0c01c81a5041b0a4c5bb83250a6a312a0d2d0cf0686115c1674187a19e0c0c004811914de2dbc191834b0f963fa410640098232002414681d3034a29bc5b78323046608dc1828a13030e26fa0d2c1a502320b54539848305522774192845e8553433c08c8a730906074c37f815f064a0fcc4029163148e15bc04786050c1220fc2e0881c82bf046486782a902be294216ad0cf034a1bfc1918233046e0aa450b89c30b8e433c37f82ed05aa3a72176c5830b76181216ac54703a612e42228b6082bf1bfc251815e8553433c37f88050ade3f9a0d2c1d3023200e453a8b77064608cc11b8305143227141f981a515790a3601c90cf04030804388828d219e08043888760840300e486786a716e1002608c90cf0402002453782332252284a100c1190072433c0e982a921fe080403590a1143208cc53a4201a19e1c2c08c8039057e08cc53a82010ea2291c32a8a6a857f433c38590ff00722864100875113d2195450742a98072433c73b8b70830f061c0d2c2b7029e1d2c0354119834a0aa408c82bf098e041486781a509461bd436c8b56857f433c15481a51062128c36c867a85530dec08c41df8eb60d320d2c325023200e40ef8b59034a0a7c5b841a5807206945bb90cf0e160a363a8829283bf00e417c8292834b00e4149819f85da433a0c3cb6f07e62ada08cc0390686046450c81c1064a00040c38b77063a132c5ac819f034a2af4410808f245a3d8c21b41a5864a00e40c38b77099621cc5ac419f8072433c8a588731579061e1928039030e0e4455e41878632153208cd0cf0786046489f8a168233433c4188119227e284a08cd13f0232433a01cc039030e067c0d280cb1419069618181a5246201aa0d2c1a506060c9c2eb8898834b00e4181849d03be067c0658a68833f22948674187830e00e4193920b0f92213c0cf81d321fa3d0440090cf169e128424e8cfd11fe45b20cfc18700722004193841f219e067c5ab418780720c9c90587c9034a433a01cc303030e127415f80390012074c867870b21fe0c9c8ff82a9244a30d42d58b4f0b2218120c3c2bf00720c5c8674039913a433c15f828d0e22061c5b080f10072412c4e185ab2609061e15f8483219e1c44242910f08c60dc40c3428d851a074a15fd0cf057e074c238846d16b90afe15f8b6f033e433a15fc305057e3f0c5ae42bf87ea433a12cc2591d9108f60e9823d024e0b5415f82cda3fe2c7a15fc23d03a6049c16a82bf0e1611c416642d5877a127c2008c530f920b5498489fd15420c741b042d58802127c629875926010afe3fb82bf093e100462987590f924c2424086ce857f1fdc15f90ff23fe2c7c166c0cb16b90afe4fe89e91eba283a11ec23d020e3214309423d982e1d9c42981d30902026491b80e9093a0ccc92386db0c9211fc0939297163d08be083861283a70b5459281d3142a08f45aa822f10022db2117c449045e2dcc3858751089208bc5b9870b05aa2c945af87f71ff22ae20e9c2bf16ea127416a8b2508920c0c0e98a7103be2db487f8b73059a0afc5ba849d05aa2c9418181d314e2077c5b691bb05f5074e15f8b7505aa2c9417e80b916e60fe40e9806a85fb0afc5ba82d5164a23040e08f7705be4aac43f42fb889243fc1c38b7285ab049c22442bf88920afc37a82d4857f11240938b25057e0b561178b72857f0c9411e8b550892122415f8a1520e60a545b6833f090229c411d87870fee2ae215fc325047a2d5422482bf16da20c428c8a70857f08f45aa8161057d08be1178a15047a32145aa422f8892049c592831105aa400c1178fae85ab1d1c59242bf820a29c211ec449045e049c592422f845e2dd43408303060108be1928449060608bc5b988b505f2069450a8b5f0f9245dc1a584d9235201ac11e8a7116da)) (q (ReplayFast.packedGroup 6 0x7e65028a3d145211c451c401784ae0c6491681c10d863a1c19d801703f106ae0d581ad0071087e10f87fc852b322c24a42938daa1cb45f8878884a318b421a4215861a45d2055c21504a2094c055428d85f2220a145c495190a1752144c867079a125a142d007041909b60b682618f061f74106424f89d23ada122c2450ae1092e30782e2848b145c05f423d806a0592117c4852105034637c81ef01a108b618c81fe8457100484d8c6c80eb0e3403a4223871a14ba110c38d0a6508761c683fa84370e342274217871a0de2106c38d202d080e1c68fee84030e341ba4009889a00220fdc39d001107de221800883eb0e5c00441ef871e00220f1c3a10011076e1cd8008800f0e5400341d9a3c60a720c2c1e90309013e027891283ab17dc13041c985e6041a0dfc4f1217506c68a58106834b120c1b841a183d2353a0cac5f9108104ee30e813b24c5061e052922d0b1105c65ce8b3714562e94144817082f31274241822307a105c6515880116f505be27483ee82b7056c29682eb06ba19ac35c8465121d058e06181f682b70b4c094415186221acc0b887f4829b0cac077814d08a20e7a0a6c1c90d261e5a0a3c6650db90396072810f89ea496c3f840e5893a0394447925b1151039634f81e2819f37b416540a18eea177c2e285df0bca17ac77c409d80c2407a036c06d021204346bb407b824e041a036ce25021635aa001c003014201b40a881fd020e1284278836700f61b2425a407b800601b40a8831d014207e404e8107024e203c03d81fd0b3243fc16582e905c222d401f9053091a100c33181792332092c159409d81ca08aa036c003020e1284093806d02ae0974168406d8006041c093806705a2039414240678e6a041a021c3f10011008619383a88007061c2b780f50d6e041c45a859909e243fc18e809d1cee13e436480cf0182056c20781ef03ea023c0ca880f0b0e0e340e686bf00da0a2c06682650206010c033806900720f9c1da854911020624305810f1baa08144828f33063e1064001802106ea1f643ef87a10fd61d0c0a383f7104209146c48e891cf5051e6c681a10009008673e8d8b104e3b32001c47300061d343a98fad10561e0c0b684b7028d000e239802102da12dc0a680030e7a3eb44158147828e189c751414d9b5a36046b090b102990086239877d0f0620ac83180031b5a36042718626800711cc03a8021000602bc701415b882e434c16e820280db0c7408388b5013a061c2cc80cf0182065440781270be643fc03683b500720e0426882d080db0c7408388b5013a061c34180cf03de07d4060819509f21b2473b880f0ade03d42c386b700da00e40dc837f10060a8c31f866280db17cc1d2854907ce2204482806d0d0e05ba067c195030e0c7408388b5013a13e43648e770942203c2b780f50b0e049c2f990ff09e21adc0638329080a11d420b83dd07b2038c0ad80cf00721a0c0b181b31d51058e01c80c701520e340e682d10a923ab43248687050e069433d8335090232dc3ac884f02c611145df8ba0834b062401c81ad034a06c46cb8dab0bd236920d8c1b1037e17a40e9c10b1cd106fe0858e6a8363042c72f41a5a01a06940d08dcd000a224c74241a59b12364c2f48d8c834326bc01390bc832b061c18e8107116a027427c86c9101e049c2f984f100fe01f4202841701c60b420c3c31d020e22d404e877b0c86061c03f80c51d5207f20c3c10709420c7445a809d0ef606543218039030e02dc40680c108f207f42a08ea8832b18bc279837f003a11e41c08720830f00e41f38e070a1e11e204ecfe5013a0dba0c0c32f11e104162ee800b03120ce42ee831305860ad4447832b01de041489f88090d1a06040b38cb31cae04048b384a70b561bac32483a30f6a1ee43ad879917ce085c04781bb10d5041616182b50f5e08fc082888f01de062419c868d0302059c0d0858a82bf0ad40054135832e1e3a003d1d1000e1cfa08cd25b119503ce23b8483090240dc45740d19aa203446e881d91bc903460eb81db1d4101ce14d812a80d701cc0044039875a10e4004c00900d6218c08c8b1f0ea2002403580d11652046458f8681001201ac0798b2710c6034459486a703a6496c55086ff16462c7401c8faf190a2f2c41289fd011e035c218411980d6002443180d11652128c222890303a503ce004806b10c6034473b8b2881a30024035886301e62c9c06883f5163d034606891ff03a503ce06881d300d6002416680d100d6002443182f9047a2c72068c06b00120344593800900d604d443140d180d60024199886301e62c8c38880d10ea22c7a079c06b00120ccc431812503aa2c72068c4190906002403588630e22234493480d705322a82035c12701e604643b3815f056a01ac87d80d082bf10fc117925b03a6057c15e806a82bf03cc21f822f0d6649543ac925b03a6037c412856f0eba1eb40af8483211e0b1c378415f8612102c15e831500d6093c136813d065a07ec16b81bb1e5e10ea08cc0f30eb6057c21f80df24aa467430984810231057e0af82c303a5057e07982b500d62fc406840f386ae03cc035832b01de041c309815f08fa2fc424e81d311e2061a0afc0f300d60cac083861309060ce40af822d10f649a40c3c2c3087d057e079806b01de041c30981d324b610fc0af9055003e0b0411090610de2) (q (ReplayFast.packedGroup 6 0x16d42d986248207099424e83330bba068c5f891ff119e0be44538c850fca043c429876722da30b466892370b56192405480e92326096c06a82a7020620fa087c48306221acc3ad884323b22f9c7168c6b01b2023c1df861b0ade1e9c0ff83ff03761cc43d1403382520ad4019406985f20a22019c10700d222ec01981150ade03d422285c310d101a601981150ade03d463588411e8201a408792f30b8620ca087c1150ade1dfa034c073021d00ce08a856f025201cc019811d020e05dc034832f02a6245a08ec8ed020e1ff4183817700d206f4457858f0132120406f811b0a56047208ac107025205dc034832f006604e408a81530576087a0a9c10705c2496c0f387ae822b04e40838073124a04e4184812902ee041c17c80df1f1a023c08a87590ec63d0442692f3044a3dac43b4139820e01cc01987f10ffe245c8ff82f9106503ce08387fd0eee05244764033806601ce8f18128806704a415a8253020e00cc039810f0b1d01ce083817700d246ec07981cf0ffa1ffc71691ff10820d644194033820e094c30c80732376041c0bb806901e6073c3fe87ff23fe20cc36981390b560a4490f916d0152214c801803302a60d5c171413986ae1814303856f027231ac289846b1081073e65b87591e82213c668916d015216ac1f382bb06ae315c0e74253a19e041c129811681fb0ec467a82eb1cce1294320872301f90bae46c858085cf07041ad891d0b290b9662b806307cd0b8e879926d0c110b86457925b115904ae095813909de1e940f485630845078e1708d1503c62f5a170c1fb03b62f6a092c33302490b7e24e869e838f0c940e3812285bb0cac5e942d791561a345f88496850b1e6c455876501c2125a06dc49701b622aa123c0570509007e00f8d9a826f04dc83340498322012425d824685ab180c050811e85a7009c0cb8074826b075c09a42cd8a1a325a0bac17511750a8e1de83031f860a8a163cff9173d0afe14d89fe8547177415142a9929e09ec5bf41c98c860722151c5770c8902ee08b80bb140a15d42bd867a852b0cf48e24179860605e213bd049055a10a2135c8371071094e40d925b1079089646583cd10d102b67b28f3c814b041c0fa88d901de029446a8889024a0be445340a581de041c0fa88d9014a22ac89f87e5190a15d405688a6814b03bc07480a501be22a406b8129044a08e41608788844b0d5c43740a581de041c0fa88d9104a15bc2b98575114e1f9405282e7245a2f0a0fac0ef1119076608892c083070b0c0ec4149846205220b6c2df21b5052609f804e82330a542ea40bd8a0a17a41544087a39642ba039c4f50fe218842c740698d1a04643b2401f80e6021c02780bd03f6367400f8069179e13a428986ad0ab2093c0c48d9f0afa357401d8610803f13a404388450f0200341b7814900d21ab400f40bd810e144c05e91190ed505266418c7d0d5a093a05ec04f00e63b9c2708d9909d2021c2898009025a060c3bc81fd1bba01a4356824f0aa615643d78ee9062e1c5c37f8189035a157c51f8a07148205247618305064e1dc4024850702d20d1c403852704a61f240b686590179060e66c84e909aa00ec0c14073810e144c004804f0ade139407a84d503ea154c2ac85fd0bee07dc11287d50ea2031c1eb84a500e640fc4568fc504d607ec223426b9b42359c6ae826b01321ffc64387ae844b089443b41f58d5a01a2064c0030fd9021e0438d9903ea3b72043c1ef03f6365a034cda303f63bba027c0c91afe0a8c023c0690d1e03246bf810d021638a472582771d1a011c74c86950d263acc7488e9b1d2e1f7c64c8357050644b473d875705a20a1c0c48f4c808f03246bf810d1c5201a402382d51d21011e02382771d1a01a422280c91afe042c7258c991cf6143410b87df225a0ab40868e290d1e3a6c1ab82cf000a06242a7816d040a41fc74a8893009e373c0438e0084ef03246bf810b1c96043471480cd04ee3a6421682ad240909de0348695074a3a42023c0c91afe011c0248e4b003239ea034c0c91afe01a40858e4a8113401c10b4037819a00dc2d4801b011209dc07e4069819235fc15180691d220e9474680191cf6143415f80c91afe012c10642bf857e3a6415687db0fde43ac10d42bf819235fc759841b05990aa6154820c854707ec0024069819235fc0348415021a38a2034ce9709b60a8c7468069019235fc0f18525003239ec6cd80490a0244cc4088817100e1fbc849810d050e38a47db841904350a8e0648d7f03c6149402584ff021a38a415f82a322650afe8ae8d9a81930afc06483ab074e3a4474684ff058e0b5c1698e4a85af0b1c15f83a71d1a0eac74884ff01920b5c00242c7858e0afc1d58e910d2e1a5474b8e99082a0ab471481091c950b1e15f83a71d1a0eac74884ff01920b1c3ed87ef04360afc3478e9b06ae01fc16742d58d2e0b5216bc2cd194d0b5620a8e9685a7006473d8057042e0b363ed87ef04350b1e0648203057d032620c80c8857f0afc74681ef00090afe00288b1191e076c1ed8e90856709cc6aa42a99ffe0872151d03310210a760bb812884ef0a9413b429b860620e43e487cb053628947e1835914350a6e3e88fc3143614d473b8a2284cf28fc5c781bd0aee099a14cc16700d635c2109c2130532082c1038e5a853337d41048dfa8427395c73282131bed) (ReplayFast.packedGroup 6 0xbc00f81070dd610b401c80c5238e03342e684f708610136017801f023e0ad41ab80a51cce39d42f882188067324c09482c3003e041c0198719056a00c4863800b005e047c07b80a505ae040c11c81cb00ee03f47d282eb0186055c41690608067002c25480330ba6061a019c33906ae4042018c00b0632007c0838031013e02c4046403182520b04005913f003e041c09482c30e32047c0bb80a5066e07040178031016a016490a8d7d1cce39d40ce82928063002c094833702ee1b0c0e083190b2a4114909887503da2182005c02f003e047c005856f020e234c05085ab00620a7437680a5123e15d4026400b805e007c08f81070066013c38c800b0b4a3bf479485f11e45002e019801f020e013c38c8031017201a4094829d00160b042c9917080d3023c14e8bcb01c9013e08a8128809b412c2c74033806200bc00f81070bb21bb42d282d48063007c08f8107006600c446580690aea2f2c6428497011e1aa435e403182520134019802f003e047c0838031009e01ac45d404f8066007c08f87f510821e540188cd50282050c0968575061a04a4017832f02a245442d685af0156013c035c35722d1013e094804d03ca0ad444740318252013402780310daa037c16087fe809f013c1af8008809f007c08388d3023e00cc11a85a50aae3bf2026c1290066007c08f8107009a232c2ba804e80d30c3c00f811f0aea239a027c10711960b0c3bf8764809b060c019801f023e01343fa84831082212c1e98f41069e01a408c404d857a03da019c8cd065e226c08387e1005e007c08f83110906013424a803311a616943e88bcb0d8a21044248f410e662ffc441815b01421ebc86787c3119a007c08f85ab02aa01aa019c3b100661d9c5ff828c8067041c1cc87e08063007c08388bb02ea2092017c02f035a00c409482c3006204a400f86ad001500c600f802f0a2a13a42aa402f82520454017809b018a216c0618031003e23f2017c09b036e007c017809b0756156a017c02f006306dc04d402f8d5a026c0da8033009e1a9409486ab057a0b0c175802f045600c412c403382521a3c04d81b5003e047c08388ef0d5a04ac2b785e3006608fc3f088cd020a05dc052891e825704a435686a5020e04ac15e815b0d96236408088bf1cf104ae00f811f11de04d411f8495119a05dc052812a826b041c3bb879b0e5a0fb47ba409b813604a2095c3ed209503ce00f811f020e03ca04dc09b022b0d5c08a411da46e14dc2ea4103803e047c3d481030f35045600f82c30015040e138872c81ef007c08f810703ea03ce2c784bf11950396083817a8137007c1ab8351013606241bb84eb1fee46d4072815f01c1039600f818909d63fdc2ae83e081c30b5c0c4801f023e08e47648f010b6214a204dc35106ae007c04d80db05820ad414991b509ca13ac0198bcb1b823afc77e808f10b604d206dc357003e002a04dc10711761ddc08382bb058222340a687fc80d7041c3c787e105820b6a019c1070eee007c08f85730aea1cac940878e803f04a48f18033058600cc38980db25c2039430280e100d603dc08e8115003e0a8415e876f08ce0a1401987550fe222a40b3809b049a49aa00fc0f7023a041c00f88cb092e1d94199849d11e1007e019871301b6181c2a1811502ba181407080e525c215bc07a836d023a041c5e184cf01e608c417282a70186007a079c0330e26036c3038543022a057407980f7092a20ec24e818081ef00cc07480ef058600cc07082bd11121c4c06d86070a76181445485dd034615bc07a8033020e49543ac84011e823344252911d0152051c8378eab02550396019811501ca03bc15e878881cb00cc16181150e5a0ccc24e80e5020e04e43bb40e5822a041c3bb82b511e21e72070c0330e26036c97081f700661c4c30392e1023a04543cf86bb01ca23640808f21119e0a64061821281b700cc08e81150bba16ac06d80e50346236416180f7050a0cbc09f81031066038446741038932040c47888a88207059c081413f8fe2114c478410390aa486a07bc7890e5a197c07b879e81cb0af401940db80660af401982c301ca04542d5810322ae036a081c03301ca119c2fb87130d5e17740d18311090603942b7810281cb16ac0198713022a18242a1853b01ca04fc18a880b05de0ba42b4840909f600743558616827f045420980da81cb00cc38986090a86094206dc5dd0346047408a813901b612543f280e11075036e06d8765115216e407240db829204fc06d41398f121cb416f879c823b045414e8564822b3e4c01941038c321b1c420884b1e820d3c92a80e58fe243ec45440739b0a0644741403380e6040c019888909ea04543b38ceb10ce1ed409485dd0346047424b80e5011e2f9c3b1884d1ed638b43f882c10e5a03bc34983a281cb040c2ee8033034604a444484f5022a1d9c6758867023a039424b411d866e16742e580b91f2e0a2a072c1030066222427a81150ece1ed409485dd03460394675886705821cb407782dd074602a417c86490516096c41f88e8822b04a42ee81a30eb6210c5f38f6b18d6023c3f8856f022a422c7438529087a175463290c706ae3b5208ac49509061d6c4218be718d6441c0ee804f05820f82081c033025217740d180e504ca0c4c08188c5111e43ec07787670eda412c42188591c5a31ac16c8c2c821f)))) (q (q (ReplayFast.packedGroup 6 0x56c0338325113a0e445c94067966605045984009801201ac04a8b2b1666037c24d80f1066649dc0338b3080d7027c0358126812b3fe45bf839300ce2df2004c0cd0012033404a8b2b23fe496c59980f71661025606d867b019a0bfc1928fc32486253c3e483f30d221e147a08b7d08a2048c00180eb057e03dc12080950276033a06dc0cd0102036c055844516fa0aa459540db819a036c2228b2a81b7020417f80cf093a12bc0d792250e2a2be42d5864924b618143038b7d01a313bc2bf853d0121033e2228b7e819b2cbc7fc8b7a817f02fc0868e32817f006414b40bd89da092a05bc0f70d6e0df405f85db0f82159c05b80bc817f02d405c816d1c0e11e491940bd901a0522059c6ad0231029605d81170622120c63591ed10960d3c37940a19e82213c5ff916d1675023605391731f750206052809f024d01de0a58fb1044101ce32180d701e501c6201860f02cd00ce019855480cb0324034405b89020c0c41c8fc304de1f2c5cf88432199010e0138d0b0ee60b4a01fc10d1b6200fc6e08d9d000204246bd804f00b232646c880730a1a015c05e8dbd008635941308c9680872f84038806107b211d4069840101fd00fe0868da8806b443478d401fa5e62d2a00ac0e3030d0036181922480170c0c43c400180020034061800b01ca0f14094400b801a02d40628035018600c40008faf06de1c9405884c103fa01a482e83e71fb20534068817b075e035c00f801500d603dc2ec86e1057e003c03b800b0012010c15187c70476099a00fc001016a02c40348031007d0056000800d1f5e031439281fd0062005400481f702e100560068035018600041b784c120ba3f640bd80d71f5e031439281fd01a2019c0fb8645104a28b2007c031022e02ec412400b83ee00245404001801a000417c8c6c8003003400082f903050006064800d006a100402d808103e2447400680350192100408e805b0102003c00080151f5e07c42198725018a07f425e903f018600c406b800b077202843018229003619ec07182cb02fa007c50284411479007e0fe86f90012076c9768dde802b032402d84bd006a0da4089801f01f23e6a007c7c5001b0034063803b0faa02d40008015001e148c20083891f5e05741b782b105ea0f540538c071f2e01943e9842a80cb0034063803b002a003c05880b500d20004291815d07120dbc17a801b019a3ebc0719023080200c40dc843305a1005601c81292045003e00680c7016202d403487d5007600c4428800f1f5e408c1b781b9098213cc88c838b22e6005486988fb07d20b441648115026a1a8c3379038802b0034063800f00760dbc260838b22e6005481181e310a23ebc05a80010faa00c481f80e707aa19c4050860303ee06e44e68b35130629fa007c00d018e02c405a806900020394007834100ca1ab465c4065801a031c1e580b50002078c81f806d03b607ec48640538e3648d4168403f83ee0024046400f822210141e7400d801e0f5c05c80b3016a0304032805307be00c40588069000211d481f8149080a1e041b5801b001a236c0fb80a10c06033c53f400f818200e427480b701b6014c1b7800f007e02c408288c30a2202fa007c03909d20dbc0b7800f20a606440fd81ef1ad204246ba40db807213a40958f8d01b6093c2fb80e08317041481d40e18a1e15840c2801d013e01ac07b80e11b7d0616350888082f338fc0848e68811b02340bc8b3682a302d43568068819f414c5148b3504660a5a03bc00903ee04145ce400d801a061427285fd009e448c2d180030b3d0036392800d0316016400081e30faa103446e400d89de003202fc117140e3214597400d8316003403b808d015605440678ec10716017c8b98be2819f21443928faf1c8e06e42cd80ce801b3f940a8800d00660e2a0c8cca300d9062e28985fd221213947f28151001a21120c2c725007105e605280ab174a05e45d14137902a4472039c073032e062c6c84113809a044c7b7401f803e04b428e8184801704dc0054187848a002a0c1c23d00150606159800a82f708bc0054087810e002a0bbc895001505c60b8800a82eb18f400541678ae2002a0b2d0af0015057e139800a807f00fc005415d82ca002a0a9c3170015054648a800a829b403c0054149921e002a0a3c8bd0015050e12e800a82830fd4005413f8786002a09cc535001504d62db800a825b11fc005412b8cc2002a094cf810015049e887800a823f1634005411d8ea2002a08cc4f900150456373800a820f083c00541058336002a081c28f001503f6880800a81ef39dc00540f3a4f6002a072cc8300150386605800a81b731f400540c9893e002a05ac4a1001502c6242800a81571c2c00540a58dfe002a04fc4a30015026e37a800a811b1c4400540778e2e002a035c6fb001501a625a800a80b312cc005404f8962002a026c487001500ce06484c88063049c005402f858a0b0438d401fa516002e09480db02520ad4026803101ee002c0198031003e047c3b3876d1086216440f86bd22de1752005c031009a03dc00f811f014a00bc019800b020e013c07a8bcb104a023c06b843106a20d5c13a8e78809f002c00f811f0ade15cc08e402f809a00c416080e901e6040c019802f003e047c08382c3056a34241ab82d701c208e45f588f4809b0d5c02682b50202129c19c80330016) (ReplayFast.packedGroup 6 0x9601c80b102a2004c058802b0202009407e402b84920002012c04f0072004c01281b3010e031c0188023056e0a94094803b007213a40748005020a0234001871b0dde360c01485ef007e35ba014c3350eaa0b1c08b40258072021c27488fc804700042d4818b020a0d7c0808cab22e60adc15280030232211c38d804f0ddd004e063803b006200e427480010e8a0ab4352807702020b3c16580250a9e008c40181f100260d7c0538003005e19d437184b9034207140564023800200e43528031055a0b3c2a7810100ee00941658019105208a40b6868b1b92409a008c105242d001e7d5803909d202d4798873900d2024438d4005804600a40028d5f0182358c6cc802d0002001c00c80111b1a06241038034800f00b40118029000a357c0608d6300a236640008d77083a08043ef912d000e06240d582cd1b19001e0148023000a357c00380c109d2000404380b3076900160148007005600140d98e51002201b2015c0230052023c06380371b6a36640168007000204f401581d709c600f40088d7700aa107410087d71f5a3a9482786a100c5004601480070062004403b86ad059d00f601480070062008c0168049000100de003803d000a00ac01b403d808206cc14040378052023c06380231b32001c018802d000204f40eb803d006e01262a881ab031200046c6850d00ae091c10682870fae0b2c7d68265028900de1028023005236640038001077636341048db3034e00da01ec029018e008c0168001007a01241dd8d8d209e00d2024c029004600b40008189006a06ac6c6403d80521a8201ac50d00ae09b2014c0cd000f00e406280c3006200b401a8001000e37746f38dcb1b8a13fc00c8051041a37643ef8193225a325a003c001000e39b47728e1b003201440428ecf0a1a044a003c00109fe012466d8e151cc201440428019041a3b0c3eb87d90fb61f7c7d690570fde02bc0148005031e00ac26e87fb048e052c00384d680530064761812f000201e403f8727007a40b471c821b0052106483d85be809313fc000807f0096066403a8005007a0122025c00100f201fc0378727000a217426e804a80eb00a427f8001032601d40288085041a1f5c3ec9057015e036411c823704161164825891b010224aa03acdf900323842037c4ff000201bc6fc8e1d0032208c708881100ae40ca037c4ff000201440428f6d041a1f643ee9057103202bc41182051da23e548f740499c4a37c400c8085035238d201ac039018a030c000807f006200b402a841d021208043ec87dd20ae206401a80050e4e00f47228e391c8637c46e388230d2e136c27f8085044608e405740358212000402a841d04021f5c7d6804900fe039c8658034809338e4721885d1b8d00d609e800100aa10741008035031e4484024806f1bba06646f3406f8002015420e82010fb61fcc03a8f1d0a1201ba03ac00100aa107410087db0fe61f5c7d684ff10ba3bb4037c0ef0cb500d63ee88190fae3eb403780351dca208c775403590ba00d2037cde7104637aa025c4ff0ee23eb47f68813040611148994011805a008c00c8d8d00ae14340008287055a0044067808880933c6c0cc8eea806f039c6dc402380f6042c037802d00721ab40118c7b00da02f47288219000a0b3c3ab81ab1cde063472c402380f601bc01c86ad005a012c0008019004600940029219209e01d439e873b1f5a3fb400081010832085c01884b70e8100960d98036804700640378287054a0ab400881152432008c01281b31ca218d462d80491d51004615280190312413c75480411ca200441f0816708de034c0248279013a031a03dc10b00de00b401c815f00f60a1c05e8019055a039490c904f022b010c6648ed2817b0a1c0378e6100da39440029219032e33240218e710556396203dc06f0072042c01680771cc206040368e51000a48640588197199201a4738809f0d4a1a1a03bc11d0201010e0258043000101260f58eb0808b000c96481be808712ec7a6403780620b3a016c02d1b4a074c03d8e3f005a369403b80c11c32011467d8edd19ee00042d4835f0072006401b827f1d9645cc0029219209e012400180431e120754783407b805a04346d24077805a031c0168da5021604347348e3f00c23e6c156818a805b0334782800100fe3b740168193033201ea016c0cd1e0a00b478584db00ee3c3434a84fd000201fc76e9133102620447d688070186031470c8de318e23a9403dcecb000a006401e8178805b033478280771e1a1a5427e800100fe3b740168ea9000a066426e913310263eb442e8114805b09940668f0500ee3c3434a84fd1dba00043938283000a38fc0cc84dd005a44cc7d885a080ef0334782800100f201fc76e81231e1601ec13290ab082a1c9c818818f1c7e001401680770bce17b478480bd1e0d01ee0918f0b0c1e000427980e70d3601fc3238c3f01ee01ec055805282470334782869709b6000403c807f1dba42ac7659031032644cc408880718e2030c70c4115818a378a03bc4dd00ed044e106820721cd039e00080c3074e0592072c039016206cc72887491d51038e55781250669036e07880da817b158405e40e18242407a06dcd3d03c22d2a067cdb708363692066c3ab0001028e08880a2812b0004192806704ca1e14348808f08a209ac05480c700fe0b42033c009028e)) (q (ReplayFast.packedGroup 6 0x237c5e580d701be023c00c80e28037004c0188b331216019c551814104e20c645958a5d0dd24bca00bc0b50062005c0018025016a049c00b80090062000c08b913f00220084047922d0002048435c8013003a496c2f980b500b2009c41280d7088a2a9441784310036056420280d508ea059c08083b704d1009e02c80310006045c010808f0026496c2b7857303fa2a8c52e8b2b02ae0f3400d8767080a0692010c3110906004c018811b17961d642b98f4114ba0f34595401180020df400881191052030c00381370e5d005e01080f70042007400480130062000408b80bb01ea009c6428017088a2802013c0f5002600c400084451656005e1b28016804b1c6c0934021803a00240098031004200945f891ff15c62cac500857702c2322c52f87590ebe0cec7a0884f0f224aac43281bb02e6085411f89b8804b00240188023888a2cea010c0130062007c50586f30ebe1f8c599800106fa02d401884810aee058404c8a6701720f941d783c6803f21b4000401d8012004c0188001165e007402f8a071a7a05843ac8a631e8204fc00f8b4b118e05c200ec0130062002459780010006045c1888ce70ae6237c092884101ea2f2c06b80df16963d040478aab227e10c45318159079a005c59b4011800219cc1be874f0cfe1b3441490e5098a058a004c00100120044058811d0802222c1be82f0802f02c444588c30971004600880090062009400483250026000400b8031003a02541d486b70192004c5638401246a190c0b3856f09de03d4022903e803b000c18191bf0f961d6c19280cb053e21cc311807313e100460048017064a051c0ad801d0486004416280230042032c4398ade8047005c004814702b600741218011058a0c94009839111e62274563401d80120c0c93987cb027200240ad8147002e0074010c013113a2e4a00ec30324e61f2c3ad832502b6051c06588730c462b7c06b81748023004c0cf89db01962722004c017003a004408c801d002e0c0c00980310e36000c7e191bf02e21f2c3ad8021191609040048b7f157e089c91a8643093a0ff40068af9056e174481685ab0d2603ea010c013145e032c14d401186063f0c01180110041008e18180131f8600c4065923100122be415c8abe80430c940098b7f11e62e9a008c3250026000c0d8801116fe0a7c5174011864a004c0088a251e4e27c200ec09f024e016400e8017064a0c0c00980011f8646fc3e5875b0042107c1c888f3100a2f9c0d28a1b157e15bc047846f080a238419880e080430c0c8df87cf0e661f2c3ad80131f86007419e8107002e03dc04f832517462df414f882110e6188c516808f159e035c18c82b7227e48b412b8431204a27445418159095a16ac0aa401d802e03dc19283030026000408080b1026a3f0c8df87c91e8200745be8b09053e208443982dd145a023c56780a901aa17cc03e80c6803b0c0c8df87cb00263f0c1928031083e0e444798a1b11c62afa00bc01d002619ec1928873066a077c31180d710721f247a09149002e05d417b8ba0802f004c192867b10e60cd400e81df191620e43e587c91e82452401084ab011e188c06b80030862053c01882cf003a004c192867b10e60cd40ef8c8b10721f2c3e48f4122920084255808f0c46035c001843102b248b4417884309020adc00b802317422e744e68b9f00b629fc04f833d238a427c11b902a8047000c0188023004b1c6c08e402384ae0c64018833d11c240940e1817f01f205aa010ca29147a04e40e48a3a803b000401080230dae00c401281f900060072012c01306f619ea011c89d06063f0c009867b064a0c0c4399231066a0ae4582401d8e36046200cc121105e006c2028c1280270d7c0004011893603c40e34007800e004403081288023001c094802b01fe034c00380a30072013406083eb025606148934007802600e408280070d5a1aac6558102800f00e40038087018e00c40098023003200ec0008105011a000c0e68101050e13a405880e9000a004404f8fab003a360c0c482b70366009c012802d0bde087419a80290fce037c7188ddb1c55009e00080271b2e0abc6c440278002011c05f802d004e138402181690a163b82014c0050002087401487e9005a009c952402d821a020c720805d1c5d004601c808700621c6c0b24007807200ac058806101fe034c0098011082e00dc355802d0576001a016c03100721aac00982d10072000401680fd0a7a17ec019402b8026041200ec081026a0a52009c0b1002600ac21380c900c200e427480010e8a07a44068475011617d427480010e8a01c4461801c8057018401c84e900021d140f480ff207602c40698071082e007434e809f076e00d2012c039000200940158745055a1a948d6807702021c7c8f9825f0192109c08880b108ea00c416782cb0d4a46b403880f30d0a152413e86e30ad500ae012802f006e0aec012802f002200ac0034037820247cc0698df2800f000401c85410a9e00dc0038033059500de05a803909d200042a081e90a9e018400c83d9006a37cc0af8407018207cc0c280b70e3500d607f80b103b100be0128011005600e4000802f006214f416880b5006617ec0934033816a00e42748f310da100be0188025002200ac016c001108e0b3c7d5803909d202d409587390066014c034402b80721ab4355815f02cd) (q (ReplayFast.packedGroup 5 0x2dfa001c0070606000c8df87c91e820c9435a849d0e2a48dc098864901d204b413d8011000200140038013064a30d45be4001800e004c19280010022003c24e801507fa002c32480e9025a00344398b7c802b1ad40038003064a0c1435887c9026209ea007c011000e000c0048081060646fc3e5800f09060d5409c8ad0801f001c19280090102004c56f8873172500160028007000600240408011145a225c13d8a2e800b001c18180090102032420091bf0f921f2c6298139148500060038013000200240408365000a032420088390f921f2c629875b02722e4c31180d701e618cc0048291001d004632b8006800b001c1818fc304ca0034004800106ca001c00980b1064a02045d38b7f0d62201441087cb0ade0f0404781a5066207441168005245a3444202840303420e1480f400d800e0c0c0098003064a1ad424e930923fe2fc400683fd04d6002c3e4864b01da03ac098827b16fa2c2441085d7012e024c54184cd04220952001c007060600441928009023e020400988391f861f243e5896f174a2dec7a0875b1086127400683fd186a48dc2818a2b01da03ac00185791745004600383250012047c04080c902a6100418183490f921f2c62981391775001e00480810062001c00880230022001c00080090102004c018833317e247fc5718b2b002a045c00180ab1402322c3ac884f014230b42d586490c0a03443034015800e00c4009801123fe2cac5f88ae30012321492d8a01154a00541738a5e802b00c4009801123fe001c5958c8514022fc492d8aa50622244419986b50012020400a87590ec63d0442780a1109a48dc6688c2d0b6616d41088e2d01d6192c3de861f04c500562f9800123b22f9c0478121002a1d9c0849236802b02c480181a502ae04ca008c0070012047c040801300622cbc4908b4b166e120419980f124d24bcc06d904b15561d9c3b680030632210c42c81171eee38b46358c2d14c6137c306810e800f002408f80810062001c00f8b4a800f00c4004800102a6045c040801324b6007c46b8aaf080204e43b3801115d20b74054905f245209241be85f30b7a005403e8006802300042008276801f00041be905f0e5e030c00340098012004c018800f0cf6005c5a38011140a321464581170eb213c404d813f1e82019453083cd166900460048031001e005c5a3806b168644fc00884451669005e009800f0cf6120400480310666007c59a91ff22ee49a45a18ae505720cd2007c0b50012004c01880170286045c188806b0032003c05d80a511ae036406e8c6b179616c40ca40198be6002401880b5002e050c08b80130002046402c801b0ae6) (ReplayFast.packedGroup 1 0x240bb8001000a001c1818013064a00240408011237e1f2c001800b186a2e4a005c8430012020400987f90272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33784 : (runProg 6 (evenMask 217) (s33784,get4 s33784 0) p33784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1146,Z5458,Z1146,Z1146⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6056 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2888 u88 88),(R Z7083 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z191 u76 76),Z4306,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u92 Z1348 92),Z5574,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6274,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3045,Z7495,Z3045,Z3045⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4506,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5679,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3299,(R (R Z7684 u64 64) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z984,Z4697,Z984,Z984⟩,⟨(R u103 Z1798 103),Z5807,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2763,Z6797,Z2763,Z2763⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨Z1192,Z5478,Z1192,Z1192⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨Z2959,Z7165,Z2959,Z2959⟩⟩,⟨⟨(R u72 Z285 72),Z4354,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 Z1390 92),Z5598,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6384,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3083,Z7534,Z3083,Z3083⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4541,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),Z5712,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2617 113),(R Z6616 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3317,(R Z7810 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z1013 u28 28),Z4730,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u44 Z1838 44),Z5859,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2782,(R Z6826 u88 88),Z2782,Z2782⟩,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3873,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1216,Z5507,Z1216,Z1216⟩,⟨(R u44 Z2250 44),Z6158,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2990,Z7260,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4402,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 Z1450 92),Z5620,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3180 u64 64),Z7562,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z895,Z4575,Z895,Z895⟩,⟨(R Z1604 u79 79),Z5745,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2664,Z6680,Z2664,Z2664⟩,Z3357⟩,⟨⟨(R u93 Z1070 93),Z5379,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨Z2818,(R Z6877 u64 64),Z2818,Z2818⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4254,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z5538,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2317 109),Z6214,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R (R Z7335 u88 88) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u14 Z476 14),Z4454,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1485 93),Z5653,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2529 49),(R Z6472 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3242,(R Z7658 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z933,Z4614,Z933,Z933⟩,⟨(R u98 Z1750 98),Z5777,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2708 113),Z6739,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3456⟩,⟨⟨Z1117,Z5427,Z1117,Z1117⟩,⟨(R u103 Z2023 103),Z6012,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2843,(R Z6977 u88 88),Z2843,Z2843⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,Z5462,Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R Z6072 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7090,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4322,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,Z5578,Z1374,Z1374⟩,⟨(R u109 Z2358 109),(R Z6292 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3049,Z7499,Z3049,Z3049⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4515,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5696,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3303,(R Z7772 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z989,Z4703,Z989,Z989⟩,⟨(R u103 Z1809 103),Z5811,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2770,(R Z6806 u88 88),Z2770,Z2770⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1197 u88 88),Z5495,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2232,(R Z6122 u88 88),Z2232,Z2232⟩,⟨Z2973,(R Z7203 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z300,Z4362,Z300,Z300⟩,⟨(R u92 Z1394 92),Z5604,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6392,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u92 Z3091 92),(R Z7540 u104 104),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4547,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1564 29),Z5716,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2646,(R (R Z6628 u64 64) u104 104),Z2646,Z2646⟩,⟨Z3321,(R Z7836 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1019,Z5318,Z1019,Z1019⟩,⟨Z1854,Z5863,Z1854,Z1854⟩,⟨Z2786,Z6851,Z2786,Z2786⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1224 u8 8),Z5515,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6168 u64 64),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2999,Z7307,Z2999,Z2999⟩⟩,⟨⟨Z406,Z4418,Z406,Z406⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5638,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3195,(R (R Z7577 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5750,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩,Z3375⟩,⟨⟨(R u93 Z1083 93),Z5388,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1956 98),Z5976,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2822,Z6918,Z2822,Z2822⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4270,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,Z5542,Z1316,Z1316⟩,⟨(R u109 Z2321 109),(R Z6232 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3030,(R Z7362 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5662,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6480 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3259,(R (R Z7663 u88 88) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z957,Z4675,Z957,Z957⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5781,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u113 Z2720 113),Z6755,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3463⟩,⟨⟨Z1121,Z5433,Z1121,Z1121⟩,⟨(R (R u103 Z2027 103) u104 104),Z6020,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2850,(R Z7011 u104 104),Z2850,Z2850⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,Z5468,Z1164,Z1164⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6084,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u113 Z2933 113),(R Z7099 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4331,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1380,Z5582,Z1380,Z1380⟩,⟨Z2382,(R Z6356 u88 88),Z2382,Z2382⟩,⟨Z3054,(R Z7506 u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4529,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5700,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2603 113),(R Z6598 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3307,(R Z7790 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z995,Z4711,Z995,Z995⟩,⟨Z1824,Z5815,Z1824,Z1824⟩,⟨Z2774,Z6813,Z2774,Z2774⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1202,Z5499,Z1202,Z1202⟩,⟨(R Z2237 u108 108),(R Z6138 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2979,Z7213,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z329 72),Z4370,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1406,Z5608,Z1406,Z1406⟩,⟨(R u80 Z2471 80),(R Z6400 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3105,(R Z7544 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4553,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5723,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2650,Z6660,Z2650,Z2650⟩,Z3334⟩,⟨⟨(R u92 Z1029 92),Z5330,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5867,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2796,(R Z6858 u104 104),Z2796,Z2796⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1266 29),Z5522,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3005,Z7314,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5642,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u113 Z2517 113),(R Z6446 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3207,(R Z7609 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z921,Z4598,Z921,Z921⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5756,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨Z2674,Z6696,Z2674,Z2674⟩,Z3386⟩,⟨⟨Z1101,Z5406,Z1101,Z1101⟩,⟨(R u98 Z1969 98),(R Z5984 u88 88),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u103 Z2829 103),Z6950,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3619⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4278,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1330 u28 28),Z5548,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6246 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3034,(R Z7375 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4470,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1494 93),Z5668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),(R Z6488 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3291,(R Z7673 u88 88),Z3291,Z3291⟩⟩,⟨⟨Z962,Z4682,Z962,Z962⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨Z2742,Z6766,Z2742,Z2742⟩,Z3488⟩,⟨⟨Z1138,Z5442,Z1138,Z1138⟩,⟨Z2042,Z6030,Z2042,Z2042⟩,⟨Z2859,(R Z7045 u104 104),Z2859,Z2859⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z5472,Z1172,Z1172⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨Z2946,(R Z7137 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z267 14),Z4346,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1384 u28 28),Z5586,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2394 45),(R Z6372 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7510 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4535,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5704,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2613 113),(R Z6608 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3311,(R Z7804 u104 104),Z3311,Z3311⟩⟩,⟨⟨Z1002,Z4722,Z1002,Z1002⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨Z2778,(R (R Z6821 u88 88) u104 104),Z2778,Z2778⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1208,Z5503,Z1208,Z1208⟩,⟨Z2241,Z6150,Z2241,Z2241⟩,⟨Z2985,(R (R Z7230 u88 88) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4383,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u92 Z1443 92),Z5614,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u49 Z2491 49),(R Z6418 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7555,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4567,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5741,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2654,(R Z6670 u64 64),Z2654,Z2654⟩,Z3341⟩,⟨⟨(R Z1038 u88 88),Z5367,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5871,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5530,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,(R Z7324 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4445,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1473 29),Z5646,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2523 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3233 u64 64),(R Z7622 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z927,Z4606,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5760,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z6708 u64 64),Z2678,Z2678⟩,Z3451⟩,⟨⟨Z1108,Z5411,Z1108,Z1108⟩,⟨(R u103 Z2019 103),(R Z6000 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),(R Z6963 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3645⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4294,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1344 92),Z5556,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2331 45),(R Z6262 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,(R Z7391 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z554,Z4493,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5674,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2575,(R Z6571 u104 104),Z2575,Z2575⟩,⟨Z3295,(R Z7678 u88 88),Z3295,Z3295⟩⟩,⟨⟨Z971,Z4690,Z971,Z971⟩,⟨Z1789,Z5803,Z1789,Z1789⟩,⟨Z2751,Z6773,Z2751,Z2751⟩,Z3495⟩,⟨⟨(R Z1142 u88 88),Z5451,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6048,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2868,(R Z7060 u104 104),Z2868,Z2868⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1147 u88 88),Z5459,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6066,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7086,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z194,Z4310,Z194,Z194⟩,⟨(R u92 Z1349 92),Z5575,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6278,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3046,Z7496,Z3046,Z3046⟩⟩,⟨⟨(R Z562 u76 76),Z4507,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5693,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2586 49),Z6584,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3300,(R (R Z7687 u64 64) u88 88),Z3300,Z3300⟩⟩,⟨⟨Z985,Z4698,Z985,Z985⟩,⟨Z1799,Z5808,Z1799,Z1799⟩,⟨Z2764,(R Z6798 u104 104),Z2764,Z2764⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5479,Z1193,Z1193⟩,⟨Z2229,Z6116,Z2229,Z2229⟩,⟨Z2964,(R Z7176 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z286 72),Z4355,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u92 Z1391 92),Z5599,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2411 109),Z6386,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u92 Z3085 92),Z7536,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4542,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1555 29),Z5713,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2626,(R Z6620 u104 104),Z2626,Z2626⟩,⟨Z3318,(R (R Z7811 u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z1015 u28 28),Z4731,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1841 u34 34),Z5860,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2783,(R (R Z6828 u64 64) u88 88),Z2783,Z2783⟩,Z3559⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1219,Z5508,Z1219,Z1219⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6162,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u106 Z2991 106),(R Z7266 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4403,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 Z1452 92),Z5621,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3181 u64 64),(R (R Z7570 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z896,Z4578,Z896,Z896⟩,⟨Z1606,Z5747,Z1606,Z1606⟩,⟨Z2665,Z6682,Z2665,Z2665⟩,Z3359⟩,⟨⟨(R u93 Z1076 93),Z5380,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u34 34),Z5958,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u103 Z2819 103),Z6887,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,Z5539,Z1304,Z1304⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,(R Z7337 u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u106 Z495 106),Z4455,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),Z5657,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2531 49),(R Z6474 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3244,(R (R Z7659 u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨Z934,Z4615,Z934,Z934⟩,⟨(R u98 Z1751 98),Z5778,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2713 113),(R Z6740 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3458⟩,⟨⟨Z1118,Z5429,Z1118,Z1118⟩,⟨(R (R u103 Z2024 103) u104 104),Z6014,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2844,(R Z7001 u104 104),Z2844,Z2844⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,Z5463,Z1158,Z1158⟩,⟨(R u109 Z2128 109),Z6078,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,Z7091,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6350,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3050,(R Z7500 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4517,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1507 29),Z5697,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3304,(R Z7773 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z990,Z4706,Z990,Z990⟩,⟨(R Z1815 u97 97),Z5812,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2771,Z6809,Z2771,Z2771⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),Z5496,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2233,(R Z6124 u88 88),Z2233,Z2233⟩,⟨(R u106 Z2975 106),Z7206,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4363,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 Z1395 92),Z5605,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨(R u92 Z3093 92),(R Z7541 u104 104),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z830,Z4549,Z830,Z830⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5719,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2647,Z6654,Z2647,Z2647⟩,⟨Z3325,Z7844,Z3325,Z3325⟩⟩,⟨⟨(R u92 Z1023 92),Z5321,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u98 Z1860 98),Z5864,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2787,Z6852,Z2787,Z2787⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1226 u8 8),Z5516,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6170,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3000,(R Z7308 u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u1 Z408 1),Z4422,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R Z1462 u76 76) 92),Z5639,(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3197,(R Z7597 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z907,Z4586,Z907,Z907⟩,⟨(R (R Z1630 u16 16) u64 64),Z5751,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2671,Z6690,Z2671,Z2671⟩,Z3382⟩,⟨⟨Z1091,Z5403,Z1091,Z1091⟩,⟨(R u98 Z1957 98),Z5978,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u103 Z2823 103),(R Z6924 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4271,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5545,Z1327,Z1327⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,Z7366,Z3031,Z3031⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4463,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1491 93),Z5663,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2552 113),(R Z6482 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3260,(R (R Z7664 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z958,Z4678,Z958,Z958⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5782,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2726 113),(R Z6756 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3464⟩,⟨⟨Z1127,Z5438,Z1127,Z1127⟩,⟨(R (R u103 Z2028 103) u104 104),Z6024,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2852,(R Z7013 u104 104),Z2852,Z2852⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5469,Z1167,Z1167⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6086,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u113 Z2934 113),(R Z7106 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4334,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1381 u28 28),Z5583,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 Z3055 44),(R Z7507 u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4530,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2604 113),(R Z6600 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3308,(R Z7793 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z996,Z4714,Z996,Z996⟩,⟨Z1825,Z5816,Z1825,Z1825⟩,⟨Z2775,Z6814,Z2775,Z2775⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,Z5500,Z1203,Z1203⟩,⟨(R Z2238 u108 108),(R Z6140 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z2982 106),(R Z7215 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4374,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1412,Z5611,Z1412,Z1412⟩,⟨(R u80 Z2477 80),(R Z6402 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7545 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4555,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5724,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2651,Z6662,Z2651,Z2651⟩,Z3335⟩,⟨⟨(R u92 Z1030 92),Z5335,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1905 109),Z5868,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,(R Z6859 u104 104),Z2802,Z2802⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1267 29),Z5527,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2300 45),(R Z6186 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3006,Z7316,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),Z4431,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z5643,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2519 113),(R Z6448 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3208,(R Z7610 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z922,Z4599,Z922,Z922⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5757,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2675,(R Z6700 u64 64),Z2675,Z2675⟩,Z3388⟩,⟨⟨Z1105,Z5408,Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5994,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2830 103),(R Z6951 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3620⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4279,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1333 u28 28),Z5549,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6248 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3035,(R (R Z7376 u64 64) u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z522 12),Z4475,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),Z5669,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6490 u64 64) u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3292,(R Z7674 u88 88),Z3292,Z3292⟩⟩,⟨⟨Z967,Z4683,Z967,Z967⟩,⟨(R Z1786 u39 39),Z5786,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2748,(R Z6767 u88 88),Z2748,Z2748⟩,Z3489⟩,⟨⟨Z1139,Z5448,Z1139,Z1139⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R Z2862 u64 64),Z7054,(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,Z5475,Z1186,Z1186⟩,⟨(R u44 Z2197 44),Z6094,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2947,(R Z7146 u104 104),Z2947,Z2947⟩⟩,⟨⟨(R Z270 u8 8),Z4349,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1385 u28 28),Z5588,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6378,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3079,(R (R Z7511 u64 64) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4537,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5706,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2614 113),(R Z6610 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3312,(R Z7805 u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1005,Z4723,Z1005,Z1005⟩,⟨(R u44 Z1835 44),Z5856,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2779,(R Z6823 u88 88),Z2779,Z2779⟩,Z3542⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3861,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1210,Z5504,Z1210,Z1210⟩,⟨(R u44 Z2247 44),Z6152,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u106 Z2986 106),(R Z7235 u88 88),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u103 Z342 103),Z4386,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u92 Z1444 92),Z5615,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2492 49),(R Z6420 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7556 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4569,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5742,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2659,(R Z6672 u64 64),Z2659,Z2659⟩,Z3351⟩,⟨⟨Z1042,Z5376,Z1042,Z1042⟩,⟨(R u109 Z1917 109),Z5872,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2815,(R Z6873 u64 64),Z2815,Z2815⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z5532,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),(R Z6202 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,Z7328,Z3016,Z3016⟩⟩,⟨⟨(R u14 Z465 14),Z4446,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1477 29),Z5648,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),(R (R Z6463 u88 88) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),Z7625,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z930,Z4607,Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5774,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,(R Z6712 u64 64),Z2679,Z2679⟩,Z3452⟩,⟨⟨Z1111,Z5417,Z1111,Z1111⟩,⟨(R u103 Z2020 103),Z6006,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2835,(R Z6973 u88 88),Z2835,Z2835⟩,Z3647⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4295,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u92 Z1345 92),Z5558,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2332 45),(R Z6263 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,(R Z7489 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z558,Z4494,Z558,Z558⟩,⟨(R u93 Z1499 93),Z5675,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2576 49),(R Z6572 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3296,(R Z7680 u88 88),Z3296,Z3296⟩⟩,⟨⟨Z979,Z4691,Z979,Z979⟩,⟨(R Z1791 u39 39),Z5804,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2754,Z6774,Z2754,Z2754⟩,Z3498⟩,⟨⟨(R Z1143 u88 88),Z5452,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6050,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2871,Z7064,Z2871,Z2871⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,Z5460,Z1148,Z1148⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6068,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7087 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,Z5576,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6280,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3047,Z7497,Z3047,Z3047⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4510,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5694,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3301,(R Z7770 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z986,Z4699,Z986,Z986⟩,⟨Z1801,Z5809,Z1801,Z1801⟩,⟨Z2768,Z6801,Z2768,Z2768⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),Z5480,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R Z2970 u42 42),(R Z7180 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z289 72),Z4358,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 Z1392 92),Z5602,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6388,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u92 Z3087 92),Z7537,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4543,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5714,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2628,(R Z6624 u104 104),Z2628,Z2628⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z1017 92),Z5313,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u98 Z1847 98),Z5861,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2784,(R Z6848 u104 104),Z2784,Z2784⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1222 u8 8),Z5510,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6164,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u106 Z2992 106),(R Z7269 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4410,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 Z1454 92),Z5622,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3182 u64 64),(R Z7572 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z904,Z4579,Z904,Z904⟩,⟨(R (R Z1627 u16 16) u28 28),Z5748,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2666,Z6684,Z2666,Z2666⟩,Z3372⟩,⟨⟨(R u93 Z1077 93),Z5381,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u34 34),Z5960,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2820,(R Z6893 u104 104),Z2820,Z2820⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4262,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5540,Z1307,Z1307⟩,⟨(R u109 Z2319 109),Z6220,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,(R Z7339 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u106 Z505 106),Z4458,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1487 93),Z5659,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),(R Z6476 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3245,(R (R Z7661 u88 88) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z936,Z4618,Z936,Z936⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5779,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u113 Z2714 113),Z6743,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3460⟩,⟨⟨Z1119,Z5430,Z1119,Z1119⟩,⟨(R (R u103 Z2025 103) u104 104),Z6016,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2846,Z7004,Z2846,Z2846⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,Z5464,Z1160,Z1160⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6080,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u49 Z2895 49),Z7093,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,Z4327,Z244,Z244⟩,⟨Z1376,Z5580,Z1376,Z1376⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6352,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3051,(R Z7503 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4518,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5698,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2591 49),Z6594,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3305,(R Z7774 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z992,Z4707,Z992,Z992⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨Z2772,(R Z6810 u104 104),Z2772,Z2772⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z5497,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨Z2976,(R Z7207 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),Z4366,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 Z1396 92),Z5606,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u44 Z2440 44),Z6396,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u92 Z3096 92),(R Z7542 u104 104),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5721,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2648,Z6656,Z2648,Z2648⟩,⟨Z3327,Z7846,Z3327,Z3327⟩⟩,⟨⟨(R u92 Z1024 92),Z5322,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5865,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2791,Z6853,Z2791,Z2791⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5518,Z1254,Z1254⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6178,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3003,Z7311,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5640,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3205,Z7602,Z3205,Z3205⟩⟩,⟨⟨Z908,Z4587,Z908,Z908⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5752,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2672,Z6692,Z2672,Z2672⟩,Z3384⟩,⟨⟨Z1095,Z5404,Z1095,Z1095⟩,⟨(R u98 Z1967 98),Z5980,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u103 Z2827 103),Z6946,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3616⟩⟩,⟨⟨⟨Z139,Z4274,Z139,Z139⟩,⟨(R Z1328 u28 28),Z5546,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3032,(R Z7371 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4466,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1492 93),Z5666,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2553 113),(R Z6484 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3261,(R (R Z7665 u88 88) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z959,Z4679,Z959,Z959⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5783,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2731,Z6758,Z2731,Z2731⟩,Z3465⟩,⟨⟨Z1128,Z5440,Z1128,Z1128⟩,⟨(R u103 Z2029 103),(R Z6026 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2853,Z7029,Z2853,Z2853⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,Z5470,Z1169,Z1169⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6088,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u113 Z2939 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4335,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1382 u28 28),Z5584,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2385 45),Z6368,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u44 Z3060 44),(R Z7508 u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4531,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5702,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),(R Z6606 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3309,(R Z7796 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z999,Z4715,Z999,Z999⟩,⟨(R u44 Z1826 44),Z5853,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2776,(R Z6817 u64 64),Z2776,Z2776⟩,Z3536⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3857,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1205,Z5501,Z1205,Z1205⟩,⟨(R Z2239 u108 108),Z6146,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2983,(R Z7219 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z332 72),Z4378,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1440 92),Z5612,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6404 u88 88),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7552,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4565,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2652,Z6666,Z2652,Z2652⟩,Z3337⟩,⟨⟨Z1031,Z5347,Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z5869,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2805,(R Z6860 u104 104),Z2805,Z2805⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,Z5528,Z1278,Z1278⟩,⟨(R u45 Z2304 45),(R Z6188 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3009,Z7318,Z3009,Z3009⟩⟩,⟨⟨Z455,Z4434,Z455,Z455⟩,⟨(R u29 Z1469 29),Z5644,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6458 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3209,(R (R Z7611 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z925,Z4602,Z925,Z925⟩,⟨(R u92 Z1645 92),Z5758,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2676,Z6704,Z2676,Z2676⟩,Z3433⟩,⟨⟨Z1106,Z5409,Z1106,Z1106⟩,⟨(R u103 Z2015 103),Z5996,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2831,Z6953,Z2831,Z2831⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4290,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1335 92),Z5550,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,(R Z7387 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u15 Z524 15),Z4479,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1496 93),Z5670,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3293,(R Z7675 u88 88),Z3293,Z3293⟩⟩,⟨⟨Z968,Z4686,Z968,Z968⟩,⟨(R Z1787 u39 39),Z5787,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2749,Z6770,Z2749,Z2749⟩,Z3491⟩,⟨⟨Z1140,Z5449,Z1140,Z1140⟩,⟨Z2047,Z6038,Z2047,Z2047⟩,⟨(R Z2865 u64 64),Z7055,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1187,Z5476,Z1187,Z1187⟩,⟨(R u44 Z2198 44),Z6096,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2953,(R Z7149 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z276 72),Z4350,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 Z1388 92),Z5593,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6380,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3080,(R Z7531 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4538,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1535 93),Z5708,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2615 113),(R Z6612 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3313,(R Z7806 u104 104),Z3313,Z3313⟩⟩,⟨⟨Z1008,Z4726,Z1008,Z1008⟩,⟨(R u44 Z1836 44),Z5857,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,(R Z6824 u88 88),Z2780,Z2780⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,Z5505,Z1212,Z1212⟩,⟨(R u44 Z2248 44),Z6154,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u106 Z2988 106),(R (R Z7237 u64 64) u88 88),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u103 Z345 103),Z4387,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u92 Z1446 92),Z5616,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7559,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4570,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5743,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2660,Z6674,Z2660,Z2660⟩,Z3352⟩,⟨⟨(R u29 Z1044 29),Z5377,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5935,Z1924,Z1924⟩,⟨(R u103 Z2816 103),Z6874,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5533,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),Z6210,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3017,(R Z7331 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4450,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5649,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2526 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R (R Z7652 u88 88) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z931,Z4610,Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5775,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,(R Z6719 u88 88),Z2680,Z2680⟩,Z3454⟩,⟨⟨Z1114,Z5421,Z1114,Z1114⟩,⟨(R u103 Z2021 103),Z6008,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R (R Z6974 u88 88) u104 104),Z2840,Z2840⟩,Z3649⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4298,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u92 Z1346 92),Z5572,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6270,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3043,Z7492,Z3043,Z3043⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4495,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1500,Z5676,Z1500,Z1500⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3297,(R (R Z7681 u64 64) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z980,Z4694,Z980,Z980⟩,⟨(R u103 Z1796 103),Z5805,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2757,(R Z6778 u64 64),Z2757,Z2757⟩,Z3500⟩,⟨⟨(R Z1144 u88 88),Z5454,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2056 u8 8),Z6052,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2877,(R Z7067 u64 64),Z2877,Z2877⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1154,Z5461,Z1154,Z1154⟩,⟨(R u109 Z2121 109),(R Z6070 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7089,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨(R u109 Z2357 109),Z6288,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3048,Z7498,Z3048,Z3048⟩⟩,⟨⟨(R u12 Z567 12),Z4514,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5695,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3302,(R Z7771 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z988,Z4702,Z988,Z988⟩,⟨(R u103 Z1808 103),Z5810,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2769,(R Z6805 u64 64),Z2769,Z2769⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),Z5494,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R Z2971 u42 42),Z7202,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z298 u78 78),Z4359,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1393 92),Z5603,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2420 109),Z6390,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3089,(R Z7538 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4546,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1557 29),Z5715,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2645,(R (R Z6626 u64 64) u104 104),Z2645,Z2645⟩,⟨Z3320,Z7835,Z3320,Z3320⟩⟩,⟨⟨Z1018,Z5317,Z1018,Z1018⟩,⟨(R u98 Z1848 98),Z5862,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2785,Z6850,Z2785,Z2785⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1223,Z5511,Z1223,Z1223⟩,⟨(R u44 Z2259 44),(R Z6166 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2994,Z7285,Z2994,Z2994⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4414,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u92 Z1457 92),Z5624,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3183,(R Z7573 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z905,Z4582,Z905,Z905⟩,⟨(R (R Z1628 u28 28) u64 64),Z5749,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2667,(R Z6686 u64 64),Z2667,Z2667⟩,Z3373⟩,⟨⟨(R u93 Z1082 93),Z5385,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1949 u34 34),Z5974,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u103 Z2821 103),(R Z6909 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4266,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,Z5541,Z1315,Z1315⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,(R (R Z7342 u64 64) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4459,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),Z5661,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),(R Z6478 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3258,(R (R Z7662 u88 88) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z941,Z4619,Z941,Z941⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5780,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2719 113),(R Z6752 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3462⟩,⟨⟨Z1120,Z5431,Z1120,Z1120⟩,⟨(R (R u103 Z2026 103) u104 104),Z6018,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2847,(R Z7010 u104 104),Z2847,Z2847⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z5467,Z1161,Z1161⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6082,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u113 Z2921 113),(R Z7094 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨Z1378,Z5581,Z1378,Z1378⟩,⟨(R u109 Z2363 109),(R Z6354 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,(R (R Z7504 u88 88) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4519,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5699,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3306,Z7789,Z3306,Z3306⟩⟩,⟨⟨Z993,Z4710,Z993,Z993⟩,⟨(R u44 Z1823 44),Z5814,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2773,Z6812,Z2773,Z2773⟩,Z3530⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3854,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z1200,Z5498,Z1200,Z1200⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z2978 106),Z7210,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4367,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1402,Z5607,Z1402,Z1402⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3099 u108 108),(R Z7543 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5722,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2649,Z6658,Z2649,Z2649⟩,⟨Z3333,(R Z7848 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨Z2794,(R Z6857 u104 104),Z2794,Z2794⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5520,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6182,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3004,(R Z7312 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5641,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3206,(R Z7606 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z920,Z4597,Z920,Z920⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5755,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2673,Z6694,Z2673,Z2673⟩,Z3385⟩,⟨⟨Z1096,Z5405,Z1096,Z1096⟩,⟨(R u98 Z1968 98),(R Z5982 u88 88),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2828,(R Z6947 u88 88),Z2828,Z2828⟩,Z3617⟩⟩,⟨⟨⟨Z141,Z4275,Z141,Z141⟩,⟨(R Z1329 u28 28),Z5547,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2324 109),Z6244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3033,(R Z7374 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4467,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1493 93),Z5667,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6486 u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3263,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z960,Z4681,Z960,Z960⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5784,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2734,Z6759,Z2734,Z2734⟩,Z3467⟩,⟨⟨Z1131,Z5441,Z1131,Z1131⟩,⟨Z2041,(R Z6028 u64 64),Z2041,Z2041⟩,⟨Z2856,Z7039,Z2856,Z2856⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,Z5471,Z1170,Z1170⟩,⟨(R (R u106 Z2185 106) u108 108),Z6090,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2942,(R (R Z7117 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z265 14),Z4345,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1383 u28 28),Z5585,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6370 u104 104),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u44 Z3066 44),(R Z7509 u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4534,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1530 93),Z5703,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2612 113),(R Z6607 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3310,(R Z7803 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z1001,Z4719,Z1001,Z1001⟩,⟨(R u44 Z1827 44),Z5854,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2777,(R Z6820 u88 88),Z2777,Z2777⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,Z5502,Z1206,Z1206⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z2984 106),(R Z7226 u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4382,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u92 Z1441 92),Z5613,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7553,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4566,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5740,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2653,Z6668,Z2653,Z2653⟩,Z3339⟩,⟨⟨(R u92 Z1035 92),Z5358,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5870,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2809,(R Z6861 u104 104),Z2809,Z2809⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z5529,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6198,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3011,(R Z7320 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z459,Z4435,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5645,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2522,(R Z6460 u88 88),Z2522,Z2522⟩,⟨Z3211,Z7618,Z3211,Z3211⟩⟩,⟨⟨Z926,Z4603,Z926,Z926⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5759,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2677,(R Z6706 u64 64),Z2677,Z2677⟩,Z3434⟩,⟨⟨Z1107,Z5410,Z1107,Z1107⟩,⟨(R u103 Z2016 103),(R Z5998 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),Z6957,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4293,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 Z1336 92),Z5554,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨Z3038,Z7390,Z3038,Z3038⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1497 93),Z5671,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6570 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3294,(R (R Z7677 u64 64) u88 88),Z3294,Z3294⟩⟩,⟨⟨Z969,Z4687,Z969,Z969⟩,⟨(R Z1788 u39 39),Z5788,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2750,(R Z6771 u104 104),Z2750,Z2750⟩,Z3493⟩,⟨⟨Z1141,Z5450,Z1141,Z1141⟩,⟨(R (R Z2052 u8 8) u39 39),Z6046,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2867,(R Z7056 u88 88),Z2867,Z2867⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3818,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1190,Z5477,Z1190,Z1190⟩,⟨(R u44 Z2199 44),(R Z6100 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2957,(R (R Z7151 u64 64) u104 104),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z277 72),Z4351,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 Z1389 92),Z5595,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u92 Z3082 92),Z7533,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4539,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1553,Z5711,Z1553,Z1553⟩,⟨(R u113 Z2616 113),(R Z6614 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3316,(R Z7808 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R Z1010 u28 28),Z4727,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1837,Z5858,Z1837,Z1837⟩,⟨Z2781,(R Z6825 u88 88),Z2781,Z2781⟩,Z3546⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1214,Z5506,Z1214,Z1214⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6156,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u106 Z2989 106),(R Z7257 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4398,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u92 Z1448 92),Z5619,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R Z7560 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z894,Z4571,Z894,Z894⟩,⟨(R u93 Z1594 93),Z5744,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2661,Z6676,Z2661,Z2661⟩,Z3353⟩,⟨⟨(R u29 Z1057 29),Z5378,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨Z2817,Z6876,Z2817,Z2817⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,(R Z7334 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4451,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2527 49),(R Z6470 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R Z7655 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z932,Z4611,Z932,Z932⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5776,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2682 49),(R Z6723 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3455⟩,⟨⟨Z1116,Z5426,Z1116,Z1116⟩,⟨(R u103 Z2022 103),Z6010,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,(R Z6976 u88 88),Z2841,Z2841⟩,Z3651⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4302,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u92 Z1347 92),Z5573,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2337 45),Z6272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3044,(R Z7493 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4502,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),Z5677,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3298,(R Z7682 u88 88),Z3298,Z3298⟩⟩,⟨⟨Z983,Z4695,Z983,Z983⟩,⟨(R u103 Z1797 103),Z5806,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2762,(R Z6794 u88 88),Z2762,Z2762⟩,Z3501⟩,⟨⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6054 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2887 u104 104),Z7082,(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33784 ok33784)
