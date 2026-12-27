import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172035) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 963857187447930910) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 16846225512) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 7674737338654227218470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 110512261111941) (lf 138546787237955) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 918829989012013102) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 8781541999571487998020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429659287) (lf 112161863598126) (lf 14429659287) (lf 14429659287)) (node (lf 516139) (lf 9127026696) (lf 516139) (lf 516139)) (node (lf 6375989279) (lf 8707745986390446866446) (lf 6375989279) (lf 6375989279)) (node (lf 3440961) (lf 1153052362060709992) (lf 3440961) (lf 3440961))) (node (node (lf 88255274378863047984037892) (lf 6420241640352802766872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1130511269615927332) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 140749836845088) (lf 7986798631) (lf 7986798631)) (lf 3244399))) (node (node (node (lf 1089541) (lf 810734798842003486) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 7527136365566029725736) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 140754334679156) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 1098979471933243440) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797121270128132100) (lf 105563317338136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 7527172400960118521908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 9002902895471056437256) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 1153051260133146692) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 109964048269376) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575925) (lf 16845471756) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 828743699055116308) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375437)) (node (node (lf 10847144907794593103878) (lf 864774696573861912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878448541828) (lf 1130534359494672422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161833) (lf 16509747232) (lf 7584161833) (lf 7584161833)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 94568939651116) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 1134999473396285480) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 1153003977105915912) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576181) (lf 1062977062656868400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667109314694) (lf 10603839518) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989974287270054) (lf 1135012667536048192) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810643) (lf 82472767504396) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 127557308317776) (lf 3490073) (lf 3490073))) (node (node (lf 12617678988) (lf 13690896460) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851)) (lf 3473749)) (node (node (lf 31338833174537) (lf 1134990677303492632) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 1130517868027969592) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1062939679261065252) (lf 1941613) (lf 1941613)) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 109956397858883) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605737) (lf 900814488709169196) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292552) (lf 7674593206973476683784) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986815033) (lf 8560226100085774745656) (lf 7986815033) (lf 7986815033))) (node (node (lf 12147925125) (lf 11275206696) (lf 12147925125) (lf 12147925125)) (node (lf 11511056563710483300376) (lf 117655261069390) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389369933) (lf 9529720846) (lf 8389369933) (lf 8389369933)) (node (lf 3457325) (lf 134155988795496) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238779568160) (lf 137999849668640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 17181098006) (lf 15638241477) (lf 15638241477)) (lf 3473761)) (node (node (lf 101716168335497) (lf 7527136360068471586846) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 140754334285892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 8707908128071660404772) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 12885450816)))) (node (node (node (node (lf 1106053) (lf 1597552) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 16846323828) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946281) (lf 8707800042780114944038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900812293645844612) (lf 138546787287107) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973740197) (lf 95665028448302) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 7305793433487435923464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652382) (lf 8707800059272789360708) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10671546503) (lf 123156980039726) (lf 10671546503) (lf 10671546503)) (node (lf 1564861) (lf 1130534357481406472) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8781587005880947834894) (lf 14967038111) (lf 14967038111)) (lf 3547567)) (node (node (lf 99517145063557) (lf 774702704428941336) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 1130533259848810532) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 140750642249760) (lf 15638257863) (lf 15638257863)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 963857187447791646) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 900812289685913640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 6051171642093026263048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 936857579513495600) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472325) (lf 10201235480) (lf 13758472325) (lf 13758472325)) (node (lf 16577405107) (lf 9298059832039456702516) (lf 16577405107) (lf 16577405107)) (node (lf 1108007568553951382) (lf 8781587002582412951560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 8781587036667273412678) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598996) (lf 117660629778496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107765) (lf 1130537656284774412) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1153022669609173012) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 11745419399) (lf 9298023787849274884120) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 138001863180336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474212521) (lf 140753326932000) (lf 128108474212521) (lf 128108474212521)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 864786790262095907) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 7379481350381815316524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554908754100) (lf 1099008059235991600) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 3422740499) (lf 10604118046) (lf 3422740499) (lf 3422740499)) (node (lf 1107989973884518550) (lf 9298077857433082495048) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827019) (lf 936825693676109836) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 135253889826896) (lf 3473695) (lf 3473695))) (node (node (lf 120958896734348) (lf 138552156323916) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228243487) (lf 1130517865612050452) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 8781478923887937257494) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 26940786647049) (lf 7084324430306089467934) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 1130534360702631992) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564993069) (lf 101166076067876) (lf 59930564993069) (lf 59930564993069)) (lf 13087604776))) (node (node (node (lf 13355835527) (lf 1135017068199903304) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126824) (lf 7379562416274619760686) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027423944) (lf 1153012773199069192) (lf 14027423944) (lf 14027423944)) (node (lf 206716105719864) (lf 127555697705016) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 17044108140551) (lf 105564659515436) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953526441) (lf 138005084799003) (lf 12953526441) (lf 12953526441)) (node (lf 16980353229) (lf 7231862345302922264590) (lf 16980353229) (lf 16980353229)) (node (lf 3178801) (lf 134156257230956) (lf 3178801) (lf 3178801))) (node (node (lf 1297089473536073752) (lf 6346391613663047041048) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 106115624304824) (lf 138002668584992) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 11006148640) (lf 15906676901) (lf 15906676901)) (lf 3162467)) (node (node (lf 128105521160357) (lf 864777997390446622) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 1130531063107223622) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 891803990382477350) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 13423370312)))) (node (node (node (node (lf 1138823) (lf 711652308504789016) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 783718701655769128) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 1130534363923857512) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913457) (lf 134151559610406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9597722763) (lf 138549404860528) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 963865985285799982) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 8707745983091911983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224555201) (lf 127556503011396) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7895918115861830975622) (lf 109963242962996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 137998104789004) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600452128) (lf 130851414065166) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 7084333434206809341976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 137999849750566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 13959299104) (lf 16040911015) (lf 16040911015)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 918841537642201128) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 918826688598081576) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 8559928836122088685576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1044949469739221040) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794827) (lf 138548666662936) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577405095) (lf 918839882334961728) (lf 16577405095) (lf 16577405095)) (node (lf 778333) (lf 129751499767816) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 129755660517446) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462601) (lf 112163608428616) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581245) (lf 1130494775464869902) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 1153030366190682132) (lf 1876131) (lf 1876131)) (lf 3490127)) (node (node (lf 1384489) (lf 963853888912998424) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 138004279394352) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541313192) (lf 747687701318516772) (lf 128108541313192) (lf 128108541313192)) (lf 3441023))) (node (node (node (lf 1543626759) (lf 107214463991860) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 8264925065921484406828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 90169080578056) (lf 53331750412365) (lf 53331750412365)) (node (lf 974963) (lf 140753863868464) (lf 974963) (lf 974963))) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 112157702864972) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 8707800028486463782924) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 1153049061915164752) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798350) (lf 917582) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 1130534358286712852) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 114359276273686) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 57727112224777) (lf 783713201815928862) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1130517868833275972) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 107763145932836) (lf 62129722466349) (lf 62129722466349)) (lf 11678277678))) (node (node (node (lf 40134926082057) (lf 1008918473160097859) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920812058490978322) (lf 8265006131814288850990) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5839167571) (lf 9127198728) (lf 5839167571) (lf 5839167571)) (node (lf 2056427) (lf 135252279214136) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 11543412780) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 137997836353544) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 91268994875406) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 135255903092846) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 711652309242986520) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 138004547862560) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 140748628738080) (lf 1892455) (lf 1892455)) (lf 3178857)) (node (node (lf 1044928033423917192) (lf 918821190637289502) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 1130538759688732742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584210991) (lf 1071947978161651750) (lf 7584210991) (lf 7584210991)) (lf 639043)))) (node (node (node (node (lf 1204363) (lf 1008889885857701912) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 7527082322370501181480) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1130534364192292972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 936849882931986480) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 92369177608216) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 864790089736650804) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 7674737322161552801800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248813248) (lf 135253084520516) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759301653) (lf 117659824472116) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 1130504670935449612) (lf 2056371) (lf 2056371)) (node (lf 141302345474257) (lf 82473304375316) (lf 141302345474257) (lf 141302345474257)) (lf 3293511)) (node (node (lf 10846892702916925472774) (lf 783709905562746904) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878649893058) (lf 1130517866820010022) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 15570108448) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 810742501865848876) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 92366493564968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 1153002877594271752) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566549) (lf 15972810800) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938911371) (lf 98966650126366) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819161239) (lf 105560633098304) (lf 12819161239) (lf 12819161239)) (node (lf 778315) (lf 17180983304) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 17181491270) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640520) (lf 123158724870216) (lf 101165338640520) (lf 101165338640520)) (node (lf 16980091061) (lf 1130517865209397262) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 1153052356423565332) (lf 1892515) (lf 1892515)) (lf 3195219)) (node (node (lf 57727112241189) (lf 1134990677303263256) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 138005219033136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 1153012775078117412) (lf 15906726059) (lf 15906726059)) (lf 107213658325027))) (node (node (node (lf 4764917767) (lf 1135014320561684532) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 1153011673687425032) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 7674737348549831868472) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876947) (lf 11274928168) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 1135019264605585484) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 7231799294908138962958) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 1153052360450097232) (lf 3211559) (lf 3211559))) (node (node (lf 122058542669974) (lf 917588) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 16845553686) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 129752439291926) (lf 6778560549) (lf 6778560549)) (lf 3318163)) (node (node (lf 57728185999369) (lf 9297942726354516951070) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 1130533261996294212) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639725) (lf 127554355527716) (lf 139104127639725) (lf 139104127639725)) (lf 12080144436))) (node (node (node (lf 92919001325703) (lf 1135019264605519939) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466515) (lf 900815590502498350) (lf 1466515) (lf 1466515)) (node (lf 16309215443) (lf 140746615554056) (lf 16309215443) (lf 16309215443)) (node (lf 1711436585662906428) (lf 7674737355146901635140) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10671562903) (lf 138550008840236) (lf 10671562903) (lf 10671562903)) (node (lf 516157) (lf 1130504670667014152) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 1044913185855242254) (lf 6376054863) (lf 6376054863)) (node (lf 3522875) (lf 17181884534) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 17180131355) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 135247849455648) (lf 7986864231) (lf 7986864231)) (lf 3342697)) (node (node (lf 1400875) (lf 9298077834343338311710) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130533262801600592) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 8560118003799113007142) (lf 7449731119) (lf 7449731119)) (lf 1597524))))) (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 86868935475230) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 16846258284) (lf 13758980235) (lf 13758980235)) (node (lf 16040935598) (lf 108862791794726) (lf 16040935598) (lf 16040935598))) (node (node (lf 110512261243017) (lf 117653516222531) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 9298077843139431333934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879364) (lf 8707691939896383438856) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445872513900345000124) (lf 9002902928456405270596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546515) (lf 11677581358) (lf 10671546515) (lf 10671546515)) (node (lf 516123) (lf 16845438984) (lf 516123) (lf 516123)) (node (lf 778271) (lf 108861181181966) (lf 778271) (lf 778271)) (node (lf 3473729) (lf 1153052362329145452) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414891845003001860) (lf 6641602569237720039448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 1130512369127571492) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 13153894432) (lf 6912794663) (lf 6912794663)) (lf 3309935))) (node (node (node (lf 872488965) (lf 900827138461597726) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 8265006128515753967656) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 6124949611188743929864) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 140749836845104) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11610988683) (lf 109961363914776) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 900818886755680308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 114358336749576) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 114362497499206) (lf 3416479) (lf 3416479))) (node (node (lf 31338296188949) (lf 112163071557696) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362575917) (lf 1130531059214909452) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668560) (lf 9932505108) (lf 140752589668560) (lf 140752589668560)) (lf 3391821)) (node (node (lf 11745435815) (lf 864774696976515096) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1130537658029604902) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 2097184) (lf 62129453998121) (lf 62129453998121)) (lf 3441021))) (node (node (node (lf 13221666949) (lf 107213927350316) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 963862686750916648) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 9127067656) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461493) (lf 1071984262045827120) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95668115988618) (lf 10603888670) (lf 95668115988618) (lf 95668115988618)) (node (lf 1107989974287270038) (lf 918844280381472840) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810635) (lf 140746883858444) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 129756331606096) (lf 3359007) (lf 3359007))) (node (node (lf 14765162636) (lf 117661435084876) (lf 14765162636) (lf 14765162636)) (node (lf 4362592303) (lf 1130504671472320532) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819)) (lf 3490133)) (node (node (lf 57728185999399) (lf 6420223629252828135454) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 16845832248) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 1071946878650023972) (lf 68727060930667) (lf 68727060930667)) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 109964249645128) (lf 13355786375) (lf 13355786375)) (node (lf 62125695672361) (lf 900814490990870572) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716465226540220488) (lf 91268592222216) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7852597305) (lf 8707800052675719594040) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 138549740404776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526453) (lf 123152819290190) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1071934784021987342) (lf 15101305037) (lf 15101305037)) (node (lf 3506477) (lf 135255500439656) (lf 3506477) (lf 3506477))) (node (node (lf 53330676293663) (lf 15033303136) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779502624) (lf 16844718112) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638241445) (lf 90163174998048) (lf 15638241445) (lf 15638241445)) (lf 3490145)) (node (node (lf 128105521160359) (lf 864777995108745246) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 1130517868967493702) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 1153051257985663012) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13087801408)))) (node (node (node (node (lf 1138821) (lf 16912769148) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 7379472340983537303592) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 16846340214) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946257) (lf 1153035864956862502) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900812294652502150) (lf 138551552344148) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716973740181) (lf 1135002771931119662) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509764628) (lf 7674728314962298044424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 210014640521278) (lf 8781587035567761784900) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171532423) (lf 11677859886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1153035863346249742) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 125906229469349) (lf 7895981166252251250712) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412128261) (lf 1130534359360454692) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 13288128544) (lf 15638257831) (lf 15638257831)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 86868935335966) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 900812290088566824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 6124958618387998687240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 13288128560) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758734477) (lf 117657945423896) (lf 13758734477) (lf 13758734477)) (node (lf 12819308711) (lf 1135006070466002996) (lf 12819308711) (lf 12819308711)) (node (lf 1108003719927611542) (lf 9002947931467330224136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 9002947965552190685254) (lf 3383707) (lf 3383707))) (node (node (lf 10330428900450345582600) (lf 123158187999296) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107757) (lf 1130538755796418572) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349)) (lf 3359055)) (node (node (lf 15503581351) (lf 918817892102406168) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 138001997414448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1108016358136594464) (lf 128108541542600) (lf 128108541542600)) (lf 3359103))) (node (node (node (lf 1543577607) (lf 900827139535339566) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 7527055302971760164908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 738665108900970504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706416615604) (lf 140753326932016) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 109958679609416) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 9395634188) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 17181573200) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 688206) (lf 1302559) (lf 1302559)) (node (lf 516143) (lf 16845537300) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1153022669743390742) (lf 7852597349) (lf 7852597349)) (lf 3473751)) (node (node (lf 57727649128485) (lf 7379472335485979164702) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 1130537659237564472) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662989) (lf 8560118002699601379364) (lf 62129722662989) (lf 62129722662989)) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 1135017070347386952) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333678120) (lf 7527136368864564609070) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15034097868) (lf 828737101985349640) (lf 15034097868) (lf 15034097868)) (node (lf 206715971502136) (lf 129754720993336) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836387863) (lf 109962706092076) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 1130480481410842632) (lf 12953526425) (lf 12953526425)) (node (lf 1810637) (lf 90169483231246) (lf 1810637) (lf 1810637)) (node (lf 3244337) (lf 135255768875116) (lf 3244337) (lf 3244337))) (node (node (lf 303139) (lf 6420178589958019465240) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 262171) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 140748494503968) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 128104447385737) (lf 9298023791147809767454) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1130533262130511942) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 936839987327270950) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 13691543628)))) (node (node (node (node (lf 1204359) (lf 783709901133471768) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 9297942731852075089960) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1130537662458789992) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856716849) (lf 17181229094) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11476770955) (lf 138546787516483) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 1008901981559586862) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 8781532959386884407304) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249042656) (lf 129755526299716) (lf 17249042656) (lf 17249042656))) (node (node (lf 1253401) (lf 112162266251316) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1130493675819008012) (lf 1564843) (lf 1564843)) (node (lf 1585320401457250336) (lf 134149948997646) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342661)) (node (node (lf 8412490009117514285188) (lf 7527055291976643887128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 1130504672680280102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1062963868517138464) (lf 16577781959) (lf 16577781959)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 107213658914856) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 918826690477129768) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 8707502788712033533960) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 1062963868517138480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43432789794823) (lf 92369580261406) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577405079) (lf 918839882737614912) (lf 16577405079) (lf 16577405079)) (node (lf 761939) (lf 130851011411976) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217))) (node (node (lf 101715094446217) (lf 13422411848) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 137998239137806) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 127553281785876) (lf 1925351) (lf 1925351)) (lf 3539279)) (node (node (lf 26940786663461) (lf 83570400542744) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007083520135) (lf 138004547862576) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108407095464) (lf 6789149506826970382372) (lf 128108407095464) (lf 128108407095464)) (lf 3473791))) (node (node (node (lf 2617368583) (lf 1008905279020490804) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 783720900679024684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 8560027915313891016712) (lf 62127843434573) (lf 62127843434573)) (node (lf 974951) (lf 7674728341350577111096) (lf 974951) (lf 974951))) (node (node (lf 945853788350218387) (lf 105564391079976) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638497305) (lf 963882476215369804) (lf 31339638497305) (lf 31339638497305)) (node (lf 1126021967398977738) (lf 129751768203276) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3227941) (lf 8781713142954398154832) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572064459407374) (lf 16912449614) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 1130537656821645332) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 8781587010278994346006) (lf 7315693605) (lf 7315693605)) (lf 3440987)) (node (node (lf 31339370061833) (lf 783713202218582046) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874249) (lf 13153894427) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 108862657576996) (lf 68726792233005) (lf 68726792233005)) (lf 11677491246))) (node (node (node (lf 9740061028098481635332) (lf 112161125695564) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1482931) (lf 9298023799943902789678) (lf 1482931) (lf 1482931)) (node (lf 7718215763) (lf 1044909887320358920) (lf 7718215763) (lf 7718215763)) (node (lf 2072701) (lf 8781695115361749106744) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 117659287601196) (lf 10268893331) (lf 10268893331)) (node (lf 101716973658265) (lf 1130493675550572552) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338127) (lf 8560036925811680657422) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 17181818990) (lf 3522869) (lf 3522869))) (node (node (lf 1351843) (lf 711652309645639704) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 138004682096672) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 101158828245024) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 8560118005452542083208) (lf 918821191039942686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044945627757707400) (lf 140754334302278) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856700463) (lf 140748628820006) (lf 62129856700463) (lf 62129856700463)) (lf 1597518)))) (node (node (node (node (lf 1597579) (lf 83570400190488) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 810740297540993064) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 1130537662727225452) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 1044936275599491120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 909820592747806859) (lf 94568200896536) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322458773) (lf 864790090139303988) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 108860778528776) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 17181474884) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 123157382692916) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056363) (lf 1130511268005314572) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 1153003977911222292) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 10847144907794660253730) (lf 9297942723055982067736) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 918844288368394372) (lf 16845684774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161895) (lf 15838576672) (lf 7584161895) (lf 7584161895)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 900827139401121836) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 1134999473396236328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 675614714117668872) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566517) (lf 16375513136) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454247) (lf 1135012667535769664) (lf 16577454247) (lf 16577454247)) (node (lf 680011) (lf 8707908112678497615880) (lf 680011) (lf 680011)) (node (lf 3211543) (lf 8707908146763358076998) (lf 3211543) (lf 3211543))) (node (node (lf 253979) (lf 13422690376) (lf 253979) (lf 253979)) (node (lf 1548461) (lf 1130531059349127182) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 10066591766) (lf 1990891) (lf 1990891)) (lf 3375445)) (node (node (lf 31339370061863) (lf 963853890657894424) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466154191170060422) (lf 17181925424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 828752495148138532) (lf 16040943819) (lf 16040943819)) (lf 10200834072))) (node (node (node (lf 4765048839) (lf 105558753960000) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622121) (lf 864785691690139692) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418185) (lf 747672308155727880) (lf 62127843418185) (lf 62127843418185)) (node (lf 135805928259798) (lf 108863999754296) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147925139) (lf 11274977320) (lf 12147925139) (lf 12147925139)) (node (lf 4362543145) (lf 963882477960216652) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 82472901722126) (lf 8389402717) (lf 8389402717)) (node (lf 3309863) (lf 1153055658985029712) (lf 3309863) (lf 3309863))) (node (node (lf 122058542669966) (lf 16912449620) (lf 122058542669966) (lf 122058542669966)) (node (lf 1581121) (lf 1130531059885998102) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304034852) (lf 130851950936086) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375457)) (node (node (lf 101716168335525) (lf 7084360459103108497438) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 1130534361507938372) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605)) (lf 13087703092))) (node (node (node (lf 110511187370119) (lf 117653516173379) (lf 110511187370119) (lf 110511187370119)) (node (lf 1990835) (lf 918829986730311726) (lf 1990835) (lf 1990835)) (node (lf 14430134419) (lf 7305739390291907379208) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585126035516) (lf 108864805060676) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118208171548823) (lf 98967723868206) (lf 118208171548823) (lf 118208171548823)) (node (lf 499763) (lf 1130511267736879112) (lf 499763) (lf 499763)) (node (lf 778327) (lf 1071934784022118414) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 6346436649659320827928) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 17181925408) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 17180262432) (lf 7449927751) (lf 7449927751)) (lf 3178861)) (node (node (lf 3154485291) (lf 963857187447881758) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1130534362313244752) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 107763280150566) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14362001475))))) (node (node (node (node (node (lf 286731) (lf 1335408) (lf 286731) (lf 286731)) (node (lf 15771984011) (lf 1134993975838146590) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 15972810779) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 114360350015526) (lf 16040902830) (lf 16040902830))) (node (node (lf 756688309476966532) (lf 123151745450051) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568025198314593337364) (lf 963865983540903982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200348022960848916) (lf 8781478916191355863048) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445872513899808129212) (lf 114362363281476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 11677630510) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 1130531058946473992) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 114358739402766) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 1153055660864077932) (lf 3506497) (lf 3506497))) (node (node (lf 99517413531813) (lf 7084324427007554584600) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 16845668388) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1062957271447273504) (lf 16040927463) (lf 16040927463)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 918821190502998046) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9298023796645367906344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 76974940848136) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 936856480001851440) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13758472331) (lf 112160387203096) (lf 13758472331) (lf 13758472331)) (node (lf 12416606375) (lf 900818887158333492) (lf 12416606375) (lf 12416606375)) (node (lf 1108007568553951430) (lf 8560226073697495678984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 31337759285257) (lf 12885540928) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 1130533258238197772) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652176) (lf 140747420860436) (lf 140752589652176) (lf 140752589652176)) (lf 3440973)) (node (node (lf 96218610196615) (lf 7896071238244798824472) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 1130538757541249062) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047028777) (lf 140753058463776) (lf 7047028777) (lf 7047028777)) (lf 3473789))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 1008898683024703528) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 1071931485487104008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554908754148) (lf 140753058463792) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 95668115988614) (lf 117658348077086) (lf 95668115988614) (lf 95668115988614)) (node (lf 1107986675349635222) (lf 918844280784126024) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 130855843250256) (lf 3408159) (lf 3408159))) (node (node (lf 14765490324) (lf 123158993305676) (lf 14765490324) (lf 14765490324)) (node (lf 4362592287) (lf 1130511268542185492) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 10066722838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1130531062167699512) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 140748494602276) (lf 62129722712141) (lf 62129722712141)) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 109964249694280) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446957) (lf 9298059827641410191404) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 8560036922513145774088) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 206716105818216) (lf 8781587028970692018232) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1237015) (lf 95669054717996) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1135030259721961556) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 140747018076174) (lf 16980386013) (lf 16980386013)) (node (lf 3457327) (lf 17181769832) (lf 3457327) (lf 3457327))) (node (node (lf 53330676293657) (lf 138553498501216) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238511067168) (lf 138001863180320) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443613413) (lf 828752495148040224) (lf 16443613413) (lf 16443613413)) (lf 3514795)) (node (node (lf 128104447402121) (lf 864777995511398430) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 13288128539) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 1153055656032239652) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 16912449603) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 774711502401011752) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 2097403) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946225) (lf 127554489745446) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900812294652502148) (lf 1135024762163740739) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702322573461) (lf 1008901980485746734) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 210014103650366) (lf 9002947964452679057476) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429708439) (lf 138550143057966) (lf 14429708439) (lf 14429708439)) (node (lf 1548459) (lf 1130538755527983112) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 127552879132686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 99517413499013) (lf 774702706307989528) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021381) (lf 1130537657895387172) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 1071965570347876384) (lf 16577847527) (lf 16577847527)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1134993975838007326) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 900812291967615016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 639585917098639368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 1044943972181000240) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 123155503644696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454265) (lf 1008905279020630068) (lf 16577454265) (lf 16577454265)) (node (lf 1108007568553853078) (lf 1153035862943596552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 12885819456) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 137998239006734) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1153029266679037972) (lf 1990885) (lf 1990885)) (lf 3408207)) (node (node (lf 15503515783) (lf 918817892505059352) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 138002668585008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 140753461166112) (lf 128108541542568) (lf 128108541542568)) (lf 3383707))) (node (node (node (lf 2617319431) (lf 107214061289518) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 783720898397323308) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 6789140484234552836104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908639412) (lf 1099009158747635760) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 1135017065582329928) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1153030365653811212) (lf 1728715) (lf 1728715)) (node (lf 3244321) (lf 8707908152260916215888) (lf 3244321) (lf 3244321))) (node (node (lf 18144022421519) (lf 14362001486) (lf 18144022421519) (lf 18144022421519)) (node (lf 516127) (lf 1130531059751780372) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 107762206408726) (lf 7047258181) (lf 7047258181)) (lf 3490135)) (node (node (lf 31338833158153) (lf 7084333437505344225310) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 140754334187576) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 8707691955289546227748) (lf 68727060930637) (lf 68727060930637)) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 112155421147203) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661736) (lf 864786791201767470) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15034097864) (lf 891787497708060680) (lf 15034097864) (lf 15034097864)) (node (lf 2072827) (lf 130854232637496) (lf 2072827) (lf 2072827))) (node (node (lf 47830433718279) (lf 112161729380396) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416524441) (lf 1130481580922486792) (lf 12416524441) (lf 12416524441)) (node (lf 2072797) (lf 747675606690611214) (lf 2072797) (lf 2072797)) (node (lf 3195187) (lf 17181802604) (lf 3195187) (lf 3195187))) (node (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 2056224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 882796790993436704) (lf 16443547813) (lf 16443547813)) (lf 3309923)) (node (node (lf 128105521160329) (lf 7527172388865490616350) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747652) (lf 1130534361642156102) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 11140464678) (lf 1957999) (lf 1957999)) (lf 13690830915)))) (node (node (node (node (lf 1335431) (lf 918817891968114712) (lf 1335431) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 7084360464600666636328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 1130538761970434152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 1153051258119880742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 138551552344176) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 1135002771931398190) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996332616565440534) (lf 9002893888271801679880) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249042624) (lf 130855037943876) (lf 17249042624) (lf 17249042624))) (node (node (lf 18143619768341) (lf 12080234548) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056383) (lf 1130494775330652172) (lf 2056383) (lf 2056383)) (node (lf 1585320401323032608) (lf 1153049057485979662) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3162439)) (node (node (lf 8412526037914533249156) (lf 783709903281045528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1130511269750145062) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1071971067906097184) (lf 16577781927) (lf 16577781927)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 1135014319756378152) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 9298077839840896450600) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523139655) (lf 666607514862911496) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 15570108464) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 94568603549726) (lf 43433863667727) (lf 43433863667727)) (node (lf 12013854871) (lf 105558754050112) (lf 12013854871) (lf 12013854871)) (node (lf 761931) (lf 134149546344456) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 134153707094086) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 13422461000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1130511268139532302) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 134150351650836) (lf 1990887) (lf 1990887)) (lf 3178833)) (node (node (lf 31338833174565) (lf 1134990677303214104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 138004682096688) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 91270471270436) (lf 7449976939) (lf 7449976939)) (lf 3506559))) (node (node (node (lf 4764852231) (lf 98966986162228) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365801) (lf 9297942734051098345516) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434569) (lf 8707601867903835865096) (lf 62127843434569) (lf 62127843434569)) (node (lf 974935) (lf 107764488110136) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1008918473160163404) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 9003074071839315427408) (lf 3309861) (lf 3309861))) (node (node (lf 104464276177038) (lf 14362001492) (lf 104464276177038) (lf 104464276177038)) (node (lf 1564847) (lf 1130511268676403222) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1153035863883120662) (lf 7852564549) (lf 7852564549)) (lf 3473755)) (node (node (lf 57728186064937) (lf 8264925058224903012382) (lf 57728186064937) (lf 57728186064937)) (node (lf 12101532530700077023300) (lf 16845930564) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 110016382146554406048989228) (lf 1153030367264423972) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087653934))) (node (node (node (lf 9740205143286557491204) (lf 112163273179212) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 900815588220796974) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 1062924286098276360) (lf 5704933395) (lf 5704933395)) (node (lf 1711436585663037532) (lf 1153049060304551992) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288604825) (lf 1130494775062216712) (lf 106115288604825) (lf 106115288604825)) (node (lf 794719) (lf 828740400520232974) (lf 794719) (lf 794719)) (node (lf 3227961) (lf 135256305746036) (lf 3227961) (lf 3227961))) (node (node (lf 1368227) (lf 7895918115857467949080) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 138005084799008) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 108856349163552) (lf 7047274567) (lf 7047274567)) (lf 3228009)) (node (node (lf 1044936279962468488) (lf 7896125284738862252062) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044949476249747592) (lf 16846028880) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960527) (lf 7305739406784581795878) (lf 7449960527) (lf 7449960527)) (lf 1335380)))) (node (node (node (node (lf 1597587) (lf 83570400452632) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 8264952085320225423400) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1130537662861443182) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510992464) (lf 1062950674377408560) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 95667712540696) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 8265006135112823734324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 8560181037701221892104) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 8707908145663846449220) (lf 3195139) (lf 3195139))) (node (node (lf 31338296188951) (lf 12080513076) (lf 31338296188951) (lf 31338296188951)) (node (lf 1126004373065187498) (lf 1130512367516958732) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709958095056) (lf 9932374036) (lf 123709958095056) (lf 123709958095056)) (lf 3408201)) (node (node (lf 88859811084653856798556166) (lf 7084360455804573614104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1130531060959739942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161893) (lf 15972810784) (lf 7584161893) (lf 7584161893)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 918828892922937388) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122137102) (lf 1008898681950863400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 82472499068936) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852433461) (lf 16509747248) (lf 7852433461) (lf 7852433461))) (node (node (lf 783713206178758790) (lf 109961766567966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577257623) (lf 105560633147456) (lf 16577257623) (lf 16577257623)) (node (lf 12765570287955020955674) (lf 8781695088973470040072) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227927) (lf 8781713137456840015942) (lf 3227927) (lf 3227927))) (node (node (lf 12684796045) (lf 138551887888456) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 1130533258372415502) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 1071939182068498454) (lf 1925315) (lf 1925315)) (lf 3391829)) (node (node (lf 26940786663433) (lf 9298122867041077215256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 1130511270958104632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 11006246948) (lf 16040943787) (lf 16040943787)) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 1135012667535679552) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 8265006130714777223212) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 6789149491433807593480) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913385) (lf 1153030368606601272) (lf 7986913385) (lf 7986913385))) (node (node (lf 10268876933) (lf 117659019165736) (lf 10268876933) (lf 10268876933)) (node (lf 4362543129) (lf 7516880974) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 882783596853854222) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 129757942218856) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552427150) (lf 123159664394326) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35737953509409) (lf 1130534358420930582) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906709733) (lf 134150485868566) (lf 15906709733) (lf 15906709733)) (lf 3408225)) (node (node (lf 92919941079177) (lf 810734799982854174) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1130537660042870852) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 134151425392676) (lf 139104127590573) (lf 139104127590573)) (lf 12885426211))) (node (node (node (lf 110512261111943) (lf 117660831105102) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482805) (lf 918829987132964910) (lf 1482805) (lf 1482805)) (node (lf 1089988771729391762) (lf 7674674271766769500168) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020088509751603462204) (lf 8560181070686570725444) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10268893319) (lf 105564793733166) (lf 10268893319) (lf 10268893319)) (node (lf 499739) (lf 1130512367248523272) (lf 499739) (lf 499739)) (node (lf 6376054815) (lf 8781478919489890746382) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1130494776941264932) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 12348489760) (lf 7449927719) (lf 7449927719)) (lf 3244397)) (node (node (lf 11745468587) (lf 86868935426078) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 1130537660848177232) (lf 5167996939) (lf 5167996939)) (node (lf 16040935654) (lf 8707745999584586399782) (lf 16040935654) (lf 16040935654)) (lf 14362894422))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 917571) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 6420241649148895789096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 16846274670) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 8560226090190170095654) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 900803497552822404) (lf 13087146068) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593222676) (lf 1008901980485697582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879316) (lf 1153022668803866632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9335178535360133824700) (lf 8560226106682844512324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 117659421818926) (lf 14429642899) (lf 14429642899)) (node (lf 11584834534455200006170) (lf 1130533257969762312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321375) (lf 8707800029585975410702) (lf 15101321375) (lf 15101321375)) (node (lf 3522881) (lf 1153055660998295662) (lf 3522881) (lf 3522881))) (node (node (lf 95119098552453) (lf 774702704026288152) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1130531060825522212) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1071964470836232224) (lf 16577798375) (lf 16577798375)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 86867056287774) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 7527172394363048755240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 8559919828922833928200) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 13153894448) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988677) (lf 10201186328) (lf 11610988677) (lf 11610988677)) (node (lf 12416606359) (lf 900818889037381684) (lf 12416606359) (lf 12416606359)) (node (lf 999917328870719638) (lf 8707800026287440527368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 8707800060372300988486) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188937) (lf 12885590080) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074925) (lf 1130534357749841932) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 11342766215) (lf 864774698855563288) (lf 11342766215) (lf 11342766215)) (node (lf 47834057990151) (lf 138001057775664) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807456308923179341512744) (lf 1099008059235991584) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506557))) (node (node (node (lf 1105927) (lf 1135014320024813612) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 140746615422984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135041812513980596) (lf 1071986461069115440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 123155906297886) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 918844282663174216) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1827027) (lf 8560036924712169029644) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 134154378182736) (lf 3440927) (lf 3440927))) (node (node (lf 14765490316) (lf 13691125836) (lf 14765490316) (lf 14765490316)) (node (lf 532543) (lf 1130512368053829652) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 31339370061861) (lf 6420241643651337650206) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874311) (lf 1130533261190987832) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478797) (lf 7231952429390097743908) (lf 68726792478797) (lf 68726792478797)) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 109964249923656) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 918828889500385324) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 8781397851398063046664) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716105818168) (lf 1153035866164822072) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 17044108140563) (lf 98967589650476) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416622745) (lf 138546787516500) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 6789140487533087719438) (lf 1843421) (lf 1843421)) (node (lf 3522863) (lf 130857722298476) (lf 3522863) (lf 3522863))) (node (node (lf 1297089471455674392) (lf 16912449648) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11806208974138999439392) (lf 138001997414432) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906676933) (lf 882795691481792544) (lf 15906676933) (lf 15906676933)) (lf 3539297)) (node (node (lf 101716168319113) (lf 8265006123018195828766) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 16845946950) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 828753594659766310) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 13422362691)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 8264925063722461151272) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1130533264412213352) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 130853024677926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 1135030259721961539) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 1135002771931168814) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003847) (lf 8560172030501967134728) (lf 65426781003847) (lf 65426781003847)) (node (lf 1720439936224313406) (lf 1153035866970128452) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14429642887) (lf 105565196386356) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 1130484879725854732) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348640) (lf 129751902421006) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227973)) (node (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1130538757407031332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 140750776483872) (lf 16040911047) (lf 16040911047)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 918826688060915747) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9298059825442386935848) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 7231763262812585050120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 13959299120) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 10201464856) (lf 1171471) (lf 1171471)) (node (lf 12416508055) (lf 9298167918430513791028) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 138551351017536) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559213) (lf 1130493675953225742) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 108861583835156) (lf 1876163) (lf 1876163)) (lf 3457359)) (node (node (lf 8486285992611741450374) (lf 918817894384107544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 2056240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 140753863868448) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408255))) (node (node (node (lf 4764803079) (lf 95663149309998) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 783720898799976492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 7231862342004387381256) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 140753461166128) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 95668786282536) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 112155823816780) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 8781695128555888640080) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798358) (lf 15033172046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1581247) (lf 1130533258775068692) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 108861718052886) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 57728185999397) (lf 7527055295275178770462) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1130512371275055172) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 7305793448880598712356) (lf 68727060930605) (lf 68727060930605)) (lf 13087637548))) (node (node (node (lf 1122313) (lf 112163272900684) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 864786791604420654) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 936823494652854280) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 134152767569976) (lf 2056435) (lf 2056435))) (node (node (lf 10256777027746147745798) (lf 11543363628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288703145) (lf 1130484879457419272) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826911) (lf 7231871352502177021966) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 134156391448686) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 7526983234382605828120) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 138004279394336) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 11140382752) (lf 15369543845) (lf 15369543845)) (lf 3424613)) (node (node (lf 828755251310133384) (lf 900806792127774750) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 936859236700815496) (lf 1130537660177088582) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211023) (lf 1044926379994775590) (lf 7584211023) (lf 7584211023)) (lf 13691805772)))) (node (node (node (node (lf 1597575) (lf 83568118751256) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 7379508369780556333096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 1071986461069115419) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695729) (lf 891813885987192880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 86871619387416) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 7527136372163099492404) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 1153029265873731592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304157438144) (lf 134153572876356) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 13745439023113) (lf 12080283700) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 137998104920076) (lf 1466539) (lf 1466539)) (node (lf 141302345490641) (lf 8781713106670514438158) (lf 141302345490641) (lf 141302345490641)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 783709903683698712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1130512369261789222) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 140751447654432) (lf 15503777959) (lf 15503777959)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 783720896249823267) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 1008898681950814248) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232238784583) (lf 81372987424776) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566579) (lf 15838576688) (lf 8389566579) (lf 8389566579))) (node (node (lf 9961593105863866925062) (lf 95668115193886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577355943) (lf 1008911876090347584) (lf 16577355943) (lf 16577355943)) (node (lf 778323) (lf 135249057988616) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 135253218738246) (lf 3244301) (lf 3244301))) (node (node (lf 101165338640532) (lf 117661166649416) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548469) (lf 1130512367651176462) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 1153049057888632852) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 22542605918217) (lf 83570400591896) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 138005084799024) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 8560036937906308562980) (lf 16040960235) (lf 16040960235)) (lf 3539327))) (node (node (node (lf 2617434119) (lf 1135006070465912884) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 7379508371979579588652) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 8781388844198808289288) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 1153029269094957112) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 112161460944936) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 112157702914124) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 17181016076) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 9076870055333542608976) (lf 3162407) (lf 3162407))) (node (node (lf 122056462221454) (lf 15033172052) (lf 122056462221454) (lf 122056462221454)) (node (lf 1564831) (lf 1130512368188047382) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 127553416003606) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 57727649128457) (lf 783713204097630238) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532530700077006856) (lf 1130531062973005892) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 110016824868412175078228012) (lf 114360215797796) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 12080930868))) (node (node (node (lf 9740205152082650513412) (lf 1135019267223158860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 8265042160611307880494) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1071931485487235080) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1711436585663037500) (lf 1153055657374416952) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87421443301511) (lf 11543642156) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845361676440) (lf 137997836484616) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510338079) (lf 9529851918) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 17181868148) (lf 3359035) (lf 3359035))) (node (node (lf 1400995) (lf 711652311524687896) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 138005219033120) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 393248) (lf 7047274535) (lf 7047274535)) (lf 3309929)) (node (node (lf 1044936279962452104) (lf 918821192918990878) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044949476249731208) (lf 1130531063778312272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927759) (lf 7674674288259443916838) (lf 7449927759) (lf 7449927759)) (lf 688195)))) (node (node (node (node (lf 7158066364012550996100) (lf 1134990677303123992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 9297969753449839362088) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1130538762373087342) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 1071957873766367280) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1206988890263601156) (lf 98966247473176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424759972) (lf 9298023803242437673012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 8707754990291166740488) (lf 135804653068487) (lf 135804653068487)) (node (lf 3219847) (lf 1153049061109858372) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 138550545711156) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 1130517865075179532) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 140747420729364) (lf 140752589668572) (lf 140752589668572)) (lf 3457353)) (node (node (lf 10847144904496058220550) (lf 7527136356769936703512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 1130533259983028262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161865) (lf 16375513120) (lf 7584161865) (lf 7584161865)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 918841537910636588) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 92366493614120) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 8781325793804024987656) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 2097200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86871016292486) (lf 112160789856286) (lf 86871016292486) (lf 86871016292486)) (node (lf 855785096216887446) (lf 1135012667535818816) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827037) (lf 1153049057083326472) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 1153051260267364422) (lf 3424537) (lf 3424537))) (node (node (lf 14832279693) (lf 13690847308) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 1130534357884059662) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 6789140491931134230550) (lf 1925283) (lf 1925283)) (lf 3424597)) (node (node (lf 57727649128487) (lf 1008889886931681304) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 1130512370469748792) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1044925280483147812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10201096216))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446959) (lf 7527172396562072010796) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 7231871349203642138632) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986913337) (lf 114361557975096) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147957909) (lf 123156577386536) (lf 12147957909) (lf 12147957909)) (node (lf 3825541145) (lf 138546787287118) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 891790796242812942) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 130857453863016) (lf 3391789) (lf 3391789))) (node (node (lf 35736342749209) (lf 14362214486) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238779568176) (lf 1130537656955863062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 135249997512726) (lf 16443580645) (lf 16443580645)) (lf 3440993)) (node (node (lf 128104447402149) (lf 9297969747952281223198) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 1130538759554515012) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 17181212708) (lf 139104127393965) (lf 139104127393965)) (lf 12886237248))) (node (node (node (lf 110511187370117) (lf 13087146062) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579237) (lf 7896125293534955274286) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 101164197019656) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224719085) (lf 8707755023276515573828) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879239) (lf 109962840309806) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 1130517864806744072) (lf 516147) (lf 516147)) (node (lf 778319) (lf 107761669537806) (lf 778319) (lf 778319)) (node (lf 3408193) (lf 1153051262549065832) (lf 3408193) (lf 3408193))) (node (node (lf 55528357404677) (lf 7084306412609045069848) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630403) (lf 137999715532836) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1071957873766367264) (lf 7986798663) (lf 7986798663)) (lf 3309933)) (node (node (lf 15772000427) (lf 1134993975838097438) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 1130538760359821392) (lf 7181295691) (lf 7181295691)) (node (lf 131407344877742) (lf 8781532975879558823974) (lf 131407344877742) (lf 131407344877742)) (lf 15033720928))))))
set_option maxRecDepth 524288 in
private def p27057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fa81cc37d0ade0e8215ec65b057a129a81bc2b3094d40d6283851ca067024405f5015809e4052818c5850bf940be1a88368802b00542a2502d8b060eae1bb83aa9ce33bd43318e70a057163c2fe502986ee016c1d6502784e60c72812c1750b221512811c16d023601cc0cf90219e761ab27d3c3c91f4d407e2c885fca03b08bc062501ba036247c31c8916a03718ec31e895aa03301dc368c6d1202f1e6c35746eb8f161baa809c5a7033a1e6679d87708dd31e643744fa79f4e404c03b47359ff21cd280ac377075601dc38ac71520271e6435647ab8f561eb439d50118026006405f500f976e19745dc500d8cba2ffa805c3d3078e2bf2804c1fd0491401e22b88d8a00b18e45a9500389061e8c39fc7930e7d400601c839e9fff1514337862f09a53e9e0b68fa69ffb16142d6479f86860d7a351c79f0d461d7428747918f46199c352c6a50f213fee26d8674871f0dd41c74ff98f321c527fbc16b03013fd602f80869fe7226416e88d29fe309243004fef8b0a16aa7f6c5a511c13fae1ba854d079a0e3a7f4c6b70da53f9e1fd84d9082d3d261ab8f489fbb3f742874fe582760d2405a81509fc719543444fe18656174c33d4fdf8a223f761b18fdb8ec61d943824fd989ae1432342c4e90d091a7e22b85ef1db10dce33686830d0a18a42b2854486e305cc01b856d052a079c0ca408d86e60c241b8408b811a0024045469d800e1a7c34e45bb8b7610127ebc095083e02b21dec06b07793f562888fd38d1a3f46790875a8d7f1e4c35f43bd86fe128c2c983bc9f9f15841cc4fcd8a9e06027e5c27b06393f2613982c09f8f010c0714fc583fa089259fcb3f09a53f0e2b7804507391c463ac87109f831e6c3684fbf8b123ee27dec0cd06393eee04c80be876f0dfc1db4fb986fe0ee27dac58f0b2e092a7d7c37f1f691b0e7d786c29e7f17b412746c98d4e1b22397cf3f0e5d3ede2db85fc9f6b165c1dc4fb388ce14727d8c4e71e193ebe3d6875a9f5b07f41274fab86fe0ef27d4c37f0b2e0ef27aac33106dd3cf6271846708553c3e38786b78f161ada395c7ad0e551df63c5877c8de718a432246a98d521bca534c66d0d0921a63cd870c8e8b1eb43a246a78d4e1cba3c2c7a10dbd1dee794875c8e9b1d143d6879c8e931d943a646e58d4a1d22355c4eb0d370cc40a34605865e3dfa2ebc4eb1e1d0ffe27683fe8b3b1c343cd8772847b119c28b844f0c0a21a449d84e3047a1a442ce88ff069617c4499893d09fe1a343d586ab0f0a18842e78f3c8b3b23fc12c8f3c847b1a5411e89210897097c47f423d880e08f449943ff867e051a11ec23d015e3d5447f423d847a0d1c1a58a68847b17bc27f868d0f561aac3c286210c4616742cd85a10f661a9c39786e50ce6112c22483ff11fe08f411d816d00b607ec2eb877b0d363e9e36b819e9e8718ec194867890d3119c49d86051e8621a47d2c32d05c60da27cec33106d121a627184670c0a3d0c34883311f3a0da417485b11e1e3e040a3842511d621a42e78e3690d321a45548a2f03223e8e2d0817d1b7d3e8616583689f3f3e343104f9d86620da449d82e911aa3c3c13188ea8c5719bc31584d29f3716342fe4f9983fa092a2d9c5870b5516c62d885290b653e5e29a853b0bf93e56294852b0bf93e4e27f8f2c9f2317bc7c48f8f8c463e363d587ad0f091e1e35387869f173c843ce4f8989fe17bc3444f83865e0da278cc2f11e313d0e30284670a2e138c34a8f89124224ec7c1866d1ed23c3c19f8147028a3e040bc841f014a134c067801f1ed624cc47588bd09fe17bc191834702be1a3445187ab01be1aac7a189109f13119c271892112763e0c787893311d60c8c78a4f8785923e1618b82529f073c3c7ae4f818152051a0bcc17702f20c727becf7d06c13dfe0fe822a9efb3c443464f158bde3c527aecf5d12753dee20184d29ef30c341254f778cda0cf42ef86869eeb16843114f739eb20d827b8cf5906bd3dbe19a81fd030a3db421282269edb061419a82249ed702ec0ad46ef8f421bba7b4c3810706134a7b3c471090d3d9623884969ec7173c10c4f6184e63d7e0fe833506393d7613288ea9eb70b4431d835f0cee3d6679486fe9eaf11bc2694f5582b63d3a7a9c3371ea3037c0a24f4f926602d445e4f4d828e050c19b80e29e970bb409c4f4981f205627a3c56b073d3d163678f3b8f321b5a302c4671e760d54499893b018a17bc6ce46039e220d92062c6030a661812061c0c30022031279dc46709c60d3c79d4f4385a21bf41af4f418f6e0d7c383c6a90e0d1b9e35486e68ed31a6c3b485269e7f1e243d94f3b9276248479d835711793cf678788ea9e771f943f483410612057c4518f0f028e051406f88eb014a02a406a80d9126a24441918265003e0b4431e835f0dfe1a8c377828702fa235417680791e7303f409c4f378d1a3cd611d87b31e671e243724f318be23cbe281868c9e5b17bc3464f2b8196007a794c7a10f3d3c9e37e8f258f5a1b0a791c7b50d971d943654f218f5a1eaa78fc36906160b0278ec4b508913c6e1778f19865a0da278bc335044d3c561a384ff0d1a3c4e1b18f118f561eb437e4f0f81563c3619d81469e17115c279851086cf14ec295833f09da051434380df0c950d961b382f906c93c2609d84f7068a053a28ac4010851144e28a84b10a25) (q (ReplayFast.packedGroup 6 0x229a876c1af032a3d840c950eb8ade0652874c2571135439e01c83e7011142362b78192a07300dc0c843e380c60f8a3ccc0df066e13ac0a244338aee1e62216c42d098610ca36ec58300b608cc21c86dc8e6f160c02d8f3b211a0672231c575078e0eac38b8ff90e6e1dc4231479b848e1e6a2aad0390aa9436e17583688b73087c2dc90da86d70d3c1b550e58a1e1a843ae50e384e60a72870c595035d437e10185448d031a0432450dd8a66178286dc093040d43661a9836e9e1f1544047802d04220284787838ea1af3e547fe50d58b0a3e027f5c40d1fd54336816873508c13e062ae85ac9ed7014c7b547999fce186c3cc4555805a3e021c8c555072141ce0cf90730759118e23185a7080e4332869c23103394346139829ea19f0cc40a250cd8a8e0e72865c4bf028941de2c39076a19324541688924a18f0d5c0aa50c589921472861c7370e1d43061328f149b93141c0ab47a18f42372285fc063076d427e2b090928807100c04d4f879706134a6b2c3551f0d34fe69f814d1ac9417e207838ea07316747f147998f323f8a811cfe30a9a00bc3b988690721404e2ba83aa9fcf014c118857703393f8e2a685a69f9b40b47d3d07320e93e062078fea8dbb1b748164de18c3618646f04f6ba182160c11886dc9ec73e547f747ad9f2e42c238dc4e702851b7638d86dd03391e863d08dbf037636da3d0c1c303aa36c23cdc591035d1e4e2cb83ba8f1716047d342bd8b2a0af23c4c04b20451dbe2bb90128edb152484f4765808a40e21b3c67106cd1d8e1958f628eb30df485f46f78c1a1bda0b5c16b1f991d5e093905e8eab13ec7f1475388a23f9a0a8c13b02a10e4e2758f80830705ac0c141a186ea0e4a0a9c13b02a5053e09d814e82db05b40d0419982da06621d6c377075906760b6819c833705b40cd475186b23daa1d4c37707511bb63b286ec8e871d943b147318eca1d0a394c7650e611bee3b287288d831d9436046b38df61aca003c759000d1c663ac87188e4f1e24393471f8f121c7a2adc7930ab51bc63c986f08d431e8435047238f421c8a39cc7ad0e711cde3c587368d9b1e2c36644778f3611da138c79b04e11ad63cd86b48ab71dbc2ad45278eda149a25ec75309791d3e3aa84bc8e731d3c25e46ed8eae12f2350c751097911de39c847684e31bb413840078d42001a860c58300b610ec1d5507580b641d2832c37f20c906062a98180a05b016c81645bb870216ea342c66d0d093f962808fe49f070d447c14fcf86fa3f3a319c66f0c65081e0bb8206835f05d40d7440587021012784c1631e11065e0b98196832b05cc0ca419382e6064a1cdc37d07350e861be83a08b7f19c42df46838cda1a0a1ddc37f077511f61c1847c832305cc0c846878cda1a1a1cec37d07390e661be83988947164c2514fc386fa3f0a7bbc4e91eed42fe211839ca17b0c5c18982c0851b03c400f422d851a0c72114c229061a08b285dc0631f55404e0df9012a173018c85bc58f1f713ebe0318faea16b16dc2f042918ace0a427b0c3551ec11b7637d86dca13f075484f50b3854a0c72858c58d0cb5404e0b682330c22404a857c7990b4d3f5627a8fd4a0df41bc2d345eb89d617aa856c75d0e7b1e8439e4fa980da3ea2855c16d046e06721c8c3750721067e0b6819ea1530ce418e507d8aca41f2836c16d20d9429e0348faaa14b15342b986110b4d428e2ca865a8ef31acc3bc85a6a1431de4359509f8c2e169a844c49f2111128e1bf806b09460eea1dcc37f00c60ee21cfc01700120e7a3c0c78b0f011bde10885510826175236bc6d704d109ae0b6826a860f1eb437b8306a1031624840509d86a6055284dc035010d0f8e1bf858907c60ee284cc0350109425e284909586a6056a849c37d073d42462c385aca1170cc40a046e9862e0922135c19d04d61b5e37486d685230df401f908a85170a44145831c8447088c2f145d58b6a1752847c2a70639423611780c0a0e741cc38c508b884e0e72840c5612101422624d84d28c5b18b418e42b7856e0aec18e476b8f361dac29350878b120f6c2b085aea10b0a5c3255083846617ea840c3db0b5541fe2c28600a00340042f0507d8c5219fc322507b8942134a80bc20306391c3680b870ca0f305b42c0819ea0ef18a432d507582da160c0cf50738eb21b6a838c4c9085141be7fc8770a0db08cc0ce50018a761912256c37f07ba4002255c4ab098e12b27a3c06d1f5d1ac61be8f46858f1d6435842c5858a0c44163506b80664102833c16d20cd1ae63c586b8a0d3002408850678aee015c0cf43b586fe0ed2832c0690771418e282851c94b30c94190832314b141866be905f824a34724cec173007a0642326c2df05b62672324c64d0a5a19222f5c019014a3d322f3c5eb0a56179a82ec46709c610ca82dc7a50dc31e243704abf8c7618f455f50598286032c7a650578d2a148a82ac0d3003d414e18482ad8a0e056a154c2ad05520c72828c4e72069413e1aa82bea09b032c088504b8a5214ac2ff503d9d8a3b043048ec28ef31bec3bc46dfa07a1b7a824d0491d8106060b5802b04260602824cec70cc6397a823c0cb01c5411604880c0a087024405e5041812202b281fc66d0d2d40f63d087ae9f5b0d447d647098626089a292c37d09c60e82291c525097e148a37cc7b7060e1c2437c503b8a52) (ReplayFast.packedGroup 6 0x17441768a2c94530bb4513421b84362482312c33f0289086e2278aa31eba0c841a282cb0a060d7c37e86ff0e063c843c287870d1a189453182ed07fe28b404e821a8c4b17bc31285a105da28a2551ca57154e2a8c91ac2652361480e19f920307fd48ce11e9203884a1a1252cca5923f347fc49046778c760cac2e786770f461e9437886e123f1296617682cb0fca2964901893c9e233c4434552038fca23ac45e834524060d7c13088d4a407480c37f52318a0a48be34a851ea41b13949064f358bf23cd4347522d813a0502915c4db1e852b3631d8acc843705f410d51ffa1b647fa914c3330d22450a7d0c3511f41489e19992258d220dba911c2f51f394886273851ea1b70cc486d51e7a3ce1e8a797c34d1e5d487e2d082631c89487631e921b8b4219aa354c6a90cd5486622e850c9e630d247984e219c3a19fc7105217864e05f416a8286a42b1c8c39e84190976121a909c0df028148462b481928dcf08ec3738448a41f0d4478c5201816a33ea8ffc8bd0fca24ec4518161127247fc900520d8d2229a28ffc4e7066223ac2e791ff0d2224f2900c7e5117a24ec45181611272451c19884e711d6483c908893d0656483490052118d2229a42128522a41f23ac498920f127a1a448ca520f8656138433d920d8f3a3c847968932a417138433d5085a10a02327d1c2631f45482612c9198a40f1954902c66722d61a2a901cf29240345c449a4f3f815e3cfa8fbc09d23ed47fe2e085cf14d224f28fec34f1f3947ee20c84b90a1947e6131817d042e0c1414151f781aa05028fac56d0ad21a1a8f9c1fb04b208628f8c09d07fd47be19f8a68a3db13847f051eb85fe0a128f4c3fb083146c61a385ef09fe3e7a3cbc35f0dfa3c848d846a98d521e5a8f3c73f090d47960d4904ea3c70d1c8f0c4fb2361477e32a91dd868e1a2a8edc2cd0f3d436e1a790da8fcb1f9445e51d985d20da28c4c5a10c491f968c487e51241475e2388655090e1eac34551d589fa3c848e9c34d236147467908f2d8a020d3479651cf859a099c1af51c7830a0a728ddc58b0b5546de2f8868ca36b159c84947e5a36e472c8c391c70676139c49a863d0fca1fa48dd8345230e03f4190813900f2235416691b4a39b3dc433c51cb82c624e28e4c1a7057d457e26f866722be19e28e3c33b09ce051406f8910a38b17341af91c39eb219ea8e0c3fb082946fe27391baa37b0fec2f78448a3773ec40a2803b0146036400f51b989ce05128dbd18912420b2c8c38345126a0bb417388d512220c8431e91b59276099c2d0835f22b3456438051b3836e37ba8d8c6550d1546be2b48194a35b1e8c33c51ab85ea01e409c51a9865e45928d3c7b1234b1a94334519785d60cbc8cb51a38c7a199a8d0c5050a3d2b3631e8acca33f0fec224519d85d63e0a8cdc067003d46662f88f9ea3130cbc8c49197869e0da28c4c2eb231145462969150a32b11a42914aa58c7218ec5525189a312228a8c9c7a70e8614328c8c4df1e85463e79486390ce9463614b86489f3f3e7c346518982c224e47d8833b09ce02742eb815f124246241a6850323192d7e585811b16bd463649d8931126611a41fd85ef08a61484348868d127a1ebc27085cd0e4610628c5c34f06dd1b263648448a31324c4499834f06d20dbc17485170b62235449d85a108a63b028c3c8bd02be228a8c2c5071e91460e1a6868b23033c8c0a8517f8b260ed2397c72f088945f627f83fb22e945ee2fc868ca2f31ebc8bbcf291e8545d6346872f089145ce18b82268e131c241b4517189be18e433c516f9f1619e28b6c66722d71a943d851698df61ed2376c6ed0f69459e39f8482a25b159489685e4a2cb0d441b7516381aa458627390ce8e6718f457346e78dce1cca8afc6a50f451d263a487b4a2bb164c1dc515b8f464566352866aa2af0d3c7aa51559a1a36640a68d56a2a7159432391518a7617827d2c34f1f49453e0208190a29b039432782c2a297068c124514985d216c28a3c4e70d3545162738146a2870d3c175836ca2830d548598252a09b04b4826513f914e227405a8896a27b158c89dc037032544e60e390fea26f012403951358076038a09fc13f09a53cae0328f2aa267160c0ce50a98c96191413990a8a263091c060512f80d242da1c8c481072141ce24690728f37019c3cd512d8a76192a895c5610086424a894c03d0325443e020910ea24f158c7fe51258ade01148765123808215b414d8194a2430fdc7dc49bf936611444df511f807e0e6a250c4a11f5544762a790fe8b7702542dd511b8aea0f2c013854f0ef1081e103831c8b7b16f410351198a7614ac325511781960a4c07147798ef201da88ac56f008a424a881c03f22051d661ec8758a0df15cc307843920dd0f962b083e50eb1444e02186b08eb300fc3ac511188321d3e393874ea0db15f4836510f83d2158c886c2930329155e1408556a21701ac7df43df8b120f7a2abc5570305417e2ac905ea02b15ec01184392029442613982c2a04340840ce5107836216c21efc3df20c91c562cb81ae80eb15ec027802308720eac38a8074a20b0184042510388460e6a880c61b078e169a837d06f075543fe015820d1fed43f639f84bca1f715b40ca50f984e60d5416150f7897e12a287ac3511e3543ce263851ca1e3016c2c1906ca0f7127483d50ef88a2))) (q (q (ReplayFast.packedGroup 6 0x14f42fe514d8c9e03948a6409b8992028c04d530b83a6075c0de8df8a6131314955530787863262975c34d25d54c1613982bea6070564032815aa6030cd407080a702814bfe04292fd006a0502822d04502a94bf60198084a5f74be457c81d516094be657b8ba703b22ec297bc033010d4bd602e9044a5e7167c31152f18d961ed494e52ef86964782571c5f915c54bae0fe82491f3202bc2f692eb24ed45ce0c79172a1c3018487052ed9c7238d43048e36a5d73c8c79751c982124722974c0a704494b9e32780e505914b961928678a5c740fc5bd52e18ad20a8a381c703246d06260c4829ca517068c94552df8982129a8bdc4ff22f5499e02b9266a56f4adc3db52dd81fe0ec4255514da53a3c8c0a74f5fa53a45340a74f51866a0d649098f510146029c25f84c50ea23d7c00f4f3f9e5e3cfc93b428d89aa3d4a07bc0f705194b6e02e8088a59302ac9644f5f84ea3d7a319c0bb0c65457e31c915ea47b038491e52d980ce030296bc0db01c2007a96ac34505ba3c9c94952d38902408a968c343068a2752967c10b02b14b362db8226a5970c5c18690de8c6702e400f427784ee18ca360c6c10e094b262758148a58f036c00f52c5828a4b040a350df82f2437c18e52c380d20fca960c03b01594afe0a381450076410295cc33525714af604283f0a57700fc1d0462f8c5e151285dc3f721760fb295cc22705130a2418e52b78e0e0d8295ac4fd02a14ace19d80ab04554ac619d80ab1efd4abe1ab831ca417173490542d985b20d92956c0df066e0522955c33702894aa60fe8226a4130d2c90450af878e42ba93ac57724e9094625a8250a54f135c243506f878e41ba880c575220115561e6855488670f3421945eb801617aa91fc56b247d46de1a591b6a47301e491c525188a24942025c025009519de16a8676a307140c8c14075879201d288dc1d12235417e015905ea1a7014c869447786f611da138c17104e14a76281929ca267016c8994391805e0e42250c58f0941413602f904c9fcf06fc7f352a586a60ab27adc3251eb517ee221860d0af608d42da85fa9ce339c432e86611cdd33ce2b48cf2986315ac618508d808a4232906c3332419472e27691caa27b07ac89e479380da1e4a951c35324894a8626c845d0a214a7e0a3925701594a761a6868aa537068c8274f1189f60d1c32a8f11252d48fe1cc84eb247d4a6627a850ea37f0cec8df529785ba0d9294acb2109a54a4e27e80eb029d4a4612f879ea51f143c946cfd10d15452e1aa914a9f3f0d1c2f8825f1f3d4a2e07c8357057d4a260ad821aa337092c1278091233545ce19a9173053d4a1e19291708d0b177c3424cf9830a07da679c03d0442065a676c35702b130c602183a0985b30b461881d7038a33b2618ccf9037a33ca616cc2b185a06fc61850018aca4002857c05b20dd0676857819ca50b10842f049c3829a270a7a7cf4f11fd4a0e01885591fed005600b8014834b06941245281880e49fe2a6838e9f870f642108fc2a4f300f493c527d820204da93dc12d010949e62b4822103251e262c08788a03340647fb52778a060542861d0c3071d49d62a481c50b4d49ce7f28f279e4e0d8238ac06d0e291c0e3708702a4e30ac425450158792405236bc2330dae41b2937c61110cd0f9e221884c873b159c01c83e7073941fe2db907ea4db16147db526b8b1616b27f4cfe924d623a412c892ca4d7095c12f88f69fd323947f4890aa4d33c2c8e8d1d10eb53fa613288fc81433fa405052679e8a0672932c1df0b59446e027911aa4c7016c3b7511d83964472930c58f1f6d497e2db9024873b10841ce46d18da201ca025c04b022e01ca787c08f01411dfe2098f0e8e231dfc388838ea4bb13dc8c3525b8b1606ba59fc233167d49661a28360a4af0ffc01d862482170414085801ea4ab0804127525386fa0e04214525189b247a2321c6410c861512927c3570a1249360868158a49714d4294864aa4930d5c07c815481f7142407d8156a48f1a9c3a552458a1203ec0ac5243869617e479b524186ae04240aa523f8ad6444c849923d815205228fcc4cd099212a28c3c1511d4b1b0c2874e9f9d0e32941e28ea4997f0f3c1e68cbe992f3a3c64b83d31d3d086e8fc821b230d47fe0d382c4a3970cfc341421ba3fe22f410d91cb124147be27691ee8c4b13b431252378646095c91b479789da1e5a91dc1a503dd48e617681a703dd094625d84090909093612883130499484e19b92129fc313648c98fe0a46f07ec10c518984c646228e9c4fd23a5086e8ff821b124148d62388738a17b068c1624faf86aa3e460d18937a17a092a3f2c5cf2469086e45e8503068a3e4449a821b0caa48ca10dc7e5117a0d14281821b0d1624dc3db4d3f81fe04e249bcf9106420b443838f5d06bd086e10d864f126e040425581391f5e0b12673cd3f19cd48ce345916b154d46c613285d12347114c8d84f9195422442553c2d123452a8e32a8f648437086c550c4e71ea529662d082631f211e5e06f8624843747fc45e87e514b2086c49083450a06139483182cb11d624dc49d832304ca1e5a514c65508e20fec26e86ed0d15086e490821b0b820d14272833f07fe1894343923301aa18d45508f5d14512a8652b8aa70ba22a82514c2cb06420d7c37e86ff1e421bbc5148a631f262982514d2171452) (ReplayFast.packedGroup 6 0x4ffe00c800d01594fd60b993f4a7fb1f040b287e2a7f713b434353f998960a245d88af7038a2e4297dc3471fa94be697d92f8a7ef0f4474244598fde11643f452fba5f6074c0eb8bc4a6174b5c0a24defa61637ba135c23304d54fc69f88e91078a3aba9fac177044d4fce1e18c9aa7e30f2c1e88e7a94fb136426b8a7ca7bf4f7c459531d864a4c722f4c5690bd14fbe26c84d712814fb6107820d19a14fae27683ff01224a7a6f5cc6f038237aa9f4c55f0ac60a7a706c1bd03ae3832135c57d04d536c619c8db08e631cc438253e78672190c343528f89ea4a3a9f2c89902c222ca9f1cdbd1bda06dc638530ba6164f8c0df81d518b94f8e9858c65037632026dacdb518c606cc6284db5839206f46da53e189d610a289dc56922754f7e45a8261117502f6005800901794f767518ec10796328a9edc56707314aee2b392baa0ab04cc0989054a5b7018c01b80889d4b13dc752814e851f00dc96d4289851e0a22987c4f10a1d070e9ed81c327ba06e40e8930e83874f6c0ec81c3261d4f7662681c51b654f6e9ed93dd036a073498753dd9bf206dc64053db9b9636dc0e08c529bb337649ed81b903a2318a9edcc51038a36d26eccdd9195e06dc70653d98ad619129ebd3d1117537be9eb8de71bde076462d53d7a7ae31cc0e18c6aa7af07140e08e1aa78701940339304a783136c26c89f884ab4f0c12a4a098e86144212ac8fd278209545044e0f846a08c47074237846e38e29eac5350a52191298cc32526324b929e9c8b71176096c459467d83f618e42e9867c9ee74a1c1928f72a7a322d412b88b69997332c1098dbca79f13dc1a286c38a221b0c0a853cd91a6058c45953cb837e44ca12ac25511a54f2626d84d909ae2b629e3d3c702c2059445d53c7912e058c450518789ee0d148c353c3a786239413088cea78b0c8c19288f8a787095c12d88cca78309544744f41868e3d048f051f38a8214bc32546dfa3e61b7c8db53bfa6823d0a30fc61f0f654ef68db8f8b24154eee7c5867aa77303f40d482c495cb26748a78140854b0c741528248955f15b43234aad955a2b945574aad8c762ab2974c0650221061e0c392e881bb029c06e8140a65b017499680bea65f002c99753b7826205629dac00b001202fa9d9c03701094ec600c8013017918be7b4862f09a54ebe3c28214a4ab189406c925524914eb60be8a22a7573c843aa53a9815e492239bc7370d9d4e8627580dd27414dae079936aa74f03fc02e8138a59f142496752c986764b229d2c1b919494d861aa9360955b18e455653a386420a127adc5cf1eb54e860548142a4ab495c319504187fe495c94f904124a93ffe2c98ffea73f035c7b3531f869a4c7c8f0539d80160064071539b8c4a495c071537b815e4dea8a6c35503460d34281929b229a0b029cccf952169436619890d88d0b0cf43425397867a0c729cac56b0c954e4e11285b7272315a42f04ae58c7a2b929c7c1a306aa4baa9c6c1a327170d547cc4f7d868e3df29c4c3e1010d3cfe7928f211e7d4e1e34991a8a70b0c849c051d9869e4762571c32924152a1e5718a930bde2a1a571c5f115c54e0e13c82c2a6cb4d9437e5381868e4db29bfc6fd26fb3c848f053799e4a3c8493b8f2f015e4de29bdc0e50c9e17b46b253798bda094a9bbc35123b14dd62c48544a6e711c4242531586ae4c529b8c1a31ac94dbe1aa81a305d24dbc36587b5253a3cbc32785ed126d4dbe174834d0a0649dc0a780af01ca452c18b929aa6db0b441b0536b84f24a6a2dec2430b793c7e174808c860b068c1a98f1e84ff0c1413f8214a6d307f47bf8227007a4d9e2b18194a6cb3c9493b536383a2386a9b0cf251e423d7c18b8f3ea6bf3e2c8f04f3f869a3cfa9aec64f095143ae02290eaa6b701740605359801a004c04253578456089c01e90faa6ab0ce4995836ca6a717bc27f86551e421a229a8c3471f25085e1918216a5170bcc945429d80860a729a7c60b1c3d4d36127824b00ce40ca9a5c011001202b29a4c503069a053a93bc34d24ed4d1e1ac9346a2530cdc8945347a5fe02ec02f8154a253037c8949212a2b716848ad9170a68b14d42d65343865a40ba8adc63922b54d062598496880708040528402a67f17b4057824ca67b05dc0ba824a8c3f1e1c30f51819e5e0d342819180a677017481953398bc610c299bc5690bc5405e3389016a66b15742d693338a66178a998c1090206007a945c27325154cbe00480c0a65b002c042532ba366472a2dec0970b791c0e38186bea47b13ac19b923c8d8f1d242494189866e03840c446bf86460d8a094c6c70d7e04a2963c33709d61e641c985eb258e4aaa994c63501aa3d9a993cf8b25dd44a682d912905394c963ce867a9ebf140c1a68f5ea6471e748b84f5f9e4a3c847af505b853a15b4150467d8656086482d867ca3930d5c8e452af84e64aba79ac4ff1e694c861959170a63f1ed43659292a63b0d1c1b1531b80ba021298ccf5906c508ee1a585f104754c5e24384b7236d4c56284810d02b94c4e1a98f18a623073c6f7530f98ba31240e78c64a3670a5c3124dbf8b3207ca534c69914d136c62768625052e1a1a625cc4b1b7e46cc6394c4b989607140e88db0a2eb13fc8ba51e580ba01841244dc581fa479263ccc791be606dc6e24c4b989606e462d418d866a0634974530d8a6e)) (q (ReplayFast.packedGroup 6 0x33ce604819b8cde19b40cd4bcd8316076c5574ba38cde428a557c66317991c4602091168db7132c1be81730ade131433884d11ffe2e94a3c865d1745062e0c58b9a8b0719c4336861b0c2e2bfc9428b068317062c5818baf28e651dc36d82c71e761dc455783cb009a1c44a3a84d1099613142678583180633cc94a458385ca160a557d4771e761dc4a3985770b0606c4337866d1f865154557947da89e15bc1be8173201a152c6044fc39f8651565d78bd507a24294a3a8c0717ce49846014fc39f864454a2a83d917553f0e7e18be6a8ab44541df83d928ea2faa806d00d07a6169c30d9454a01b19c426884cb098a2f8c5fe8fff20193f9e5d68fe720da51f2a3fcbef0cba2fc2a3ecbfb17c644bc59c547b8ce25162a3cc66f0cda2aba850c5a7214240a2a3bd473036215dc026819e955f0a5455754758c2e49d2a39c58303d230027f8c67106360c542c7912f1fe151c61df9114a8db0824a27804d1762163c608946d16460884607946f8c1a1b5aa36d44f0b1e3044104804d17620c6c187809d04561b5c7e1861317ed2f86337865b091a3e9a2c1c583031607d22c1c315063241cc0b9856326ea160ca278be7062a0c645f082c0a8bf19547d34be197c20f140d8866f0cb612345cd8fa79f4e1bda5f0d44d17c1160ea2f818b02e62c142b1946d289e160aa36c315063241ce2c382c08b074dd457e8af528da2c340ee858300b606c433790730cb551b618a83190c9e0b029bac6710cde0dfc9ba546b8ce2134426584c517be2f3c1bf8ffea8d3008c0128b0ea8cf19bc3368644a8cb16345845463a89e15bc1be867109a2132c26281731ffe163c3308c1f0c123baa9eac66d0cba4f545e54bcda89a2f32a30c02300ed29e62f78a78a8bf062c2cc81f4a8b70f2c1e88bcea8af30041e58b02a89b0c3c18a866d288b0da434a41dd96062f9c1e28bd4831707740f3818b16b12f065ea83cd17e92d6618c8315057d2d0625490be8317079c0c583bf1682128ca22944c968351340c586f3877e44541d343bd877a0f1c1e68bce877b2f8c1e18bd0874f2f9c1e18bd4833715b4322418b83d630043798f3b0362062c1d3906716b1062e0d881dd03ce2ebc5e0877310d2066c2b885770316512a0cdc1b10de63cec0cd819f074f07745cd418b83ba0dfc01b86710cde05cca278545172a15b40c58ba307222d0409690468337066c1de83a700b62f9a1d3c1dd03ce066c5d7867106360c541d38f9b04950e9e5cb9457061e0c541b4945b00aa2cc4061835d249e24a41d38924833707740f3819b28ae511c02d945d8cc22fc2a2dcb6700b62d82a2bcbbf00b62e4a81fc51d207d066e0ee81b10de63ceca2b819b1735515e0ee8baf0ce208bca2b8ba50466307ca2cc58f0c0d515e0f394538cc22f0a379c1e703d619b4a298bb1174e198c5db856d0cc21bcc5dc54558c1e2eac2c78bb4a8a707740d881e70ee22f04a2654518a52196aa27c6710cde05cc1be856f0a8951360f58c00a89308bc3034bc18ce2134426584c502e62f041bf876d0ade3ffca22476d8ce21db45de90a520562f223b6c37f0ce2134433784cb098a05cc3b68fff0a8a163ca24866117bd51268528661183d510e60c90a517b11db62b4856d0eda15dc3318ba28edb1db49e5c66318352f063389443289203141178bc127963e6ca2353cb97ce4f2c36d87190dee123433087ad18152f06a2586710cda2efc5de854d1fc6440430b8f9517822f345e38693047a1782a25c5750aee2e5aa24c6710cde05cc1be856f0a8a1634a2254478cc22e92a22cbc30cc2302aa21cbe7180e15d430890a50b4e15245ea8b9b0dba5106601839d17e950fe2a6854b17b9430e88a84670ec91196206855121861192a0dc333283550f603081e1011150ee0df805b033950e61078ff6a86f014c0df8231033933161078cc4a86b018401b81dd011150cea1989670ba6251aa19c5d10b9e2522a18c3c1081a15441d58001071d50be47b88e104c224b20cec5770339505e1a384db282d50b626b9298a85717c47ea542982b2086aa13c50706a60562161c2f705854f369e688dea84b184c36b449f893e45faa11cf3b20e9508602e80868e23008c3885029809a1c460de80768def160c8144413882600b438886f6a83f08bc8994a0994124772a0ec4c70a354a360e981cd1b813b6e27a928c9ccf375c76d82811ccd4b3e1a992cea8371a443415365a6ca0d92a0cc2650d7d505e1929299251e1d743b38f290e0e4b9432f8360a82b1e44972462188ae17bc78586210f0e1d82a09c26506bd50461b08fdb0a25503e2c483b4a81b3f4428953e385a23d029b6c32126d94dae05a86c88d0b1a6434246f983f61be48db51e7a32218fc8f34153869a054a182c2e9060910ce0df8432a527057c949533d85da4daa8bdc34b22f5128603584a0a613009c6eb519ba67a466a8ebc4fb23ad1e2e02d878aa4670d1c919428985264c241444db59b6a4f8a8b9c55f22e53f4e27a8fd30a1d383e64683cd195d08de11b8cf11a2208cc67b42379c1e08dc6f6540b83aa074c0e38c52a5270d149495409a3da23a29f9c5970a894aee21392ba9c0f07440db8e06a7e34fc464693f3195d38367068caf037e318a1ddc5290775501e19c8686941328243da528da51a1442a02c4f523b9500e1888309053d50062898fdb06c9) (ReplayFast.packedGroup 6 0x9b45eb856302e62ea42bf85710b0a162c5ed8b950b6a420a2bfc6710cde21fc2a243a984da2f5c0b68bd1031e2cd421d83a90e2e16745d443a980aa19bc1d583a90ae215fc246865b17bd167633887810bf610de8188bda84db00bc5d481d5037e2ef45ca82b10b8506be1f68088805f05b478c818f031619c40178bd10b3a2d14891843717ae15d4a1f8637163649e45ec86150b4e1dc43ba8ff90dd62ea4136910d052614a48a7820904d208bc0d784390c0e2f6a0d7d02d20262e5402381ae84db2d945d4830f062a19b45de836904d918de04e8437031600bc2ce8b45224601049ea8293179910de017816d1e3219c43368563086e171e2f08bd88b3b00bc0c5830f098a03542ce8bd924f205222cec02f086e2f5c2ba818f02da2f442ce85290ada171c5ef863717c22e5231bcbdd17ae035415886631685171e017843728b5167621b802f17ae16742e1d45517bd1676017843717ae15240b68bd10ce219bc0b9859d0a8a16542c68b95215e2f6a2cec16d086e00bc5eb85490aea063c5e886150b4e1dc478c8377031619bc33688350f7220c42e387690c6e19145ee4437805e05b478c818b0ce219bc33681730ac610dc5ef85870a8a20d441885cd106510de0c5818f005e158c93586551f4e2e52017c16d1e320ddc0c7818b0ce219bc3368173086e00bc51385510b3a158c37b840d146a20c4417838f0a8a1c2c2b885850b0e28cc30585c3183e19443b446f78b3a158c513843702da3c640c594670cda2ff424086f71482173451f459d944e10dc017816d1e32063c0c5866d145615b451785750b3a2ff42408a4114621734811459d9fd6167450c4a2f97ee304c2068481146128ae5138551086e00bc0b68f19031e062c338866f14562fdc2068831071e28cc385860b1e7630448129075173928ae513816d1e32062c515840d0c2a28ca515c575144e10dc0b6818f0cde19b45d68617204612043228bfc944f05b478c8c03144b19c43369390943315d430a8fe2942f062c60d9279165110de21b843e8def28d431c8a30887f05b45fa426d86ba289451085d304d910de21f816d1e3219c43368437081a1bdc2b185e118051f2636e8c188def103c206818b22461bdc3e4818b224649e45e393cb181d1f2658c8b290cc62c8a37bc18b224605b41d1818f0cda4434149856918361bdc50b4437887e05b478c83a3031e062c5138a31086e443c37bd47507e110de0b68f19031619b451a8639087e062c0b68f190cda28d426f818f224619c457486f7182610dc9c88c1a886f15342ba86150b4e1dcc3b888691ff23faca188001086e10d41d6847121fa3d9a37bc18b106219c43378315063205cc2b185450b1641ca21fc16d1e32062c5a486f7087e28c40c5866d146a51e480246f7831610342078b4f24f22c3a21fc16d1e322d2421f866f0cda19140b68b490746063c0c586710cde0c3c336831902e62d4c1508a17032a003c01b803d0a8a2bbc1f88b0f202a16145a8443f83160c3c33683190ad215b482d8b4f16a610345188a350c7e28621c8cb0703ae2eca0b6c16d19e62abc9ba42bd887e1ce20b6d3d30f920e8c0c7818b0cde132c2678c0117aa302c2ba9479181205b45a5910d0a5240dc32d416d874619bc26784cb057a2e6c02d83910e163cec7fc902d0dee12343d68c070bf205b250bca2f145618fc50b5477837e2ebaa3ac03728e70a4c0999471a6b2038aa2dd45517ad4f4e9ba93d3286b1974a3953d3a8a64dd2886c04122194dd63e48c0096b31a4c60647c996b2158c0c787c928ce2f5460493751696443c32f8bc2a6eb15fc02783910e163fe432a83ac8f93133c2b18b590746062c338866f099605cc6058587057a15145d78b9b037a1f2299bc80f0b9a1fba969c5f90be22b2a5accb0303bb158c0c586710cde00dc1f5808900be50d400a858716b1063e1df9115031e4b4c0ee500b809a18340de86d69e33062c26884c5085649e42144b5ba8b62bf41e18afa93874f1c456892b02be231a178d00b15fe0f2c5f1418fa5a6062c01b818f26ce43ac17883a717d10bc60c5818f21d600dc9b38315266e0174265805f02ba01844e18bd705e22d524e1c3c318011bce21d890285e30c5418d8249172a2cd45d48b65046206fc4e1418f831e062c1df808a831f063c96986f2831f4cdc18a805d00be01840c58319031e0bc42c382c896b30c5418c82c885e30c5418d82490996057459d8bb116b62d641788b6f029a4f4a0c7c31506364cdc02e80610492005c0c586710cde05cc2a28563031e2ec478c8254a66f00dc1df818b01114b4e1df933725a64dd29eac18b06360c3c0c881950ad208aa99bd33717964f545eb946d979605cc2b790a3173a062c8468bb1037a51b29ead33717aa513ca3886610cba4f54a39d479181151c6265837f02e6131433884d10ade51767ff8c0aa8ab198432e8bbd28f22f729f9cc1f183b197460e5375a66e51c457d4b0b8cba2c2a99bd28507a20efc58192d383164b6a94ac23514a54a166008bcb82e6158c9ba4bc58b2a2efca2e8be896872f145de8bcb168618549695121889e165c0369120a22f00a47f550a38ce219bc1bf93f2979b2ef45eb866317b92bae338866d266e1784110840715d600b493f4aed8b2219c421d8607048e2bb20c5c18b03be2f346004fc38c36183c5da4bcd979a)))) (q (q (q (ReplayFast.packedGroup 6 0x43ac2cc816d289e16340108371175e063c1ae902886e31664001856f0316009413692791dd62d3c330910d178d0d76a1186ac84db000c2b7818b004651a4886826c851f000ca27858d031643ac586866115f20a54585426d96462cac3308b1884572ed40de8ba082db01bc18d831525f2075c9fc4059a22a000a017c0652065008600187650316423426884c50b82113c055842e800701640108bcb005e01bc8908002813f0594a0b4021813e01645e5802f0006063c01086150a9208ac5d48b95009a05b43b7822f28f62f6a115c003013e063c01780591796008430a911710d21dcc93a8b9a80432f5c5d88b9d005215442068021071d066e0e285770c36428204fc26d180500de11981ae805f000c2278f19005e062c0b9809f0ac62f2c5e78afd006e4d9c0cd826d17d610341158bed15a20ea41ae422b8ce219bc2c288750a89066e017809f17962eac001844f1e3218645128bea813f00bc0cd8afd000600bc5e78be904da2fac2068037089e3c640c7818b061e13140b98bab04562c7404f8b97037e10cc4188b3700ba0a3a1aec43d166d027e017818b00062f3c5f4826d17d62eac206844f1e320c3c18a809f177e07541ae8b66813f00bc04f422b8c2a1534209877f04562fb43cd8b3684db000c2278f19144908ae5cb944b04d9066e115819b180109b60df85548337066c1bf867109a2132c2628173180630242b4865d28b908ae1158b0318022f54136837102e6428c2b68c0886e309b4001840d089e3c64031803703160dc42408b4b28e62db45d7830f062a0e445e1835d86d20d7451043718316165c5188fab06e20e465d781d517850dc626584cf055e49c2136c003081a18542278f19031e062c1368b9b28ee15dc2c786150a9219c42d3877310d23fac0009449033909b65d08bb5037e28ca115c22b15ee000c1158afb081a2c1430585ed089e3c640c5831b062a09b45408a3304964be4158947916162c32115c0030c160dfc2278f19031e062c18784c502e600dc0318c010a922ebc115840d08260dc41478b2086e328cc2f6831b062a093c38a8a81046a10da115c54900c6182c2f6837f06360c3c18a84c504560a3c1278b350e2a50dc5ca428f8122021400f80d9028908ae2e0831b061e08ac58d84110422299a001c05900064a120eec05f24f5000e017800317cd05b60e2804d0339000e00186712056301a001cbaf17ea062c02c816d17aa2fd40018b03031e18240c5866d0052075c85287730eea21a437581dc84db08bc119871515e9077693f88e30ba623642fc826880b300bc5f34003805e01645e7800317d5027e158837128fd00b632e8bee8007062c0018afd2276082493c8b1d005a07745f4818f0cda2894203927f0e1e1adc7878b37051e119c3498bf28007062c93c8b1d005a07745f48bab031e19c40eb8003214a2fb4512901f080e2e5c93f80218e1a40a2001c18b24f22c74016818f0ee61ddc43486b5058e008403b82090006027a0eecbab0ad2063c338866f02e6077457e826d172e162c2a2930d0fe620242f78bec84db19c40de804d20521ab479d906d20622fb202cc18f031619c4337817306fe2f2c02c8bd7181e49e42b48b23214615145d8802d173a15c42c78c11046606bc0b68b04835f06f4026902120510166338902b00b1064e7a38ff080b305cc02c8193214615a47a383e10721064e0c58193172207140b68af68327062c0df81d715ea05b61f092da80b305b40c94021831e062c908805900424a020c9c02f02e62f642b4945528d505b61bf818f0ce2134426584c502e605b40c99443214a15a48518fff0eda307ca3c8c1c83270dfc33884d1099613140b98bb30ad23ffc5dc943528a505b60c7818b0ee621a40b68bb324f22c5c016927f080e28920b6cc070ee621a42a6818f0316184451683e1180615a45128aeb080e00a41c740598ce219b42f4402f887e19c4136903104da0164017840d081e05b478c8a25181e06bc2bf402f82da3c641d1818f144a00bc6078bb10c320fb4563402f82da3c64512826d005e0e8c0c7818b06360c3c2bf81af013a08ac2ce80371f2a064a2cec39107e21854563457f8ce20c6c18a85fd018a164412441af805e05b41d1818b0f3615fc01e859d1722075c0d78af48b3b00f4017816d0746062c0e281bf15ee06be02e81ae8aff2c5c0df8b14886f2cec59981bf16610ea602e818b098a1672136c26d074605b402c8f190ce219bc26584cf02e6289460c840d075230442b18bb50c3221d42a28587183e19542528ada87530164136816d1e32289460c840d0c2a05b41d18f19005e132c2678bb503aa06fc5e48ba1055e0ac42578b5d183e124456d426d82da3c6402c83a304da10e40c783a9144a303c30783ed159509b621c86710cde05cc2b1826d0a8a21bc20686710cda178443f8613176509b62b184390ce219b42c585e107520c6c18a824b04d90ea6206860b15a109b65cf8bb30c2603e61198a8880b305b478c86710cda09b45eb85630b8e09b45eb816d17a219c402c860b086d01660b68bd10b6a2f6c21c85b517b615ec0b683a917a23c640c7818b15a215fc208878316361c6404883ab008e013c02c8afb16aa4ecc07c80be8b6b0ea40c5826d17ae158c0b9866f0ce216142a2800f032a1e6c5ca8015005e13145d481bd15f616767a993b28aff) (ReplayFast.packedGroup 6 0x1ad4271823d206a0fb400146d78dae21d42e988428daf17342e7883e800721ac10d80028d6b1a4431b86b50d6e0da418a843e8d6f0c3c21f46b58a7a14bc2f0840f06fe15041be83ed10ce21ac42f85cd10ca191431c90491c92186c77e46ad88ce1fa231bc37f002e003c1be85e907e60bac174808484db09b471545fb8a0a129a2f4c40f0fd116de19787088b3b0d4480445958a0e48822b6c5532871103e1be859d0b2a103c2b64595881e16522dac20f250516562da859d077e16541e185b68b2b16d41df85951dc9171e28384d28b870d6492245b786fa11b421f8e9a8b6b0dfc1be83a718011676404837f0b3e103c7574595887e11b22c1c20d19a515c6107860d108515b62b68e8507863b022b6c3c707823a422aad0ad0909152e445863d10b1088e21283fe80ef19cc349400389ce000c33980771b2214f429b851d206a17f428282c10a96088c6d5843910fe184c6bc454b8a7a14dc2fe837f1b1a152c21e843719bd152e1bf887f0c2635d2111c37f06fa0fbc29e852f0a9621fc43e84911b3a34ec305904d1b36050c11181448a9710ec21c8ce3086f005c00d80be80ef01dc29e853710ce139c2a584370bfa218c2f78d948a97219c29e853706fe17f443185ef1b1910de03b886707020e0c2a5843709a5152e2838863104610ec21c91808a67138c92944438caa3682001c07700061fa221bc8630a7a14dc21b40038a7a14dc233800310ea21bc2738443086f17f42f78b72800719cc233853d0a5e178421b837d0ba61734421887f0676139c221831b0006089a221c53d0a6e17f41bf801707020e0c00d843f09a6363c6d68507088602fc67244379b522dc421f4077886e01dc1bf8b670786103c5b740779b4610fc1bf840f00ed10fe1c083830a2e1464269443786fa360a219cf450aad103e1df85370a5e16aa206c3d1260d0ea61398335238d0e46790917a871f1e1c30e437186b205621aec25d1ee90b0629b85410cb50aae27984f110f90a3e147886f08ba21fa147c45108ae21d2136ce3d09223512115c2ab216506be29485330bc9067e79d819e831f013c01390188317153c2d3416d8662459207cc32b0b9e136c33d40779b3236441e38d8a80eb02341b483330d2501662a781cb2201012e2db903b0bc1008e272941a804300840118bf4804b08f428f4023800619b48618b588043008c010818b000615bc1be86710cde12b401290251f86012c03a8a388097000c2b780250ce20df43379025180e000c2b78021095a01640254075980e016621c8be68097008c001856f289e0094338837d0cde40947e1818b175e43ac0d58a8904b63e9455c40258046062c18d8315004a3f0c125805900962eba02cca39142217e4603404b804600de0df8b9a804b000c2b78021095a008ca27818b0996133c2c684a5175e2e6c605861b037e195452140238042000c02c83e918010086001856f031601d4011910d16060084a368003289e15c40c78be9168e16142c5802517562fb401b8b9680432c0c0c580030ade008c88690eb052a01d4227944f0ae20df40c7817300422fbc5a3854b004a2eac0eb819b201a2e5c3bb82c700960abc5ab402182e6000c2b790a300461b6c001944f031643ac58181730ade428c2cc816d09960df4262867109a23ffc011829500ea00842278571031e01341b88077058e1ddca3e402380ea000c2b7837d0ce213442658315098a0c640b9802315fa428c7ff82c0804701d4001944f0046162c2cb8bc4804701d40c58003211a0824a27802328da2fa45d58bbf172e16140e9804d284a2fb2011c0750042000ca278571031e062c2cc92f901f249e41158b1d17562efc5cb8023035e19841198bf10b1a2fb2115c5990006513c2b8818b211a08242b7837d031e19c426884cb098a05cc7ff858f1f8609b41158ba7179200dc5c9422ba88e01343308bb90dae307a07cc18b00064234104944f17d62ecc5e38b9f0b1e518c02686d7183101d61158003289e03e42ca867106fa19bc2b790250b1601d497c828f06ba307c3308bc886bb0a3c7e1818b087228e2147c0210316303c6089279202a2c8a03ac18b000615bc88690eb052a08ac338837d0cde03e4812944f0b2a162c03a828f201d01d6010818b181e30445a68b6f24f2048403a8b22851f08ac001944f01f21654338837d0cde15bc81281d727e6013c010901520de152c50b422b8ce2000c1be866f0ade03e4812944f0b162c145848fc30872254207cc003289e15bc07c822b15ee160c3098b050b0a2c22115c0f90042000ca27818f03160a3c30d8613071e304460c8ba104560d721c7c003289e15c40c7818b0b0a303c5ce92791646008c80e81ae851f013c07c80210006513c0c590eb031e2ecc5c89279144a2c5c2038023051e2ec47e1816d00ee1ab479d941f01890a3e5c8866d0b0a2ed421c8bbb219a142c34940f9975e000ca27828f01f200840c5838f0b0a16346078b9d182a49e40de826d0f150e3e5cd80210006513c0c5818f037a1b7460c8c1106bb49e42c38391183e008c3c540f986360c5457b8af5160a16141258b09087203e2147c18f051e0d7457b8af5161206fc36e435d8b32000c010818b21d6063c027816d071e0d7403b8023072249e43e48bb287232c5c36e8b26871f00840c58b9f174249e480a8b14851f0a3c5cd818b0006)) (q (ReplayFast.packedGroup 6 0x2a423e0ca850be22b823d0d2d314f229d23bfc0211716083c60c47698b0e196a392c03500be04b40434709959a2a9455446f98df225fc168897c8df30b5c16e8a148d6f4aec9ca86868d47000c2b4925e8cf7003483442ab81be471a007d17b1e463f92001c0030556003c00b46458922362a29bc321239d0aae00182aa8a67195491942ab900614cc1a3800f0f9214dc92787fd05561fe432a91e124661ebc3ed8f290f2e4a1c40745e984e63d7a2b8c73f0e49150632a82bd89f611c426b850d0eb63c843a2868b0d12124c18182bc8a6f14dc43f453d8c72137c8eb4537801e1f8c29b9417101e1adc29e87fd0a121f1c3f987f909ae49a4404453d868e195494784d70ff114de00793fc8a67003c3f1452f86420b3c1b042c18bf23f4a111c38f236d02fe26284cb0a4101d631c91d68037141c2738520802f1a646d1400f802e000c401801b0fde136403a8809001e4c3427a85110eb63c8439591b70faa3eb405791bd0fe5005e00b86b70036000c23582230581005e00b801b0a7a14bc2f080bf0faa202499b807500064c342f8846b1da502fe007832f0a65006e2eb800e802f2024007800310064c3400b801b10461fcc05f8fad0faa22542f98d0908d613ac055869a8a6721ac7c1401d869e007222cc2e31f91104e27a91b687cf0d2ca15428f86a23e62111d197001d01d600780031006175c147401d85c64422007c331001e13b43b48331001e13b400e868723e6000c1a782e300e9007600e8223001f000c1f387cf0006200c00e844f21b61f04289875d1e5214dc29784130d26003c2d68834882703e41959171110d003e00186930e1214bc2a086450a7a178c986800f032e14cc7838e511bca15c4782440f881e37046e681d318a9103e2078c8303923872207d28d038e31d21f3c69321b10e0632a8ef083731e840dc81c7039606cc6fc41b9837206d4988437f9fa23f62056c34b0df1007686d80ad144a00743bf82c18006200c3e0850910464c3440487f30ffa17bc160837e86fb13ac215401d9012000c4018823015a28943bf80ad0bd24c3429e852f07020df425f84290bc621446ca884d003a0d4478d939a86ff195476b41df8d4619ea056c003100602b422c80ad0a6e14bc20985af05d20df420788671d120dfc7538413015a077c0f28ca7078a0cc46c9836906a6086a0efc40f10ce398c1be8e8903be375c2ac81b1261a3b4c1bf8ea71c12016c4258e33046641b436c8fc1227233448358d07049a0f9a425c1ef03bf4c3420788671da60dfc753837d1d12104c056852f001e065c0f481df227a38cc1968e09194e08cc1e2902f1095219e29e852f0bc9217e0e38dd6882714f429785e5081e02b4986837f06fa3a9c7698e891d9a0f0c9378e32881f02b4207841290770ba48fe44139076217c2e88866815b289c29e852f0bca0efc007801b015a104a2a8c213041a38ca209d30d06fa3a147618e2f1d8a333c2a88412945708fc1154a2780060a3c4014a2580060c3c18a866d0e1528860108b84943300846eb820f1759219618d8864942f0f1c1e98c888c6f18dc2f048958faa02d43e3484d8be217bc426488b9f1647b243fc003100521f632a84fb246521d60e481b303963192437cdb31b7606f462641b99bce06e470d486b86a614bc007883103fa089c95c82e903290dae196836a90d30cac423d3bb1e5d152e1a294188a6714cc2a54835912a211c90f883490a314dc297837f002e003c1be885090cb00841134863869a3f4a42cccbf192d21462d692bc90870be433d483f9e5219d2419c47f0d4120c6010831b061e089a3e4c7c90fc520be192920a9047202422b87f28f831f1c0b087c08fd30f2c64547c982c61f1a3dccfdb06c11e2e22885108f0745dc3ae47818eb6144a3bfc4eb1ed10db6171836c8eef008487647758c7a3d9a3b6c17d04c236ea3b4c01b253d1d9632791088e2f114c8f4470f84ba312a385c69306dd1c26177808c8def0d1c37b4149867e05221b5c2e306d51ad619686b48def0c849bf93808dbb0c948e646db86523dc48c846d78922357235bc66d09da3da2299c6390a651ad613982e305411ab613982e3069e0afa2e3c4511fc114ce31d8850887f039432784aa886f3ca48c8438f9fa214321c1c655234e4782001c4370cda14cc21f87f3081e14cc35688090036005c21b8383017e113c00185990a7a14dc2fe85ef0b8e1f8c9a891ef0f6617041c745c7901217bc1c187c70a7a14bc90685e51f5a1f5405a8d108707139433683810706171a299c40f06fe0df429983ef0fd114ce20787e90a7a14dc21b85fd0d6a14cc27283810036177c35b800303ca005c82880bf049a0e0c33684d30a0a020c29186910fc61f043fe87c71fd2057c78846b7800614dc29785ac8d6b14f429b85fd10121fcc35a85ef1d891ad622987ee886f202440787f30a7a14dc2fe84370d6a14bc2f084e70bde1b6c28b86b70dae3da236dd3371e051b5e010831b0bde306411386d68d6b10dc29b80030a5e119c2d544378a7a14dc2fe852f20a210dc35a85e10fe60dfc2f793371da63af421d8d168d6b14f429785330c6f175c2f140038bd2000c1bf837d07da18dc40484670fc61fbc40787f3064a482c3ce8f2126a118de40487f30bde14f41be837f07da14dc2fe866d087e3bca001c637011a103c1bf837d0d22) (ReplayFast.packedGroup 6 0x66068001289900b601c90928017417c3869460800300043e38c0080031f1c0108baf005a000403781f1001600dc46a400b879600dc18d831517362f9c0c9824b00b2301a000c0010f8e2ebc016819300160c6c18a824b006e008457a81f11612016630882331421002e26584cf22ba002c0988b408017018c18784c502d5000602c8c0b000201640058baf005a062c5f3819b089e1f1c18d8315049600dc5b69457173605d46038233031e281a0cdc66f0996133c60590372161063e265831505660ba41768159148e26040af89c680b30164005417580422e14107817483170a441d34175a8820e9a02cc65d061e13141d38c0922260512005cbaf005a00dc000802106360c3c2658315001601640c7817516fa2d84a14805f02624bdc112818b1629063e010831b061e132c18a8b8316ce50a402f813125ee089458e818b841a23aa0bacbaf005a00dca2f405995ea517c57e400b806e00840058af515e62c3457e854f17c2498ca32400b806e008402c81750016153c2a6854917020e745c4417589960c540ba8b608017008426884cb098a133c0058f8717c2498c2c68b8a8017132c18a800b16ce05d615994288017132c18a8be124c614e42c68b7328524a2402f8131077a021c593800b0e6e43fa02cc0210ce20c6c268830f09960c54262866d174a2e3c5f88b7700b6153ca14876f00be04c460f92f7010e3e541128039267211a2016c001056205d47a3802d161a062c265831500b22bc2016c0011e8e05d4158802d16da0c542658059855e50a2016c3cb16b62fc402c802c83172d6c02c8b0a82eb132c18a81750316063c1d3942916d9062e0f08131011505d60f0806121cd05ae97b814682bb00845bf40598cde19b49ec4001975e066c401819b000200e40ae816b287a01620b5c03909960c549db808680b3067c3e3819b14420a4418d831504360164117824b049217b4057912f02d609a41078c0f17d62e7c2a7861b287505ae8c089ca80b31f1c0cd800114420bd40ae819f00720a4402c817505e205ac0c582311ed629241078bea83172e745cb861b00aa10ec231416b9f72062c2c7816b0f422e820bacb3b166205d40ce4059843613442628059085e1f5452f8b7116d21044588419d84360bd459d8b3116722cf459b854f0c36083c02d819d1396003c530415d833e000418d84cb062a018402f805d285205741248f4f16590bd60e581b317390bc65fb8bf91732153c30b9436833f1f1c0cd800114420a4418d8315033e0184031805d05e2092417a823111ca09a410786f317d50bd617a8b3a833f30340cd819f00010bd659c83c7166d0bc65ce8b97078e2e620cfc039033e021c26584c505ea40fa0cfc0390111063e26584cf056212a43c9418b97ee303c30c820f173a0c6c18a8b3b049208c45294175a16e05ae0b581750316294c544877f041e10f459e418b89a2132c26284cf04622cfa0bac26917f64a5459c416b9f86185c5fc405989960c543fe400183360a443e3802102ea067c40180011bae37845c387f315e50006010818f05e2072c2a78a0b03e201643b987711f823fe40b58001004e2bfc57e906f20262bb45844059839601645fc8be30c2e15d40c540598396186c02c818b0ca60ac45f8418f97ee303c5828be90aa607241e4818e833f0a44338866d0ff2008413486eb033e2e246078beb0c36446a0cfc6eb0faa00fc010820f0c322e1c5c181d70a9244042ba804f0ee241bc231877f08762cbc2c8819f16f916463388591048e181a0bac19b0f8e008440181750dd617545c3820f181d1bae0108af3041e2c1a2eac7c70336200c0ba826907a6075c30d80211e8e07c4516426994322fe20bac3a3004209a42ea8dd715fe072c013817502d5175613480210522203c57981cb0c3628347a381f084d31f6c40180210ce22e1c5fb8c0f160a18642a981c9004e3fdc369877d0dd609a4117911f080e1754a2c8c108fb7200c14884d1098a10bc3ea87db17ee303c591841111d91f6e401829110121f6a407c3d311d520263ea88eb07a62c0a3eac02110121f545c44809841e083459247db874600846eb8aff163e072c88e81758d9e3cec4048b9902ea428c2b587da901301347f34803852219c433687f98ace178a148c02106360c3c112829110c91fbe031808683371f1c600819b17e91f6e5fe865d0fdd0ef600180330632133c0489055010d066e0cd83cd0c3624ea0cdc61b00422e042a783bd041a2c6c3ed8b950ff22bec1e9802703351fe65ca80211702153c18784c500662f04a1b8b3500ba021c09981448fb700845c083bd041a2c6c3ed880315f51f6e0108b810c36446c3ed43bd80422e042a7861b077a2bec1e980270336446c3ed8b94877b0c6c18780210ff208945c0854f0396186c265831500660ef45ed8803172a42bc5e78063010e04c45e0942916c9200e019943c877b0c6c1878021044a00cc062943d07791ff604393b720850ef65ca80211702153c18d8315045e09248978bcf077a50ea3fcc0211702072c30d867106360c543f98afb14c60ef43fc858f225e28342ff81e104911fe67a38bdb06360c545ca824b046623923f9c3d314c51fbe5ff82b117311f8e31e81828fb73d1c5e747d584222c4a3e7c1b303922bd23e4c02117222dfc0db8af68f8f303433691490d291f063e085f90bde))) (q (q (ReplayFast.packedGroup 6 0x1fb42298806955f1ce49914aa989c63eca548ca9110192a961bb8379088a17bc4034a9182762a143fb4a898276220c542c503148529e61ba837b0c72137c801928694eb0c94972865f24b1299e5298a26944b1a845124a4389be290a531c4fd06f60ddc32a8a53092529861ba80230c6a458c2444a538dca1ec48e94a498c72137c2414a4386ea0dec1bc863922ce12f251fc37b06ee03ac24a4a258e8e289251cc32d204d122624484b3091528ce98a865a843b08741444a318c6a19aa517c27305ca06248e4801e945b099c1b240a19e4a3c840504a27896612c4512c6550925288619f84ed2081188e3118f8d1e5d286627286868aa34fb42a84a158a0e0e9c0ac487788424f6a433c32328251e862fc8fd48dd70cfc9f5431186223e122a9c7050e861bf4790834709ea136c43b886684631e846d641998462014c0cc417382e6154a03fc17300fd18ce0b986328c8705cc321468382e61baa001c1730005118e0b98462887705cc21d441182e61042317c1730c5d0ef60b983bc874f05cc1d340f782e603da1cec17307390dce0b9837285eb05cc17a41f182e607c2085c1730215066e0b9819a833b05cc0ce418f82e6063a0c5c1730315007e0b9801e80af015c83c462d8c5a1a0a508c4bf02b128360e48c68941706f462c45e3829a225a29cc1bb038e3122134c34b1e6d05ce13485390d2a05cc13485e31c7d281e273906284d305cc13449cb82fa0a1a11dc3910df9023e0fd823a8057023c0154859992e216476883d1195926fe32d844291234a1c3ce8f2123c521ce8b791d290df0b4436e486789b61b02432c11f18850ae62748686856b0ae415a831c9083432c0ac480583b644323ffc56f22191e4626d863b0f223d0a3fac33f27f50a5614a90fa8e23178492c45518aa23322381c2570e0510ae275842a8aeb13d48ef440d879a10322a7c04d0ae9077601a81dc82f305e42a74459869e1162097c12f0e21054e281815285230c4c14847eb87c242e23efc02116f91f5e0108af2854b0d54152470386861c0a21dc33708751f460b193ce8f97058c8c342fb84ca3d6a13fc2fb04fd1f0e1a58f348f7b513c89247b98aba45ca148c31b052117869b086fc8a7f47543ad45318f72143a0bbc66d272d05ce29f853102ee05cc29c833b27ea089405585e08bff210492c40a1a4ee08d4797402b805602847fb454390de06cc0e48c5c8a7319b443381790bfe20143ef87cb0fbe20143f587c302f21ffc3de8aa10a861f5c3fa863d0a7217fe1aa87d08a731f7c402853f0a7208bc12f85f10bfe39323ffc15f05ba0d543e8860384be180c79847eb86ae05e23e5c3ff013a1ffc3e585c10d3247ba3e5c4130f5e1e1427a92371f3e1f2c22e85d70fd5150e29885431542192a42ac4e52069187e30f8f2e909b0b94426484582be4b52420c6fd1e4a3c84405483d8ef64c3a41cc4f70a99202e93b933f1e5d1c2e27a868c8c8f0fbc0f683ec829313b40a445e38fbe1f2c132880484d30d3c432866d061e1c2c432830f06de20e47d285310a86219433686470a7e00042f183bf108221cc41e823d112209a430c880b176d210629885430cda191c4058c1a907b14c42a1866d0c8e05cc2e78855171a083c5db48399f4a14c42a188650cda191c29f884510722edc0008c21077e26fc2f188411836173430c883d047a2ff24dfcfa50a62150c432866d0c8e20e43498c2090ef1a34305851090e721cc44885d110ed21ce2e985cf10e526be4378c6b036e379a42ac8550c762242405c80b0c761f5a3abc75718fe048c61b47578eae048469349819302046c0908d18930330dc08a8c3c92ff049c08d8d4692fb0d1c44ad1911eb214ba443c4670a4505e6336817890ff119c82846f38de60d9241cc8390c7621120bcc33f02f121ae18482be90cf0d3c432c33102f1190e1aa81fd049e0cec18e827904f6190c05180a7003d2146229919e909b068c7e4484b9cd6197c7744835a86623b447b85cd11f1208e4578457114d203e285880f137e26ba407c45708ba26aa404c8c108a222fa401c353244d1ff6793814e854309cc17382a08ff3177c95947f389be1a823edc417097612123eac35905591f1e0758ea48f270e3c8bd477f86424f8a3bec2570f3d1dce31e91d68edf46443bd8fd882eb0cac2e981748dd70cc427391450dd6051239bc4f10a991c3631e84868de73f6c2874435886a10e435087af0d111baea13855325491b0619291c306c51a8e2ef92b08c8707f41248f7f0d460892095c12b0d820d82319c507055a000c0ac460782be0d14094c129029d17569b58fe48b230d1c947400b879e002a03fc07f00f6007a2bac1bd20d915ae03391308aa7024401d80028a9f1394283833f028a451492b82ad02b20244001427180d20eda064c0c904e21aec077454d89ae143a215c397015210aa2a4c47109e212522a2c03f25760e84253c56b0d0d000e0018f2a88c7000c967443b80064c2a208c00327cd0ef600192d6874f000c99840f7800603da1cec00324a90dce00192c685eb000c31942f18006437a148c003259507c60018f5083bf000c8cd419f8006497a0cec003237d042e001810a8337000c3214193800640920c7c00306e5062e0018544803f000c00f417589b613d40ef416b88e204c626f91e680b319b4606830f062a511201bd15d094d) (ReplayFast.packedGroup 6 0x27c26d83bb09ea1f142848353212e05643fb81050a961f641bc80d501c2121417a873b0fe20e443e943798a120d4c98187f70a961f641b987ed09b61d1a04fc09f02ca1f8204fc09f09b613d41bc409f813e216a1bdc7830a1d0de6223850e86eb0ddc3fd83790e820f54406872f09aa1524408882709ae13d41ba837b0a9a15543ae80d501ae1cf441084830c6a1ad22a4c72f09aa201c3f88457281a3cb226ac7c502c21efa1eac3790e8213d426a885d103e05942a4887909b20f522a4c4f5111213ac0b288570aa913561bc874109ea189406a87e10fce05943df44898086444c8da87f487ab0b742a4437987aa1d041bb87fb0e3e0de406a84f5027612243fb437989ea0dd41bd83790c4a217495190cf211620b426a84eb013a04ec43c87390e421b9a1eac74106b613d41ea837b06f21f343f986251112135c872869716f11fce27a80d50fcf1fdc2aac37506f6135c2aa854c8f9b1d041bb81630ff61c7e3e2924506b21f3438f87d28f9b1894406471f86ea0dec06a87f70fe2135c38f917a890b0dd41bd84df09091d2e95d87f48e630c8431e873106c11cbe284909706a60ffc312872d82e6056231fc4f30b8d105627b813b14861fda1ddc37b06f204ec27b816121c90dde1ea880107760ddc31f87ed0e5e189406a87f723e2105231fc80d0e5a18fc3a084f10fda1d1e397837506f214347f0875d0f9a1c8c19d922d082d1d061ea88008e5f11443f8463f901a037c39687f70c7e1f62396c3d509b6138443846e78ea622021bbc3bb06ee203437384db16211b9e1ea888f07aa1e64429854b11091b1e1ac82f502a9152e26f863e86ef0ddc1dd448986ea0dec1bc84d715ed0dde2758f530c4a03541bb8b110d8e298c26b834b0dcd0dde1ea837506ee2214429863d1622289c2a584888dcf209c1ce884e87770eec1ea8819103a205c41186550bde220a2a4c37b06f2143c2a4875b05fa1ce21ddc3bb0fed159e26d883d1e8515261bd83790a620c0c87244ad8caa2c1a24ac33f09da15140a4804318620e842b387f487770f544008375095a2f4c256848d06ee12545f283bb160215245b54495895a135c27d83770dce1524287837506f60ddc3ad875d0e8a1cf424a81170909152626b837506f60ddc08d81210e8e152238fca3f0f5d1b9e5f283dd160112b626b88608777018c1dd84ac8ae30d4c50890ce888f1d7439e8a48882b0dd41bd83790ae10f5658286830f8a2c1420a84e3219e035422383d50e5e0dd41bd813b161a1cec2424415888e0f5454487e7160a1cbc20a86e70e3e1a0c58788250fe62052373cb0506ea0de443c91470d060274416841702762c34390441587aa1f9c58280230c6a48342e084fb0e5e0dd41bd837706f2120c39d87410e8a2c343938495027610540729427104911360fd86e6888f1cbc26f84dd15121f9c582844d06ea111c440886d0666008c901923f1d1d111e1ea84fb0fce2c141bb83790e5a1cec3958447088a02bc2f792a5154a20aa396c3d50e5e137c27d87e7160a0ddc1bc872d0e961a9c22285ef14c2224a396c3d506ee289a1eac7e7160a1cbc1ea8375150a139c34190cf1052035457e84df111a008c43d8aa50c6a1cb439e848895fb0f545828683105204ec27390cf01aa1cbc1ba837b06f22bda544cb050d062c2457e83d5151220a2584c72f15fa137c5884afd960a1a441ea8b0911191f9e22687e715fa1fc2588c86106061b1a587cb050662450a586c37b06f213ec39c488386f60ddc1bc84f9088a491c249472f87aa1cbc4414b0b85d23e72397c72f14c6209a584ca6310591cbe341872f10b52c1e16b8666950b0f5427d85030d0620a2512c59f0cc921861bd837706f213ec51243d58e3e0f542278b050a0a1fb43fb84e30d0614843e2869102762a14406471f87aa113443088068ae3137420b857109090f5658387410e3e11341ba83770fce0f542cf8806960f1fdc58284e7219e03541ba837b090a122426f863500462032524c37506f62922552c50115492c1639787e096073cbc21e927695ff1394348851e8e5f201c57f872f0fe11cc6398848895ff11343f3402589c6009428e4afd88aa201a397c4550e5d2bee00084d28e5f13fc1bb83790e5d2be62c990648c7f0dd41bd91910c7e400a57bd0fd09091fbe01c87ee95eb1704579c6350fe92b1e229844490c3116c229886095231f5442a8158889b11342338a9106b61fc427f8ac690ab139c19d8fb102e60512226c44d0f8a1134579885520a220b242bc0d501ae4aac42b46c786f60ddc32a91e109f61b1a576c6a115d92bce5488a7994f21fda578c45322e92a4622687c50d061f823a3c747147f1cf4242454b8e8a1cea226ca91147e1a443f087f115e22a4428184e506ee0de440385ef1e5a1ec43d986e50d4e11342a5814d20c60dec1bb87fb0caa12622a5c379100e17bc1bb85031e5a1ecc353844d016a1edc3838a910cda152c3e987cd270a3d843ec4af1952228fc348850308ce2b1a51fca3f0a46119c3f64aef8bde45d251fc7f1100e140c1bb8379147d2b1e1bb83790fe21f844038ac70e5f1cbc9a84a3f88a63cb4397c5ef0e5d1d3e3a784168fe713f409d837b06f21fcc51f4aed8f5e4782575c467140d2ba616e8ae1864a496251fc747147d2b3616e8f728d8313842e686c0959718e498c4ac78fe2)) (q (ReplayFast.packedGroup 6 0x1f1627f8f7c8a4f19bc7e5409f813e149a3b5c09f0ed5001e04f80068d3b027c34e47bf86761e7a378c351065e07f48478f8288070bd420146a98c92367a33bc2d70f21171e27989fa855b18ec43741f18b42485c16a86a8817307c405c86f1055a02e433b892912aa1efc48c863d05a2189406a834512be0c840f885c70f5e1edc3778707050e219c8e7817b11e6237491c819c8b8f19dc49483450b8e257a05cc67712520ab40f880b91156057c36288c48f7f07c455082ad03e20ce433b8929017222ac0af879f11891b6e2709414855b258415681f10db61bc68c288c48db71efc4b082ad03e22a8448c863b0cee24a4168834709ce0c9419d819d1f6205144aa80130012035436d91910f3a1e8c79086f11e5e0a1c2f6817b2472237412d890703fa0d540ef47bf91e6140c33b892912c20ab40f88aa112320b441a389550db64644919826104ae1e7432788dd120e3c8417683551e5e17b47c842ad817219dc49488ab02be23140f88357055a141c0ac874112322154479834705f6257a3cfc4e7228a051401d86c88e83139c19b92ab228a038436446df8b9e1b7a364c357142a0244156467783e219dc4b08679869e489a33bd0db11563e9448c867911e620ec46e867712bd19e67d289190652175c4a184e105ae18ec33c87a30d4a20ec46e921b12bd171e7c9894c842f18940b983fe83e3257405c86c9120e085c494816302ca231445581f1073a25820f8c0b9129a0594455834709ea136c0f888f30b8e24641688f430c761e7436e8f2104c2477434688dd0c9e17b41768fae8b8f1e642e3894283e302e40b188c5129a059445584f50bae07c44a1895512321c36228876e842f25743648907042e3e944af83311076246447988dd15ca05f41318dbc842f1c344b085d71286136427a894d08a23e9410b850c8e1b07f41a8862507fe495c0bb80cd0146007c86d80b9115606a40b0859d01762312364c95d09ea02e43a0892902c6059446288ab0d92258438688f303f6095c92480af24862532386c0b902ca22ac0b188c512aa1e7c48c870d23211e7e2eb894306964c047a99213097e028c07b8157015e25343c1c5f908a245f2364c0b902ca22ac3cb891906421e0c479825705a21e7c36486fc8f07255426b84f50bae250c4a68751a2f611441c7474192ba13d44af84130f5e1ed479487430e82258426d80f911e6175c90c89428e8325744af84130f6a1d0c27a874111e6175c4a1845d1fb225523a0c95d07fe02744af84130f5e1e140fd82591f4a2464193821502fa20ec46e470d8f3a1b26790917b1299117e27a845107f63f9405a85f90d910c1622f92f282db035c38640b9817213fc4a640b982da2314182895d01721b161ab81788d0b0d1c12f8f13236d02e60b688c5060a257427380b911e60cec7d88145014e028c1ab863281731b14455816d118a0c144ae86831252141c4a68747120e1f543a880b90d091b160b688c5060a46144ae468582da2314182895d09ce10ec48c868312520d1c4b0889512a90c163a083050d8a1a14479474b85ba5002342c92912be142c4a685e909b21a144a146c5860a24a44af86c50e0a1d0c2a68954860b257c3a084ed02da23141a990cf0d36495c18285d70146250c950875b1e42104c48381fd074e05dc06686c6860b2534479874b0bde115c0b688c51e163f543ad876106963c843c389071f12193c18288dd04c63dd23a5c4d712a914c616e85308e8f0d1c191917b04ae3c4a3a0c9610e82505c494474192aa1cec1948fa512311cee8b8877b0a991c7e12f83431fbd1b160b688c504ca1afc1b2834305b60b74168890711ba22ac94589188d6b11442fc92fa8bd3115c2f792fa8547173441f416d82da241c007894c842f1d748bb891882db05b415185e912be085c1a8871f244e2572151c16d054617a6479895f04ca098c36289288aa709cc172914c854725840b6855312320ca44af85e903fa0d4479f879d2416250c05582a3228e136c4ae45e9925207f41a68355271e3cfc46e86fd059a0d822a9c54912524e3c46e826712bd085e35a892882db085c0b6834d123224a419083630bd21bf20b6c2170aa605b44af873b0d221c7c4ae473b923223cc198936f11ba1cb60be8ae51ac51c7e1a8850303fa1fe479f89430eb64a822a9c331042e24644b0895f0aa623cc33b86c5a6de23722a9c35103fa4bac7c18b6304550a8e1a881fd25663cfc2e09324842f140c1a683370aa625742738aa111561b144b0866d06aa09cc7b09017063a23cc0fc82010dce24a494b82dd06461bf437f93651efa1ff47908785015e17b4072868b0c9e35940d581a90822066c1de85c1054605ec10b46e78d224d52362c34d0a9224a498e86fd06aa09cc7af82cb1ee625522a9c55312c219b4373854912520d3436286be8dcf3d8447946c58e0a1d0ca1689548aa7257c2a489290aa64c7235ac26511e6099c9c788dc8bd33c844a6935112bd17861aa85071521155636287af253a4d2432780e50039152e1a782e30bd11526171934284ef11e413b44d586a61424396909689131784a0c44858b0e120e1bb85ac888f108c24a4415867e122491f874b02910eee07f83ba87ab01ec1ddc3ff06f30294054801e86ef157c2ae87f486eb07ec134409f86ee1d041ba87fb013e1efc20a87c5254629e43f0409f8ff6) (ReplayFast.packedGroup 6 0x271a14dc0a110a613d4535829b14e61f4c0d68a46891747044198ffa85370284429924f14d627341a684d91db619444c884f50a221d74391873d0eb63c940a780e701d23f542bc829b109229bc536814989b202c42fa800723821d4c2e0809d0fea052431a80d50915028635a924f10a61e844b684b90e9602843c0496d90a61e8435a84f50a221d9c383875b12da493c429822327a21d2a4b6c0a1252d24a63838ae88f43493c42987a109b227840078ab08f43214c3d084f50a221d6c7928928800f0e2c1c480068f43214c92784f50a221d6c790917b13c51ad63d0924f10a61ad44b684d9001e26aa4b6c8530f42493c35a84f70a221d9c383896d0fa202d40d689868d6b25bc26c86b512e12c36472890109ea1f4a584c32316092c1e8f688ee960b0b74a084b0184b60b6257ec74711d925b61a182570d7d1e864d08991133e214c26c834b0f411df6191877c90a725b40b18165249e25ac4b884f312de0dfc4b9477ba50e1dec4294afb8e0e4a424b6d24f12da05844f189cd13c213cc26c879292db267c4c889a10f0625b257bc9510be2240a569c5f1157120fe481825711dd010641f8922807b065c020803d029121ee019887a957f007c071809302912a96486922b11f52a7e7388ee08447088c544c5d713e5117e6bb8d6f037a310a1f3ca9f15120f9c4a8845f128d2a7e46483e7116d2a464b38f3111952a2648588b7150b49a4481482186ee16aa316c66d23de13b431647f79042352a2b9d11d0ae608cc93343af875e16b2316c62d0fed07fe0ff92cc8c8716740d4864294f318f45024a638bde26521d7c3af0b0e12aa530c4bf20e129261fa83ef0ac23ff2508c1d503b231ba4a6cf4722ba0b120fac1f5129a07ba48cc9191bd6074c50841bf9b3235bc0df8d768903120471d406780ce01740fa4a43a0c2310a51fc52921b9289e30686171d9d285661381bf184528460dd8c60817b4ec405e80e2941b136c26c8a8292bb25746d243918a1e0e443ad4a09a4ba02d449249b18d3226c24f9c50b08d6250c6c849b18a1611ac4a18d9692c3162425547f98a161fe24afc4e9082125761e18d8e92ab13d450444819a461204713494d8ac616aa4a1c94308ae11444a3494392a2117449f48ab9e5222aa494cfe51249246663e8df7037a3862483c63b122922564a9845112911b0e19d8144853713dc36140ff81fe03d414d45d98bb2224e88c87f49113043c083801e91072afc54f863915350a6e3fd83fe835b175c9f78893112a088c28592990ece1c1c0d6888311124fbc94c87670e0e1d6c790917b270a24520d6c8950a16056c32088930446175c9f785910c9e13b419d81451e1a036c14b829b0ff6043c1629109035a0c4c3fb8f169127241c2eb88950a16220c44949078bae22543368f61112523ce4a0845112952376493892f2322243a462c4c121ed225611188949157230c45d928711950e86294858707420fca44ac50b0d2e368a449c4f5124e248c492837f11f9223e80d8dae911b09cc1644889a70a23ea32bc4db09ae256a00ac6590cae0052297c3470a5d1fa674f840d0fd239e20c3c1fd030d21ee01a8148830f0cec0c3418d83fa3db4444818d10f52226179818500f248ea442c7670e0e4db23fdc0a30ff5220e19d81fd06aa149c34c91cb23de1774325488184f205da43dc0a3003d21e619d84c108f63c340a280a701c521c6031938882b71a648e541058a120d640ad8159020a0bd225cc4d709b227ca25bc4571181088e927822303fa12e49e3835123523e0c25b816100ee21c445844b7a49e12e411193c71f060d440fe84b710e319b4312925702ee033414580e2896f175c19d84b680ef142c03b44b98446467425c44b7917e232446184b7119512e619d85d710e2058c49689271246117425b892f0c4a0ffc3cb80d5013a12e448748718676175c92788bf1192230c22e84b7119618941ff879701aa027425c88b890df3cb4492483da6a2230225cc63d09ae142c27a86991fb247bc3ae85c1242912de22e84d90c7217347fd87a30f4a1e9c39f87270e86143425c84b7083247dc9534223a49e20f443685d710c2088c22e885b919205844574223a49e175c43084d909ea216c11188c890db22dc0b0889c90b7058442d4861914a058445f485d913e058445c485b8f06229a41ed0db10791e0e1a480b50f05215e27a882890ab007c03f8d3e90a713cc2288fd88e1b13cc386483da49e20f4427c163118622dc2eb88bf09ea23041bfc45106fe45ea41ed24f0bae22ec47e8349124a02d441e4841924624bc3b7883f88a2249241ec8fd12461e0c492482d8c7a3bda415d01b0ccd20a6209845d071d0aae19d82aa904f28346dc476984f61da2412c0130012038a410c1171a51081e01a9470803300640668206903f26ec2f789b0903b480c29148198c7a19aa178cd6503560bc240bc1a3059120561ac817884ff1e1413f4731859e035c3984811a0ee3682406cfdb2531201e26b84d915a5200613c82c88ff7029c00f47f988d61a646cb47f78bba17640c547f38c7a035c9d147f18d263d5204dc35903fa0cec06e87ed0d8e0bd407b809b02b51fb607880d910811f9e271851708ce2bea3f0d15326ad037619d80dc8fb30de435547d59f1646422e3c4f70b8d001e003809e8fa7136c288877b23d91f362d082d50cd5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117434485ef124905d616c84ed0cda136400280b901420cc427a828b13e60ffc37592c5012608641a9909d12860ad40ba850d04a61d6c2f693aa8433136400280b901420ffc2768331258a024c04e866d119222d422e85d10df61ed43ca86e3106e086442e428b8cda0cc400280b90c4a0ff41a9894302ea07f47c18fbd05164e6a0bac4f509b214343ad872b1e421d741c58175046a242a1fec4f509b2232422e850d0eb61d74790872b046a23021c5d2ef12050b6616c800501720e2c7d284f5000a02e426c83fd0a1a114444a86550cee24521fecfa50ebe1a941a98f9d05960ff21c5c4d90142232c1c58fa510b90e2e1a78f9d059619543c8438981aa03942b842d9800a136427a850f0eba3ca41c482d908a22c1c44a4389800a02e41c484f509b2143c3ad8f210ebe1a94198838b205e0b2c17183fd8caa20aa1c5d2ef12a90e2600282d98172136427a850f0eba3ca43ad8f21069e3e747d286550eaa4bbc6d085ed154a0ac4147429b8b72224a141c331205e20ec93b8f2f101602bc0d582af1aee18343088d9b1f02455210cc3270caa47843aa82d70cd20c043088218846b0fec2f78f891f26111424783030d41083632a867682eb13643a840f988a21432073d257208e1892050c34d05b1001600288a50142142c06380e702ca4b8c111800501f213b419f83ff258a4ffc1008857273503e60b294171291039e06380051245031e063800510c20a6c4a3872f046a25244a1893f01f213cc8c940c7818e001445f834d000a250c4a385130eb63c847c9893e818f1cbc002829b02ea2522002d24f000902de191832111cd014606b863d05ae0c9c4e5400581ce001444b401d8a164e1a002c00501ce088c44d88af07fe174404e8719114d0016002816301ce00744d489a71346122c4d0401d85060282002c0e7000a43bc3fc400581ce203c106875b01421d7c352875d0e460a0c31083ff013a495c790929d0c9e3cbc2bc8f2524ee4d2402880e510160d4479f84f702761364117848d003a06a455f80c701de1aec35e86b9000a02dc9348753103626dc1c5869c800b00141fe8739082e10643138477071217243b5462186a23e741658f21253a193c792934901ca3cfc0fe898d26de00744bd8983243a2622141c3510fe1083627b84d9101e1442073c0e710b6058411188b50ba2117427a84d91fc21434465875d07fe1c8c04e92511181039e10680e683e7068c0f9420d8fa61d843c3875d0e461bbc3ad8f210446028446488b51182174422e9189116613647c48f930c4217bc928864f05f20bfc30e820d0f02198432e828311711f4e28589b10fa61d6c11180a11e423cbc2f6835114411f4e27b875d1e521d6c790822312d63cb422e87d290cb5024497485786aa409a426cfbd01c51e0e2e0861714621fd2073c4f501cd104e17b8d8105a71be4169864c80ef0d4403b8f5481cf136428740a18142039c927886087cf096413440a18826039c050886d07ce088c27a88e50e5e3f8448647199e5a45a4928448b8b9a04ec22e84f509b20fec79687af0e463ca4245441381421c643c19097015e088c45784130f663ccc047889a8f071e0c26c88568f071c644bb878313651c6692787188df713643a186fb23f51c6627a84d91052039c0b084d90e3211444fe472d8c4a19b4198834f106e3ef49cd471989ea14343ad8f2110991a2627a838f0d110f9e22e890a842b05f410a42358e5e4f220bac32b09ea1cec4a0409f8e32027a073c17501ce29ec54084570a261d6c7908f2d249e273a073c23509ae2b3c8bd87b50e86144c22b80e6846b0d2c160834b15a217c47e94175846a25b4432845107ce05d45454235814225b443283e7249e114411a817513fd08d61a5820908a213640ba8fd306623e9492e883b155608d43968a3a92db2194228822311dd25ae4b391ed11ed21961f3822310ca2556586890c8fa723bc3e9895290cb0f9c11185130eb63c848bd84f511de3f844a947f18a161fc2429ca63133121368bd89fc909317342e8898e87cf250c26c83e70e5e02823c5c4f30f1520fe2f789d08fe70b743f9478b89b21e2a3abc619144d0eee3ab8a4285570bcc155408f84b2023a07ac0f5077520de1a78a3890670c8c860481385b628b23fec11d10c914be0b2852e8fdf088c05c47d187ba1fba3e3c05d25f91e860fe914a8f030d54426443589fe10d23a5c3450ff91ad641892b885b305843e341ad89b606b214dc22311d906b61928530814302840d6829b02ca229214dc0a1127e088c0d68afd120102860508451035a0a6c0b288a6853713640508451035a088c481883f11de0d0c19184f51fb906b602080a081cf136426b8ad68143214c050829b01ce493c50682d90d6a0d140d694171612295235ac9cf13b213d43e986b485b3266c4b584f512aa14443ae87671e521c1c53a414984ce0b62073c0a114fa1e0414d874b068a028442981ad01ce2c2452540e790a6028414d874b0f0206b40738345160a0c8c52640e792aa13dc288875d02760fec3508627068a1d6c792814f01ce1f44028873d0e464bec2bc8b050646293c41b81488f030a6c3a5834509ee04ec05088531326204c26c85110fa24bec4aa875b0eba15e43288f250e461cf44cb814f00a226541fd814908ea1a823a5c29b0142493c429896b068e2c1419186b5835a) (ReplayFast.packedGroup 6 0x4a8c05c84f111ce07ec2f887f08f1709a409a890f06a60cc444f80a10d5613ac3a3c393219e411c41290448e53096447341258fee049408f8d1a837306e481c8dee8e3f310464381191871199e2fc8ad284d320141344435886a124a298c7430e523c742864269826a14c4134850b1046031426a846b1d8a19062fc8af68a6314c4134d24f0172249c4928655057a115c49640c784d2031a298c0a109ab0dcc20cc35305c64f0c920426989d6433c26a8146826b04d447d8135083209a2228c457120510661ad850b0f2e22741bf80a106461144472437f89ea0d1c44e81650a620bf626b890484d304d4486941702ca201444e413584d204d448a82fd09e617e448b837f0ff2244c2eb88e685fb227c16e80a10cce1d1c47387ef1eee18d41834269826a247c1348667122a493c05c82fd11ce175c489877b122d0bf60fd82570caa4ea43e14269826a505c48f4135826a1e5c1ad850b04d2059445380c50d3217e4779426986b609a411180b909e2142c22880a1114a250c45388af09b20fec3c5871f0eb60bf420c88a88583229c1bf88a884d30a0c0b2889b114e43a40fd88a909e617e41bf8269114a02bc920837285070a0c26b84e885070d0c1418257058223ba274c94b0e8e23c2141c4f51fba0a0c191889a88a313a42ef8640835b4c3c9be875a826b06b422882e702691146228941702ca175c45388a90ef62292228c223017213c445881650cae114414141ad835a20167a986dd897e3d220d6c35b0686201426d81ad02ca229c87488a90c721dec36e88a505b63fcc1b985eb002628ba0d6c343100e095c87481ad11dd201e26d8acb129622a40d6c4f3035920169e2834312a622c427981650cae14c23fcc4f504ae07ec3f8d3a904d11dae22b8952826b037c90992ab014e028c25f80f702ae4d6c09a466782ca227a2fbc63b0cce1e343c787451e524efa2faca15037a075c663430b8bea17dc3b540f381e64e0a069c30b01a51f4e7078ca28cbb0d3432e458f8b1e3ee23ddc30b10d51eae53889e7001e2ada3cac1af1f011d4e3a98127023a30fa3a9cc850236352222cc2e304e64fa42d6926b0b0e11623a6c34d0d0d1cbe16f85a107051ba61018f9a8c830ce453442778c8209da35ac14f1e4a1bf4a0c416f85a205ba328c5db12bd18de37482c8807b0cfc27691f500790c1e32a916d25dd032609d8f21060e4a7432880c88b3b0b9c29dc2732251125e38382a385a2219a0b8c4ed1ea647bc89691ca82df0b6c50e407582de05c41834007915a001c34188a500ea125c45788971152229c1a682a2892f141491042a389ba1a447c988b10f5e18e4151421d89f619547b2874d22e101d603a88a483ff0d3429e419f8c760ca44394075a28e458401d80d50d060cc429d80b900ea125c1a8872f1f0607f40cf934d0b3a3e5480880e3043a1ad40ff863680eb25dc4db89c1069a137403a4497892e225a29dd147241a14ec10fc21f0e59148627286910a411cbe2f387950ea626ec39789768ea71e5427088490ea6262c40f886912e91d4e27084fb0caa1cbc775896912e225cc3d6832b07f617bc60b87528f2b26d44de897913721d861fd84ff02760d34344472f89c20d348e9872f0f5e262439e86bc8ea711c4557472f9116478238cd24f01711be683180b8889b17e405a844c8d7304ec514467783f6095c2818676800f22b435c87bf000d1b8e1a3859187f617bc578441989f248d2003c8a1114a001c44b4417a3c21eac9b940079f620274457800711620c9427085cd24161e9439386e2800f22bc4538591068a17bc1fd9175016202cc281813b0df202e428288a70b220fec2f793510f661a9c22283a30f621a943d787bb1f62027419d84190b82171450c863511521c8c26e86a1082e11bc23a8473094a001c327859b0cc9106645393510f5e1c8c1fd8591013a106426e88a88df31a2445446f3a3a619543d886a514491b8e38b88a68d7b18e47b346b9914a22bc45085c9113617448d188a68d1313742f2468789ba1dca32ec5f107f6114c32e46778bf202d4134464d9e620c84168864c8cbb02d48ba464d95f61eda313c30d04024b12310d3b5284109c613883b48bcb11c457645dda56e477229dc023241a159434885e50a7642148b045c984ca226a19ec33d0bba157c343427184e2163a2dcc1fd06aa22022c8c453114d163e2c78f47049915e61fb858907dd12e637c82d50c9912ce44e825f1141125e45885cd09c2227479887af1e5219d431c88a8891f17c4531419f83fa4d347ca8f97033e201411343ad8b36167c1d6448b8ff63ec222ed3ff26960442141c2dd0de502860ba80a10506059449144498bde24fa141c0a1002f142c00b40a181420d4c27a817508ba251c4a1893f0caa17bc7c486890f621ecc25a84b30dca1a9c24b844901ca02bc0aa40a1850605d44308175091e122c050930f02ea1d6c79086551f1227c2247c9f702c24c7a141c175000a27d456d880702c2001427a81750a1e218c3ad85f11e4a3c841418a7e89174c7c25c44779f4a248a22ec00501710db6196836c84733f3411c445184be259a1fec2e526090e2e2dd8f5683b7076c8d742d985ae243a15ac20110ad0a2e0c382f50f4105d60ba816509b2001405c86550b21086622e850d0eb61d74790872b046a24920bac4d9000a05d405c8655125a)) (q (ReplayFast.packedGroup 6 0x476a263c4d906150c9619291c4892f175c03a40bb8176005a0dcc1b10371121e4c08d1c88eb0b5c40c445986aa24da196c32d08b1114626f86bc88830cec316438f97460e3a07cc4d901f10bce06f82f28813203c00340c78662031a1d0c4fb15450a0e13e82828143044c050438f862e0ada1c6c59307410e262a88dd686c701fc79c801e8657102447b430b89ee0e3a17fc5ef12950a8e29f8736850b05d441f420b95e6121a03ad0db00e90746352881882ff05fc6658211198905fe6ed85831c6d05461e881d10ef103de0d187c281df04047a540c98e461cf43ed40b38a66230a058c2ed03e501d607b807509ea0a1449688bb10de1ed43a1854d124d01d603a828501ee22d447884f7068a1534002888511cd01d61518323050a001417f848d00ea02c441c894a81631d9c38390c924b101d6089800500ea02c405986fc816313dc002854d016102ce1c4851280eb1d6c3af87670e0e01d4058d385122d01d627b83451e4a0544790870b0882501409d832300ea02c4059836324b23c2426b873908ea11cc07786bb0d3a0c2c1c6817f270a032432f86610416156a17fc0b923aa1d6c39b832a85470a1407b800509ea22e49c287050e861534461428581ee0a14474816311690a1614282a3125a2494493845709ee47447ec42a3850a03dc45d428581ee058c4648285119612dc3f288c0850b189407b81631186135c06a8005119222e419184b709ea1434168863d0eba1d9c3778707050a0bfc1514419869a2bba204d26911dd0e267928f2116050b361a38f93092e1eda098c2cd0ed903e627980f881ef04c407b84f5129624141c4845712b10e268bd87b50bf24ea4298413181ee034c1ce88f11296250431f895a81ef03dc20c8135098e04c405c92a308a104c6238813509ea102444a85330652087409883891081131e07b86eb2491106607b85c301720e7427a84190caa14cc4208331098e22547d08790898f13d43b782bd12a5106600288e7122a244c31f891e81ef106406992a301ee04d4228c0050a16192434b882c883303dc069813509d613d426b8005017211c431e85330832433c06a813123ae0d2c486441991ba4c9c47e440989ea135c3b7890d0f26254a201caf70bf217bc48540f78e32189406a80d3026a135c07b814108a103de27a84d7081103c627a853281a74e8406980f1080603da069c3590d8e056406c87ed098e034a204c50d215a1dd21b6c4e9124d0cae37b8916851b0bb485e414186961dca020d17922f5001600b800509ae1364020828d02820a66454816111850a3605089ac8283010400b80bb083217aa020c28d000b050402080170176001405c80a1101e22a42a088a6817709f414193c70bd602ec92040419ea612fc7a481410f2e1e6402084f51012201c2864141a1b609f42a482828083005c0a582990d7e10240b18161008226144cf89a91346001419581410c7221ca020c0170532102406f816304fa24bc49388e9065618e443982e70a760bcc0204299881209f428590db05060d44171829906d91026402801702c6058427b813b02961afc312879707fe03544cf8005134602740a0834d0bca474c20b87b50812102c37d4805802e20143cb827d050643d40b088af1132098c2d0880b914e115c311c5ef0c45201600b81610f2e226a179c33705e6201401090e2900f22ac3ae480585e60cdc139933d056a37140c4801e8ff309cc94d4299a6861a5a116c29904591fde5088e3103a632923f8c3171f691f2e132826311a51f0e7e9928f24ba4dec75241bf837e35da3c5c355035222323bdc1ab1119117e6d087ad1b3906fe6b781bf08be06cc89e8d688ca314a429586508e7714542fe4729a0224ba238fc26704c623a233ece1718da076471645eb89d617ac21d45d58b3e23822e9c5cd0e2d171e1e48eae8a970934124858505210496092871e872335442488ea286ff4bb41bf860d0c223b721bfcee70c2e3b7a1a1c51306fe2562141c135002e3e949e340179f4a005a134c4f704d212d426b854b129617cc22b85d484d30d2492e80b515ee218a0bac5f90be227f20a0c1751349010605c85c7008209a414187ef0686058c1c84041850619f44918223066e001406f81410f2e027447488650ba61e9c02086fa8cfb00143cb892e8b8f0a0c13481350b8e0d0c9e08005117e088c19b80df028202749eb88c30cfa22d22e3c8cb06871e5c0024283817204d435f834304d21e6414143918cae13dc3e593c5016a252c39d89528507088c1414343868609a42e384d70721171e0078ab487230d24504434384d204d435f83431402135c4fd85c707210d0e35f87990e520d0c26b88c28687088c9e8880d06851ca64f284d706961ca435f8fd28e5317e44f146bf8f324f1a2a5c00f15b90d0e1a186bf06ca0b744b444b7896e23221bfc457129509a647d826921b60dfc13481350a9623f40b1879913a6273c3bd89d08a970dfca0b88fc86ff0dfc4864335866a061406a90e286ff1e5c134c8fb026a0dfc134438f871e474a1bfc86d116e13dc1bf84d58a9a24121bfc75b0a9622da134c78b0bae239447e832306fd04d609a826909aa23ec98988fc88a3114448544d584d21ca426a826911f5135626a878b81422272394c269026a23f21f3c1fb07cd09a6134878b026a243c8cb8269123a1ca43c58135121e) (ReplayFast.packedGroup 6 0x6445480f1000900660208017000a01d411180b902c6026c46180191122232a00cc0750082026c00c404180ee010409a80750bae028448189050e1a2402050c0750bae01dc26d8223017213c4050894b0ea22502050c04100ea0cec03b8135044602e40b580d50dba051203bc00500ea088c05c857500ea088c002835b0bae4fbc05c84f10a161ebc3da873d0e86143444a88f30c4a4ca40ad405184be1dfa020c017000a213c03a4019802e00140b180751186088c05c84f10f2e14cc2c140058032010403b805101da031c05085d7000a03dc48740c780a22282020c0510032042c0208155018e04d410680b882ab005c0208161050622e445b88c122f61ebc79491910531010626d8155113a010445341558506227a085c0ed026a014407bc8a10e32083400c40ed80a24f1c00b4051a1b6014200ec4ad0f1a1e3c79086ef23d61a2a00cc4f5002e0064076833112ce007445880a102c21aac1c980a51196118c05c876b12a617bc1d3909d015e0bf200ec96709ea125c00e93c9129220a448640ed925e006607680f7018e02e41a990db067e495c31283ff0216001401e801926ee4d1c0aa80a1014a0e9c9cd872d213a033411f82c91b6a193c47088db200e0af446c4155915e226c41188a71132195452c4019a1b60064085c4f50bae0e3c05088a50582227207bc01701ee02e4111800521b6216c31280d5067e042c9bb93e502aa22e445a81f10c7a0a620aac01710b64f942d0822302c21544131880a8217436c07b80b904460066002801881ef005c86d80f70bae001442d83ff013a0cfc32a810b26ee4f942d081551172225c45a82d709ee19a4193826307061e3c18093ae82ab195400b816123a6227c27987b08217436c00b80f70bae216c085882302c212da085c00509ea042c45c88b7112e22d42748af52411042e27a801702c20d341858a6723a6154444e84b50f6607ec12c85f1089a3ccc3c3830506ba08e200cc34f067e18941ff866d27361cb414d801881ef028420488a5098e225a076c01724ae0ffc27a8051278e228405085d7014a23a407680b90a120414085815711fa3fa4057866706e903b600b8051114202841ff80a5278e24b492b84f5074e0d5c0aa80af124a115c2f782fc80a324b427a80750bae088c9f78923043202e200bc0ed00a2005c48e891709ae17a448a40ed81da014400b891d122e243c27a854d018e1d6c48a9353017103b602880171172247448b84d7054501460d684f500a214bc38287430a9a1bf4790895926a2252a028c0f7066209a41a881ad014213ac00b81131512014406390cf0d560e4c05c8825208e0de484e8159019a132c18e8243047e35dc69d8d9d1ade06fc076826b050a0bfa028c0f7151213d40d680510a9a0d0a028c75b1e42014426b895911863cb44a5405186560c9c3af86a50eba1bbc3ad8f2105ae09a41bd80511186232406b863d06d90146134926926de256402888e086f723044a5895126de18f43e688d886570cac45a40f786f610d40d6801701ee0284285869909d624bc49680b9239647bc28491192496176c49285fd03161a7c20e862a81ef06b428586990226005c13488bb124e0d3426b80f7082510f698f88ba886b06b41428926871f16e433692570de21b1a181c0df05ce438c0108856846b1d6c3ae8f210e5608d200ec01d00e90a8e9348914835b0a8c0d680170a7e22c42a084f52456136ca0b80b90f3a1e9c45080c71e4a3c843a1889724ee3cbc288843d114d06b6151826900ea152404d838f0606483c0d688b8860709a403a809b0a161a5c2a484f100ea195c287875b16f60c0a1c7c2a304d201d404d8549071e06b61a6865703590a8e151853f0cda09a403a854901361a8c181875b27de4a62181c2691e423d848e988b8854711041518549017222a445380c709ae225c93488ae854713d415188a9114e135c39b84710caa06b43ad82bd06061d1421a42a384d201d404d82a28883142c34c84410a921fbc45088a7115e226c19090c08547135424b88a90546225a26ad3ef261e1d6c79084d500ea474c44b44d584d20d440fe8f3f21b6225a220d1cb04fa492c22080750b85110613481fd06aa11021b6d1eb1f2509a6289836d04d10bf629887b50ea909a627a851305fa09a409a85c90a5e1c143a184d48b930bf447e45138b9209a42f282fd026a09f428580c521b6214c4118d950a2611aa2f2c2fd0bca125c44e45e585fa29f427889430a221d6c790850b08d603146ca8af711fa4d4448545c985fa152444e42fd8b920bf41b6c5e504d10bf62e48269026a13d417e87ef0bd615341b645eb8eb61d9c790870722f614bc49245e58226028409a827d0a250bf613e828505f9031e95180c68b93172424b88a722f6208ca0645c98a16031423589430c8236522e1c6f71141144e1a984eb06621d1c355437b89b613d41bd42fd922e1bdc493426989ea09a446488b7236e1ed43a184b70a2509a6134890b05fa2a122c1c1631171159e13288f08ab7172445740f385da03cc3fd80fd23fd154603a889a8a931fbc03a4541913e159c458438f8ace232a188c38f062114fe00b889e8a77162c162411180be044227bc8b502fa22ca0a1c99d229e050a25dc4bb088913ce16a91a489d30b5c183428589e2153426b863d215a4e7a0bac175050a275a26cc32104b6))) (q (q (ReplayFast.packedGroup 6 0x139c06e85d71f62418c28285450bb219b40088019017211a420292dd076201ec1c683f306ee18ba028c00500a2026c46380a512ca246c49583470642258c069894509c21734156884704ce17b49c688de814b001400b80510d46006405c80ff0136246c463832105a200144a78501068a251434c896308d6114c2c885ef1aaa05347be4051800a01442eb891b12122594078879d1e4245ec4a74051800a189406c83ff0ff6035448d89091256255c19082d10c7a253c8bd87af0f6e1bbc383828709b205ec91c88de808300143d540198032014402082f30b39014600c8337008207f418140198082014400c80a50d06458406a80ad123e22e40ff8916814b03cc0528019026a247a052c0f30162175c01e805107fe006448e80b711ce09947a082db014a2342079c019121d02c600c805101e602c482b844f121e247c48a891d0fca239a058c0510082006440a80b081e7010402885e1003202c605889151172244c48b84f9068e1ae2058c9db152e2a643b08a9a8033436c00c40ad8d22483401191a9103a44b203ac4fb068e481a00cc01900ea02b44488958815b006433986950c9218ec03a82d11cee0bb444880b080eb014400c86730c921a544419185117601d407c8abc80eb36bc8c286f3033e086c26f84e1110e2aca00cc01900a2461403a80ad10fa280a056c075003201448c280ad11960ffc01e80a527be1dfa056c04106aa4614273848d067607f47d885d7028a03cc06a80b105a218f4056878f0dde1cf49d1877504de13740bb89f8815b19545534075803213f40568019028201d42b3877e80eb01d400c4141808201442468fb101e601d4058c8db04ce1dfa03ac4fd0a650066028918500ea006456089e9157a0ffc31e80b0803301d40289185003227ac4f289c90c4a0ffc01e863d01aa02940f889c48033006402840b18c4a036492b8041091a02c41bc815509fa05020aac3551b8a4ee418b827b2162077a058c051007a029419f866d00820d54273848d257e189c5108249054a149c85881ab09062a7c88c85fc814b0104246933d05da02941bc80791b8a4ee43b480b0814b01040d1933d0c4a0cfc3368355230a139c24692bf0c4e4b1424a817104a6149c04a90b108fa134c14684a10a2e41347ca83ef1fde02c200cc4fd230a24bc4938655069a189492b83ff0c7a035406c86f3240a006449082cb014a0d8a03ac051230a139c19d85d700ea05120a0c2cb026103ce1aa938d0f5a03ca028c0051236436c02841318caa0d3490240d3800a258c06988c7068a0bec2eb88f482170d1c2444051800a13ec02840418082042c55088fb02162a8402081310d06458406a81411172245c1a4853c828304c40858aa1008248a448f413182164614098810b1542010448781359122245a098c10b1542010448f88b9121e04ec27e8349122e474c3d7873d0262239c33b89148263189406a85d71226247434484dd04a2097c20b840b2331042e002890921b6010408580b3066e037c15080fd0c6a0d2c26f801726be4b92085c00501661e5c4b240fd800a255a059c0051235023e18492be808301048c280051212023c00280b325dd03b68c8895681671ebc21b8956811f0014020808f12121a0c482887d11f9023e0209185000a01044b284fb011e0146028892a811f00141a584fb12ae189406a894f0bf2195431e868f0f5e1ec43d9873d0dca3ccc7b383a109ba03944a2909d0bae02bc47a808f12c5010602080ed09f602ca020c0ed00820b4431d84fd065214cc43991d309c21edc4a087070bae24143be88f081f3137c0cf40f789c2067a076c04101da22dc46488c309f61f548db40ed81da010407b88fd22c2241406a81fe81ef03b402080f7228e458404e80d509fa03e42eb832902d6256436f88f081f30ca40b58959277a250207bc0ed0082249c26f892d09ce3d0c0b587a501aa1b8438d8145013a0cec7f488e903f61d8a076c0ed008103c60028f432322138456a40ed800a18ec495896312ae46443d1834f0d4a1f3491188de818f04c446f4051800a14cc4ab40418082014427d85331209014602084fb0166014427e80ad8a662562050c00512c90106050804109d61aac2eb93a1219e029406a80d9003e031c07680ad152a2a3c52a863d03e2284c07e91aa815b028402080c701da232c06380a1008203b4355809d0bae04ec27d827d12ce23e4548832704b21ebc80d80ac81db1a4440e40c7800a02840208965000a4e8427590cf01b21aac052801f01aa175c13e803d018e2a4c4ea8a8d14a2195431e91d30de607c43d88a77141e0bac35283d5034e36fc33240c7800a1aac04e85d7118e04ec00284fb12ae258c47a91b7064e096431e87af015b02b413f830680830284020916101aa48a40638a8f13b21d3454140c781420104914916101aa0d2c06389f90d0e2812063c0a1008248a48b080d5018e2b9c56c865d15bd031e1a5863d23ae0c1c26e82d5107628d2020c00512ca189406a800512ae24240208944814302842eb8fe90177030c45d80c511fa24942019200814324bc312807581aa0062020c4dd0281006649388bb0e9a248a00bc92b000b006400b800502ca058c44b87190032005c002816500ea010444f407784c2085203ac019002e00140b288a709ea0d6c05d88af10464fbc452823501f1010600b800502ca) (ReplayFast.packedGroup 6 0x5ac0b085d102dd002e43d9104800b493c341816f06a6002c0ac868301a2001404985d709de4274057816107ce05da07bc7531afd034604985d7001642741a98159097e1a6c0488571007602e400c868306620bd49bb934701a209e406d823f0b7a0b244ce90d90d2612143498db5028204d40aa80f70c7a0dfc2f7867f1ddd024e005909d06a6056425f869b012215c401d80b900320cc400392bf10764c6c04982f503fa0342049c68308d60314002816f02d603c42298d951952046c6a9400b86a60cc40059095097e132c34d90cf00760e9c049831d054e0da2005c0b90032040c08487d9000e1a0c10b800b21161fec83583bb05c607ac0bd8649196a048469a400b8212085c05c801902061f640038683066205cc0a384c503fe002c0fd81bf0779002e17182af025e0ba47e3817b0c92384484c8ddd196a3a5c66a8ec7009a06dc00541fba08e07ac0bd8649006a07ea0ffc10902061f64341846a83f732d40938e6e83d705ec35440d186a60cc40f5909502b20344001831d098a433a0f5c353066212fc2658fbd219d07462dc828a8083074406380410596037a0f4c177001e03c206fc01901be49f405c41d185ba005a0dfc097255d06e63ab903d0c26186c77d41af9b6e06f4629402d87d200b20c3c3cf030d06b60f09104833b0d5432c877a831b2a840034005800a2a1a003c005000d061e002846482f700145564177800a24220b8c00508c105be002896282d700144a24167800a059a0b4c005118d0596002816882c3001447a4155800a28720a0c005147904d60028a44824b001446f40f7800a28da078c005129d031e00288ac8163006405c406780ba4b0a017c02f271a0cec09a402f830e1e840488067074e00ba033c83b00ce02e40c380c70f424e340d1835507fa02c407882f50f5a2002078c005000e03c4487815f117103c6078815f059e22fc465863b0caa1b6a078c8bb125e03dc49140b1800a20ec03380b9018e001c05885e1087a1bdc9c788b88163001400b86f71235019e1aa81a3030e1e84048888907fa0cec063938d10f24ddc927869501e2019c9cc92a880cf061c3d0809111120cec0fe80af004240cc0348067055212bc28280b081e3001419d83550346061c3d0809111120ff4063800703fa4e340788831044e0c740f581e904f2038c092413583fa4e4c7bf412d89ce3d4c01e40ff869a17bc07dc65509f21a3c3d887b30dca1a9c25d849281f30a4412740f18aba42d2077c66f0ce2062a06cc25d04b624b2069c56324c9031e06e82ab04ea063205dc4e7255502b63228da0811f006405c80fb011e4912052cd5d029a344a04dc09b13ba18e44ef409b8c7629e201ec03d014a010201ec01901720ffc01e809b073a4bd407d409b8082189401e8133015a0ffc27380190172141483180dd01b2031c012842506f20d9c3fa93a700f2018492585fd049a3fa404d80ba818f037400c80b90082189401e812d02661bac1ff866d067e139c83180ad258a024c0698a1908d203740d780190172139c831808307c23edc06340d381ba006405c80410c4a00f409681330dd60ffc336833f015a139c962809324964464069846920c5034e00c80b909ce418c06e808307c217f4063c4ab056e09340dc80d2807b006405c80410a0a139c336906301ba0ffc92b8fd709a611e419f80c7007a0ddc3258a19084a03bc3ca40c7a30a010201ec04107fe139c19f80dd003202e483180f9143210949628093035e1bac063866d007a3edc07840f981f2010488c924b003202e428284e70c4a031c19f83ff0cda418c06e92571fae134c23c86b701b200f427380190172418c28282ed0bfa11a4012837927e201a4036824d04aa38d462585d481f3010400c80b90a0a139c336906301ba0ffc92b8fd709a611e432580c7067e00f45548f950dd64b1404980f081eb3e4c3db870710cd03c617691410456095462580d391b2235c47088cf0cba22ca063c04109ce006405c9063027205dc07a8468815b006405c8625025a0ddc0aa81648083010406380050b32246c07880ad12ae07443d140c78082031c34c816a818f189406c80dd07fe0cfc276801901721a648e5924b2232063c96e837902e1010600280410c922ab477b869700830104312801901721a648e591ef0aca031c0968160818f037434c8041000a10540b8920301fd010600c80b90c4a036492b80dd007a0ffc19f866d018e04cc0b783b106f2007c375809301f60bb4152822b01f2034c02040c787fe189406c925701ba00f400c80b910aa024407d8177025a020c09a80c7000a279c0a08ce682ef0ffc92b862501b2215404a84ed0cda04e483d816f87ea111c1f940c7800a246c06388f482d7472c925882081ff216449c404181fe01020b2c8210b6625820b1c7d302c63b041e78e9082c70f4c9fb4161a496192c31483b90955055604183ae8283001452e93ad153903fe00280ff129d04d6002816f153a0b5451140ff800a4b4405b88c7121203c493940f9800a24ac47a8257121103ce002893881e3001448d82d1125503b60768a410c76286a076c6390c7a287a06ed0db00a1034e62593cc816300144958945129e1b8c4b140ad800a246c0768964813702b404d8e68815b167c7f6409b85a20b6c468405180a2026c052c4e7003248c405c409b803202e4028819d0676)) (q (ReplayFast.packedGroup 6 0x44241648a2b25b1031e0598017068e0a0c063804102d2270c07880d501fa3dcc09480a101ca042c1aa81e8821702cc00b83470506010403b81090c6a0a5c3b29204821302cc0ad40f18166010400b816913860d1431280fd1ee60282059cfa500ef003c08480770216005c059803d018e0b3c190834701e20d7c29b85d704be04940bb81d1005d03c608580f1002d0426059810b002e00f406382cf064205a44e192590dfa0424085801701fa02cc01e80c701d205a2078c6fd1e420a1a06bc4fb240d01de07e810b002e02cc03b887d017101de0858017016600f406382cf06420d1c078813103e20d8437f87850dfa3c84792833f0cda058407e80d702d24a74797927701ce4e6c1ff86250c9e17b405780cd013a0d549b8831d024a07e403b40d78166042c00b803d018e035c1678321068e03c409881f106c21bfc377816105060d640df864f021a18f43f9921704de205c09241f19386495c08241318216005c01e80c70166028407e897d249e270a078c16102ee03c40858017016600f406382cf04761df2085c00f016603f486d80c705ae042c050869306523c7c8ad8124821702cc07e863d21b6031c06b800502d204c40b081f11e621ec435287cd021507c60bb81fd0e5904c61a781f116160492095c4fd0261042e41d812481e71a6c01e401d85ae195427d801c804b00942758299066203cc0858019228602e411e90628217228c118812b0532001410d829b053203cc0128505021624f2095c231004a175c475893526421e747908f2f126617bc09542318532001445e410b8d22480c290408d81ca0552012c0251275012e16f915a804b03cc0468261021600940258ae3122100963d287270f3a098414c9147013a0014046829d09c21c5c4f78f211e4a042c14c800504360094046800124ee3cc405782310bce190c47f429d9e420a6400289ed1e5a2b0a085c2610532042c002821b011a22f449a918f0aa90986012893c846319243848da68097042c33a863915890096012804b0d2224820bdc2b527390236025808d0d220a62046c93d0b9a24c2025c0251242139c14e8309028a0c4c0bd800506a2086c046804b1b520984113910f1af6185c6d2404b809608c214ecf5505330094490417b804a05ec490426184c217342e78a5e8217137c2708ac4804b24ec0858347004a0a74409410b821623520a5c6550171042e08585d711d6009414c410b82160d1c012893d12621b04225802f1eb9042e079810b02960d540bc88bc82970d1c01280f30896042c0a58007252e1bf47908f93067e1e7c4f7414b82de03ca085c0250a06042c47f86030d0a193448882dd064609cc00382ab11d5042e012938f0a060d1c01283550aa6068c085814b0dfa3c947909379029e4a7418b92e68217009416582d10216295a14ec6fd1e423e4c499402581e6086c2839051004a11a20a5c14b043649649c2832314ad0a6e98f80b8853320cc499428d89825072028caa100a10a2e042808b00c60fb2121c32f26d243542ae8242850f4d44078428589ce1c6c0a292f700ba414a13dc27b12390a0e27f80f081bf0b9c06f4243a4d60a3a11ac1ed0b6107de9ee82350486326a0f7c1f7237607ba13fc52d28a109ee31d873284f30924374824c82bb1f7c0ae81bd0fad096e720860b1c8506ce12d8c790366282a13ac3550c6d09ae2be90aa84d30454694426195921744532425d87324f6c253425b904e37ca12cc7970079095e17283a884a736a48008dae84a316b42bc85b084870f1c65742399bae381c9d28c60846b0f4c2e342239cda04746ad4221898243ca10cc4e50679085e10b87e9081a285a08bc981090e310c08b8d3a842b445414e8214842f1fa410b83cf0782327210bcc8f079239f210ad1b507361ac415c420d898643120ffc8c520c507ee15a8f61258905be1ad812c826b04d48f0400f82de003c464812b0d8a259a0dfc3470bb904ae0df891d0c7604ac496800f1192256426f92870f461cfc01e88af273e1c620dfc00f11921d040b7412b801e0014464400f825622bc86d812b115e003c13e803c825706fc05c80eb001e04ac4b3815585ae05520dfc16f037e24b4007812b12ce0ca413e82d722c2451c01d811303d605bc2828959208e4d748af41eb88f6038a0dfc12b12ce003c0af897d12b105461aa82f08257003c0df892d12b203a606b863d059e057c1a283210a064e1491981290dfe1c04398812b0ca603a437786a500520a1c23a855902a106fe33c816e82f70ccc8c5400f83fe24740b78aa1115e07ac0df89672366003c0b7891d154222bc0f581fb263e02e41a6850302f6039410641bf83f60b741a681be841b18d40b78aa1115e0b74902864f058a43e438a84aa801f24740fd8553001d07ae0b7891d03f6139c0f58967280e19b41398337228a083414f82e5042a3d84007421586b650bc6bb420d813a170448e81fb24f208842a988f70e06242a0fdc91d02de07fc0af81fa83ff24b47d2891c83f72a8445741eb868a24740b78aa1115e0b740dfcf7312b1003e485800f12a105ee9a48f250dfa140c16e874b15c20c8c4b388f70cda3d844858b010c0e0cd447041738c2e393a0b5c65507421d247c4415589f619542fb414181d6474c09ac749074104be17287f882133c8479680f0820714a499940d19f6e1cea049c835241a) (ReplayFast.packedGroup 6 0x33a46808cef19ba0134195811b221633621bdc05300e600440f185630ac21574295837b1b0a359c6b6820f201640ac6c3437b8ac215747498053009201cc00881e30ac615842d481b11ba2009c195856d02361b3c79d8d4d09463a646fd858121a50cae01386d10ad9014e0cc807307be00440f181ed0ac615842ae852b0362313c62f8c91185e083c029946f2056324a039c0730ac20cac0f68c890b5215742b1801106f639fc0d88dcf004e15b43678f3b0a9e3d8c7404073802215742b081ed065601cc64885a9001e18347b18c9280e70cac2b0855d1d2616a42ae85610ac60044195837b03623744013820f201615b474a86cf1e7601ca1bdc1e31bfa078c007860d1ec637fa1bac5a91ec50cae2d48375050e00440f181ed0ac615740d8832b1c06374c2da86cf1e76153c7b18eb286eb07b464d81e303da0dec1ba8c6286f71b3c00881ed0ac615742d481b106f616d4658437b83da31541bd8f6318ad0dee306800e86eb06c4008805b1e7644cc836822f064f07b48258cb28333158c1b181ed0ac20c9c6eb801103c615742d481b10332328a1b6c37b002d06661ae8e051d8615b43678f3b0a9e3b1489781991a090d767428ca3050e3a8a180c3751d1105fe1ae8e8a80e744cc117904a80230d8c71785630b521584295855f0aba07b4180910b1a8a36f46388027281e0f7c0f18ded009a2ebc71381b108da0db46bb8dc91186046c3c4848100e638f435780111f8205fc941438787be078c7b1824c86030c047154383a11245fa1bdc40703c607b41b185630b5206c42348dd706f6082494186cf1e76139c71783871ec60e0a1c3d063281d0e0e1c18c9918c243c46544383850e0d742a78e0086f7158c203846900821574294837b06ee101c41a437f98de0a1c714437b86ea3ee49a5838911e10dd67538287194d0cae1958cb086db33dc6a2814d1aed0d8e1b1800e86cf0d341c143638b520a94085893f0aba1584227801709c6298428e436186c209bc14e8c9086c339fc1518c9e86bb0a1c1518ea886a732cc762826b05460a7476f8e9521023aca00ac0150f150d2e0b0862285e30bc47558cab050e3a321a4c65523c245ac33243439dba3ac414f8cb0867b32c474982a71db90cd6658832f9d260cae1438eb0864f375c984803119150bc61788e83053a3252178c2a305e10c96772826b1d950c5e74d8ecb054632e2185c4bf098240dc252415582aa045400e4307995a0a1c756430582ca005a0aec15d0f9e1f22144c629272908960fe83551ec221320edc35103fa0cbc7d6828f269a4ed47bf82250512076a181c4b3001d0c0663882ff850e389a17ece351c4e0a0c71541878c32061a17dc55b11410be61aa81fd23c90236046815885eb0e4476442f399fe0a9c1438d0d1f7e340a146c09505190bc6650826f195507be0c28cf90f7207ba177c6310cb504fe77182831d31004624d849f0b123ee4008813f051b107c20240c1851a17ea032c0c301820194a1342e788a6003a0b8c73502e10b8e1ad812d000e057c45f40f78ea603dc622811f1a790b868b181be85a70b4c75a428b8516049216cc4e70032468405c40ff818e0a9407f42d5802e141405c80191142249c00b85050172195428388bb09de03ac5298f64804b010401280c90e390b4e36b8ef4859f05840074133857204cc160d161002d0af66cc8d8b0506360a110c5050a46147c1f092de83ff138419240378a0a088401b81fe857304b400b40d991a6036447e403d85d60b9c01e42ad877e169a0b8c3bf02e10aae1df83aa804b0f5c01242a98b460092153c3d100490a9622a802485470f3c01242a1879a009214fc3cb00490a761e4802485330f1c0124287878a0092141c3c3004909be1e0802484d70f4c01241f98b4a00920adc1f91d5d0426084815a81271704049416382c6367210ac339042903d61a380f481e74ab4079426189c2174a0c3c029030d04d61a3813484b7044c169425186b600f211ec05304d5034e2c580d2847703f4208402d8ac200b211ac0fd280d03be077862e8463139c38d80351e99086e85f940f0249085e2eb800683f3355c2488ee283ef0fac11a40ad815a34ea0f8c467002d07a646c88d7119a46c4469417d8bde2362064c4dd0191059600385d71136003c0be816504c6168400788a70bde001444b861f069e173c37388b082cb05f413e800f114e17bc002835b113243d417780c3227e031467e8ce305c21bd4366816482fb227c00788a70bde001c2eb817d107622620bec3310362098c0be8ae51f46435c6e141bf8a7a114431c84df05f21cfc8d64045808a005a036c1b9001d01162b7804500da3d1c1ec859703d23eaa0dcc1b9207a06fc12d41e98a4a418a0e8c4e3002d06fe81e860f0c2a391a0bbc59700da14147d54175a2b24e120b4c2dd05b1058e6ad811b196505862cf802482b739cc73086131c3504c61288124825305d407587c0824b058c1fb80248217116c01241098216042470c410b8c36184473241098c1e387a07ec4e5002d03c6012895d1b11031e1d280248167141c00b407180e20092050c3f503ee009204bc3f1042e009203bd3f1004901061c38024802f01dc06f80b3002e031c07e80410142224438c404180ee031c1ab80b3002e0d1c141804104e60cdc33692af021218d406b92050172193c98a810d012e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e406e807511d20d1c16e8015024223e200ac13d116a01d447482dd001e180c472801901720cfc478801709ca19b4089862502f64b14575801511ce18f406c4015a4ae222419f835504e610ec3289017002904f600b813d0d8a23e209ec07511d20d1c16e81219ee623c206ec15f249e22d206cc2dd02ea0584074407580ea23e41a780a98666489400b4075803202e400b88f1249e22d41a6850309be01d43ce8f210d16193c8a3916100763e9486d80a9002e14140f584a88153040482340759e863e94473401980ea23a400c88e711e20dac00b869105c223e203ac07511ce0d6c00b91e30f6a1b2c04788b525260072047c741002d01d603a808f113501d603a88f90642005c19f879f108a22d2047c019057101d631d801911d20b4403a401d825a226a00cc01d0032226a00ec2d7011e005c00e88f9100604ac45a401d811e005c19491630039023e00b86350c76008c47c4065927e02d4480405d9cea395c1418e5c80b71a44096405395420372028c7fd18fd012600b8aa1000e01240af892711a6248c0248017066e451404e80bb01aa2a8400384e7069a0144007872f0df1014628182df09ba04ec227800f124a16841fd8f2d0f5e1ec406486a10d4a11fc3354049802e2a8400384e7009222cc45d805120c602e41a3872f001d014602488b3089e003c46085a104ce01369a885ef1f1d012600b804900b6014a024c0050092005c02884e7011d012600b8741009a0124003800505ee01746b9404d802e1efc00b804d000a0192048c4e7062a0c3c3198144809300c400b804d000a0124032c255102a0192039c36106010196273814305ee179c0078835081e07a2024c031002e019402984e7257e04f40268007000a0bdc02440658062005c2739053028a4e74962405d800a096a02dc0a90d91014e0298595002d014e1ff80050d290136026805f03ba4bf438d404d8a0e37240ac805d06124bfa024c049024e048c61a404998d6048469040318f7e005a015c0d904ce003a013c5b10b56004600883630ac615842ae855f0b52009c6eb802b006207947a3805305e20c0402482811ec60134306891d046a500c78d8694809b05fc65440318ac60d8c0138dd7002215842ae855f0b5214a40d880651cc63a2476a8e090062155c3678f3b009a41946838f95012101360088363004e15740328e630abe3b542b18dd70362158474480310aae1b3c79d8e091d4e016c8998e2f20da0132032c065004e01ca048c23d1d8901ce1b18e2e80cb0d8c013800f0c1a3e54762404d845e412c769402b86c6009c2b085a9005607947a3804c80a70dfc712404d860e3a3a015c02700220d8c2d481b1005501267298e59050e31f2015c5631bae15842af85471d1e382c733803103061b3c79d85291ec63b6411e8d0b20ca41d475640298806393a013c027001e012471f860d1f2a3bca013c5a908d2009c0f280110ac615842ae855f00a600ac02685a90aba15842b18011004e0794234801700a600a4015c017005601947b185b7046e2392029c0170b5211a40078049004e079400885610aba157c2e78053004600ac0328f63046e2432029c20903ca013600b8f63009a100c7f48e38809315742af8ee90b521574008802703ca01240158f6308063b9a024c3770aba0044735855d004e079434a80491c2a392c117823320963c0a024c5a90aba15842b1802703ca14a41dc81b11c2a3a8475f8de3033244ca013c0170b5206847a38561009201cc2d481a11e8e00442b185610aba157c0d88375004e003a024c5a903423d1c00885630ac215742af81b10a3207d4024800f08d202442b5802780a6083c19780270c1a013c75940498b5206847a380110362157c2ae856103ea158c0b38027008e01241794167801e3e54029cc7119621834659402780a6059c09380271ba20a1c6e94027804e1b442ab406580560192107c2ff1c5507d66218d83050e362a0d0c0110b5214a40fa4099891e003a032c4e300ca024604c809108610666018843282cf31fc72a82871cb501ce6238d83050e3ae2029ce971d6a0a1c65a404d9ec61a5450c83091ef100ae1a883691ec63de2014c2190d2900462af855d00223ba402981b10a8e16a42ae81ed00e60044885836d009a32c4014802b03421c4c359913702ce3562015c5a90aba01cc008910b1ab2014c0d8855d0ac607b4008804d196200a40cc802b1bb5066636a82c7226e059e08d8d9a805700a42a387e28023014c00881b106f616d436986cd0d9e3cec1078199064e005c28c85a9009a0cac000807307be078c0f6852b0a8e503c885836d1b9200ac0b38d431982434c14685812112357a0b3c1b1029a059c44b811b18c6309402b828d211232da0b3c11302cd0dee0cc8017009a0cac03983df03da158c2d48c51221635046e4814d02360bb444b432b80e600440f185630a560cac6b48d6f041e402c8158d9c865707b46214327864e07b465c43278ac6377c00881e31c2601cc295820f201640ac779404d833201cc1ef8ce1033201cc1ef855d1a1e066403983df03c633c4193804d0b52066403983df0022158c0d8910b19d6336c08d832a864f014c0cc807307be00440f181ed0ac615742d48529036230ac6148c330b6a1b3c79d8fb9008e41b41c3832680a7014c0cc807307be00440f185630ac215742d481b106f6) (ReplayFast.packedGroup 6 0x175c7f4802884ef02cc676426f95722aec2e78a5a82af055c0ac8359265d096e469813511b5096607588c084330b7c7f9407386ce22ca01fc17504b60964039909f007e086212dc17504b2096c64f8ca7053232ea12dc25b04d60a7475d425b9d9a0a7c753417584b20cd41a183e5225605d212cc255070a009c19e4255859e3b7412a82cf004e3a7212ac561073e3efa127c1d108360e0a124c3b7076a14a41cf413f827e3ada11ec35504f108b644682f684433b2c65c829d1d7105ce11081731e06184472542219dfe05ce110860902e50886780860d1c8908660218174804f1624013420999723b941538e9a840b0ed41db8535002611f2100c6250d86179a09bc007026708240584101916e23f44868905068a2b32077ce3518e20a7c71540cd8cf63fd2025c04b1cb502260668e348107353c6a682831aad01fe1ae807f191a09bc64d407f86ba0a741518e7a80f7097c45b404b9cd20a0c72a4017802e020c01b40178096005c104404b80f600da00bc017006a00cc0ba4017820202241f583e1026604dc00b91231cb608f4757401781120f846e9808900960f8409982051cb60f841168e0304420f8400b807f0432133c2558133026e438415d8201047a03bc15b422d839e151c11083e1095615dc6a790671f2a08f479d8eb320fa1dc475886090559081604483e107d63aba077c22d0d01012e1f083eb1d5e092411083e1002e01fc10c8479099e133426084ab02ca04cc32c80ef040a396c11e907d2152192c0258355018909261f0801700fe086423c84cf095604cc87082bb040242a472d823d8cc63ad211dc03900c60f740444237a07a183c3058edc846734bc69582831a6508c6152800e845f07447bd422b803a003c2298924844f009c046896080f301e47428e7b05323a4203cc0791d460a0c760407984de0a84757401780f2005a0b7c16f002d016e02d80168443088400b40c18182005a10cc5fb002d05de0bb8016841f2bac00b420d8462005a104ca07002d080e142801683fb200c00b41f5841a005a05dc0bb002d07ae40a801683d3488400b41e58f3e005a00dc01b002d077657f801683b72aa400b41b5910e005a0d6c87f002d02fe05f80168343509c00b40238046005a0cdd0c3002d066695280168327483400b418da28a005a0c1d147002d05fe8ca801682f3415c00b41758e36005a0b8d05d002d059e79e801682cb141400b41518d22005a0a3c51f002d051628e80168287146c00b41318a2e005a068c4e7002d033671382a718e102ae8538fa90499026e21c857b0135029e00b84e30b0a41fc28a86008123005c271858501a1016600b84cf098a132c268851f0fce016495f8091018a19b42f380aa81230c54338831b0cde09241278f950325016600b8059098a05140a3803b09961344267851f0fce19b40518091019a029c418939903b503360628403180d02ae20188351831029e00b866d0996131491740538ff6029a006c0170676139c0a2801700a6209400b848b002e050c001813100a60cec0069359019a032c1aa822500420b0c15880ab1f89050e0d180028157005c02980ab00a2001a09ec06909a504e68dc801680cf019c81940f3802e014c10b40ed85ea186c0074003802e000c2dc80532735000e00b833b09ce000c0a2406580ca007203bc3f300ed01460768050814f3ec400b400381e6005c00180a71f61000e00b805302620bdc00b833b09ce051c05181fd06aa014c1248003057e0c641124131802e0cec0fe916106a23e0c2eb9227107604c49c58f95216a44341134131802e0cec1a892270bae07f441d87e1228e029c7c1805302ca06b411582af20362d7c5ba4121826236f409089ae8263150c0e98538824306d40e68c5a80a3014461e411f8f5a0c42085c1250aba04c2079c5d7005d01a60348fba81db25fc6be811f1a75026e0b882aa80f311ec2fd40658216003a01ec0150f96003a01bc017025a00dc0328101230a146401e8133129a17ec550847b00b603cc881846902720de403c93a70136048407682a904f5026e7709155013504e62d882ed00220362096c2d9002d048674b8eb505063b8201bc03701d3148c00b40d9811a14ec2d540378202036401b8139061603768318016806f00dc1a781331f3900de01b82590d2d00de080803681b3040401e8133129900f6080803d027102362d880110b65019600b82b92452005c550864880974c1435683130d2a16fc0cd401d8096244c23b804b1226005c5508007011a007445f82dd01b2252433680650dfa496419188ed1ec2003c301890080cb012c48980171542001c16e80d9129219b400e88bf011a09cc98f80b90a060cdc7928f21269249dc8ee8f2f01ca02bc32785ed04ee019415a88570f16080c0ce8151077a066c970823a80cb007445f808d1e4a019493b40d9811a007445f83451ee62502046c04b1226007445f801702be0632025c01d002e012c49182e31282012c00b812d000e248c1688321003a22fc2818f7d089203a2025c017011a001c198834f244e252419491d911ae003c0258940811b250413e801d117e005c91482eb1292192419491710f3a3c8402980930bce212c94e401d86ae00744a48179002d007692780b9011e244c00b8507003a001c1ab808c803b493c0584019868a1ad200ac01700ea007403a88e90032)) (q (ReplayFast.packedGroup 6 0x2302001c0b9057a000c17e80b10041000e0018233022a020c016804b056604fa001c07705fa01e4140909b0e4a022c0308003017206f404180eb001e20ec45d807b04ca0be445a400385020c1417d8303000e3dbc001402d824608ca015cd2d050634da010c305042e0bea00bc655043a06fc08c915e8013005c010800903e201fc1cb80a10ac200cc0d8800f008a17bc524926b005a00ac6f88c771c9e06dc34a8dbd211a0a547bb402b836200ac9c5803c808b0a04453800f006624940048017035a23040af850302921bf47928f2125264d248ee843f0171005e0d885b10012008401980a100ee10842118045002e03ba022c0770142066c114403385020114010800903e201fc1cb8033060a011c0d8807f0ac249ac8488117058a443c6da404783620cb482382c0808b441c019c021001201dc0508421084607c40198605001e011407740338042002405081f1050200cc00780990552031476f40338042002405081f100e207e4657402d805a07c401080090362011c019804f035606a4034926b01a63e041ca840f00da017c0074069836201a2036c1c903a6375c0c38dc680d3025c3de81ca80bf06c40698f81081e36f40e6934f1c31013e1aa8def0242116412585630b0e0a42023c02103e2011c48c80c5005a0a0400484070056013c04481c100d1013e0c9804f00bd011e062800903e20a0420381b100da49ac92d8047012212e4015805f9c2e017c70c409184e60cdc9f4406d818a00b4010800903e2101c015867d009e003c08481d90fee026c721402d804200240f88281005a022404880c503e206c41408021001200b425c8089012201b43cd857f04e60d541208337063902460078091014e24643fb8c6f01a6217a053c4390c2631b2048cc77038e07540dd8c57197a034c633408985be0b6c4d0402d804200240f88c7d005a32146358613001d01b60d88def224e048202fc09b1c3d00ce0f88009004200b60d88a48804306c41408021001200b40079359011600cc1f680c5041a109c0dc402d80da00840d88281005a00cc053805f2122021605c8403070101b60d88281005a00cc0e8855d0265017e0b281b1050200cc13e403f858a413c3dd811e804300fc01c81b100120a040108033220a021498d805f00da02e4044823d04d9022605c823d01da056a01fc03f001206c4140803300420fb2034cde9087237c201fc1b10502022a010c033005a0082019c1f1011500860108091006609342c5835501f100ce3e3837d0992076c2d840218aba10b43e392fd00c2024412640178e3e003a004c009006606c411d802100d2005c0f8803e80db074406e40698b120f6c7c0817080670024010816703e207d2010c00903e2008400b8033007f00fc0d74033836207c41ee803305020a2a022c263002900860048589036200842d6403f82ee076a010c3db03e2157453081da802f06c40108009008a005c0d8908d0ffe4b22010c1b1001201140f8803f07660084092403f836200240f8803f03a2062c2b48132807f074401f404583e207442c483db0ac6062c01fc4010a2a49e41be40178362005c031802185024eca00bc00903e204940228dee801306c47a3815d002e4b6c6f780690362005c96d802102ba01b40818009027a002485b83b71e8e4ed4997828f007e022209ed0b721b63d1c0cc858f185a44fc00780710552100c65e41038bae06c400b806903220a4c160406982ba005c0348f4703624b6c6f740698362005c96d815d00da01a413881d680d30ae40b281b1002e008417b8069093a08bc91e888880d3005c0d882f725b600840ae806d1e8e07440eb822d06aa067457c8a3300d1005e0ae81cf1e8e0e8c0d880171bb100fe0d883a3002e04940b28f4703a206840cc81fd093a419408184d3007e107c2fa821100e901a67a3813d00d2422413a82c90fe24192034d1f900d209e209ec16500d6127409e858e802f005c045422d806e0d5411641d7805602220e7cf47217e37620aec1b10b1216bc2b183e31e8e36d2036c1b1210e01b42108f47036208ec0e7406d83ae01b40cd82390eb2106c0d8823b070a09547a3815d03a2312c11485f5042209ac138824d02ca134c849849d06e24ed2135c00f0e1e239211ccf47036208ec2b78db483af075c295902a83af0e7c85b41af835e003a015c1b10055073e706826b1c6906be11c8c4b10ea186c0d741cb8396502c6de81cd039e31ca0e5c1cb189a36f40eb8dca83970a1c64081cb18d50a1e0e4936280ff0fbc03f42859a8a046c6bb426b98e209ac7174281a1b60ae213ec1d10289087e296934484071a540a341558c760ca40aa41bd840600d43929421218d01661878058827f195409f41939bea385c0de8c7a826f138426e895a826729840a240238b1a196c31882be803704dc13e88c10266001c00d844f00460a6c07e80dc804704dc13e88c10266001c00d815f0456060c7d280230326087c896427d8036067e19f81e4826f0b9c00e401b889e04dc00e82e70036067c4fe844f04fa034406e829a833f034400d827d003a0b9c227895311821384140822b033e037405c4281905e24a43d4401b889e001400d427d84fa0014227801b04fb0074173844f0266001c4a988c109c2034406e80b9033e057c492419f9f4a067c48a401b8d2a006a099c44f026509ee11888a68053) (ReplayFast.packedGroup 6 0x15e0078161069a03fc1a4890712a500b605c8655119622e40aa863b005a367a027c043069e003c10781611f3a083c86d82e92292022c6cc8caf0236355c083810f0fb1012e0f880dc808f003c0b0892511fa030c02385f31a223d8c686403f83e205841138d98807b000c0ed403b8462031c25d849880570cdc868401786aa005a014c1130431009e07e825c80430084073402380b202fa010c05b0259005e0d1833707fa0b9413982b503122222009c34d068e22ea005c017001606fa008c139226a0632005c0d5063e04e2001c003001e002c86d82c1030600ec0118011080605f42d0801302a204c40108ec1051608dc213801a8043000c10f832d0486002499a801b01263b0a009d157000500460018331069e0dbc011800f0016004c00180b302623b1400d85d700ea00441658e3904c6186c0394011801600440b280030086436c05982231cda013c010402380060cc4160800b0022059402180b305d24ddc20182231cda4134010c1271965002e0018331018a0d447cb93770016003403a80130022000c02180a906de04c401088e302aa2342010c00f0012098c00d8e2e8027059405c401182ca02e40018043263e003c0b280b3118217bc32a845e80173e94001c1650162008c00581650172004498f80230022009c038801300160d3400184ef001e4a7445087b50f6e1b2c383814f1026039401081a31131004600581650172003c008814d114e05ac45440278016059405c80b3227e004498f4023801601c4978801300160d34001816501724ad40a9801101ca001c02e821705f600840d181a906e612e467a402182ca00fa009c0b30186004c12393b5202208fc12281df097e3d32009c01302ca02cc39480030589004e0b280b30e524ed4061800304fe0d540098023209e1eec98282ef0b0e00849c6819703e64cec0c6402182ca000c05987290186008c82782ef0b0e0d54982827f0c9e4ed4057800b263606540e180208047000c0b280b3018609fc32793b5015e002c0d581a3035244149358777039600860259182802702cc061816506aa091c011401182be0b52005c00302ca02e405982d5112e0d1c16e80d70c6a002c8e5800f1afa04c4030400ba3c622ac3d74003801600440b280b302f21a542348021000607dc2d881e30e5200a2008c1650166105400981310436004403f401381d2480c0bf400b80260b2c0b280b30016009c0bc862507fe4aec32392610056177c01e90bb1f5602ac1f1806b00ba3fa40b18285025230ea01ec17702f20ffc0b280b90166164c2c48067049a01747f4844300be38ba015d2bb0c8e059405c801b0056164c036402b82ca3eac1728824804f004c0f88027067e0cec2f34027897e004c0f882010262002c0b280b9031a009c99591cb01ce492c88c8825031e3eac01e40278076059405c918d22a228fc32d82e5208e20947d580568017004c0b280b905ee002c09881f1265601248a88a3f137d002e00982f7066e063495d80bb01c20594059817902160a2c996800b06ee49b4848802b0109004e00980b302ca0abc07280b9004e018c17280bb0526013c0d9825a80c7004c01384bf02ca02cc33d9059208e1b0c0da8068804f004c013813102f1009e6d880e680270b2c0b280b90166132425f801303e210ac214842f004e1a54312833f1b621fd435b80e3104a0bdc144924b1f2e40447d59371015a0bd402e805f80be003a013c1b50027001c0b280b9002604c4031802707d600f43d68173001d004e00982f7003601246d886951b2d004e172817902ca4e6c24a87f50026191c9258faa80e305940a5402b80560932036c6551d9100a60148f6302620934201835280533d8c126802880c7018c6d1403d9d7200f477c406982ca02cc22e40639ac2046c65c40619cbe017e00d85d705aa02cc0af88c101ea22d202ec00f0166030c062848f227e0c0c67d4057a0360b4a027d3590221012e44c88b302be234a023c8bb008b02d447e4039920a097c493401f810201f400f403587f62b1a015c0c51f2e0d542a5402780060f840744003850201140138003059e35846d2802b218e50840598156805718840234003804e03a401c80451ac2044c045804b009e07840018113011606c401587eb00c64bdc01a8da51ae235ec6b58dad0ae6330a01ac1151a6e349469c8611001d00ae0788115005634c2001c03510e2000c0b281e88097044c01380e9007201146b0804b006a21c402e811d01e1012e6b0804b0232047468f404b84d2360201cc12d00723b2c03280450fa2074401c8d610182050c02580b8809f0a040f3808a80973b2c059823104b209ea01cc12d008a00e4a108087011605fc2118183031a0c2418681a5018a00a2023c5e31a2901160228221062e011c1928cb8808f503c0b2814303a23f3a022cd61004e082465c8ee5053e3ae40228ef908d210842118f4702ea335c70981c500ae1b647e081810336377a022ccb9053e3ae4000824f08d1009e0138227017200f40468ef88087436c1824027804e3ae201ec4911ac100860748021049242fc1044033807605ec11292c0805b20446cc4011819a022c001801103da0362010c0b90006066c8818877005a00cc010839a806700e4021867b022d00b605c8217114e031c75f80c71baa3334109889a8043368c8f785d71d723bb4063826f02be))) (q (q (ReplayFast.packedGroup 5 0x3c012801b007a230400a83fb26a217bc27f80a30f5e1ec43d987b70e461a9435387070e2e11143c183a306be0134190859911720fcc03e83bc804b189406a83ff013a000400382dd001e0074032804102c20094064806f0dfe1e3c4338475002a22e417281ee802f0d6c00982dd005202e401588b30002007400788c1236217bc00a8017006d00ae00781490dfa3c8441e40178cda0614000801d09ba003c00b82e504ae22dc03d802b01aa0d9431a86fd0dfe3c8439e93168053003c3978f1110fa04d4459807b005222e2016c001000e057c14d802d0002001c0af835b0012004c16e80330c6a00fc01d804302be0b7400785030c064814327804511f60c842018f7c808b0b741ad82e5008a095c06a80db0c0e039416281a700a50116000801d001e00547f485d11c42388a021c00f0c06233a01dc001000e00240168033007e0cfc33680d1007607ec000800702be0b741ad800d016e0bdc388403b800200ec003403f82be0b74471803f0aa61922019c02d0002001c0af800905ba0d6c019869511c600fc2a9888e80670004336833f07fe18940198403018a367201fc15f06b6003c30181008077068c0af82dd000200ec01793c50bfd00ee0d1815f05ba19b400b800d016e17fa016c001000e003c133815f1aed0066001835702b2493c0728135017100260cf800301a20d6c10140018012003c000801901e600b4453889b059a227a016c25100110066000802d0bae000c00481d103b60514227801901be226a00cc00f04ca05bc44b834b114d00062eb802d001e0024000803b002a0994191803d1e2a2304281801901ca00fa01ec00f02be230416e80f48077000c13e4037918222e419087c4805b493c000c00303b602e4007802d0bde08c4063800906b6000400980fa805b002400080b91182474c46080b90f6a1b2c94980b1114d000605c8009001e00f401683470806031427d868d0f661a9c000890304be38e2000c003017213ec00081d10462031c22283f909a60814759402d800607440a3800906b607ac34a402981ca04ba004c00303b600b400480b90caa13ec00789250bde3e2407f87b10f6622ec37286a704ee039401d400983a2012c9278003005a07441018003005200040e8833f0012134c20f818c801300b423c89270012234c01b88a111762494000800f008e058479680170f62243c35284748053000c0168037114207440a1924f0d2a22ec007802d02c2249c49285ef1e5a08c43d887b30d4a1e1c23a861d121e170413982350c6a19ac33282cb0052193c10a878127c201141fc8418805b000c007804f0172010c0ed81dd02c23e9402b80050059) (ReplayFast.packedGroup 4 0x8ac00580b90502001c07e866d0672005431283ff24ae036c24a8017003230146ce8049003611bc23f84d31dde025414b801f111203da00dc3ff013a189406a8001003a137488884bd0b821cfc10540198006002449284ff001e17bc000801d07f6002c05c80c50b76041426988bb08de04ec3768f2e802f000c04e8001003a2f4c74a838b0e9d0056000801d001e11a40b08041004e3a1c7b18e8a80170024005892f00020a040038655003a003c1ff833f013a00540b481e5117603ac8e9812b0f5e1ec431a87230dca4fec2e08925002e1c5a00ac00900020a0400389270282023c45d400b8012000414080070016249a004c019001200841a3801a80130004007801d0ce6002401180152362252a011c673001219b4000816f000e0b7400780311186057c301802512090066007835b04ca005400c86730cda002401280388033003c132801504ce00041ad801d00421a542e680290c72094c000816f000e003c1ad826704ca0054014869504be057c0118025003222da014c001001e00e401788da804b3d8400640218012256a00dc00102de001c16e800f03fe0072004c16f0011005e258934080130024000800706b6004c01688cb002e1894000800706b6006c02482f7040e0084028401b87fe02743128001092a001c16e801d09ba)) (q (ReplayFast.packedGroup 3 0xb5c1a68503028248149ae80b88017000c0f440098002002400e800b09ba249a005c001003a003c00489250bde13fc00987b30d4e214401a80550f621a943d7873d0502001c00a800b121e1f7400b85cb0b8a249c0b6847508e60eb42cd809e802f000400e800f0012249400987af0e46005c49791f10e2d004e001800b0172003c7c98341249a004a00bc00300120054487892509fe003c2f7800b0172000400e85cd09c20ca49de884711fa22ec0868370802b00244928001003a003c49384dd002a24bc2e68337031a027413087210e4e3c843d288431f2500560018001003a002449384dd124a13fc00785ef07f6) (ReplayFast.packedGroup 2 0x2007400780030b9a00240058151026e436c00282c103060cc47d28011013a192480d80cb27fe19d400687a5017a1c9c1308d9f014a2302001c0030012002c0a8800121b6001c4ad800505820cc47d28011123e232c80d80cb019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27057 : (runProg 6 (evenMask 217) (s27057,get4 s27057 0) p27057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h63 h64 h72 h78 h80 h88 h91 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4031 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z5292 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R (R Z6632 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7597,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z183,(R Z4643 u103 103),Z183,Z183⟩,⟨Z1322,(R Z5555 u120 120),Z1322,Z1322⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,⟨Z3197,Z7737,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4817 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1474 29),(R (R Z6001 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2397 45),Z7132,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3616,(R Z7839 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z906,Z4952,Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3821⟩⟩,⟨⟨⟨Z35,Z4203,Z35,Z35⟩,⟨Z1140,Z5364,Z1140,Z1140⟩,⟨Z1962,(R Z6708 u64 64),Z1962,Z1962⟩,⟨(R Z2864 u64 64),(R Z7640 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4740 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1356,Z5608,Z1356,Z1356⟩,⟨Z2233,Z6853,Z2233,Z2233⟩,⟨Z3325,(R Z7762 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z576,(R (R Z4849 u8 8) u72 72),Z576,Z576⟩,⟨(R u29 Z1501 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2485 u80 80),(R Z7227 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3671⟩,⟨⟨(R Z962 u27 27),(R Z5004 u103 103),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1763 u106 106),Z6436,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2646 60),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R Z5401 u106 106),Z1187,Z1187⟩,⟨Z1993,(R Z6778 u64 64),Z1993,Z1993⟩,⟨Z2979,(R Z7673 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4776 u8 8) u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1408 91),(R Z5748 u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2314 109),(R (R Z6925 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7797 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R (R Z4869 u8 8) u72 72) u106 106),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩,⟨⟨Z997,(R Z5052 u120 120),Z997,Z997⟩,⟨Z1819,Z6504,Z1819,Z1819⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4559 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1212,(R Z5465 u103 103),Z1212,Z1212⟩,⟨(R Z2052 u8 8),Z6810,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z3061 60),Z7706,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z502 78),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1434 u27 27),(R (R Z5824 u103 103) u120 120),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2337 45),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3531,(R (R Z7820 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z784,(R (R Z4892 u8 8) u72 72),Z784,Z784⟩,⟨(R Z1629 u64 64),(R Z6300 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩,⟨⟨Z1023,Z5259,Z1023,Z1023⟩,⟨Z1851,(R Z6568 u64 64),Z1851,Z1851⟩,⟨(R Z2781 u120 120),Z7552,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4007 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨Z1925,(R (R Z6644 u44 44) u108 108),Z1925,Z1925⟩,⟨Z2841,Z7607,Z2841,Z2841⟩⟩,⟨⟨(R Z190 u72 72),(R Z4667 u106 106),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1335,(R (R Z5562 u103 103) u120 120),Z1335,Z1335⟩,⟨(R Z2160 u44 44),Z6839,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7743,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4821 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1484 93),Z6016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z7148,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3620⟩,⟨⟨Z923,(R Z4959 u106 106),Z923,Z923⟩,⟨Z1729,Z6384,Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R Z5374 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z6734,Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R Z7652 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4744 u8 8) u72 72) u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u91 Z1390 91),Z5615,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2238 u108 108),Z6859,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7772,Z3339,Z3339⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4853 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1507 29),Z6092,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R Z7247 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨(R u91 Z979 91),Z5010,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R Z6456 u88 88),Z1787,Z1787⟩,⟨Z2670,(R (R Z7482 u64 64) u80 80),Z2670,Z2670⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4377,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),Z5421,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,Z6793,Z2001,Z2001⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7679 u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1412 91),Z5759,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2319 109),(R Z6974 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R (R Z7801 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4874 u8 8) u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1567 29),Z6204,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7349,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩,⟨⟨Z1001,Z5211,Z1001,Z1001⟩,⟨Z1825,Z6520,Z1825,Z1825⟩,⟨Z2744,(R (R Z7515 u44 44) u108 108),Z2744,Z2744⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4582,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u8 8),Z5532,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6817 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7712 u44 44) u108 108),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4802 u8 8) u72 72),Z517,Z517⟩,⟨(R u91 Z1444 91),Z5942,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2363 109),Z7085,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3545,(R (R Z7824 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4922,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6320 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3765⟩,⟨⟨Z1030,(R Z5264 u120 120),Z1030,Z1030⟩,⟨Z1860,Z6580,Z1860,Z1860⟩,⟨Z2785,(R Z7569 u88 88),Z2785,Z2785⟩,(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R Z5336 u120 120),Z1111,Z1111⟩,⟨Z1940,Z6660,Z1940,Z1940⟩,⟨Z2847,(R (R Z7615 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z221 65),(R Z4714 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R Z5573 u120 120),Z1345,Z1345⟩,⟨Z2209,Z6843,Z2209,Z2209⟩,⟨Z3306,(R (R Z7748 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨Z560,(R (R Z4828 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 Z1489 93),(R Z6044 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2459 u64 64),(R (R Z7154 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3639⟩,⟨⟨Z930,Z4968,Z930,Z930⟩,⟨Z1736,(R Z6404 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4280,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R Z5383 u106 106),Z1154,Z1154⟩,⟨Z1975,Z6742,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7661 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z315,(R (R Z4749 u8 8) u72 72),Z315,Z315⟩,⟨(R u91 Z1395 91),(R Z5717 u103 103),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2297 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,(R (R Z7777 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R Z4859 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6120,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2510 113),(R Z7264 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3686⟩,⟨⟨Z989,(R Z5030 u103 103),Z989,Z989⟩,⟨Z1800,(R Z6472 u88 88),Z1800,Z1800⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7489 u88 88),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4444 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5426,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,(R (R Z6799 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7686 u64 64) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4786 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R (R Z5792 u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z7011,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7807 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z748,(R (R (R (R Z4879 u8 8) u72 72) u103 103) u120 120),Z748,Z748⟩,⟨(R u93 Z1581 93),Z6220,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨Z1005,(R Z5227 u103 103),Z1005,Z1005⟩,⟨Z1834,Z6540,Z1834,Z1834⟩,⟨Z2750,(R (R Z7524 u44 44) u108 108),Z2750,Z2750⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z4603,Z161,Z161⟩,⟨(R Z1278 u27 27),Z5537,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2084 45),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7716 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,(R (R (R Z4806 u8 8) u72 72) u106 106),Z539,Z539⟩,⟨Z1451,(R Z5972 u80 80),Z1451,Z1451⟩,⟨(R u45 Z2383 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3566,(R (R Z7828 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4929 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6332 u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7422 u64 64) u80 80),Z2575,Z2575⟩,Z3793⟩,⟨⟨(R Z1038 u88 88),(R Z5277 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,Z6596,Z1867,Z1867⟩,⟨(R u63 Z2796 63),(R Z7574 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z5343,Z1119,Z1119⟩,⟨Z1948,Z6676,Z1948,Z1948⟩,⟨Z2856,(R Z7635 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4735 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1352,(R Z5600 u103 103),Z1352,Z1352⟩,⟨Z2215,Z6848,Z2215,Z2215⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7752 u44 44) u108 108),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z568,(R (R Z4832 u8 8) u72 72),Z568,Z568⟩,⟨(R u93 Z1495 93),Z6060,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2475,(R (R Z7181 u44 44) u108 108),Z2475,Z2475⟩,Z3649⟩,⟨⟨(R Z957 u27 27),(R Z4975 u120 120),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1759 u106 106),Z6420,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2628,(R (R (R Z7468 u44 44) u80 80) u108 108),Z2628,Z2628⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,(R (R Z5393 u103 103) u120 120),Z1170,Z1170⟩,⟨Z1983,(R Z6763 u64 64),Z1983,Z1983⟩,⟨(R u60 Z2958 60),(R (R (R Z7669 u44 44) u88 88) u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z340,(R (R Z4771 u8 8) u72 72),Z340,Z340⟩,⟨(R u91 Z1403 91),(R (R Z5728 u103 103) u120 120),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u45 Z2303 45),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4863 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z6140,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),(R Z7289 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3699⟩,⟨⟨Z993,(R Z5040 u106 106),Z993,Z993⟩,⟨(R Z1814 u103 103),(R Z6488 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R Z7500 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,Z5441,Z1205,Z1205⟩,⟨Z2041,(R Z6805 u64 64),Z2041,Z2041⟩,⟨(R u91 Z3045 91),Z7697,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4791 u8 8) u72 72) u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1430,(R Z5800 u106 106),Z1430,Z1430⟩,⟨(R u45 Z2331 45),Z7058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,(R Z7814 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z4885 u8 8) u72 72) u106 106) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6268 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3756⟩,⟨⟨Z1009,Z5233,Z1009,Z1009⟩,⟨Z1845,Z6552,Z1845,Z1845⟩,⟨Z2769,(R (R Z7546 u44 44) u108 108),Z2769,Z2769⟩,(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4615,Z175,Z175⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5547 u120 120),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u109 Z2121 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7733,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4811 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u29 Z1468 29),Z5988,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2393 45),(R Z7112 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3596,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6345 u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7432 u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3800⟩,⟨⟨Z1042,Z5283,Z1042,Z1042⟩,⟨Z1871,Z6612,Z1871,Z1871⟩,⟨(R u63 Z2807 63),Z7582,(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R (R (R Z4024 u8 8) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4032 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z5294 u106 106) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z6636 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7598 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z187,(R Z4651 u106 106),Z187,Z187⟩,⟨Z1329,Z5557,Z1329,Z1329⟩,⟨(R Z2157 u44 44),Z6834,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3207,Z7738,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1475 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7138 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3617,(R Z7845 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z907,Z4953,Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6368,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z5368,Z1141,Z1141⟩,⟨Z1963,Z6718,Z1963,Z1963⟩,⟨(R Z2865 u64 64),(R (R Z7642 u64 64) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4741 u8 8) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1358,(R Z5609 u103 103),Z1358,Z1358⟩,⟨Z2235,(R (R Z6856 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3331,(R (R Z7769 u44 44) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z577,(R (R Z4850 u8 8) u72 72),Z577,Z577⟩,⟨(R u29 Z1502 29),Z6080,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7231 u44 44) u88 88) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3672⟩,⟨⟨(R u91 Z967 91),(R Z5005 u106 106),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨Z2647,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z2647,Z2647⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R Z5404 u120 120),Z1190,Z1190⟩,⟨Z1996,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1996,Z1996⟩,⟨Z2990,(R Z7674 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4777 u8 8) u72 72) u106 106),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1409 91),(R Z5753 u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2315 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R (R Z7798 u44 44) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4870 u8 8) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z6192,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3713⟩,⟨⟨Z998,Z5194,Z998,Z998⟩,⟨Z1821,(R (R Z6508 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2736,(R Z7508 u88 88),Z2736,Z2736⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4560 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1214,(R Z5469 u120 120),Z1214,Z1214⟩,⟨(R Z2053 u8 8),(R (R Z6811 u44 44) u108 108),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z3067 60),Z7707,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4797 u8 8) u72 72),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1440 91),(R (R Z5828 u103 103) u120 120),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2357 109),(R Z7078 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3533,(R (R Z7821 u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨Z787,(R (R (R Z4894 u8 8) u72 72) u120 120),Z787,Z787⟩,⟨(R Z1630 u64 64),(R (R Z6304 u80 80) u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3762⟩,⟨⟨Z1024,(R Z5260 u103 103),Z1024,Z1024⟩,⟨Z1854,Z6572,Z1854,Z1854⟩,⟨(R Z2782 u120 120),(R Z7560 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4042 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z5317,Z1099,Z1099⟩,⟨Z1930,(R (R Z6648 u44 44) u108 108),Z1930,Z1930⟩,⟨Z2843,(R Z7611 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z192 u72 72),(R Z4668 u106 106),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1336,(R Z5564 u103 103),Z1336,Z1336⟩,⟨(R Z2162 u44 44),Z6840,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7744,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z556,(R (R (R Z4822 u8 8) u72 72) u120 120),Z556,Z556⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7151 u64 64),Z2435,Z2435⟩,Z3632⟩,⟨⟨Z924,Z4960,Z924,Z924⟩,⟨Z1730,Z6388,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),(R Z5375 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z6735,Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R (R (R Z7653 u44 44) u88 88) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4745 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u91 Z1391 91),(R Z5630 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2239 u108 108),Z6860,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3341,Z7773,Z3341,Z3341⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4854 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1509 29),Z6096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2507 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩,⟨⟨(R u91 Z980 91),(R Z5021 u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,(R Z6460 u88 88),Z1788,Z1788⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7484 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4384,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5422,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2002,(R Z6794 u88 88),Z2002,Z2002⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7681 u64 64) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5764 u103 103) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z724,Z724⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6208 u44 44) u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R Z7352 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3721⟩,⟨⟨Z1002,Z5212,Z1002,Z1002⟩,⟨Z1828,Z6524,Z1828,Z1828⟩,⟨Z2746,Z7516,Z2746,Z2746⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4584,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1226 u8 8),Z5533,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6818 u88 88),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7713 u44 44) u108 108),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4803 u8 8) u72 72),Z519,Z519⟩,⟨(R u91 Z1445 91),Z5956,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7088 u44 44) u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3547,(R (R Z7825 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4923,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R (R (R Z6321 u44 44) u80 80) u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3767⟩,⟨⟨Z1031,Z5266,Z1031,Z1031⟩,⟨Z1863,Z6584,Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R Z7570 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4014 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨Z1943,Z6664,Z1943,Z1943⟩,⟨Z2850,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z226 65),(R Z4715 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R Z5577 u120 120),Z1347,Z1347⟩,⟨(R Z2210 u44 44),Z6844,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7749 u44 44) u108 108),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4829 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1490 93),Z6048,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7155 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3641⟩,⟨⟨Z932,Z4970,Z932,Z932⟩,⟨Z1737,Z6408,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z7463 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4300 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z5386 u120 120),Z1155,Z1155⟩,⟨Z1976,Z6743,Z1976,Z1976⟩,⟨Z2942,(R Z7662 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z318,(R (R Z4768 u8 8) u72 72),Z318,Z318⟩,⟨(R u91 Z1396 91),(R Z5718 u106 106),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2298 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R (R Z7778 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z605,(R (R (R Z4860 u8 8) u72 72) u103 103),Z605,Z605⟩,⟨(R u93 Z1530 93),(R Z6124 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩,⟨⟨Z990,(R (R Z5032 u103 103) u120 120),Z990,Z990⟩,⟨Z1801,(R Z6476 u88 88),Z1801,Z1801⟩,⟨(R (R Z2680 u120 120) u124 124),Z7490,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4451,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z5427 u120 120),Z1200,Z1200⟩,⟨Z2033,Z6800,Z2033,Z2033⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7689,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4788 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1427,(R Z5796 u106 106),Z1427,Z1427⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7017 u44 44) u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3491,Z7808,Z3491,Z3491⟩⟩,⟨⟨Z750,(R (R (R Z4881 u8 8) u72 72) u103 103),Z750,Z750⟩,⟨(R u93 Z1582 93),Z6224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z7373,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3737⟩,⟨⟨Z1006,(R Z5228 u106 106),Z1006,Z1006⟩,⟨Z1837,(R (R Z6541 u44 44) u108 108),Z1837,Z1837⟩,⟨Z2754,(R (R Z7532 u44 44) u108 108),Z2754,Z2754⟩,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4606 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5540,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u45 Z2089 45),(R Z6823 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3158,Z7719,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4807 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1453,Z5976,Z1453,Z1453⟩,⟨(R u45 Z2384 45),Z7101,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3570,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4930 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6336 u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7423 u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3794⟩,⟨⟨Z1039,(R Z5278 u106 106),Z1039,Z1039⟩,⟨(R Z1868 u108 108),(R Z6600 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2797,(R (R Z7577 u64 64) u88 88),Z2797,Z2797⟩,(R (R (R Z4020 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4105 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z5345 u106 106),Z1121,Z1121⟩,⟨Z1951,Z6680,Z1951,Z1951⟩,⟨Z2859,(R Z7637 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4736 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1353,(R Z5601 u106 106),Z1353,Z1353⟩,⟨Z2229,(R (R Z6849 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3318,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z570,(R (R Z4833 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1497 93),Z6064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u108 108),(R Z7187 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3651⟩,⟨⟨(R Z958 u27 27),Z4977,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1760 u106 106),(R (R Z6424 u44 44) u108 108),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2633 60),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4332,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,(R Z5395 u103 103),Z1172,Z1172⟩,⟨Z1984,(R Z6767 u88 88),Z1984,Z1984⟩,⟨(R u60 Z2959 60),(R (R (R Z7670 u44 44) u88 88) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z343,(R (R Z4773 u8 8) u72 72),Z343,Z343⟩,⟨(R u91 Z1404 91),(R Z5730 u103 103),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2306 45),Z6869,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3424,Z7782,Z3424,Z3424⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6148,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩,⟨⟨Z994,(R Z5043 u120 120),Z994,Z994⟩,⟨Z1815,(R (R Z6492 u64 64) u88 88),Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R Z7501 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z3973 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4527 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1206,(R Z5456 u103 103),Z1206,Z1206⟩,⟨Z2042,(R Z6806 u88 88),Z2042,Z2042⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7698 u44 44) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1431 60),(R Z5803 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2332 45),(R (R Z7061 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3505,(R Z7816 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z4887 u8 8) u72 72) u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨Z2548,(R (R Z7379 u44 44) u108 108),Z2548,Z2548⟩,Z3758⟩,⟨⟨Z1017,Z5236,Z1017,Z1017⟩,⟨Z1847,Z6556,Z1847,Z1847⟩,⟨Z2777,(R (R Z7547 u44 44) u108 108),Z2777,Z2777⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z4627 u103 103),Z176,Z176⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5551 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u109 Z2122 109),Z6830,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7734 u44 44) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4813 u8 8) u72 72),Z545,Z545⟩,⟨(R u29 Z1469 29),Z5992,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7114 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩,⟨⟨Z883,Z4937,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6348 u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3810⟩,⟨⟨(R u29 Z1044 29),(R Z5286 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6616,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2810,(R (R Z7590 u44 44) u108 108),Z2810,Z2810⟩,(R (R Z4027 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u93 Z1088 93),(R Z5296 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),(R (R Z6637 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7605 u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4655 u106 106),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1330,(R Z5560 u103 103),Z1330,Z1330⟩,⟨(R Z2158 u44 44),Z6835,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3208,(R (R Z7741 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z551,(R (R (R Z4819 u8 8) u72 72) u106 106),Z551,Z551⟩,⟨(R u29 Z1477 29),Z6008,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3618,(R Z7847 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z920,Z4955,Z920,Z920⟩,⟨Z1712,(R (R Z6376 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z7448 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4219,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),Z5371,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,(R (R Z6724 u44 44) u108 108),Z1966,Z1966⟩,⟨(R Z2866 u64 64),(R Z7644 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4742 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u91 Z1388 91),(R Z5610 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2236 u108 108),Z6857,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨Z579,(R (R (R Z4851 u8 8) u72 72) u103 103),Z579,Z579⟩,⟨(R u29 Z1504 29),Z6084,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7237 u64 64) u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3674⟩,⟨⟨Z968,Z5006,Z968,Z968⟩,⟨Z1770,Z6444,Z1770,Z1770⟩,⟨(R u60 Z2648 60),(R (R Z7478 u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R Z5408 u120 120),Z1191,Z1191⟩,⟨Z1998,(R Z6789 u80 80),Z1998,Z1998⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7677 u64 64) u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4778 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u91 Z1410 91),(R Z5754 u106 106),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2316 109),(R (R Z6952 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R (R Z7799 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4871 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z6196,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨Z999,Z5197,Z999,Z999⟩,⟨Z1822,Z6512,Z1822,Z1822⟩,⟨Z2737,(R (R Z7511 u64 64) u88 88),Z2737,Z2737⟩,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4564 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1216,Z5471,Z1216,Z1216⟩,⟨(R Z2056 u8 8),Z6812,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7708,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4799 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1441 91),(R Z5845 u106 106),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2358 109),(R (R Z7081 u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3540,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3540,Z3540⟩⟩,⟨⟨Z796,(R (R Z4896 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1631 u64 64),(R Z6312 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2553 113),(R Z7400 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩,⟨⟨Z1025,(R Z5261 u106 106),Z1025,Z1025⟩,⟨Z1856,(R (R Z6573 u44 44) u108 108),Z1856,Z1856⟩,⟨(R Z2783 u120 120),(R Z7565 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4010 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4043 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5323 u120 120),Z1107,Z1107⟩,⟨Z1936,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1936,Z1936⟩,⟨Z2844,(R (R Z7612 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨(R Z193 u72 72),Z4687,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1343,(R Z5567 u106 106),Z1343,Z1343⟩,⟨Z2189,(R (R Z6841 u44 44) u108 108),Z2189,Z2189⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7745,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4824 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1486 93),Z6024,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7152 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3633⟩,⟨⟨Z926,(R Z4962 u120 120),Z926,Z926⟩,⟨Z1732,Z6392,Z1732,Z1732⟩,⟨(R u113 Z2612 113),(R Z7457 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z5378 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,(R Z6736 u88 88),Z1973,Z1973⟩,⟨(R u113 Z2928 113),(R Z7654 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4746 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1393 91),(R Z5633 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2240 u108 108),(R Z6862 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3351,(R Z7775 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z593,(R (R (R Z4855 u8 8) u72 72) u120 120),Z593,Z593⟩,⟨(R u93 Z1527 93),(R Z6112 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R Z7256 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩,⟨⟨(R u91 Z982 91),(R Z5022 u106 106),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1789,(R Z6464 u88 88),Z1789,Z1789⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7485 u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4392 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R Z5423 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z6795,Z2003,Z2003⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7682 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4784 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,(R Z5772 u106 106),Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R Z7008 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3471,Z7803,Z3471,Z3471⟩⟩,⟨⟨Z729,(R (R (R Z4877 u8 8) u72 72) u103 103),Z729,Z729⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6212,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩,⟨⟨Z1003,Z5224,Z1003,Z1003⟩,⟨Z1830,(R Z6532 u64 64),Z1830,Z1830⟩,⟨Z2748,Z7517,Z2748,Z2748⟩,(R (R Z3991 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4591 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1227 u8 8),(R Z5534 u103 103),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6820 u88 88),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7714 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z521,(R (R Z4804 u8 8) u72 72),Z521,Z521⟩,⟨(R u91 Z1447 91),Z5960,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7095 u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3555,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R (R (R Z6324 u44 44) u80 80) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7413 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3773⟩,⟨⟨Z1035,Z5268,Z1035,Z1035⟩,⟨(R Z1865 u108 108),Z6588,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R (R (R Z7571 u44 44) u88 88) u108 108),Z2787,Z2787⟩,(R (R Z4015 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,Z5341,Z1116,Z1116⟩,⟨Z1945,Z6668,Z1945,Z1945⟩,⟨Z2852,(R Z7626 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z227 65),(R Z4716 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R Z5582 u120 120),Z1348,Z1348⟩,⟨(R Z2211 u44 44),Z6845,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7750 u44 44) u108 108),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z566,(R (R (R Z4830 u8 8) u72 72) u103 103),Z566,Z566⟩,⟨(R u93 Z1492 93),Z6052,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7162 u64 64),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3642⟩,⟨⟨Z933,(R Z4971 u103 103),Z933,Z933⟩,⟨Z1750,Z6412,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R Z7464 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,Z5388,Z1158,Z1158⟩,⟨Z1978,(R Z6752 u88 88),Z1978,Z1978⟩,⟨Z2946,(R (R (R Z7667 u44 44) u88 88) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z320,(R (R Z4769 u8 8) u72 72),Z320,Z320⟩,⟨(R u91 Z1400 91),(R (R Z5725 u103 103) u106 106),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2299 45),(R (R Z6866 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R Z7779 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6132,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3689⟩,⟨⟨Z991,(R Z5034 u103 103),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z6480 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4454 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1202,Z5429,Z1202,Z1202⟩,⟨Z2036,Z6801,Z2036,Z2036⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7690 u44 44) u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,(R (R Z4789 u8 8) u72 72),Z459,Z459⟩,⟨(R u60 Z1428 60),(R Z5797 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2329,(R (R Z7019 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3495,Z7809,Z3495,Z3495⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z4883 u8 8) u72 72) u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6256,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2530 49),(R Z7376 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3738⟩,⟨⟨Z1007,Z5230,Z1007,Z1007⟩,⟨(R Z1839 u44 44),(R (R Z6544 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2757,(R Z7538 u64 64),Z2757,Z2757⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4608 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5543 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2090 45),(R Z6824 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7722 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4808 u8 8) u72 72),Z542,Z542⟩,⟨Z1456,Z5980,Z1456,Z1456⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7107 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3583,(R (R Z7830 u44 44) u108 108),Z3583,Z3583⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6340 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7425 u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3795⟩,⟨⟨(R Z1040 u88 88),Z5279,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1869 u108 108),(R (R Z6604 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2801 63),Z7579,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4107 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z5347,Z1127,Z1127⟩,⟨Z1953,Z6692,Z1953,Z1953⟩,⟨(R Z2861 u64 64),(R Z7638 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z247,(R (R Z4737 u8 8) u72 72),Z247,Z247⟩,⟨Z1354,Z5603,Z1354,Z1354⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩,⟨⟨Z571,(R (R (R Z4834 u8 8) u72 72) u120 120),Z571,Z571⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6068,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3653⟩,⟨⟨Z959,Z4980,Z959,Z959⟩,⟨Z1761,Z6428,Z1761,Z1761⟩,⟨(R u60 Z2639 60),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1173,(R Z5398 u106 106),Z1173,Z1173⟩,⟨Z1987,(R (R Z6772 u44 44) u108 108),Z1987,Z1987⟩,⟨(R u60 Z2962 60),(R (R (R Z7671 u44 44) u88 88) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4774 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1406 91),(R (R Z5734 u106 106) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6870,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3425,Z7787,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4866 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1535 93),Z6152,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),(R Z7303 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩,⟨⟨Z995,Z5045,Z995,Z995⟩,⟨(R Z1817 u103 103),Z6496,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),(R (R (R Z7505 u44 44) u88 88) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1208,Z5459,Z1208,Z1208⟩,⟨Z2044,Z6807,Z2044,Z2044⟩,⟨(R u60 Z3054 60),(R Z7704 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4793 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1432 60),(R (R (R Z5819 u103 103) u106 106) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),(R Z7072 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R (R Z7818 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4889 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1623,Z6280,Z1623,Z1623⟩,⟨(R u113 Z2549 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩,⟨⟨Z1018,(R Z5240 u106 106),Z1018,Z1018⟩,⟨Z1848,Z6560,Z1848,Z1848⟩,⟨Z2778,(R (R Z7549 u44 44) u108 108),Z2778,Z2778⟩,(R (R Z4005 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4628 u103 103),Z177,Z177⟩,⟨Z1307,(R Z5552 u106 106),Z1307,Z1307⟩,⟨(R Z2133 u106 106),Z6831,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3183 u61 61),Z7735,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4815 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u29 Z1471 29),Z5996,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2395 45),Z7124,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3614,Z7834,Z3614,Z3614⟩⟩,⟨⟨Z894,Z4939,Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6352,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3813⟩,⟨⟨(R u93 Z1070 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z6620,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7592,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,Z5313,Z1091,Z1091⟩,⟨Z1924,(R (R Z6640 u44 44) u108 108),Z1924,Z1924⟩,⟨(R (R Z2839 u103 103) u127 127),Z7606,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4660 u106 106) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1333,(R Z5561 u103 103),Z1333,Z1333⟩,⟨(R Z2159 u44 44),(R Z6838 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3209,Z7742,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4820 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6012,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2412 109),Z7147,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3619,(R Z7850 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z921,(R Z4958 u103 103),Z921,Z921⟩,⟨Z1723,Z6380,Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z7449 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4227 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5373,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6725,Z1969,Z1969⟩,⟨(R u49 Z2907 49),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u91 Z1389 91),(R Z5613 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2237 u108 108),Z6858,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨Z582,(R (R (R Z4852 u8 8) u72 72) u106 106),Z582,Z582⟩,⟨(R u29 Z1505 29),Z6088,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R u91 Z970 91),(R Z5008 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1783,(R Z6452 u88 88),Z1783,Z1783⟩,⟨Z2651,(R Z7480 u80 80),Z2651,Z2651⟩,Z3878⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z1999,(R (R Z6792 u64 64) u80 80),Z1999,Z1999⟩,⟨(R Z2994 u124 124),(R Z7678 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4779 u8 8) u72 72),Z406,Z406⟩,⟨(R u91 Z1411 91),(R Z5757 u120 120),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2318 109),Z6965,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R (R Z7800 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6200,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2522,(R (R Z7346 u44 44) u108 108),Z2522,Z2522⟩,Z3718⟩,⟨⟨Z1000,Z5208,Z1000,Z1000⟩,⟨Z1824,Z6516,Z1824,Z1824⟩,⟨Z2742,Z7512,Z2742,Z2742⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4576 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1219,(R Z5477 u120 120),Z1219,Z1219⟩,⟨Z2067,Z6814,Z2067,Z2067⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7711 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4800 u8 8) u72 72),Z513,Z513⟩,⟨(R u91 Z1442 91),(R (R Z5848 u106 106) u120 120),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7084,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3543,(R (R Z7823 u44 44) u108 108),Z3543,Z3543⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1632 u64 64),(R Z6316 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7401 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3764⟩,⟨⟨Z1029,Z5263,Z1029,Z1029⟩,⟨Z1857,(R (R Z6576 u44 44) u108 108),Z1857,Z1857⟩,⟨(R Z2784 u120 120),(R Z7567 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z4011 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4044 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5335,Z1108,Z1108⟩,⟨Z1937,Z6656,Z1937,Z1937⟩,⟨Z2846,(R (R Z7614 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),Z4703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,(R Z5570 u106 106),Z1344,Z1344⟩,⟨Z2203,Z6842,Z2203,Z2203⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7747 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4827 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1488 93),Z6036,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7153 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3635⟩,⟨⟨Z927,Z4964,Z927,Z927⟩,⟨Z1735,Z6396,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4277,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5380,Z1148,Z1148⟩,⟨Z1974,Z6738,Z1974,Z1974⟩,⟨(R u113 Z2933 113),(R (R (R Z7660 u44 44) u88 88) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R (R (R Z4747 u8 8) u72 72) u120 120),Z300,Z300⟩,⟨(R u91 Z1394 91),Z5645,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2241,(R (R Z6863 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3352,(R (R Z7776 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z594,(R (R Z4857 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1528 93),Z6116,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩,⟨⟨Z985,(R Z5025 u120 120),Z985,Z985⟩,⟨Z1799,(R (R (R Z6468 u44 44) u88 88) u108 108),Z1799,Z1799⟩,⟨(R Z2678 u124 124),(R (R Z7487 u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4395 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R Z5424 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z6796,Z2030,Z2030⟩,⟨Z2999,(R (R Z7684 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4785 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R (R Z5789 u103 103) u106 106),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,Z7804,Z3488,Z3488⟩⟩,⟨⟨Z747,(R (R (R Z4878 u8 8) u72 72) u103 103),Z747,Z747⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6216,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2526 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨Z1004,Z5226,Z1004,Z1004⟩,⟨Z1831,Z6536,Z1831,Z1831⟩,⟨Z2749,Z7522,Z2749,Z2749⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4592 u103 103),Z141,Z141⟩,⟨Z1254,(R Z5535 u106 106),Z1254,Z1254⟩,⟨Z2083,(R Z6821 u88 88),Z2083,Z2083⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7715 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u27 27),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1450,Z5964,Z1450,Z1450⟩,⟨Z2382,Z7097,Z2382,Z2382⟩,⟨Z3564,(R (R Z7827 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4928,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6328 u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3778⟩,⟨⟨(R Z1036 u88 88),(R Z5269 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1866 u108 108),Z6592,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2795 63),(R Z7572 u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4091 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,Z5342,Z1117,Z1117⟩,⟨Z1946,Z6673,Z1946,Z1946⟩,⟨Z2853,(R Z7634 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4734 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z5599,Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R Z6847 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7751 u44 44) u108 108),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z567,(R (R (R Z4831 u8 8) u72 72) u106 106),Z567,Z567⟩,⟨(R u93 Z1493 93),(R Z6056 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2469,Z7163,Z2469,Z2469⟩,Z3645⟩,⟨⟨Z934,(R Z4972 u106 106),Z934,Z934⟩,⟨Z1751,Z6416,Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4313,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5392 u103 103),Z1167,Z1167⟩,⟨Z1982,(R (R Z6757 u44 44) u108 108),Z1982,Z1982⟩,⟨(R u60 Z2947 60),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4770 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1401 91),(R Z5727 u103 103),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2302 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R (R Z7780 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4862 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6136,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2513 113),(R Z7282 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩,⟨⟨Z992,(R (R Z5038 u106 106) u120 120),Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z6484 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z7495,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4463,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,Z5433,Z1203,Z1203⟩,⟨Z2038,Z6802,Z2038,Z2038⟩,⟨(R u91 Z3041 91),(R Z7696 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z475,(R (R Z4790 u8 8) u72 72),Z475,Z475⟩,⟨(R u60 Z1429 60),(R (R Z5798 u106 106) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,Z7813,Z3498,Z3498⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z4884 u8 8) u72 72) u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6260,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2531 49),(R (R Z7377 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩,⟨⟨Z1008,(R Z5231 u120 120),Z1008,Z1008⟩,⟨(R Z1844 u44 44),Z6548,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2759,(R (R Z7539 u44 44) u108 108),Z2759,Z2759⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4614,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),Z5546,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R Z6825 u88 88),Z2107,Z2107⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7731 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z543,(R (R (R Z4809 u8 8) u72 72) u120 120),Z543,Z543⟩,⟨(R Z1465 u124 124),(R Z5984 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2386 45),(R (R (R Z7111 u44 44) u88 88) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6344 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7427 u44 44) u80 80) u88 88) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩,⟨⟨(R Z1041 u88 88),(R Z5281 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1870 u108 108),Z6608,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z2804 63),Z7580,(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4115,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,Z5350,Z1131,Z1131⟩,⟨Z1954,Z6696,Z1954,Z1954⟩,⟨(R Z2862 u64 64),(R Z7639 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4738 u8 8) u72 72),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨Z2232,Z6851,Z2232,Z2232⟩,⟨Z3320,(R Z7758 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z573,(R (R Z4836 u8 8) u72 72),Z573,Z573⟩,⟨Z1500,Z6072,Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7201 u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3656⟩,⟨⟨(R Z960 u27 27),Z5003,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1762 u106 106),Z6432,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2645 60),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5399 u106 106) u120 120),Z1186,Z1186⟩,⟨Z1989,Z6775,Z1989,Z1989⟩,⟨Z2965,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4775 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1407 91),(R Z5736 u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2313 109),(R Z6873 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R Z7790 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6156,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2517 113),Z7309,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩,⟨⟨Z996,(R Z5047 u120 120),Z996,Z996⟩,⟨Z1818,Z6500,Z1818,Z1818⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩,(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4556,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1210,Z5464,Z1210,Z1210⟩,⟨Z2047,Z6808,Z2047,Z2047⟩,⟨(R u60 Z3056 60),(R (R Z7705 u44 44) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z4794 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u60 Z1433 60),(R (R Z5821 u103 103) u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2335 45),(R Z7073 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R (R Z7819 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z783,(R (R (R Z4890 u8 8) u72 72) u120 120),Z783,Z783⟩,⟨(R Z1628 u64 64),Z6284,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩,⟨⟨Z1019,Z5245,Z1019,Z1019⟩,⟨Z1850,Z6564,Z1850,Z1850⟩,⟨Z2780,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2780,Z2780⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R Z4636 u103 103) u120 120),Z182,Z182⟩,⟨Z1309,Z5553,Z1309,Z1309⟩,⟨Z2144,(R (R Z6832 u44 44) u108 108),Z2144,Z2144⟩,⟨Z3195,Z7736,Z3195,Z3195⟩⟩,⟨⟨Z547,(R (R Z4816 u8 8) u72 72),Z547,Z547⟩,⟨(R u29 Z1473 29),Z6000,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7130 u44 44) u108 108),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3615,(R Z7836 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z902,Z4941,Z902,Z902⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7440 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3816⟩,⟨⟨(R u93 Z1077 93),(R Z5290 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1885 45),Z6624,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7593,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R (R Z4030 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27057 ok27057)
