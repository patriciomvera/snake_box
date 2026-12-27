import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s40576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 1044917583901917206) (lf 57349)) (node (lf 61026049810471) (lf 1008918479804039244) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 9371846809433940754486) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4899282953) (lf 3490139) (lf 8707908128071660404772) (lf 4899282953)) (node (lf 12282388647) (lf 123156980039726) (lf 12282388647) (lf 12282388647)) (node (lf 15101272265) (lf 137997836746760) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867123) (lf 1153003977105915912) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117657878806662) (lf 13087637548) (lf 140753326932016) (lf 117657878806662)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 1130534357884059662) (lf 876647) (lf 876647)) (node (lf 1693419988264583272) (lf 9076536751577721241612) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8486322021408760414342) (lf 900814488306475052) (lf 1153049062452035672) (lf 8486322021408760414342)) (node (lf 48933703852101) (lf 9298122878036193493036) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642343) (lf 137999850012710) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358904001) (lf 1153030365788028942) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335435) (lf 3424565) (lf 9076861016248450646038) (lf 1335435)) (node (lf 62125695688749) (lf 1135024762163740739) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482329) (lf 9298167925027583557696) (lf 16443482329) (lf 16443482329)) (node (lf 132507192090799) (lf 138005219033168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167489035) (lf 3211625) (lf 891803990382641190) (lf 5167489035)) (node (lf 16711606441) (lf 109963377180726) (lf 16711606441) (lf 16711606441)) (node (lf 2056415) (lf 1130481581190922252) (lf 2056415) (lf 2056415)) (node (lf 139104933028069) (lf 891787497708224520) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156134677839884) (lf 13691543628) (lf 134148203872324) (lf 156134677839884)) (node (lf 1441187619047702576) (lf 9298059825442386935848) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1071941933398343700) (lf 1892515) (lf 1892515)) (node (lf 16712114409) (lf 7969885229540465754124) (lf 16712114409) (lf 16712114409))) (node (node (lf 10920940892388331913224) (lf 918829992434565166) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 16844881968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3187075) (lf 7305649324896429572116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 972867685371478052) (lf 9463472261)) (node (lf 12282388627) (lf 1144052856904466556) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171595) (lf 3195253) (lf 8707908129171172032550) (lf 1171595)) (node (lf 1564861) (lf 112163608428616) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 972862741059141644) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 1062924286098538504) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274378863047984037892) (lf 16912449603) (lf 1062958370958999622) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 9372026945722454507560) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 140747891458070) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675216444) (lf 6051207674188580175886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 900819985864613942) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 9298122879135705120814) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 17181138992) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 8560181044298291658772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3539273) (lf 891802891542118436) (lf 4764917767)) (node (lf 12685058197) (lf 100067101294636) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061472918) (lf 698136016694919176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419347177) (lf 140754334629998) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 3416479) (lf 140750776483888) (lf 14161207443)) (node (lf 4362575925) (lf 138552827412566) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 747682759824424974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421719) (lf 639588118269378572) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724199943) (lf 1008898686447255592) (lf 1062968266563715152) (lf 30239724199943)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 1062939682415673380) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953199) (lf 9076536752677232869390) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95119232770189) (lf 918844286085726280) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681671) (lf 8265060178308352278580) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 135250333057092) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375389) (lf 1153011674626949142) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286731) (lf 3506473) (lf 891795194960723990) (lf 286731)) (node (lf 91277957943850287122169870) (lf 1117004868713644108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756684) (lf 9298122883533751631926) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007368016167084) (lf 140754334302278) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11342520453) (lf 3408225) (lf 9076861023945032040484) (lf 11342520453)) (node (lf 16577454263) (lf 139649654702126) (lf 16577454263) (lf 16577454263)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 66528306044981) (lf 1153011673687425032) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1543675913) (lf 12080930868) (lf 140753998102576) (lf 1543675913)) (node (lf 8523341879) (lf 7527055300772736909352) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 1130493676355878932) (lf 942187) (lf 942187)) (node (lf 141303956300021) (lf 891789696731316236) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 22542605918217) (lf 963864889196724268) (lf 1153051262549065832) (lf 22542605918217)) (node (lf 48933166948361) (lf 9371954890327439704108) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 1130531060959739942) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224686305) (lf 1071934784022380558) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1153056754604359702) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 1117015863829921888) (lf 35737416605737) (lf 35737416605737)) (node (lf 120960776290452) (lf 8265105225299742343240) (lf 120960776290452) (lf 120960776290452)) (node (lf 17114734831) (lf 1130531064315183192) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 3195245) (lf 1062940778772856870) (lf 13758472331)) (node (lf 16711688361) (lf 131953610063926) (lf 16711688361) (lf 16711688361)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667)) (node (lf 16712114357) (lf 1062924286098440200) (lf 16712114357) (lf 16712114357))) (node (node (lf 1843393) (lf 14362001475) (lf 1062968266563715140) (lf 1843393)) (node (lf 17248559295) (lf 8855355982071061905448) (lf 17248559295) (lf 17248559295)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851)) (node (lf 17249018073) (lf 972854491232206860) (lf 17249018073) (lf 17249018073))) (node (node (lf 11342766217) (lf 1116988376039227438) (lf 11342766217) (lf 11342766217)) (node (lf 127556839325832) (lf 7896107279136445759534) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 16844980272) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293443) (lf 747678906567671828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 1098968476816900132) (lf 11074117765)) (node (lf 64324987412517) (lf 100066832859176) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 140753058881640) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 3252619) (lf 1153052357631524902) (lf 11745222795)) (node (lf 2056381) (lf 136352864600136) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1062934733606715404) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162455) (lf 140746615816200) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95119098552453) (lf 17047249022) (lf 140750776565830) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 7895990184446622285868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 90170355744804) (lf 16443580645) (lf 16443580645)) (node (lf 141304224653501) (lf 675618014800035854) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8633859947400709554314) (lf 1135007169977540662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 9371954891426951331886) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 10402529348) (lf 15906726059) (lf 15906726059)) (node (lf 3244301) (lf 8560262109091584475156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 9076689887159191650340) (lf 11208302727)) (node (lf 16443154581) (lf 117659287601196) (lf 16443154581) (lf 16443154581)) (node (lf 5973401673) (lf 1130485978969063432) (lf 5973401673) (lf 5973401673)) (node (lf 140753663541484) (lf 140754334695542) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 172037) (lf 3539325) (lf 130849266335792) (lf 172037)) (node (lf 4094074925) (lf 138553498501216) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098192) (lf 85221681168398) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310192311) (lf 666609716033650700) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811084653856798556166) (lf 1116985077504344104) (lf 1062977062656868432) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1130537657895387172) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106302) (lf 78069889368078) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130303739076749) (lf 1080973869248479299) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 9150593965840568942644) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873101) (lf 17181925444) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490077) (lf 8707610882799672016918) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1044917583902015510) (lf 1204357)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 9372026953419035902006) (lf 1761491) (lf 1761491)) (node (lf 9298240007367613317292) (lf 138004279394384) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1138699) (lf 3514795) (lf 1153055656032239652) (lf 1138699)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844770111562) (lf 1130534357481406472) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13724936101522781798452) (lf 7969741112153366380552) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 153933104447496) (lf 12886237248) (lf 1062958370958917700) (lf 153933104447496)) (node (lf 17114341567) (lf 8264952085320225423400) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 85222083821588) (lf 1892581) (lf 1892581)) (node (lf 141303956299993) (lf 140746883989516) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 57727112241161) (lf 1116987276527599660) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 1130534359494672422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141303956250817) (lf 1153040261392826382) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 747687703466000420) (lf 2483101701)) (node (lf 11216124826914795126824) (lf 1117024662070427760) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134155184308372) (lf 9150593976835685220424) (lf 134155184308372) (lf 134155184308372)) (node (lf 140203773485231) (lf 1130534362850115672) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 3162479) (lf 8560181054193896308774) (lf 112711552835717)) (node (lf 136352328237224) (lf 109964048269376) (lf 136352328237224) (lf 136352328237224)) (node (lf 1810525) (lf 85221546786828) (lf 1810525) (lf 1810525)) (node (lf 16443547829) (lf 7969885227341442498568) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 15033983072) (lf 1108013059601662020) (lf 319523)) (node (lf 2105537) (lf 8265105207707556298792) (lf 2105537) (lf 2105537)) (node (lf 1876069) (lf 137998776172566) (lf 1876069) (lf 1876069)) (node (lf 1024123) (lf 140746884251660) (lf 1024123) (lf 1024123))) (node (node (lf 15637749925) (lf 918833290969448500) (lf 15637749925) (lf 15637749925)) (node (lf 1679563) (lf 9371846805035894243374) (lf 1679563) (lf 1679563)) (node (lf 132506789159081) (lf 138004279394352) (lf 132506789159081) (lf 132506789159081)) (node (lf 3416479) (lf 972858889278455828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 90165322743844) (lf 1006706695)) (node (lf 11363716799950764785700) (lf 117659019165736) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804250415255) (lf 9298276023513268551766) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722499121) (lf 1099008061853302892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171593) (lf 3408249) (lf 118753161936944) (lf 1171593)) (node (lf 1466539) (lf 123158993305676) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1098963530625744908) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672243) (lf 1153040260990173192) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229436549) (lf 810740302842593320) (lf 8707908146763358076998) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 7527082324569524437036) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513899808129212) (lf 738668408778031118) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26941055082509) (lf 963875884313002048) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 9372062977818008420398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 127553751547972) (lf 1941613) (lf 1941613)) (node (lf 3260687) (lf 738672805482364950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 1062939679261327396) (lf 13355835527)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 1130494775062216712) (lf 8120901705) (lf 8120901705)) (node (lf 7986913395) (lf 639585918440816648) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 3441023) (lf 1044953867785797680) (lf 98966046916740)) (node (lf 8389107757) (lf 139654083887216) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 85221681266702) (lf 15101305049) (lf 15101305049)) (node (lf 9150697582724241866934) (lf 738667307924226060) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96218610196615) (lf 1144006675268616232) (lf 1071986461069115472) (lf 96218610196615)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 140754334023716) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002361) (lf 891790796243107854) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1062952877763674252) (lf 1135017065582231619) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122059348295822) (lf 9372062981116543303732) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307900154029) (lf 1130522267014070342) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227941) (lf 82468741185558) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 140747555340310) (lf 1204359)) (node (lf 1071961176664260750) (lf 1080981571400237142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 9150503900445091135552) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 138004682096720) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624254603) (lf 3260771) (lf 1044926379994775590) (lf 13624254603)) (node (lf 12282405033) (lf 136351522422836) (lf 12282405033) (lf 12282405033)) (node (lf 2056413) (lf 1130538755527983112) (lf 2056413) (lf 2056413)) (node (lf 136905641320629) (lf 74772159791112) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 153937533632520) (lf 13423108168) (lf 118753162035268) (lf 153937533632520)) (node (lf 1581121) (lf 7527172394363048755240) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 137998642053140) (lf 1876131) (lf 1876131)) (node (lf 16712130777) (lf 1044912086343778316) (lf 16712130777) (lf 16712130777))) (node (node (lf 57727649128457) (lf 1144021519279570988) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 7379517380278345973806) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1130538757541249062) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770506746634698944) (lf 675621311187435540) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1153012775078117412) (lf 4630618117)) (node (lf 3691421747) (lf 1135043456478969976) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 9372062992111659581512) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040911023) (lf 140754334449752) (lf 16040911023) (lf 16040911023))) (node (node (lf 148435076464646) (lf 3309935) (lf 1071947978161913894) (lf 148435076464646)) (node (lf 516147) (lf 131954281152576) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933)) (node (lf 66528440377431) (lf 9002902895471056437256) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1466531) (lf 16644333688) (lf 140753461166148) (lf 1466531)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1044920335768289302) (lf 7047258149) (lf 7047258149)) (node (lf 2056435) (lf 1153049057351761932) (lf 2056435) (lf 2056435))) (node (node (lf 1400875) (lf 1008913530995081268) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9298077843139431333934) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 138004682096688) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 81369229721620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1071946878650187812) (lf 1543626759)) (node (lf 12148170901) (lf 138549740404776) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571270) (lf 9372063014101892137072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488242360368) (lf 140754334613612) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1543675923) (lf 3187075) (lf 108857020432432) (lf 1543675923)) (node (lf 2056363) (lf 139651667968076) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 140754333827084) (lf 1827031) (lf 1827031)) (node (lf 140204444672215) (lf 1153052355618258952) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412526037914533249156) (lf 900812289283219496) (lf 9076861042636729712710) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 9371756731943835041836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 972867689868099620) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529086) (lf 8560027918612425900046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 90673421238059478307651620) (lf 1116998271643877440) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120960038027404) (lf 9150449850652492824628) (lf 120960038027404) (lf 120960038027404)) (node (lf 68726792478765) (lf 130852286480452) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408153) (lf 7969732112650693017622) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3211609) (lf 140748494864420) (lf 1122313)) (node (lf 11437512784544503578662) (lf 105564793733166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885015) (lf 137997836648456) (lf 16711885015) (lf 16711885015)) (node (lf 16577880275) (lf 666607517010395144) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 136350381572163) (lf 1071984262045827120) (lf 5838921751)) (node (lf 12685058221) (lf 6420241649148895789096) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1130531059349127182) (lf 843877) (lf 843877)) (node (lf 66528440393833) (lf 7969732107153134878732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875364007) (lf 819749701120606252) (lf 140753461166160) (lf 127005875364007)) (node (lf 44535120453641) (lf 9150503889449974857772) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 137999849914406) (lf 16577781959) (lf 16577781959)) (node (lf 141304358969585) (lf 1062927584633323534) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 26941189316623) (lf 963882481382768716) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 7896107283534492270646) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091597) (lf 1130533262130511942) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162407) (lf 1071939182068629526) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1062931982679834646) (lf 90117)) (node (lf 34637770711055) (lf 1080976071694614604) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078755400) (lf 8265060179407863906358) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 130307497500845) (lf 1107994370387132486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9740205152082650513412) (lf 3539291) (lf 8781695104366632828964) (lf 9740205152082650513412)) (node (lf 16577388723) (lf 131953073193006) (lf 16577388723) (lf 16577388723)) (node (lf 16711950553) (lf 972862740790706184) (lf 16711950553) (lf 16711950553)) (node (lf 66528306159669) (lf 738665108900970504) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 117659959222418) (lf 11678277678) (lf 1108016358136594480) (lf 117659959222418)) (node (lf 4362592303) (lf 8855211866882985787432) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1107970730014720014) (lf 942183) (lf 942183)) (node (lf 1693419988264583256) (lf 747674508521160716) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8486322024707295297670) (lf 900827139401121836) (lf 9076861052532334362712) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 8855446056262632734764) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 972868789379727398) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224751857) (lf 972855590743834638) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1597579) (lf 3473717) (lf 1153051257046138902) (lf 1597579)) (node (lf 35737416622121) (lf 1144031966183538774) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832836757) (lf 8855355999663247949896) (lf 14832836757) (lf 14832836757)) (node (lf 140203907735783) (lf 17181139024) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5167751181) (lf 3228009) (lf 91264834371622) (lf 5167751181)) (node (lf 12953493673) (lf 112162400469046) (lf 12953493673) (lf 12953493673)) (node (lf 1826971) (lf 698139315498287116) (lf 1826971) (lf 1826971)) (node (lf 16980582645) (lf 74772159954952) (lf 16980582645) (lf 16980582645))) (node (node (lf 156136825651220) (lf 13690830915) (lf 135247849717828) (lf 156136825651220)) (node (lf 175926223028272) (lf 9371846801737359360040) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 140754333892628) (lf 1990891) (lf 1990891)) (node (lf 16712114393) (lf 8560181039900245147660) (lf 16712114393) (lf 16712114393))) (node (node (lf 11342766245) (lf 918841538044854318) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906121) (lf 7527136368864564609070) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 108862053597232) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195139) (lf 738671708118220820) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 1044925280483147812) (lf 10000343173)) (node (lf 16308953267) (lf 94569274638376) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 8855446073854818779212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946257) (lf 1099005862830047336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222791) (lf 3277173) (lf 1153049059096592422) (lf 11745222791)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1130522263121756172) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260759) (lf 1071931485487497224) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414891845003001860) (lf 16913031292) (lf 1071965570347958342) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 9372080988917983051816) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 140754333909014) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050138345532) (lf 6124994650483552600078) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 900827140072210486) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 9371909855430677545006) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 17181925424) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 1044916484390387732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 7969885242734605287460) (lf 4765048839)) (node (lf 16443220149) (lf 105564659515436) (lf 16443220149) (lf 16443220149)) (node (lf 9076798001593970114710) (lf 1130481580922486792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153054011731837160) (lf 140753864188020) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 118753162035248) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 139652339056726) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130494775464869902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310421687) (lf 7969633027961332547596) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 56628540203047) (lf 1008913530189774888) (lf 1071975465952673872) (lf 56628540203047)) (node (lf 118210990497927) (lf 8265006130714777223212) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1130533259848810532) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953183) (lf 1153011674090078222) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 130303739125925) (lf 918844280247222339) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 8855355988668131672116) (lf 13624729743) (lf 13624729743)) (node (lf 68726792233005) (lf 138005219033156) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391773) (lf 747680004737122326) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 8560181045397803286550) (lf 548875)) (node (lf 96218744414351) (lf 1117004870861127756) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 9371909859828724056118) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8855504637150434525356) (lf 118757658394704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13490004101) (lf 3440993) (lf 1153051257985663012) (lf 13490004101)) (node (lf 12282290327) (lf 100067638165556) (lf 12282290327) (lf 12282290327)) (node (lf 761939) (lf 1062934733338279944) (lf 761939) (lf 761939)) (node (lf 13724936103172250681444) (lf 747672308155727880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5972877333) (lf 12080144436) (lf 108857020432452) (lf 5972877333)) (node (lf 8523341871) (lf 7895990182247599030312) (lf 8523341871) (lf 8523341871)) (node (lf 876579) (lf 747682760227078164) (lf 876579) (lf 876579)) (node (lf 136905775554793) (lf 76971183046668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241189) (lf 1008900885470511148) (lf 9076870070726705397868) (lf 57727112241189)) (node (lf 57729259970569) (lf 9150666019036560490540) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 1062940781927301158) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224686273) (lf 140747018469390) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1089541) (lf 3424567) (lf 747687701318516772) (lf 1089541)) (node (lf 62125695672361) (lf 1117015865977405536) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269854691476) (lf 8855401035659521736776) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 140203907735727) (lf 1062968269717995608) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11610988677) (lf 3244397) (lf 140748628983846) (lf 11610988677)) (node (lf 105565331554472) (lf 136351656640566) (lf 105565331554472) (lf 105565331554472)) (node (lf 2056395) (lf 1130493675819008012) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 1098953083654275080) (lf 16980549861) (lf 16980549861))) (node (node (lf 1835200) (lf 14362894422) (lf 1071975465952673860) (lf 1835200)) (node (lf 1581245) (lf 9150503887250951602216) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 85222217875478) (lf 1990819) (lf 1990819)) (node (lf 16712016089) (lf 1044912086343876620) (lf 16712016089) (lf 16712016089))) (node (node (lf 15637749927) (lf 1135002774548742190) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874296258696) (lf 8855337970971087274030) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 118757658394672) (lf 128108474212521) (lf 128108474212521)) (node (lf 3318163) (lf 81368424251412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1107975676205858852) (lf 11074183301)) (node (lf 64325524299813) (lf 105564391079976) (lf 64325524299813) (lf 64325524299813)) (node (lf 122610110881943) (lf 9150666042126304673878) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 140754334580840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11745222791) (lf 3277175) (lf 1153055656166457382) (lf 11745222791)) (node (lf 1564843) (lf 138551887888456) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911)) (node (lf 69826975162423) (lf 8560262102494514708488) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99517145063557) (lf 774711505823563816) (lf 8560262136579375169606) (lf 99517145063557)) (node (lf 11953940559313576148996) (lf 8264925065921484406828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 137999715532836) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131228) (lf 8781325797102559870990) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1417261) (lf 900825483422752832) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9150666020136072118318) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 16844980292) (lf 16040943819) (lf 16040943819)) (node (lf 3162383) (lf 1153049057888632852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 1153030367264423972) (lf 13355786375)) (node (lf 103915996881045) (lf 123156845821996) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 738675560167014408) (lf 8120901719) (lf 8120901719)) (node (lf 140753663541480) (lf 630578719186059272) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 434197) (lf 3359103) (lf 134148203872304) (lf 434197)) (node (lf 499765) (lf 139653010145376) (lf 499765) (lf 499765)) (node (lf 15101321433) (lf 137998239301646) (lf 15101321433) (lf 15101321433)) (node (lf 9372063017957968363734) (lf 6051207673089068548108) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811120682653817520134) (lf 1116999921246863400) (lf 1071984262045827152) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 8855337969871575646252) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1107975678689460260) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099733975230) (lf 78070694674446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846771849111306380) (lf 1080973874818842696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 9298167918430513791028) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873069) (lf 108862053679174) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522845) (lf 8781397859094644441110) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1062931982679932950) (lf 1335429)) (node (lf 855780147877691534) (lf 1144026468625399884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990867) (lf 7896107289032050409536) (lf 1990867) (lf 1990867)) (node (lf 1957999) (lf 129752774836304) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3539297) (lf 1153056755543883812) (lf 1006739467)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 1098963530357309448) (lf 1827037) (lf 1827037)) (node (lf 13724936103172250566708) (lf 1153012773199069192) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1261056275651919880) (lf 12885450816) (lf 1071965570347876420) (lf 1261056275651919880)) (node (lf 12819292335) (lf 8264961092519480180776) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 137998641954836) (lf 1925349) (lf 1925349)) (node (lf 17249018103) (lf 891789696731480076) (lf 17249018103) (lf 17249018103))) (node (node (lf 26940786647049) (lf 1116999921515298860) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 8855247898978539700270) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 1098969578946330662) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482770506747171700960) (lf 1153049057485979662) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 11216124835161333678124) (lf 1135039058432458864) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 9150666034429723279432) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 1130537661385048152) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891447050372) (lf 3211631) (lf 972868784883367974) (lf 918828891447050372)) (node (lf 136352328220840) (lf 112163071557696) (lf 136352328220840) (lf 136352328220840)) (node (lf 6510321741) (lf 137998104920076) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 8560181037701221892104) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351843) (lf 16107462768) (lf 140753058463812) (lf 1351843)) (node (lf 1597507) (lf 8855401018067335692328) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 891797948437413910) (lf 7315726437) (lf 7315726437)) (node (lf 1040507) (lf 8560262104693537964044) (lf 1040507) (lf 1040507))) (node (node (lf 128104447385737) (lf 918833285130903604) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 129752774836272) (lf 136904835670185) (lf 136904835670185)) (node (lf 3449251) (lf 1098959680723877908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 972867685371641892) (lf 1543577607)) (node (lf 11363716799950764785684) (lf 123156577386536) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129454063665) (lf 1130537662727225452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155209) (lf 3424633) (lf 127550328700976) (lf 1155209)) (node (lf 1466523) (lf 131955086458956) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1130537656284774412) (lf 15101321431) (lf 15101321431)) (node (lf 136905775538391) (lf 1153049057083326472) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 6641602578041397330052) (lf 819747502097350696) (lf 8781695123058330501190) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 7896017206044386557996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1099008067021611172) (lf 1130512369127571492) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9335178535360133824700) (lf 7305649321597894688782) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926672416805) (lf 1008911880586788928) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 7896026217641687826484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930667) (lf 138004279394372) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293455) (lf 738672806824542230) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 1071946878650286116) (lf 11208417415)) (node (lf 65424633258023) (lf 139649520484396) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449987498056) (lf 85221278351368) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577896691) (lf 639585919246123016) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 3473791) (lf 1062968266563715120) (lf 1237015)) (node (lf 1024061) (lf 138555109113976) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 137998239399950) (lf 17248821469) (lf 17248821469)) (node (lf 9372063017957162926262) (lf 738667309266403340) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005338443943) (lf 783720904101576748) (lf 1108015258624950352) (lf 127005338443943)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 91269867372582) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002353) (lf 78070694838286) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8707709974640019669132) (lf 1135017070347386952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 9372080995515052818484) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091621) (lf 1044943975603830854) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260709) (lf 972859988790083606) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 8560262110191096102934) (lf 1335431)) (node (lf 1071961176664227982) (lf 1117010366271782998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 8855401031261475225664) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995246) (lf 134150821412944) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 1062940778772693030) (lf 7453250302387237781643)) (node (lf 16711606453) (lf 138550545711156) (lf 16711606453) (lf 16711606453)) (node (lf 1810587) (lf 140747891343368) (lf 1810587) (lf 1810587)) (node (lf 16980549875) (lf 972852292208689160) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269907) (lf 13422362691) (lf 127550328799300) (lf 1269907)) (node (lf 1441187619047702576) (lf 7896107275837910876200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 1044920335634071572) (lf 1925351) (lf 1925351)) (node (lf 141303956283625) (lf 1062926485121695756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10920688686960707141640) (lf 819750800632234030) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99135754527527676485861384) (lf 7527091332868290822190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 140748629696550) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482770504547611443392) (lf 6125057704176870785044) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 90164517273636) (lf 2483200005)) (node (lf 12282405043) (lf 1144050655733727352) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 9372081006510169096264) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718383) (lf 1062977065811017832) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215997189164187654) (lf 3342703) (lf 140748629082150) (lf 1215997189164187654)) (node (lf 516139) (lf 136352327729216) (lf 516139) (lf 516139)) (node (lf 761933) (lf 1130512367516958732) (lf 761933) (lf 761933)) (node (lf 66528440377399) (lf 1153030365385375752) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1351717) (lf 16643981379) (lf 140753998102596) (lf 1351717)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 3154485291) (lf 1080962874132160564) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 8265105211006091182126) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 138005084799024) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178761) (lf 1044916484390289428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3408201) (lf 1098968476817063972) (lf 2617368583)) (node (lf 16443154611) (lf 139649252048936) (lf 16443154611) (lf 16443154611)) (node (lf 8191327264458147414166) (lf 10402881584) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 1099009161364930670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 3219847) (lf 972886377069330480) (lf 10134659219)) (node (lf 2056347) (lf 123159664394326) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 698140415144149006) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 1153056753664835592) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113556504708) (lf 900827139132686376) (lf 1153051260267364422) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 7896026213243641315372) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 1130522264732368932) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902398014) (lf 8707601871202370748430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 90673421184014633310388236) (lf 1135012670153392192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097464460) (lf 7527172400960118521908) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 138004682096708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424537) (lf 8560027923010472411158) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751537159) (lf 3277145) (lf 8560262117887677497380) (lf 2751537159)) (node (lf 11437512784544503578646) (lf 109962840309806) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 891797947497889800) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 6124994647185017716744) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832446984211) (lf 11275624488) (lf 140753058463792) (lf 47832446984211)) (node (lf 16980091061) (lf 7379472340983537303592) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1062934733740933134) (lf 876645) (lf 876645)) (node (lf 66528440393817) (lf 8560027917512914272268) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6715398561535624495238) (lf 819749694678155308) (lf 140753863868496) (lf 6715398561535624495238)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 891803996086911014) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969569) (lf 140747018371086) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 61026184060967) (lf 963882483530252364) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 8855337975369133785142) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 1071965573368102982) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211559) (lf 140747555078166) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 1071939182068793366) (lf 286725)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 8265105215404137693238) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127393965) (lf 1130538759688732742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11342520455) (lf 3318163) (lf 9076843009546522525732) (lf 11342520455)) (node (lf 12819292327) (lf 136351119769646) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 1130522262853320712) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867109) (lf 7305649318299359805448) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 140753461166128) (lf 963870385950048390)) (node (lf 8523358271) (lf 6715398561528040243240) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 140754333843470) (lf 843843) (lf 843843)) (node (lf 1693419988264484952) (lf 747674509326467084) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1384489) (lf 918828892922937388) (lf 8781713156148537688168) (lf 1384489)) (node (lf 44535120437257) (lf 9150593961442522431532) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 1130522264866586662) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224751841) (lf 1044913185855504398) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1153052356557783062) (lf 1335443)) (node (lf 62125695688745) (lf 1080987066810892384) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443449493) (lf 9150503904843137646664) (lf 16443449493) (lf 16443449493)) (node (lf 16175194343) (lf 17181925456) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 972868784883269670) (lf 9887797121270128132100)) (node (lf 16711688373) (lf 117659958689846) (lf 16711688373) (lf 16711688373)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 139104933028021) (lf 972852292208853000) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825651212) (lf 13691805772) (lf 17180524612) (lf 156136825651212)) (node (lf 175926223011888) (lf 7896125290236420390952) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925315) (lf 738675561106538518) (lf 1925315) (lf 1925315)) (node (lf 141303956185305) (lf 8707754992490189996044) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 92919941079177) (lf 1008901984982138926) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983430) (lf 8855301942174068244526) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789388457) (lf 138001997414448) (lf 132506789388457) (lf 132506789388457)) (node (lf 3219847) (lf 8560027921910960783380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 1062939679261065252) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 95668786282536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 9298167931624653324364) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946225) (lf 1130537662458789992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171591) (lf 3309941) (lf 9076861025044543668262) (lf 1171591)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1044920335097200652) (lf 1810637) (lf 1810637)) (node (lf 69826975260727) (lf 1098953083654373384) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274414894044026257412) (lf 17046986878) (lf 1098987168514834502) (lf 88255274414894044026257412)) (node (lf 11953940561512800755778) (lf 7379481350381815316524) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549)) (node (lf 114852565098911132447113276) (lf 675618012652552206) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745452171) (lf 918834384642531382) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 9150593962542034059310) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040960235) (lf 108862053597252) (lf 16040960235) (lf 16040960235)) (node (lf 3178765) (lf 1062930883168305172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 12148056213) (lf 109962706092076) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 698139315229851656) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 140754334679156) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3473789) (lf 127550328799280) (lf 1220629)) (node (lf 532541) (lf 131956428636256) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 85221681004558) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323415) (lf 1152999579327774732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88858040197222780681601030) (lf 1080956277062172707) (lf 1108004263508508752) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 9298023798844391161900) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663)) (node (lf 141304358887647) (lf 747675608838094862) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103915460010125) (lf 918844288233209928) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 9298077846437966217268) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 17181139012) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440925) (lf 747680006079299606) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1153030366324899862) (lf 77978150488493595035746308)) (node (lf 131403384971431) (lf 1135019267223158860) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 9371954895824997842998) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 138003205521488) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490266249) (lf 3473761) (lf 9076870031144286797860) (lf 13490266249)) (node (lf 16577388711) (lf 105565196386356) (lf 16577388711) (lf 16577388711)) (node (lf 1007709) (lf 1130533257969762312) (lf 1007709) (lf 1007709)) (node (lf 13724936103172250681396) (lf 747672309497905160) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5972877321) (lf 12215148598) (lf 972886377069330500) (lf 5972877321)) (node (lf 12953575607) (lf 9371729708147047514152) (lf 12953575607) (lf 12953575607)) (node (lf 942115) (lf 85222083657748) (lf 942115) (lf 942115)) (node (lf 16712130805) (lf 972854491231944716) (lf 16712130805) (lf 16712130805))) (node (node (lf 26940786663433) (lf 1008913530458210348) (lf 9076897092324469669996) (lf 26940786663433)) (node (lf 57730333810761) (lf 9372062976718496792620) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205487820840) (lf 1130533259983028262) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224555201) (lf 8560262105793049591822) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3359035) (lf 747687702660694052) (lf 872488965)) (node (lf 62126769446957) (lf 1135030262339436640) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154915823764) (lf 9150548940839411433544) (lf 134154915823764) (lf 134154915823764)) (node (lf 16175194287) (lf 1130533263338471512) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472325) (lf 3309933) (lf 891803991053746214) (lf 13758472325)) (node (lf 136352328237236) (lf 138550679928886) (lf 136352328237236) (lf 136352328237236)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131)) (node (lf 139104664461493) (lf 140746615717896) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 15033720928) (lf 140751984590916) (lf 1335331)) (node (lf 17248559293) (lf 9298077839840896450600) (lf 17248559293) (lf 17248559293)) (node (lf 1597603) (lf 137998776008726) (lf 1597603) (lf 1597603)) (node (lf 9445854497302812360920) (lf 1062926485121794060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447402121) (lf 864790095440904244) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 9150485876150976970798) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803273) (lf 138003205521456) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326211) (lf 891794094777827348) (lf 3326211) (lf 3326211)))) (node (node (node (lf 738671712145571973) (lf 3342661) (lf 140748494602276) (lf 738671712145571973)) (node (lf 64324987297813) (lf 109962437656616) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 9298239994716249522262) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 1071986464089030764) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9597722761) (lf 3309943) (lf 108856349327408) (lf 9597722761)) (node (lf 1564827) (lf 139651399532616) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135)) (node (lf 69826975031351) (lf 8707836055084459556872) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 878296496611885096) (lf 8707836089169320017990) (lf 99517413499013)) (node (lf 11953940561512599404548) (lf 8855220876281263800364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443613413) (lf 90170355908644) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131196) (lf 6125057700878335901710) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 26941055131685) (lf 900827140743299136) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 9372026949020989390894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 118757658394692) (lf 16040943787) (lf 16040943787)) (node (lf 3211535) (lf 9076861015148939018260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 972867685371740196) (lf 10134610055)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1130493675550572552) (lf 6510288969) (lf 6510288969)) (node (lf 140753663525096) (lf 630578719991365640) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147925139) (lf 3383707) (lf 135247849717808) (lf 12147925139)) (node (lf 8389107765) (lf 136355548954736) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 891797947900542990) (lf 17248821471) (lf 17248821471)) (node (lf 9372063017957968363702) (lf 1153003977374351372) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120685952352403462) (lf 1134999476013858856) (lf 1108013059601662032) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 9150485875051465343020) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 1130538757407031332) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099197104318) (lf 972855590743572494) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1062952877763674276) (lf 1117002669690388552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 9298239976024551850036) (lf 16040845455) (lf 16040845455)) (node (lf 139104127639757) (lf 138001997496390) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178789) (lf 1153012774138593302) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1071939182068891670) (lf 1597573)) (node (lf 1071961176664260774) (lf 1008923977362178134) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 8855337980866691924032) (lf 1728659) (lf 1728659)) (node (lf 69826572574767) (lf 138004547862608) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 3162467) (lf 91264834207782) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1130537656016338952) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 74771354484744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 153937533648916) (lf 13087801408) (lf 1098987168514752580) (lf 153937533648916)) (node (lf 17114325175) (lf 8855256902879259574312) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 891797948303196180) (lf 1990885) (lf 1990885)) (node (lf 136905775456473) (lf 76971183210508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727649128485) (lf 1135001675037114412) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 9150395804158429397038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 1130537658029604902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 9482770506747171700928) (lf 9076861011850404134926) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 11216124835161333678120) (lf 1135039060579942512) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 65426915254343) (lf 9298239987019668127816) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114718439) (lf 1108004265991782488) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 3244399) (lf 1044926379995037734) (lf 1171471)) (node (lf 516157) (lf 117660629778496) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 85221546950668) (lf 8389402717) (lf 8389402717)) (node (lf 2023543) (lf 8707754990291166740488) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 16107044931) (lf 1108015258624950340) (lf 1368227)) (node (lf 565315) (lf 9298122875837170237480) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 85222218137622) (lf 7852597349) (lf 7852597349)) (node (lf 2072827) (lf 8707836057283482812428) (lf 2072827) (lf 2072827))) (node (node (lf 15637749897) (lf 918841538447507508) (lf 15637749897) (lf 15637749897)) (node (lf 13758980235) (lf 8855355985369596788782) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 138004547862576) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3482023) (lf 140747420860436) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 1044925280483311652) (lf 2617319431)) (node (lf 11363716799950764670996) (lf 131952670539816) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804653068439) (lf 9372081014206750490710) (lf 135804653068439) (lf 135804653068439)) (node (lf 13577312605488510992464) (lf 1108015261108060268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9530605704) (lf 3449251) (lf 129749620391984) (lf 9530605704)) (node (lf 2056371) (lf 136353133035596) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 1107970729880502284) (lf 1843423) (lf 1843423)) (node (lf 136905775538359) (lf 9076861008551869251592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8412526040113757855906) (lf 900812289282998307) (lf 9076843028238220197958) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 8855247897879028072492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 90170356006948) (lf 1892455) (lf 1892455)) (node (lf 2089087) (lf 738668409583337486) (lf 2089087) (lf 2089087))) (node (node (lf 59926672416781) (lf 1008913531800387648) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 8264961099116549947444) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712141) (lf 129752774836292) (lf 62129722712141) (lf 62129722712141)) (node (lf 3326223) (lf 7305649325995941199894) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 1098968476817162276) (lf 13355901063)) (node (lf 65425170161703) (lf 98967723868206) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272279) (lf 137997836484616) (lf 15101272279) (lf 15101272279)) (node (lf 16443662547) (lf 1152999579059339272) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 3506559) (lf 140751984590896) (lf 3691175955)) (node (lf 12953559213) (lf 139654620758136) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 972862741193359374) (lf 17248821465) (lf 17248821465)) (node (lf 9372058511608756486326) (lf 7305649320498383061004) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875314855) (lf 878297596391964716) (lf 140753326932048) (lf 127005875314855)) (node (lf 48933703852103) (lf 8265060173910305767468) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 137999849750566) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002337) (lf 972855590743736334) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1062952877763625100) (lf 1144024267454660680) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528078) (lf 7896071254737473241142) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823949) (lf 1130531063107223622) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309861) (lf 1044917583901753366) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1153040261929697302) (lf 1597575)) (node (lf 26941189365801) (lf 1117010368419266646) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443449555) (lf 9150548936441364922432) (lf 16443449555) (lf 16443449555)) (node (lf 140203907735787) (lf 138005084799056) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1155085) (lf 3342691) (lf 1098969576328527910) (lf 1155085)) (node (lf 12953510057) (lf 139650057355316) (lf 12953510057) (lf 12953510057)) (node (lf 1827027) (lf 140754333794312) (lf 1827027) (lf 1827027)) (node (lf 139104664576181) (lf 1044909887320358920) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 13423370312) (lf 129749620490308) (lf 1269899)) (node (lf 1441187619047702576) (lf 8855337967672552390696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 1130531059751780372) (lf 1990887) (lf 1990887)) (node (lf 17249018101) (lf 140746884153356) (lf 17249018101) (lf 17249018101))) (node (node (lf 10920940892388331929636) (lf 900815593925050414) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107668906183) (lf 7896026214343152943150) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 140754334040102) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482761497348356702400) (lf 738671705970737172) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 891802890870849572) (lf 4630683653)) (node (lf 12148170899) (lf 1144050653250650179) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372026984762366017710) (lf 1130533264412213352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 148437156880390) (lf 3457393) (lf 8560262118987189125158) (lf 148437156880390)) (node (lf 417835) (lf 138551351017536) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 85221547048972) (lf 1024093) (lf 1024093)) (node (lf 69827109511255) (lf 972852292208951304) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 16644595832) (lf 972886377069412422) (lf 29140078370853)) (node (lf 1630403) (lf 9371954888128416448552) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1062934734277804054) (lf 7315693637) (lf 7315693637)) (node (lf 2072701) (lf 1153051256375050252) (lf 2072701) (lf 2072701))) (node (node (lf 7181033515) (lf 1135006070465912884) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 8855401021365870575662) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 135250333057072) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211529) (lf 140747421024276) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3424585) (lf 1107975676206022692) (lf 4764852231)) (node (lf 134702322573477) (lf 95669054717996) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 698134917183275016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 1130537662861443182) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161191059) (lf 3375485) (lf 1044943972181000240) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 131955757547606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 738675560569667598) (lf 2089183) (lf 2089183)) (node (lf 136905775440087) (lf 6051171644292049518604) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368103) (lf 918826693899681832) (lf 1153056757825585222) (lf 1368103)) (node (lf 15503794375) (lf 8264961094718503436332) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 1044925283906158628) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 8781388847497343172622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 90673421238059478307651596) (lf 1144019869408149568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 8855337974269622157364) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 134150821412932) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490073) (lf 8707601875600417259542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899020807) (lf 3359067) (lf 8707836070477622345764) (lf 4899020807)) (node (lf 11437512780695877238806) (lf 112161863598126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 1130512367248523272) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056519836713138) (lf 675614714117668872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 11544059948) (lf 1071986461069115440) (lf 118209782145171)) (node (lf 16980091053) (lf 7527046293573482151976) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 1130533258372415502) (lf 942181) (lf 942181)) (node (lf 66528440295513) (lf 8781388846397831544844) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8486322024707362447522) (lf 864785697394393132) (lf 140753998102608) (lf 8486322024707362447522)) (node (lf 48933166964745) (lf 8855401020266358947884) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 1130512369261789222) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969537) (lf 891790796914212878) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 61026184060943) (lf 1008918473160097827) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418185) (lf 9150485880549023481910) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 1130534361642156102) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227943) (lf 891795194289618966) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286727) (lf 3457321) (lf 140747555242006) (lf 286727)) (node (lf 91277957943850287122169894) (lf 1080976073842098252) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082760) (lf 8855401025763917086774) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007368016167116) (lf 140750777180230) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490004103) (lf 3375457) (lf 1153049058962374692) (lf 13490004103)) (node (lf 12819292311) (lf 138550143057966) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570696) (lf 1044920334828765192) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867061) (lf 738665111048454152) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959222406) (lf 13087653934) (lf 140753863868464) (lf 117659959222406)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 738675560972320788) (lf 843811) (lf 843811)) (node (lf 1693419988130267224) (lf 76970377740300) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 26940786663461) (lf 918841537910636588) (lf 9076861061328427384936) (lf 26940786663461)) (node (lf 57730333745221) (lf 9298167914032467279916) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 1044926383417786406) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304224751809) (lf 1062927584633421838) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597587) (lf 3359031) (lf 1153055655092715542) (lf 1597587)) (node (lf 62126769446959) (lf 1080987068958376032) (lf 62126769446959) (lf 62126769446959)) (node (lf 134155184308434) (lf 9298077857433082495048) (lf 134155184308434) (lf 134155184308434)) (node (lf 132507192058031) (lf 1044953871208480856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988683) (lf 3342697) (lf 1044926379994939430) (lf 11610988683)) (node (lf 16711590057) (lf 123157516910646) (lf 16711590057) (lf 16711590057)) (node (lf 2056403) (lf 698140415009931276) (lf 2056403) (lf 2056403)) (node (lf 16712114405) (lf 1044909887320522760) (lf 16712114405) (lf 16712114405))) (node (node (lf 1279072875734794252) (lf 14362632278) (lf 1044953867785797700) (lf 1279072875734794252)) (node (lf 1581247) (lf 8265060171711282511912) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1130493676490096662) (lf 1925283) (lf 1925283)) (node (lf 17249018089) (lf 1153030365653811212) (lf 17249018089) (lf 17249018089))) (node (node (lf 128104447402149) (lf 1080971124630487086) (lf 128104447402149) (lf 128104447402149)) (node (lf 118760746303624) (lf 7527172397661583638574) (lf 118760746303624) (lf 118760746303624)) (node (lf 136904835899593) (lf 10402529328) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227907) (lf 9076536755975767752724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 1071946878650023972) (lf 10000375941)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9372062994310682837068) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 1130538761970434152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433743) (lf 3162487) (lf 1153051258119880742) (lf 1433743)) (node (lf 1548443) (lf 131954818023496) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 1130531059214909452) (lf 2072797) (lf 2072797)) (node (lf 65428660084791) (lf 1107960283043332104) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99517413531813) (lf 17046683715) (lf 1107994367903793222) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 7527055302971760164908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733)) (node (lf 141304224719085) (lf 675618013994729486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15772016811) (lf 1116992774085738550) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 9298167915131978907694) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 138001997414468) (lf 15906726091) (lf 15906726091)) (node (lf 3195149) (lf 140747421122580) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 8707755005684329529380) (lf 10134560903)) (node (lf 16443154597) (lf 112161729380396) (lf 16443154597) (lf 16443154597)) (node (lf 6510288983) (lf 698140414741495816) (lf 6510288983) (lf 6510288983)) (node (lf 132507124990184) (lf 140753998405750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 172051) (lf 3506557) (lf 129749620490288) (lf 172051)) (node (lf 8389140541) (lf 136354475212896) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457315920) (lf 137998239137806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310323383) (lf 6051198665889813790732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952419553314) (lf 1080971124227833896) (lf 140751984590928) (lf 88859811120685952419553314)) (node (lf 14430036103) (lf 7527172396562072010796) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1130534359360454692) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099734106334) (lf 1153012773601722382) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130304812884133) (lf 1008916278633300040) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845511) (lf 9371909858729212428340) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091627) (lf 17180876868) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473693) (lf 7969741119849947774998) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3440941) (lf 972859988790345750) (lf 1106053)) (node (lf 131404458746023) (lf 1135019269370642508) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 127553751547984) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 3490145) (lf 9076897052742051069988) (lf 900812293645844612)) (node (lf 16577388695) (lf 109963242962996) (lf 16577388695) (lf 16577388695)) (node (lf 778315) (lf 1071941932593037320) (lf 778315) (lf 778315)) (node (lf 13724918087124272316468) (lf 747672310303211528) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5972860937) (lf 12214362166) (lf 1044943972181000260) (lf 5972860937)) (node (lf 12953575599) (lf 7527082322370501181480) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 137998641790996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 1062926485121531916) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727649128487) (lf 1080971124496269356) (lf 1153056760375722092) (lf 57727649128487)) (node (lf 48933703852041) (lf 7379508373079091216430) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 1071947981182058534) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141303956250849) (lf 8707836058382994440206) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 62126769446953) (lf 1144037463741677664) (lf 62126769446953) (lf 62126769446953)) (node (lf 134155184259220) (lf 9298122893429356281928) (lf 134155184259220) (lf 134155184259220)) (node (lf 17114718443) (lf 1071975468972752984) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758734477) (lf 3342701) (lf 7969885243834116915238) (lf 13758734477)) (node (lf 136351657132200) (lf 139650191573046) (lf 136351657132200) (lf 136351657132200)) (node (lf 9224371956932425629850) (lf 1130494775330652172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549813) (lf 891787498379329544) (lf 16980549813) (lf 16980549813))) (node (node (lf 303139) (lf 15033172035) (lf 1071984262045827140) (lf 303139)) (node (lf 17248559293) (lf 9371864816135868874792) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 85222218039318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056315) (lf 1107962482066587660) (lf 2056315) (lf 2056315))) (node (node (lf 11342749833) (lf 900818886352986164) (lf 11342749833) (lf 11342749833)) (node (lf 127557845983368) (lf 9298059828740921819182) (lf 127557845983368) (lf 127557845983368)) (node (lf 136905372803241) (lf 127553751547952) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 81369229557780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3162439) (lf 891802890871013412) (lf 1105927)) (node (lf 11363464594523139899412) (lf 112161460944936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441649815) (lf 9372026971011221946454) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695729) (lf 1130534364192292972) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171597) (lf 3342711) (lf 5369266224) (lf 1171597)) (node (lf 2056383) (lf 117661435084876) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 1130534357749841932) (lf 8523620447) (lf 8523620447)) (node (lf 113038991888536552793096246) (lf 8781623031379431981064) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 125906229502117) (lf 783718705078321192) (lf 1153040265150922822) (lf 125906229502117)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 137999715696676) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345000124) (lf 738668407435853838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 24741897609229) (lf 918839888039215168) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 9298276001523035996206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 138003205521476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244303) (lf 6125057705276382412822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 1044925280483409956) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 136350985551916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967257) (lf 747682759421771784) (lf 8120967257) (lf 8120967257)) (node (lf 1990771) (lf 1152998479547695112) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 3408255) (lf 17180524592) (lf 12147925125)) (node (lf 499757) (lf 138554572243056) (lf 499757) (lf 499757)) (node (lf 141302345474265) (lf 1130512367651176462) (lf 141302345474265) (lf 141302345474265)) (node (lf 9372063017957968232630) (lf 6125057699778824273932) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 100617059377319) (lf 1135014319756378152) (lf 140753058463824) (lf 100617059377319)) (node (lf 48933166964805) (lf 9298059827641410191404) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 140748495478820) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 140747018207246) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1062944631225090188) (lf 1117002671837872200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528134) (lf 9372026952319524274228) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639725) (lf 972886381565771846) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195173) (lf 82467935879190) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1098960780235767830) (lf 1138823)) (node (lf 1071952929991475342) (lf 1080981565829988419) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324271) (lf 130852286480464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476770955) (lf 3195235) (lf 972868784883105830) (lf 11476770955)) (node (lf 12953510069) (lf 131953475846196) (lf 12953510069) (lf 12953510069)) (node (lf 1810635) (lf 1107970729612066824) (lf 1810635) (lf 1810635)) (node (lf 16712114419) (lf 891787497708060680) (lf 16712114419) (lf 16712114419))) (node (node (lf 153937533648904) (lf 13422362659) (lf 140750776483908) (lf 153937533648904)) (node (lf 17114325167) (lf 8265006128515753967656) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 85222083919892) (lf 1876163) (lf 1876163)) (node (lf 16712130793) (lf 972854491232108556) (lf 16712130793) (lf 16712130793))) (node (node (lf 57727112224777) (lf 1135014320024813612) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 9297969756748374245422) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803303) (lf 1107976778201088038) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506747171569856) (lf 1153052356020912142) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 9076545771971115532324) (lf 2483134469)) (node (lf 11216124835161333661736) (lf 1144046259834699888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 48934106488855) (lf 9372026963314640552008) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452463) (lf 1130538760896692312) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997189164187654) (lf 3285391) (lf 1062940778772955174) (lf 1215997189164187654)) (node (lf 499755) (lf 123158187999296) (lf 499755) (lf 499755)) (node (lf 794717) (lf 137998105083916) (lf 794717) (lf 794717)) (node (lf 69827109511283) (lf 8781541966586139164680) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1400995) (lf 16107724912) (lf 140753326932036) (lf 1400995)) (node (lf 581699) (lf 9371909852132142661672) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 137998776270870) (lf 7047258181) (lf 7047258181)) (node (lf 2089211) (lf 1153040261258608652) (lf 2089211) (lf 2089211))) (node (node (lf 1044928033423917192) (lf 963869287243235380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 9150503890549486485550) (lf 1925323) (lf 1925323)) (node (lf 9150666052579048063144) (lf 130852286480432) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3514795) (lf 891794094777991188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 1062939679261229092) (lf 4764803079)) (node (lf 12148170917) (lf 136350717116456) (lf 12148170917) (lf 12148170917)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510992432) (lf 1130538762238869612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 3539321) (lf 17180426288) (lf 1204243)) (node (lf 1400987) (lf 138552156323916) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1130538755796418572) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672231) (lf 1153051256106614792) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412490009117514285188) (lf 900812295390167080) (lf 1153049061244076102) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 9297969755648862617644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 137999715794980) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529118) (lf 7969732108252646506510) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 59926403915789) (lf 1080969474624847936) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137707210) (lf 9371765743541136310324) (lf 129757137707210) (lf 129757137707210)) (node (lf 68726792478797) (lf 138004547862596) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375385) (lf 738672807629848598) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 1107975676206120996) (lf 13356032135)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 85221278515208) (lf 14564384969) (lf 14564384969)) (node (lf 16443662515) (lf 666607514862911496) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 3539327) (lf 1062977062656868400) (lf 5838659603)) (node (lf 16980123837) (lf 139654889193596) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 1044920335231418382) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2039929) (lf 738667310071709708) (lf 2039929) (lf 2039929))) (node (node (lf 100617059360903) (lf 810742501865848876) (lf 1108016358136594512) (lf 100617059360903)) (node (lf 57729796874311) (lf 8855355984270085161004) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 91269867536422) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002305) (lf 1044913185855406094) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 8855301946572114755638) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823917) (lf 1062958374113345606) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326245) (lf 1062931982679670806) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1153049058022850582) (lf 1204363)) (node (lf 35737416622125) (lf 1135024764781297750) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352149) (lf 9298122889031309770816) (lf 14564352149) (lf 14564352149)) (node (lf 16175194347) (lf 135250333057104) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020005387) (lf 3178857) (lf 140748628820006) (lf 3020005387)) (node (lf 16711688375) (lf 105565330604086) (lf 16711688375) (lf 16711688375)) (node (lf 1827019) (lf 698136016963354636) (lf 1827019) (lf 1827019)) (node (lf 16443662517) (lf 140746615554056) (lf 16443662517) (lf 16443662517))) (node (node (lf 4093812749) (lf 13690830883) (lf 130849266335812) (lf 4093812749)) (node (lf 175926223028284) (lf 9150485872852442087464) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1062934734143586324) (lf 1892547) (lf 1892547)) (node (lf 136905641238745) (lf 891789697402585100) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10920940888539839889416) (lf 900827139535339566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119310502125705) (lf 9150404811357684154414) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 10402431024) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162371) (lf 738671707312914452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 90165322580004) (lf 4630814725)) (node (lf 16308936883) (lf 1144050657881211000) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 9150548943038434689100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974385) (lf 1071984265065775208) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3482023) (lf 1153040263003439142) (lf 11745222795)) (node (lf 11585104751533025017898) (lf 139650862661696) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843421) (lf 137998105182220) (lf 1843421) (lf 1843421)) (node (lf 69827109511223) (lf 1044909887320621064) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88253503491431971867082756) (lf 16912769148) (lf 1044943972181082182) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 9150666016837537234984) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1071941933532561430) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347516) (lf 6051198666989325418510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745468587) (lf 900819991971561526) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 9150548926545760272430) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052578913616040) (lf 138005219033136) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227913) (lf 891794095449096212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 140748494766116) (lf 2617434119)) (node (lf 12685058213) (lf 98967589650476) (lf 12685058213) (lf 12685058213)) (node (lf 9076770979996205891734) (lf 1130480481410842632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363561) (lf 1108016360619688046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013723795) (lf 3391869) (lf 1062958370958917680) (lf 12013723795)) (node (lf 1548349) (lf 136353804124246) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130493675953225742) (lf 1843297) (lf 1843297)) (node (lf 136905775308983) (lf 639588117464072204) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 918841537642201128) (lf 1044953867785797712) (lf 30239724216359)) (node (lf 13490512007) (lf 7527136367765052981292) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 1130531060825522212) (lf 7986864231) (lf 7986864231)) (node (lf 115457101795695841518534718) (lf 9002749776382260445198) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 90673421238059478307602444) (lf 918844280247222307) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129757137707148) (lf 9371846808334429126708) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129722466349) (lf 138005084799044) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522841) (lf 8781388851895389683734) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899020805) (lf 3391835) (lf 8781623046772594769956) (lf 4899020805)) (node (lf 11437512784544503480342) (lf 117659421818926) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762043081) (lf 85221278613512) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 675614716265152520) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 11543273516) (lf 1108015258624950320) (lf 100065692762246)) (node (lf 1564735) (lf 7895981175048344272936) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1071941932995690510) (lf 827427) (lf 827427)) (node (lf 66528306077785) (lf 9002749775282748817420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8486285992611741450374) (lf 900814494413422636) (lf 8707908156658962727000) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 9150548925446248644652) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 91269867634726) (lf 1908841) (lf 1908841)) (node (lf 141304358904033) (lf 8560181040999756775438) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 25841409253391) (lf 1008918477656555596) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 9298059833138968330294) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 1098987171132375110) (lf 139104127590605) (lf 139104127590605)) (node (lf 3260711) (lf 82468741349398) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p40576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41cc2e186450c314cd602b9341266a020a9a1c083268300cc828533f805e49d299ec65f20f14ce60fc8168a66741b4997906d266640c499c828f2677043c99b5339a0c215a4098906d00ae41dc9968857110a20040b5827104ee043c7eb9337a3f63e8a99ac7c3106621649495333a0da15c4998d227265f04347eb532d866e159421a8356a657042c7d15329a0f21134993c4f5090d4bbe9778802a62b4c542435325821e3e8a991c0f906ad4c861a5931fa3ca2142979c8db25e54c764198858a637221440053198e5241e298bc49f07ad4ac69588842a62b13d483c5313826205ac978816904e241dc0fb93118ae61d8494f930f8a4618f2986c0330691111e2258447095d4c2e9838590a6134a44983d25b113d4c1614780fea60707ec0b45301866a15041a552ff8f864bf6419885925214bee3b0907888c30cdc1a9445f88be127423052f98822117297bc0c71ea94bd619a88db00664bce422834aa5e309dc96452ef9066229c2c652ed86d61644975c53720a14ba6018802d1ded4b9e2b2843b06ad4b9644287c0a5c7019c04752e18af201ac1b452df8a921c7c2dd52dd8a921c842dd52db80b2024c00652d980d615d42248368a59304c496452d7808a01ac04752d5816e4b4e3fe92d191921f3a967c44f06d14b36008800f01fd4b2e0078100a593157402f816aa58f19cc38686f0a58b1b6436d8102a58713641ad8458a3c701dc8f151f389ba18a43b34107862e47ca081c1070032040a960c1330092054a95fc3b107e1184606d80f08c1b1844289860ca57b2394408c8bf10214aee2ad8590851319cc359428385120a0c16e52b98a5600a295bc0db02014ad628885130c794ace41988a6a56323644279290828304bc01b81d702814abe2e2860e8de71cdc39a87968ddf1bbc28e86f2a55b439c874864121c94aae09a92a98af6060a953c30f23ed4a9687590e50dfe438a951c27b254323c4415c8d510554a7e2b987610dd94a7637686eb0526116a94dc4130cf94a6642888c191b6230294bc137038200a294ac7610c7949d602b9274a52715a4948c33706a94a3e19b806306ad4a362a181450d224a2e3f988c3916e230a944c1350aee14ba943c83f0f754a160d4857700d205fa3f7c0830fde4a0e46d87bca503228c40cc8c9103149fe2c7927d82d249ee41f889e90e32214438527991b2205a93bd25b10d549d619b83550106213c46c87baa4e736ec37c8dbea4e30e441bb8c7ca4df06fc109526d8a5e1ce433c84aea4d70cdc09887f9109e05ac3608356a4d315ac2db5267857e20d4476882ca4cb04bc8ee814491bf0c0c18e47b191be1ec444484e2a4c70b9418f48d391c61c0c3d9c7b311a5498619a8348a4bf0cdc1a8525d8fda496e46c884ea4b3126c25683d8a4af04bc0a0473f8e621cfa928c73924a1495619a853707060d22929d1ed0fe1494633a84aea49f14dc1c38590a49b1abc3a7523da47a138a925c4c507b1492639b84db0dd21daa923c5ad0cd948661819218a48b1aac34d852ea4871ccc35e8756a4830bc42f18742a47f139491ec3212477223c448883ca4730c443b6475189921d4291bc3b70e761374317876d0596173a91ac7350e9e1d44339854d0a5d48ce09980450aa2099c0d781588f4b00343d287a2a4631cdc368876b093a19f2917c4e50eba48b647588868fb723543ed522b862e1dba914c54b034e16e2913c135051606ac0c052258c92155c2c952238a720502910c44d06d1487e36784fd0b2148762a485b6a437090c16e521985ce0c8290bc8d9113d485606d81048edf1cdc3b74d01898a12ba458c8d911611eae3d588c499ff340467f84aea4272214425521191b61fba3fbc24705591ebe3d787f68137047404d520fa3a60d2a43dc8b710f548363a3879ca4171304904c3b107b1481e3098218a40b0cc47fd52038e6e060c2bb857b0edd48062bd8180a3ff04d40c151fd81be03fa8fdc0db01fd47e629186b2a3ef06fc10c51f5898a10a28efd1df09c947ce39b84dd0c761db28f8c1350afa060a8f7c84723db23243e448ab919222aa8f5c4c107b147a626182fb23cf1cd43a851e591b621128f1c57d030121d64768874a3c31f8c444480d91c220328efd197111121de4488876a3bb212c44287f4a3b713241ee51d985ea470a8ebc5b3075d21e642288db10f1475641088d50fc91da639b8768a3a7211446d88a0a3a31a1c1768740a39f161409e9042a39b171430451cb9042235447145bf837e08522dec5bd0a2216fa8e4c32511cd471e04e85d1238522f62b986ec8f6b1ed445e51ab85de46aa8dec2eb2379471609b813905b9470e0df81f0a3831cd417e86050ea546fe2c28658a33b1cc48ce51bd8e6212f43438740a377468c18f51b9906e1f8e47087e2a36f051c8dac2f903d5207e470881ea3670cfc1a084aea363095c8d351af81ca19fc21551ad8bba07728d5c4bd0bba1d0a8d4c23b234f06fc17c82dca34b12f409151a3a32e20da8d0c30306022e628cfc23904f5467625e8740912b1fb441fc8d90ff11ee63dc883e8f431e8444a850e902b22fc40a481391da204a8cdc0db00514666208842aa32f238446f48eb91da23aa8cac2f903d91fa619087b791d623b441a43258f6e1fa2191c325056a0c8a274c4b705ca048a273c4e90912139a8c9c5cf05ae12ba8c8c3b707dd) (ReplayFast.packedGroup 6 0x13748d95343818e05fa416c8ed105a0afa1efc4c507bd09661b5808e830741bc0c1825900ea01ac7eb8e8726861cac99a534380e23d540358e8700ea3f5c03b9031009e4cd481f839d026215bc0c681f926861f044428801267205942b3856304e241dc839844d0dde1bc431485150b6909660c1804f20de418412c806700d23f5c81893ad0ad21bdc39587170e4241b483b9075086e4cb4338827726e14eb6034903100ca3d5481f81f9009e019c7eb8569026206d419b93ad20da10dc1ab885110ae236c4428845100205b413882af20a2042c7d1826920ea4c0401c93b181a63bda9d6c069206201947aa903f03f2013c0338fd70ad204c40da80d31dee4ec47d1937b275a05b49ddc27105620cc483c53b181b200d49d84259a0de060c8308259206215a474393bb277e40fa9e0c6710df61b3a9dfc06d1eaa013c0c693390ff223643dd9342a77b41cc2e19070a67304c40c69338a7773a1c7eb934104b24184818804f26ca020c2b483370f861f04419888510b220041ab80f926954ee626a84f6a76f19cc37542599d0e01cc7eb933500e63f5c0d5857120c2013c00d93410e5604247d18259066e0a3483b93b525cd096619b8d571aaa0abc158817d04b2098418782dd041a41cc99993b590a2236c4229344a767151c2e2865b0c154d169bd93448f9313e4948443182163f5a0c1c1831d0e41bc21893510f914df609a91e2a63b04c406980d11dee3d5404981f900b64b540b647c98ade0e840da85bd0b76414431f85310a8e0cd4838808f0056010477b83cb0696212c4238885119222b43e4931d03aa40fa98ec5e5014a170c049936c886341bc9a8931c885b10b424a8430a6430bd40f5531da0c2060c743906f26423f5c9a4903126fa0e8c836905101a63bdc01c931ca6fb4c847eb9349206206d4047856900c604c496680d104e240fc7aa81f926f94c860da833700c24c841d1906d086e034c77b80d1207e3d5404993b3206215a40fc93a906ad4ece0308337026a15c40c0817f051a07dc83b93a925cd4c8603081b5066e023c009802b008601048288fa31dee0364068903f1eaa4ec48188571030216ec146853120ee4c84973531d8ad2018c098833701a240fc7aa809303f24ecc07f810301ae10cc0068357263a1eb29d9c569026209c4147816d20ee200c98e932ca763018c0988337012607e496d87a311b64ebe3e680b6a75b0cdc3fd88db108a4d1401c9050a7574a449d4c0bb274f4b4442953a58ada16da9d1c4a5093e11629d0c2d104254e7e2db852f038e188410c539d81a23d529adc84511b6018c9ad539b82d208d493cd2790ff14e661628212a67b4cf48395397851e04129b0c56f20a214f49b09070a72b129422c537190ae4dc4367537b884a4dec828539384c20aca9c8c451271f0a3c081538d851e0ac29c5c26104b20b729c4c3b107e94e1e2e185e4a59f15bc19e839d259d4e1619b827725ce4d2c98dd31b10ad4e0e27a83a6a7031364257537f89d6121a9b7c3350695488619e856d073a4882999c56125210d4e46d88452601060e837818326a20d4c999936ea6fb05b497ed2fd10054cce1a981850a6215c42db90510a7a4ccc8384353a6a20d4a9bdc54120e94d7e368852ea6ab015c996435389fe13e41a9935526be0d4c2b79360a6f313743b75355a06201549aa537789f249d29bac4f50f390d4e83084f906a54d7e838853d20a14cc6041810d021e00ac7eb8fa304d218420c1d06f03064d44998935f0ae24dba9b9c8db112e143a9b8c88511994d7e2a3818526bd4d4e09a8180a6634d4499847ab8f56212a463c8d9118d4cc69b7933126a64cc42b7833d20e206141ce83690b7616f496f844f089a146483a8fd720ee41443388053066a4dc40bf936ea6e318fc0fb862d20e64bde2e1855f0c3622cc45d88db1066225c3ea850f0013002405d92f6a66341840c2933126df40c49b2c18d207d4d6e4289292a663015c19b81350ae2489c0c08fd7051a41dc973885111b621149985335821a41b2998c33726824d120c1d06f03064cd49b2906d26b61c5c83b933126dd4d6e2b7935b20ee4d849b7d031026201542b39355a6861f04442880102d24d5481f536da0e60fac7aa535ba6b615bc09a81ab26cf0a340c053658ade0e74395854726c94cd69b39031266a41829b5c43326d309c40825367a0de15c49b3872b244e4cbc8365367a0de15c40c193618a8e4d829b2d3330b694d8e2b49274a6c306ac9afd3330b6d4d762289214a667198483c4183a0de060c999935ba06201549a187bd11b621149ad5355a6aa07ec839535ba0a24d6619a935780660d2a9aac3eb1eaa07e481f5333a0e24ccc9a9d06d266315bc99853518e4e41e2941d28310894d3e0199300a66715bc19e839d06d2113c2268fd720ee014c9a187c30f8220cc44288bb10024ccc818934d8262159c13b816aa66715bc19e839d06d2113483b93330e5606ac58f5333826a1bdc0d5817f0b7a07dc31f862d20e6170c2af861a830741c483790612666060c837534b826215a40b553498ae2489a97dd2fb20e5060e9a0818320ee4d1e2b29274a68b0d2c8284183a66a40c402b934101061f0c41988bb10b21c54146818286a74d0493a41838ae204d419b818303ee40fc83c93450ac241cc3b086ef08660d4a9a2c33706ae10cc37787550ec2)) (q (ReplayFast.packedGroup 6 0x1f04041481ba66a41423e0c0090aba06643e187c11066221445388012652206a9a8c05500a640c47eb93458516478a99ec55d26714ca600483eb20a241cc984c5370aae19242c7444ba0da3a1c004819920c20dfc22587190e4641dc83a93092651206e99c8f5488973a1c830805700120dfc2ad83370132066440d9031089610cc1ab8857110a20049dd934aa65314d437c92baa613015c004837f25d3156c98452b3913e2364427835490374184743805700120dfc2ad83370132066409a844b08660d5c42b888510364acc7eb807305160604158817b0aee0c640fb90730c9208d2967c57b26cd48362238fd6889700242bf83a92629026698c80090afe06dc9068fd7051602642278102813300242bf920d1fae06dc7439061013211dc223c28b0205026602b800906fe156c19b828b00e604d4081843306ae213c46c87bb26523e8c06d844b00ae355c6aa8423088e46cc967802b25d20264014532980ae00241bf8199005e020a906c0090afe06dc743819900a604247d192b300ee15f4994836b20a214dc425847b089a41dc2ac933525da163c37c863f0c9e41e483a90710662483299ac03300120664995c8a525ef22143e08082909701dc2be932920a200cc004836b03324bdc83b80090ab2414419a836b084a4d1483a884b0df2221445292eca5ef04d40048199051a1bbc954863b20e6155c32492f6a6530cf400481991aae3554211836909b211342229077095e15641f090730c924bdc98ec38b20a14bde004937b20a2163c907c3350066483a959ce8702123e8c02980090afe0ea498a9341001241842ad833706fe4aca967c0090ab60cdc1bf9315256710cc9da8356a4570024828853706d61564976858f0df218fc327864920f241d48389073244f15342e287470c0d41be3e192b30b1d225e95987c2830718ec915400b8c9e163a004d06f26a240fc0c1836b00123a1c98e806b20de06d49e38fa320a20cd42b793c3277e023a004c00926ca41bc98e818300163f5c03a92cf244d002e44b800904ee41dc99a889704e2002402a813120de4c742b7818306d6488422680710de21bbc7aa85150b6a18fc314903f001641cc0fc856302d1225e98e818320de41441c4906d112e3f5c459c075259d225e0c1906f207e22cc828838920da0cd42a390710a9241d4298800900aa04c498e8d571aaa4bdc0388f5503f205943fd88db112e04247d18423265241dc2b386710a1e170c83983e707c2107e20f84aea6534c748288183071241b41b59328a5ef060c83788b320a20e2483683350a8e41c42a490750a62002402a8131263a15bc19e836b1aae35541b4922109b2111483b85670ce205ac3fd88db0212225c7d1850f0846170c25783e120e522ce0c188b3244f41b41c4905087d30fa425748b3801204c402a88b320ee159c0b587fb11b6225c0c1836b20de4c742b785b5244e01d47eb81091f46109483a90510ce2150419a93d6a44f00240988055116641dc2b3816b100620cc45d818306d641bc98e856f0b6a18fc19e8d571aaa0da496784d9088a3f5c0848fa3084612bc1f183e11eaa41cc0fc933c9167060c1b5906f263a15bc2da863f0f9e3f5c99a800900aa04c498e906f2442002c03893bd02c91f3e19e807508ae0da2005c7fd11921f3c3fc88d9102e1fec46d884500120154837931d24424d0400b800f00ea01c47eb8f5503f202ec118800b0126072c0848ef71f464dec0599051077a0d32004d03120de4c742b7818306d606ac03b92271fae4bdc74380090e5641b4047804326550026837931d0ade060c1b581ab25ba41d403b813503020a3483b867102fe07dc2de85bb26c2414431f862d0a8e0cd483990710abe170c30d88b31176236c41988970faa143c0038008a5ef41bc9a8931d00ee41bc2b792271fae014c0c1836b03564b7483a813503020a3483b867102fe07dc2de85bb26c2414431f862d0a8e0cd483992f720e14db60fd936c8a13186c28486cea77b07e47aa522f899e48ba99ed3bd0c354c768379061066e4c74027933d0dee4f3c743806700d23f5c81885690e561c5c390906d20ee41d421b82770ce21b3c9e988caa67b4c740279061066e41bc9e78e8700ce01a40328fd720623d540988569267a15ac2b6907320ee081421d827727914cf681f93cf1d0e41bc0c19061036a0dac2dd854720e216f498e80651eaa01a4818804f267a07e42b493dd117620cc3ea80bca7bb170c322861aa7af143c9ded0790cbe19849de53cfa0c24f3c0c148a991b622a298ed061030641bc98e872b27ad4f269e4816ca7b70ec425743f7835a023a1f9c3f3093e0fda9ecc5410d1d4c7698e9060a7af41b41b79050a7a722dc42a8358a7a302ec3e5c8d90f9522d646488b4a63b0cdc0c1836b20de40fc9e881b5278e023c7d1802b0082414477b93c30aaa15c42b5856d206241cc83b81fb27a64c747eb53d583aa14f41e59386a63b4b34138931ca7a704c419b806101b209dc0b687fb11b61e8c96d939ca787060c1b5906f0b7a18fc2dd85310a8e41c40ea83cb2786212c44288ad0bca170c99e53d183063a1c9e7c37320a14f3693c8230a79704247eb53c9900620cc42c8358a73704c49cd53c78086023a9e2c61b100620cc45d53c3a0a214c401e834ca76307e40b487fd11921f3c05d809327614efe0208ef6a75b) (q (ReplayFast.packedGroup 6 0x63c04c805f0aba04c49d84431a0a20264005806b0352034c77b80d11eaa024c01c80090a6e0cd409a857d02fe07dc05b92f30f990cb604980ba865300f41a5425b9fae026400580091aae35549c7818120ee156412d86f70df241e483a832d20e60ca4818903f0693063c93f432d873e01ac19e857525b20da422283e1084212ba194c181073e01ac19e8135035215f41b4817f0892060c27a833105661abc3cb425b8132002c0c09077271e002412d927d0ab24d44978425b81320024005818120ee15641cf806b206204d40d4857d02fe023c0fb8041018e3bdc7aa809301761f5441988a7276906061cf833d089a4b82005c00920c2233440184310dee418404c8009001641b437e86ff20ee41d483c9313051e19cc30c9030801740fc401843126ba3e8c9c7800920c2156c19b884520ee1be483c907520a200f40c09031031e49fc935907311b2210c44f83490016163c1de90710c7e489a105c5c50c0d060640184310132002437c907520f2019c37b8d571aaa04d40d4828b05620abc0bd818106520cb412d8577041521169c7880308621bdc00490610ab602649898451051e40c4377818f24fe4bea401c00920c2233481f8fd7108a3e8c085906d271e036421886f7001241842ad83370132355c6aa88032062483498981a926ea214442b907711b6221437c87a3117241e483a833105664144131803d0eaa41cc06880d31eaa3bdc96d81fd0a16186a422d03f20c200244668fd70012485c81892eb10074184004818f08621bdc2ad8337108a20cc401934b01f20d5c42b8885114a4bf483c521788621bdc04c81a926264c3483b484f8ab64dac90b92ba8863002483088cd207e4e3c218800920c2156c19b818f243d1fe6098855b066e4aec44f88d90ff2213c991816aa3530c4c8d444318012418421888cd86e24142218c09920620024830855b08623e8c989920d20ee215c44288a5119a4dec8368435272640fc04c931320ee06a40348135001241e438e90750a6a19c42c586cf0c9209c49b69072a72702640d48d571aaa41e49c9875501324eee06883f2a6f7483442b8885114a02640d4800920c2156c6ab8d5526f6162c83c872927261d548398649207d1d560d48069026a4a142bb820d041e1d529c9c32d272510c604c903100d204d400490610ab606a49068857110a22949da906d086206042bb907320f20cc4158871d20ea40fc29a86490b154ed68188009271e162c81f9375a0f21ca431f8099035201a409a80091aae3554327864920e241cc9428577041a083c0c0828105ba0cb43a49374a41b02649899077001241842ad833706ae4b9c219920ca71f4bac004531380d206a496752fd8012156c0c7927f0b1e41cc31f92fd26254e3641988028017063c005535d81320024033842520ea1be483b828f26b94dae09883370ff2213c0b5936b06ad4db62bb8180a4fb063c81f475583020a0416e461980124a7c839903f0262156c19b818f0c9207ec93f816909f6200c419885911760d5c3aa8618a44b063c098922503f649f23aac4330ea94d9e1d883daa6cb034404c4e878ae63a1a93fc13103f6192493f5361a4f6163a9abc5c523214bf6004855b25f910c6145843084170b7410583f2a64b00f4992924ea6a349ec2c85201826a0a4c9005345a60e163a9a0c1f701754cee36784fd0b154cd6146871905614cc609a828d0af605f2967c135259d4c9e394932686970cd429b834a863746e418d444b866e112a997c57b051a4b1a994c131040a05a2992c8a1263b0cd429b92f2a63300cc04152b3866a14dc9ab52a9826205aa1aac33704e20d549a5521fa5664aea1aac80310660d5204cc099207d3a1e3b086ea8eab1d54377435590b20d52425c073026a0a4c954484590b200243e0c55b252102667438009033202641c987c10866212c8309319108a4c74818810d1fae01d422b90770dfa043c7d1921f04e247ea90fc55d026205ac4018833114e233c90f531da5da4cba98cce8701321f04219884b20c200242bf81b700ee04347eb828b26754c0e27d858e909700241c98199066e156c02b835710ae213c44288d9114a1eec40d933120e9206e29a86ff25751f060048e87013206643e0881b108a04347eb807525da40c42ae884b100620cc453810f1f46485414790770dfa493c82852ed826a4d12425c0090aba04c40cc8169267a4db240dc7c100123a1c04c857f036e01dc0868fd70516485499240c9819200a23e0c0091d0e0264232857f20c20eb43e081b7001206641c98b1b086a41dc21b938f1fad1f06992810d1fae01cc1459214889710dc1ab4099a0da4c6404c40df82624c0a04cce8700124c74225906d1d0e1f047d18099089e4f2a04cce8720da026422587c11f4621140178009033204247eb931501be41dc40d8082908b01549a881352061206e3de881b0f85037e03a8579271a0a3c19582af020a4b1c06f826e9037236c4198845114e212a3e0c44b20da0264743800903321f04226844f20ee3f5c2ac8053261a2c7c40d92eca61b002437c907520f248ae134833105651f06836844b01323a1c00481990f823f5c03a80db020a09c4145828f206241dc098855d00aa05ac3fd880311b620cc42288a710962c7c21286f920e9212e0048199245641441de83350a6e4c323e0c053109640c400481992682) (ReplayFast.packedGroup 6 0xcdc7a7902b1de204c46ab927d012600d442c82710f5a035c08248a7830a00241b487cf20e64bbc2aa91f1250a4adc45392d309ea19ac56348a7830a3e6c9248f571eb23cfc7b086fd114e3d427cdd033206a3e6c81b86fd114e40b2924c18523e2016c0fc81690ffa040c9688287054202ec10d809317522eb42358ef8a3e33d3c81590471de2016c8f84fa780ce023c0c280d300123e9c0d492eb25c214141bb800b206a492477d4fa780ce4adc004806701a6023c0c2907306d2155493f92ef0f9e4a4c94292d309ea13ac335876702060a1c150829904364b647d381f925b53e9e5de8bcd17262f2c07586bd1f4d4a4e96a8008a4ff49fc94d929300b607e40b487fd25a202ec0498efb071a3be294ed30d1eb23d4c7a68653253a355a986d2fd081621ac41f925b261a41946ab9034a61b4c2c817800b0f814c2e02d81f90aba05a297ed1930ca640d483b927ca5f721bc2054871881621c445252f38a6e163a977c57506d14bae7ac83771ea54b9e37c858ca5c340f41bb9042a5b73d641c18f50a5b340d41c1902ca5ab410c1c1903aa5a7121c1508102a58f156c3299291253b49dc205529b9eae0e347ac5293a0660e3481a528d80b607e40b492d301794a16329864b210549fe820838d208549f66ab926ba63640fa926c4f50e4a121a924c1f9012615a48f145059ea63bd4049902f207a07e402d85050176036c96881050ffa09c40b2524387864952920c37706da415291cc00b1eae41049009032a45300d41e18346a44f017490051c1a382355a912c55b0b26227c451925b10de4a44203805d1dba488e1e18f50a43f194c3289080a42f16a438a871f0cfa14ba906c49d094a0fc2282d03d1ea640bc7d08ef5026207e402d8035012602ec3e692d10ffa05940b482710a0a041406b87a4a3a34744820520380163e7479f8f9b2403355c2b481f9238147ce13886f4a3e3024c10291e381764b4c0b451d1886a412a8e0c859271a05a28d6c57702fd46ae8d5906306da414a8d5c38106ea413a836c49320d9467696a816ca32740f43299064a0f3135495f507784e2040a83ac8b50c3541ce2be8368a0e315bc1b4506d892e0fc2830c57b253923b6097928c869315741a448e18aba489246dc1352405236639d919291ab0bc48d6481b86f6206a465c0512679232632293d4917f015499c48b780c64e1244ec33725cd226e097922291331cc492048918e6a4932447c4d124851d163988744828b04bc0a2413f825e04fa0a1c12f02850d1619a8344868f0cd41a3434d866a0d320b6c13102d90596098816486af0cdc1ab4169826205a20b3c13102cd1d6639987588ebf1ccc3af475b8e661d6a3abc7330ead221639891aa90831cc48e847418e621d021acc33706b11d0e39887428ebb1ccc3ae4329870e0ca23f5c8410fd51f7e42087de9063224441848679122223a419c89110cd1f7644887dc8f5b20cc3d647d590661f523e1c8330f851ea644287a890af221442b47d3910a1f4a432c8bf10c9217e45f885e900f22fc403485d91aa2172410c8d51041201646a8804905f238441747a791c21e9a431c8e110c521f6476887c904f23b44134883916e232a437c8c910dd1f1e46d87c68f3f23643cf450f913a143a440c89b0a1d21fe44c850e8923220c248487d90fa1242418c881092120be43f8490857f20c415f47a7905e0afa006c7a700191e7e3cf800c8f531ea400647ad8f5a0032828c05d266540fe031934aa0630cf49704fd786fa4d527d1c13525093d5639c929a828314fc0a04ef78e6e47ca6abc06325251d4639a87509aab1cdc91c49658ae248a2071c11b01c519f639c867c839304dc0e447678e6e1d9a3b5c7370ed51db639b876c82ff04d40bf417d826a05f20adc13302b50566099815882ab04cc0aa41578266055a0bdc13502f5173e39d85ce8e9f1cd43a7474d8e6a1d323a5c7350e950da619e8368848b04e412241538266054a3a9c7350ea5233e179919c919b01cc900418389ba060a3e7c5790f9d22ee0399348908b0c54924450d80ee47c204cc4c92381002e02e80631e99002604c800920c2002c02e939c86a3156c19b930b06a1096e20884588013026412d80090dee1434836839f1175002604c825b0c3200223d1c7cb10850026818800924fa002404c87a320a20e7c836836b2062157412d93251f46036c04c825b00ce0d6c08047a3a062002493e80090aba04c419e809904b6019c422906d271e113c1b481030aea09c483987a3207d21169b280090aba026412d80671eaa016c422905104e20e1c99293369177113c98a4845a71e0024422816a914f0e1c9924845870e41423d1c1fb0c924bbc0b3461983524bb2286c25b00121bf437f907720ea142e22b857903eb0a3c963416b8aba04c49a8816a83df07bc16281f48863125c1fa425b8132186403481351fae002498981a920ee1564218906d108a002c12d833d0afa478c1cf817f04e24f1c047836903ee031c81f8fa3005601042198f5526ea03648288ef701260cd405d87cd0faa236c41987a31176233c96d850b0a1a186c36790730b1218b44b24845813218640d48069026a3f5c030805920c23d542be9342886302647eb843100b24e72218c0990c3206a40348fd702163e8c9e3836b086118667eb9031207e4d9430c8f54900719042c546198012)))) (q (q (ReplayFast.packedGroup 6 0x413c81e836b17524c0e0fc805b26054bee1b583a101a6016c97d93150aba063c329930b26da20fc049889f25e63bca98ac1f900b6415477d9303812600e41e180bb0f9a1f2c8f287c710d64984052840709f208ac9b652fba0763bc41e19043033e211c437904d0662101496dc4df02554b662b585470cb616da91cc5470b6d3e7e8f2805d066e3e7c77980d9012648e43d252d38782495294ed1ab080d4a4e829839f209d4a362a4856d0e1616da93fc4c524870ec41eb5241862a0b7291cc19f006a3e7a912c4c30e95488e83693b8a42b14cc326858aa3e33bac0858ee6a06f0ca481b507584d2109a7edc33501260f0c7ed8843068d3f6e3cf80d7020130ae6158fdaa0af3f4c0858f9ea06f067c7735031811a002a7d2c4bf08513e8644f92f29ebf4c2c329924098274a4432393448b2b496c6ab450589820f5a042c3b12495002e00485050b2a002c0349073010a3d047a980610352023c015804100863d4476e83c31f423d642b88c1325be3d7c98985411ec20d3498f889c9f43018498a4085801601a404281ad011e15c40bf80431826493439585bd0b76151c31686688f4702ec3d18346982715c40d68955a5ba10b23eecfd51fa63bac02e8093078602de96980ba810b002c03490730b2a1414004808500b21f74047802b0082010c05b880912aa4c9c843855b0ca64a44429925b10de227c20584df090e1bdc391858b0a6a14dc82d495592aa304c83d8c2b82163e92609c55b25224c7442849559f3e042c8294809a08640ec98a8ef0816f0164832904f1dea3e8419a819f0786024c06c8843108e1f2c3cf91ed12aa029405b821d20791f760d4800a8fab03b4071419f8072490a042c06920e606a404780412619002e0cf8f4f010a49f47a985051e82165400480d31dba488c00582710fa9067e042857f0b2a141403c81b518260cdc02e8c2b1f9e29340698eef0126067c40487dd01721f34968885325221184283843701ee1e9401a81189857304c2ca80bd81a602f2609c08524fa40bc81e81f90a0a3f5402c80090b2a06d40698ef501264dd405d87cb10d6101c31f906b0e4e16f25d4c0d31de91f5656180f9154102162ca87d51e9a3d647a7818f149a1f542828f4d0b2a3d647a7808500112da68e98344810b063c329855d1e8202145b48f531aae496c44f92f31ea12da60c7855d00be40c49778f611eba4bc40fd83490ffa13ec83a47d58b2a141400487d516d2034c9a88059149a49fc05e90352056156c329929110a621bc93d840696d31f542ca850500124d4402c818501a62da45d480bd206a3bbc999902c9753016421d8437247202f481a90372056156c38c86532522121c42984df25f52da6832902f207a3bd42ae92d48fab1654282800900d640c497783690aaa47c4047802b0082010c3ea8a4d16d24c9c3358ba9250a2b1a5d4c059208640ac81d8ef11f3a04c419a8093248603649494b698012415c90a9285185619ac1988c130452088c5b48ba9037e085a90ad04102163e7282bd215244a063c82b5225a0f610e48425215a08210e482547d59fb63f3c3ea818f1fa147c6004859500d64bbc1b48555030a034c8f89285251a40d4777902d24f64bcc01c91d324a9415e8198439206d3f7e0fc81688fab3f6c7e78fdf00b6081432381690ffa20fc45a889f2606186a2cac59500124b6c93e929c8b2b16542828009242a01a48399225035a15c4047817f008207dc99c8059249a1cac24385bd0b76137c31f854720d60db4779905701260f1c3ea5225a42a01a48399224a42b16542828009242a4b6499b924d01a63f8402c937b06da1cac2438129056209c4779903b012640b49c2c56903f24672006c00d01754dee926906a8fab1f5405d53758786413a9b2c62d07e54cde0da92d9a42a48969128008a5ab024c9b652158a0a0024035903120e24bbc1b48555266e016496a808f00824b6490a809326ea08149b29085070641729bad0830706416296ac0090a0a01ac83883690aaa4cdc02c818501a64b5490a809325b24db60fc91e2a6d70aa409545958b2a00229b2c27723394d762b687170b751f5620487d510e54d5601e9300a6a33f3c02d8fd51fb63f440c79200a697197c2da5349826a15dc9a9802926870904071533d89f2498299ccfd506da3f4a006d2d100194cde7ed83831fa54cce01c855b24864c7c1ab532588524c8e25283d8a62b00e4921855b25614c367758fdb1faa3f4c2ad805d00724ac49215203886e10e483451ab90de211a2cad1ab00d641c49019053070641ea2c9c59509f2164a97eceeb086e3be2975d193080d49f6035907082db35446a984ae8017002c7a6927d1aae15a4429885910de4e34203822502d94b861e19260a5a71f3496891e510a61f263e49260a53b3d4c1b68f50a537211c43784070ca63d3a949c79f1085141603385050022040205ec05d1aae214c96880b9017a024c0fc8ef0a4ff4194817818f207949ee77783c3205949268e992f2a48349ec9795225a48241941c1904ea42b3bec1c18ef2a4070e341c090549f4f4bcc29b803d1f372284453d1e526dd1416033808f036a019c004808f01a63e9c45381a9030a14147cd929d244a492426f86f7090e48e27cdd02b1f3649f490182712429492694e846f244b49247ac86532449492600592fd2402489481a4f9b8016) (q (ReplayFast.packedGroup 6 0x461c8b9818f1a4d3cfe2b5934a9dbb07ec76e91589e03151492b91dd26dd3bee77d90209dff15c42a58efda6a605fc0ac91a902ad3bee0858fcc9de70b2c0f84eef89b24e22775d21102853b9e9ad936e9dbb0fac8c54d278aba033479d832d0ca643fa404d173226a20247ca8c3d21fd337e01f936e987b15747af4809831e43fa3eec03901260f0c0cf91ef01491d262ae819102d113fe2be80c702fd13ee90483b109260fba225c2110aee47fa20fc21123590cb6924819e8523108c20f40bd80c2112a05bc6950a5d002e05b80bd00160dac1968f5309f63d0403081a905223d5c21b93131ec2227442a887b07e6337c66e875502163cfc130832b05661bdc96d8472852302dc0058f5107463d64004836b052113ee05e9031065a01a41f98577065f0a2c9a9432d816e002c1b5800907423d647a8829181a63b741e1929b033d02de05e832f035a01a4069857102fe07dc00583a107460dac004829100ba1d2427f832d09f63be404983c3007202da27dc069035a15c40bf81f701a60cb402e84fb25fa3bac6548cab08c2214442991e525a202ec08580031dce4c0477f872104d21d5419582b289f70174049803901761f74968843710a61182196c05d09f60cb49d384608fa711bc2054749817a22ec1974291817a0cbc00583a1209e06b403480d31dea00e400483c3012615c40bf81f706d60fcc106903d264e419c32d85c505223f5402c87d28523151c0d6806901a60e8477a904f1aa635442b8817f26a60c4c1b5800905220b7401c83c3068e211c83591ed0e9202940e5860889ff002c19783a107e513ee82984371fa50cbe05e800b06d60cbc1a7805d2626034c27d90851df61594049929110a64b4405d81f71f460fca27dc009065e0174005836b0ab64a4442992d110a2479405e80d3069e111c27d930d101213fc61e8fa303ee0cb405d800326dd30f602e855b252221448f28c3d1de63bf49b780030f3130f602e855b252221448f28093033e1e6482c44ff81a613fc29a853720b610947cf44fb801201741b5855b2522214c96881a901a64c4c61e8d2709f63c04049879901763bbc0fb8fa29e033be437e8f009ddf423437e907e89f701742ad929124b6227c42a888310a622d49689313035201a42c584fb09fa3f6c77785771f464d4c0fb82710176024c78092fd0d9d3bbe02e929110a64b4477e80930171349e02e855b2522496c44f88551106214c968806920823bbc8e8904b1de2162c04984fd01761b3c0fb827102f530f632985091de23e8c0499340985700e41e187c89667138c41788888f93101c436886b23ca496c3e447a3812600e43d147d381261e8e1e187a28fa313ec7ed479980ba41440fe93a88a13194c3239046865f002c1b58009065e11941cf92931e9a034c77a819f0786211c43792ea865f0024197906520c6464c05e80d31dea024c005836b07e64c4c83486fd0ab206a403485771f464d4c0fb827105163f5402c920301761f443e58883113e4cea197c00b0116002405e81a900d2034c2be92ed02fe07dc7ae80bd00d215f498981a902fe060c9be8281050a09c4976800b067a0024069813506d61e64197850907c20f9c316820d013600a408d8c3d0fa6037459947d380121f4c6154c3d801212646558d6d1a4e353c90483c3087230f2599c2dd095e0cac25f812a8fa7415c81b884710de101c1e191f08a1307dc004806901a604d497d850920aa3bec01c8b328a1306a406993130a121bdc37e86ff212648ac84745098fa60cb429b8f631142227c8f288b1118e067c7758f011dfa10e42ac8508865f194c82a8efb00720cba7aed2931e9a3be47ec8093033e01649e8884296673bec1e18b32865f18fc329921f250a357c6ae8efb0b8a083484382dd07860cba3cccf5d20850cbe19787490f32137c90584050c0e21b429891e524c12cce8419285080e21b443591e51162498427d84f90c3521c62c98b3310e10cb67e98ef300b20cb27aec31303ee40ec6a58d491de2024c0cf83c31086211c3e5886f01761014203805909be191c7e8812b209a411c148832f041a0b7245cc1c70a5d1f4e3e587d3113e22e47ae52fb84320b440e2802901c64ac624e84a507e949ee8e98592a0bb22842c54fa1a4b63e8281ac4a3095a0fc27edc1fd0c353f3e28d86069ebb3d7429b8f638b16155c2ac931321193d7682c85570c3613ec2c586fd262641727a6cf4d20ca0e8c8314f4d873e0e8483d4eef8dfa4c4c8254ba9833e0f0c94e47c78652474c2c540bd817a3d34004800b20622ea47a98f4f06d63bbc3e38f509eb711bc97d47c79aae214c437840707861f1a777c6530ca2192c7ac8f5b1ec63d7439392d897533d3c1b583a11eb23d442ae818f0ca64bcc45091e5033e1f1e0698edc817b002c1b580091752017405e902b1dde40cc1d190350ab61f1c9484eef801202f48158ba900ba002c1b58fdb1f9e10dc23087c790a2214c3e392d110de034c777502d8d52109a777d02d1dde49ec0498039080e029411080ba9fb70dac03380d31dde0174816927b00723f6c1a3850725614cde0698ef0817b2ea4005836b017940be19892da9753002c1b58009175240ac81783a1206a034c816865324f63bbc999c4072356067a993c53d012600e40ea9315814a47bc93052fb88ce312a599c46716652ea6004800b25f6) (ReplayFast.packedGroup 6 0x79476a8f9500a243fc0cc930d2269083e29b85128393079476a8f9500a2072498a820ea6774cfc7e653398a72349a98ac18503ca3b5489a838b261b00cc8f7c5371caf020c289c8a70f79083e10787d083933e5487f87d10392083e8c3865f231d0836316817e8393079476a81990c7e1f442bb80511cae39540e4817d26fa4d4c107820d22b2006400782852112144c16e8257048a14540ac41c983ca3b540cc863f0fa218b40e44f3b906e0c7a3aac8190461144e0f28ed500a20a1484487550a263cea142c55b06fe47ba0e4c281050a1f442bb81e51daa01440bf8017001e01dc8ac837f0ab6072484491ef8062078629c906e8393395c72a81c90a263cec3aa81e08a27156c0f28ed506fe47ba0e4c15302ae097c28981c905b94c0e29c85570c923d8c69352eb805a0144041518b869644d27a8c1a325d91f4697587d11e76462c7a891870aae3e7c8b98647065a44d297ecf9f01054bee01685570c8e41be8378082a5d73d448c392d583ca4b5476a52e18892111425747d19ea2461c0f28ed50fa24b561c89172a5030ef493048b19f3e07940418ed48fa34a047cf81e51daa033c7ca80510106033c7ca918b1ea2461c2ab8f9f0f764b9445888a521fe19243e8858e83c3078416e528183ca423476a4c138aae304a81bc54526dd3d460f28ed5206e014c02a8f51204147460e88230a06f45cc0f28ed523a240dc846c033226940de87f918b22e6192c7cf81e51daa020c3df886f211a40dc79d508da11a101a77fc1a71dfd42361e1913487d30f8c1f440df8ac6037a81bc0cf21fe3e7c8c581e51daa3e5402881fd25364b5441f925b0f964a048628571035602ec04880931e7640dc8ac807726fa05fc1428219037e423402380b3077a45cc32591d10106101c43787bea11b3e540f28ed5231643fc96a883f2502431445d908ca5ab4a6c0f28ed500a23e7c3dd808320b344d40f290591da94a6e0f28ed5005600c401790891f9a4a4e0d8854b250b09940ac5037a06e4142940c563117d49262a4871b0b69489e1de921f8a8a4982905c3732521480e2a292e0a3e315848f7c02d24e90ece1d985cea3a3079476a83852269464e2b18055040a424e041908fa50e05a282bc56124e93e7e7cf9057230e079476a90ff031a064c86290891176012c846cedd204142168f28346a107215c948507f8ade1cac1ce85baa0d3079476a8109021e40844599182a0b73f4c8ac5059870a45ca7a0c1e51e823b5282bc1e51daa066487f504f8afa05fa7cfc1e51daa3e7c844819321fd40de0f28ed51fa70de48b94f9f83ca3b547cf90c5031a43fa7cfc18503ca3b5487f8199230e152c45d815920423d061328edd82123f323aac25f1e81079606981e5030a06a486290ff1dba408402f81b5230e15740d790891e7600dc0e8889b0fda20fc7ef8f9502d207ec8c5921111421d541f5915922e63d7e32983770b1d07968b990ff1e763b748109135066a00e41e181e501a23e5404980591ebe01ac0349159218a0db49814f5f9dba408479d90ff278e023c7e6804501b2422409781d10f3e1f1405241e583ca43fc1b5839f074645648c380610ca61f2276ecf3b03ca43fc89a8edd06d60e8c8b991870786067c329929c9ea721bc2034edd9e763b7489a90ff25c6011484481ef1ea607448b98efb87860f7c57e4edda1fe06140d781b5035242248c390c50a7207442ae8d270fda1fc4908883f103222849858f9522e6194c2c7823106ee3b72773c05b25a9349e01b81d124ad1f761d1804503664b8a3d1c43306b11d5629b913484b315440ac41e59dce460c7af908903ca096486282650c323bea0f2c259218a3f4c8c38ee722e644d47cf806b1ebe42240228e571caa054c0e587a30cce107c7ca875503ca1f7479d480984624a042c942599dce40dc7e9918704b2349c4044871892611723d1cee7206e44d48c18f5f21123e7c02281590aa246347e991870dfe14440a990ff22e6194c12c806b1cae39541ad8871031e431430c937d02fe13fc8108281050a07dc0df8f9500b20b740f287a31e7540de773806b1f3e3d7c8449031808a023a7ecc2f923853f4e7cf8ee700d63d7c84480450742023a7d1c0af07bd09667cf8ee700d63d7c844804504b13e7e7af81af21113b9e7af9089230645647d1918706f6034c7738185034a43147cf922721fd3b9e7e98f5f2112011479d8ee702b20be47ec4ee7a30645647d1918706f6156c7738f5f211201142a89135231a00e4980884324b602f497190209fb33f4c8e1918322b23e8c8c3837b1dce3d7c844804521fe3f6c8628fd91f3d3f6e034808e9fb3063c0fc8b069f4745648c18fa306ea45ca7d1cf9f22e63d7c84481b30a963b9c8ac80d300ba43fc79d80930f32462c2b585b90c7e3e8a7e9d1591ebe4224022918321fe03440698f9522e63cec02e83751fa6461c0d98fd58a96055a7e9c6531f4730ac89a4ee7a2b202340438f5f2112011472b8e55074a3bfc2a590c502b244d41b58f5f211248cc132918d1f9a150401e8ee69f3f03447ca4f63a42222842c74f6188224e027afd135007e15148c190ff01a2034c7ca91731e760e040e883c301264c527aec84d0f5e050a7acc1b5011d3d5e031856901bd3d4e0ca8187230e3d4645d90c49e9b016c0fc855d27353d060f281529a4f0dac87f83a1226a))) (q (ReplayFast.packedGroup 6 0x226aa22c49b095a0f740e989872887510c65a83c11979510628b833d288207544c3944387960f1c6e45441996a32e4654853d02ae06140d281a718ba3314019838b0c9e156c7cd858ea87f33346648533058e0b5c0f88cb102360b3408e8cad042a07ec4ba81d3195204cc0148cb5067a32e40318371069125d608d811d12ea25cc014543d83a632a2a1dccb5008a012c62e8ca307163e9a448c4c705f62242a1cc26702a950de05181248bd317a42fa852ea86b0d0419e845aa867153421345cb8e76172c2575431826e04d4109542f896e4a4aa16c6a9085950ae2678733096e20baa14c41108ee10a2a13c175036d50960e28218a8470cfc1eb54218be6179c29746ad8d3a1ab42975183899e077c91684e283bf0c248c141db83be0adc0ed541fa2363afc1b9913ea83b0e141c18ed2a8374494756839122655066062836707e5239639888e4a82f4b841f8541185c6087ca08421b8db2136c3b5421784360b2c10b5415818e18b410c541380e20da2a08c1bb03b94ef62fc83d68e7f1dfc315c62b0e7d23969de87428e7f0c5c3b642518d0e0bc42ee873f11c62394410881104a1503e3db875a8f1b130c3c6540d8c2605741878214a81715ec0be5409896a2102a03c367257d501617b91e6a80701bc0bd5401a6fa0fca9ffc2e9027a09529fec54f02ad1e363c691e6a61f147498753fb89721d0a9fcc2690d65473e11591cea7ef0a2c03991fa91a7234c46753f589ba35529f9d04d22024fc62a78154a7df1b6c3b54251845604f40ec82bd04a14fb630a8758a7d708e412853e982aa15442a78752901f203c12a5183899e460a9f3c58521e14f960dd822103b9226625c8898901f208440753e38c5a031c1fa53e18f0a4f7e352874ea7bb17443a953d78772030404d53d58f5222029e9c6e30dce17ae2fb85eb0a5d4d462689350a79f0c143ad51cb897a472a220c87708814e3e26182fd09ae1dd418a91e70ed61db42f7938ea5ff0bf497f53c381564f0a9e5c1bf018e18ec18b8218a79318543ae53c3814e00a29dfc49f07b54ef641888e6a76b0c749d8d1a30e854ea621584a507b54e9e261874e906720cc1e6539d8b0a1c1297fc4c325fd4e4e2bb817ca71f15cc91a538191d61d729bdc18921314dd60bb80c30425235e3dc88d6a5ff1e2497f53518d7a1d6a9a2c41108b54cfe1b2852ea677057c13c530d80de00a297fc5fb23cd4bf60d79030a5ab031c953529b8d7e1b34625529381d6048a8e5c23905da1a1c42080eb2396094a93ec26f05a207b28cdc7b311e1463e20e84aea3171b343ad51878612460e35f875aa2e715c40be51598f66238a89ad089022121de43b88f4906720cc47350ff8aa20552862c8e30f661c1a846c119024642263f187d8a0b707ac0e18606a0b3012c0a95021814629b27e6c16f04253b562a581549163151469347d18a96107e022815684d70e8493e41e580da466a0e4c1e51daa423413587d103920fac8ac81e51daa45cc1bc841f25f909ae3e881c907d645640f28ed522e60de4458826b0f76496c6ab81ab21893e7e2b481689f2b1fbc6934f4189f205a220fc7d10392079420f8ed4916307243e881e51daa22c420fc057083d22c60e487d1083e079476a908d03ca3b548c3837f0ab64bfc4584edd80de112a405c0310fde4ce215fc55d00aa1d2415f92a884d707243e883eb04d50afe11c83070412205415f43558aba14e4329858e84d745643e881c9040643142b4905903ca3b54135908900620d523fcc4d70ed509ae0e487d103ca3b5413583eb20b509ae3e881c904d6107e1f5915884d7079476a826b1f9a00bc3e881c9040643142b483559f3e49d2135c26b231a461a135c7d10392080c862856903ca3b547cf826b04ca4cea135c7f9204209ac7e690210fa2072410190c50ad2079476a80551f3e107c0ac83552599107e0f28ed5005e4d6c99f426b883e04cc0e4804b01b609ac0ac81530a2e00a494b809503e11fe60f28ed50fa2072410190c500aa3e7c0848fcd00961fe220fc1e51daa1f440e48203218a01547cf800f00e201b48ac9021083e461c1bf8f410ff3056429887f90dee0acc198918e883f07240369021001e152c7a08158840701bc20f41c983ca3b540e490c51dba080c0c4918300964222101d05903ca3b547ca8051226a00cc04187bb107e072486282031fbe43fa101d05903ca3b547ca8051226a00cc04187bd23ca13e49b741ff8a7200c42ae80510f7a1eec908883f1136050c4658749255208e417481ff040620b440581dca3073b740e490c503ca3b540c4819121124a4c8c35069805e0e249b74edd9dba3f327e9c7f702853b767ca8edd230e079476a802f00a20724862819125aa020c3de91e523153b760f28ed5005e07248628f9500a23b74844818920d245642b490ff1fbe20049728fd301053b7687f81b10a961f442b581e51daa00bc0e490c51f2a01440c69069021e45648c185690e5622fc2dd880106d64bda0e4c1e51daa4c348c388bb20423b74986918721fe079476a918d2112064c0e49134a31b012c94941c98fa207249869187268a46342a1929b03ca3b547ca805120b2395a9a5c54519bd4d162a481ab0e4249a233bc67704894d060bf91a926a54cfe298933e865f01cc197426b809609ac308533fa6de44d298ac04b0aa209b40ac530da5aa) (q (ReplayFast.packedGroup 6 0x51661d48b66a87722bc4d3802b28b214fc0c9943b00ae3e541b9947186f23722a37c0e70f3d50ee03c80d507d6064c29f8d270fea484c015943aa8db1c94703543ba8763712a35d46b1bd60e3c6f7546b86f20df4705545d87d637aaa2cc8af28ba06c4a2c5463893612a4217545983aa0b1c16b81f128b212b424d83db001219445bb865f1add517e9418082a8bb51740ea8079115e0b1c16b81f128be51546b7865f16061944004545f934e0b1c16b81f1093612a4025854b287210baa2ec1ab28ba22ba993c3cb264d5176101807901a9510616984a9259e5102a22c2d3095232a4662854b0ae24b3ca225457915a484c93054458a5e5106a1c867c915f0b5c16688af25f7031c10c508398ee01146a64d519a5e2d1e14592cc915f269c16382d703e2420ca1e92fb0c8a22bca228c6b28ae2d1c93c8d44968f420c457944528ae2d1c63582c705ae07c44d392fb0c8a50f401594411aa247fc0d5802b18d635741458d2500a65174041838b1a99517629986450b861ef445485e528b30f1c0044d518aaa15f42b88d511aba015c299837f20dd5106a208b02a8af31ac0c29455033205fc2b88d5ca88b22bc8419445030a51540c9819502fe15c46435445968e0b1c16b81f1134e420c97d85c3287a1914a2b4b47915e0b1c16b81f1134e420c97d8645287a00ac6548c5d0a7e064c92b87ed107e2d1ca228cad00aa037aa22c645195214fc015819324ae4844450944503563312a22c5570b1e0e2c65a543f994604246534b47858e0b5c0f8943f1606510465648af858e0b5c0f889a721064beca1e88af19522d1c0c28195030e33149008cac968f14fc32285c30056511492b48af893612b44d383dd058e0b5c0f8908325f619142e1943d115e2d1ca2bc53f028251163f888ab288617925a3cd4d0796022457e48af8c8a06144578d4d07962d1c5bb81fb28823512457c185032a061c45783cb1ba248046bb48af830e14fc0c280430c8a170c01585e516ee22bc3d79441028a03ac68552fba87a12b424d8ccd1aca51141ee8dd907962bf40ca818725f5511629f8ccd030a05043fa92132889514e2278100a88b33340158dd928770f2c1a65083934e0b1c16b81f1095a126c022804b07ba420c6ec8ccd191e34841e581d52876052c0758b50a8772bf40c6819925f7363c71f92018ae205fa841c49b095a0f744d3804500560b1c16b81f10b86191490092fb18ba420c656817f0aaa15c466281992875420e0c69082a5f719140ea92fb079614f44648b4716ee22b40fd921324c2510463783851afd51060bf85710ccd4bee0ea8c77287e35dc0bf857d0ae237146e8805706fe14cc0cc92fb1b9150fe0fd818d15f1480632280450056061490081d5287e31dc0d18d7724f307ec2b18055046249e40b4543f879614f446488ad278b484c1a65201830a19142e1804518ba420c65681a7198a155ca1d508383f6158c02a93c502d1269e16382d703e212b408d82cd093604748419445026604eca2c920100520f7419e945328ae0754a208ccd196a32e4656943f042a19140fd8cc5134e06cc2d88c5d06e6267aa2bc33d093612b41ee82d7059a33247268dd51bee515c10a8d8b03f6028c4d154578ac200e40c281a5034e322c71d837300ae020c324889725e5514e16382d703e2126c25683dd28ad511616382d703e25114a29943d28af515ca25d4431992512c6ea543da8ba50f4664545d83a207546b05449a89207f40fc8d8ea89312b4251849b095233840fd8cfea88b0b1c16b81f1095a126c6d994451961420e16382d703e212b424d90831b6632c4900944587b635240eb9457078e369a900ccb11b660b1c16b81f1095a046c24d811d0266516401483dd1b3e061419e83cb0a7a00e46d1920113ca4984046884d18e61f0ca24520186e20dcc6d781b318e5420e16382d703e212b408d82cd09360474a22908328ba084ca2f94630266516401483dd067a51ac6568c9f196a32e402d920106e20dcc66281b318b951ae0ea946b12e9518e16682c705ae07c4a22945d0426420c256849b28c607544ba83dd28d7515c1e594699aee07e46745463995a327c65481f903a625d2a2fd445095a126ca3183db28bd519e2519465867a0fc2a2cc11b023a5162a31c18528c5517684182c705ae07c4a2284ad09360f6ca2e818528be518e6568187031e32a47ea8cc4a8c3061c004545da8ba517e0ea945ea8bb32f4328945d1952074ca2fd44328ad51761f58cb9197a046c08e8133005232d4a21836d12be281c4f2808d0b620ea2a2dd287010551660ab81330a2e00a2a2bc11b023a26144c38028a8ab51540c3819318dd51566a2818d18d55136a268195031e3512a26cd5d030e361a841c11b023a420c014944d1ba9514e256849b07b5513616382d703e204cc6b08cc903a212b424d83dd28962612841c2c705ae07c4a228cc9095a126c1ee8dd5210651346b050839b160cf46fb85691baa00e428b8157030a420c71d81b31916513e1b99274a10706146c5833d1bee018c2b48dd506e214dc8418569114a3d7c709435386a61ef2a22c4ad0236126c08e813500520cf428b83dd288a33246ea8df70072513c6b08157030a06940d38c8b1c760e2ca28c55b24e9513e6ea944d83a2261ca25c3c31c25512602b8082a88b126c25683dd288a5102a23c1951ec6) (ReplayFast.packedGroup 6 0x5104695948508ca522483ac11b093612a483a80f0a90b5214a20548d870e367aa45c18b032235240228c72a90b34aca4280432913042c6865485a90a34aaa43c5590dfa1642a42c10d18e5520e0218d9f06523432a29c11b28a5520629b8d9ea8ff4dbc6cf547d829a07aaa20d4411b5551e60c28197250a352295cc11b023a14a495c54419b824fde27a8cb1866204aa4d3c19f108e21bc1e18383080d027e256811b0936047404f89a70052369c1ec8cb11b3e0f0c4924efba8ea51024d3c2c705ae04cc0f5852700f6151c256849b07b2269c3054e51a4b2182a38dc6a30e9d05462da86a30e4e1d3a04fc151013e061403d93f70a8e126c25489a70b6e370438d842682a33944639809f030a367c658807b095a128c6d383851df60e746d1805702a215ac1f741518a8e30ac31f81510b6d3bee03d809f030a151c77d93f7895a128c2b5856f07dd394603d809f030a4fdc6d583a31b3e01146a4854500860b1c16b81eb0a8e32c46d392590786394409e907f1b460db42a3849b09522f6c21786af25be50ee28d860ea7ef010c24d84a908ca10a204fc09f1b56367c658943b18e6369ca2783890056012c6a49203109a1f0c041810d00aa34ac9fb8d72a89f043c686543ba876027e6cf802b1962027c2aa856f1b46513c63983a31b4e49641e1836d01122c6204fcd9f005601ec65882d7058e027c021804b18e607ac6a4946f1b6e51e46d3547b8f5e143aa3cc38523e2480c6d1884d11661f0c6958053010551be2a384ad0936196c2e283d90c15027e6cf802b00f632c404f944506d60e741d18da31b4e31cc02b83c328b3020c84287bc813f34346cf8cb11b6e51640228c731b4e0e148f8809f1b45516603d8547009a0e8ca2c89a700f551660a885b4a88b004c00a854705a612a490bc65b0b8a16d490b85b8a8831c943a7543d9002215c1ac4efb8b72269e3308dc0841b15c42dd407b841a01ec6cf41518e4a370204fc8b3021234aa03dc20d196236cc4d382c705ae07c4256849b0a7a0f2c1ee8efb03ae3524022804b18e6343403d810f1b5501ee025804518e600ac24d84a900f6027c9308843107e05440aa92658aa210ba0a8c04b1a1a0114639811b030a042469592cd0202068c138844f1ae640fc6d1409f871636bc0d88ed480f70114639814b02a201ec1c583731b5e41fc6d1407b8296012c686804518e60cd40159261108649944ef8b1900f6027ca375265809634340228c730236042469592cd02020a5c23d812a9df7126c25683dd041a32c46d982c705ae07c41e58a669ca3352401580431a1a03ac726c145278a1fd2715c36b01d649949304d1f816a40d2457c4a307e1083610682c705ae07c44d38dd5115e322c0228d610a8a010c68f943d093612b41ee8cc91c9a022c70983c316ce518c1c08e2a9c9b08344d388af191601146b0943d1baa00ac7268f011ca238ec1c18e129ca308344d388af191601146b082c705ae07c46ea8cc91c9a50f470981b51df5393616b82cd030a061c0ca8d8b1c7615c497d817e915f083416382d703e2269c6ea8cc90056004c00a94451ac2012c4578e3b03320e2c72894411bee0fac72686490aae0cb4709544187164e7e0cc94509ca3083416382d703e2269c6ea8015002600ac66494451ac2012c4578e3b0716066467d92eb0f7a47940cf8e12915f3754a228d61273e22bc728539f8a9612b416b82cd030a06340aa8d8b0ae205fca2093530a5e0a6c2e78203273d39466ea94451ac2152c68f94590f7a1eec8f2925b26023944a3c8df71aae362c0d39438a8f3152c2b794770e3e0e740d885baa8b3043c08480831c5634f402b88b31bed51160c988b10fea484c45792031c2522be1c28e12841b269c10688af287712a424d9083808610a2457c20d134e22bca1d908328b1510e04980a4a107320c0ea82c705ae07c4256849b07b631fc32883c716ee03548419443075d420e5b383eb06ea31ea106c2c705ae07c44d388af2876516401584ad093608341ed8c7f01aa420c63b54438cbe326a841c1d5078e194429e908306d65112841cb6707d60db463d420da8b212b424d83dd041a420c0ea944301122bf40ca808b28f23742106c49b095a0f74021804503aa14f41e594631a0e345c3288b7701122bf40c38d0b0aee0832a31c089011651e45b380450086518c0158afd01d62d441a686a9109a2de43d78589028a3572a3cc04328c615aca3c5459805631740228043196a50f46549459198a15aca319477074651e60da92dea8ef126c2548428a8eb152438f85b4a8b3065444d87f524264b4c65e5445a53a4982a1dd43b288a32e403c945d115d5116a1d88af134e00aca3a9459198a15aca22947706f232f2a3bc02b00ae020c3de91e5005632d429e944324c1511666289a70026005416382d703e20b340c2818d032632b4654944502fe4d4c2a581550a460a6c9cf5475805651646628cbd06f251d40c2818d040632b2a3ac057010649d43de84f90ad248446568203034e50f492b8ca8a8b3015c327853303320dfc2ad906ea87701e4457945928760f1c6f5945d87d60352a1dd459095a126c1ed943b00f222bc16382d703e20354a2e81d500f251cc5b383eb075151ce1c883eb1be55166256849b07b650ec0ea8079058e0b5c0f8834f288651cc1bc9458a8e70d3c03c8e0f06fe))))) (q (q (q (ReplayFast.packedGroup 6 0x325c14a8c6704ee2e6a668d45d19a217046378c7f2606027c16b82cd042a323c0fd864b18fe3174256849b07b231dc1e18b09174e16c45da4cd1a60601ec2a3809f093612a40c29455231a41fc21445c180f64c0c2a3809f0b8206140c69455231a41fc685861b821e360a2e0c09f260615bc03d8547067a12b416b811b058e126c08e85c1195a015430d83d923de32d404187bd0f76479441f80df199a171432d860b0c0e07ac0999301005214bc66881490d2a4b6245ac083250e037a30dc5c1197a0e1465a45c1a60615bc19e922906d6027c03d84ad09360f6499c93f928da01540fd80df0ff61ff490888190b82186c1c28cc10011186e6e48d4d0c9647422e0c05501be1ff445a88190ac607ec1b5854702360b1c251849b023a04cc01494830c7e19849cd861b04620c642e081cb0256183c27b874f03624b7aa41c36b0a8e16e42da81490c1618342e08d170c36192c70583891b9151b66bf83851aed4fe670b83851bb14ce603d854705ae046c163811d0b8a196c30585b903d605240998028a453027c981856f00f6151c19e84ad05ae046c163849b05a612a408e83d92452171432d860b0c0e07ac09980290a5e052496c86950cfa1c3c3a75229805a0cf408d811d267204cc014804b27f2015404187bd0f76479441f80df1c2e37649148d20a7f34ce408e811b067a04cc014804b273f342c084810f1a5222cc6c15339805a4ce46bf8d771a8a22c4901d1dd24054ce6016805501061ef43dd9211107e037c6b288b11bb14c0e107809f198a321c7078d872606517471f530380aa063401680df10024b9404183851ba147e65a38d388f3332b46c78d7b0f3233828f7c02d006632d277dd1f90c11386e92980a49a2f0b1c24d8efa99eb00c40168ca89983064c4584ca786d6329c1b983891be637bc2b5946d0b69329e1b58dc51ba20df42b585b51b9a1c946f2420f841e202e4058c7f070631da405c38b07223722225ce2f26123732107c09f26720664107844b198232f43298ca68897027c99c8199005a112c40593f90ca637ac6e4805723dd202ea2e84ad0936112c1ec809f2672202c107857f19ea194c68b8dcd075e0f0c6114d17813e083c99c844b19ea194ca444cf59c16385c6e486491a2d112e04f9339041e4e7c2258e1b291633d270dc09f2672066400486531c3635942ab832d1a99386e04f9339273e5174225480b813e4ce40cc820f0c7e520c0168e1b27f25144225c199095a128c24d84a902da202c981805500a2014c6fd8d7b19da34cc145844aa91f37141428d4ca7f300b40cc857f095a126c1ec83a927f25236a288dc4a7f300b4a468deb0ab6015c9fc548d8266046c08e83c3065a279458c855b0052052c0258bdb01d6345270dd339013e083ca41811b093612a408e833d1c3633d46ac81330052012c2144cf58332202c98180511c5e0fac67a4e1b80f6027c1079339290615fc70d93f70cd5522619e811b023a04cc014804b1a2e344470fd4531a6b04246974d17867a066470f88a123ca345c0cf810928a634d270fd3091752385a70dc63f29160cf401681990b8a19742ba94890f7a4b948f288a51ade04cc2a7852f1bca067c97993010ab2386c3398e1e9a2f046c08e81330052012c68b819f1a21522601692eb0106014ca299488a9170664405930300a2014ca298d3f29130fac66d54838c7e06646608ca7a90652246548031194e1ef48f28cb5195200c429c936e994f020c0298ca6a9130664a41833d0236047409980290096328c0848ca7a8a6329aa41ccb90ab6015c65a803327f34cac979539f805a4e7a142c05705094ce699c8c8f013e192463b8c5d175231fa9d5c4ad09460fba3ccc0930f314ce603d8c9b0cba31dc62e857f013e12b424d8c7f07b2194c1e18c2328ba0ea2997c09300ba4eaa959c195267137fe32e8c9a8b031134997420f841e160463b47d38cba18222c0c09f0332160465a87d30b26194c6e447d3805a066445088a524224b9499c80831a9a043402b80551a5e37147a88d768b03119403d86f70dfe1bf424d84a91bba37942c08de0841f119404f807b29061bdc37f86fd0fa6066410747d3893612a46498c9b192e16062a686730e8e4fe4214420f813e520c37e86ff0dee1194019820f2566210c8f2925b11424c242c092f30ca61f4ca448dff08d652126ffd48b1bfd1f4e02a80828b03027ca41820f256647944509309108e21bc37e86f708ca126c254855b0aba160421387d32917128c2548dfb1c06381c6bd87610ce641823e9c7d32911083e019820ea90b015c1ab5483a90a0664a4587bd25ca479445294830b25522ea4281990a6e4acc8f288a10b264c2492794872576194c2ae9489197237ec7018d7b25d60a3476e8ceca91332f470b92eb07d633c2a42c53718ba00e4a448185032a063c6358c6f290a0ca49808c65262a324aa42d2cf192e15648f288a1290a162aa44d4890aaa15642ae8c9718de0a3496791ff034607dc63581d1267220243fa92132905522601c85371f361642a42c65318fd520e29b865326b231faa20c5c52511027ea20809f1b5e046ca42810101fe09c4145828f1ae636f4a44948d2916520437e816b290e01544508c7323ca520aa44c4a908ca128c22c833d1b7a1bf408d811d291a00a40998d490a72062c0b5805500b631cc0688ce4a90b) (ReplayFast.packedGroup 6 0x1b5465482d7058e01140f58ba89607027c65a865300f625d40d3813509fe15dc36a817f19520b5c08d82c7023a0cf4014804503d62c0c5d4cba9008a327c68b808b15f52c0e32983830c5a327c68b8b02996b01ec4ba84ad0936069c09a83d909fe1b54101809f19520b5c08d82c7023a37441e18039206a0cf40148045008607ac6ae8d1b03a21514715946316ce0e0471346d5840612b425186d4995325d427f807b095a128c73382031952331436ac6d507e132a604f897509fe399c10181a7026a12b408d84a3023a32a40228cd4995304d465a83830ca612b408d84a3023a32a466ad465005132a66548195196a010c65192cf19aa15647d34e67834e25d409a8cb5013e06140d681a5198a32a4044803f0a6e0e0c08d811d00520cf465c855b1f363d7a27fc1a712ea13fc25684a307de04d408d811d1b370cf404480289b074acc3aac7550fe113fe4ba82d7059a13fc9d54d179ba206546a64cdd867a0fba65ec5571f4d329e65e81d10011327e6cd8cb4934719842db49759a2e0b1c16b8d8303d625d404f807b193e268ca24946f15f2329c95987f52426067ca344ca799ee07e46c34af99a8a07e466e49a3993e0b3416b8213058e360c0f589a312e6028c92c89a0934725d404f8c9f059a0b5c1098ca7058e360c0f581a700f612b408d849b023a0f6473389a300524214a268af903a235341c18d5c95f3022457c5085895a128c8424e6792ea027c16682d70426329c1638d8303d6069c03d84ad0236128c24d811d07b2268c0148e67289a42169d983f49ccf022c0448b06993f0b5c1638d8303d625d404f807b095a128c24d8cad193e32a40c383f507b232d473393b3187a3312733c4ad09360f6465a93b307063312728c36d1ba138d631682149b3707446a648af895a0d3c4574d83834e12b408d84a3023a04cc0228029067a0fc468bc0d1034d268e19e81a7013e32e46e283c301a20cf46bd82d7059a084c67681f9134525d60d3811b023a329c6f5833d12ea04cc022802892eb35fc65e81a7013e0b5c16382cd03d600240e8818701a2084c67881f915f202244ba4ca7869e069c62ec4ad09462c3e06883f0929b046c08e894b129a00a22e0c65d1c45083e1a793aa834f2c3c63f85c11bd6015c8f7809f197a083c84284ad09460fbc1f88c5d1a5e35fc10181a7030a39440044c5d8b822c3c6f58c7f06e63722587c07b013e083c2e090850a8e12b416b82c709462c3c1de8c5d23de0fbc1f8865b276607ac65381a71a2e0f0c6e28d771a5f06349b14d17997232b42b49275031a064c6568ca9231a22eca1f4c5d961e31741e18c76961f01ec04f820f0b8242142a384ad0946126c5878c5d18f6345c63583d918ee00e41b693ab0b8a196c30383f119361d1c649854124c2210c92d8d5718de069e0d382029a4b031c06a4d178b8212b425183ef058e0b5c09d81eb013e01ec10785c128de42120a8c2c70936054268ac5471a292c3e2e08b0f06f20e146e24d158b8a196c2b586091a2e16d2587c09f00f6083c2e090850a8e2c3c65c80571a2a06140c68193195a32a473391ef196a18fc3e44d1580ae47bc65a8b7381061ef48f2937724c12c3e04f820f0b82421403d84ad05ae0b1c24d802d161e04ec0c98cc103d60f646e293b323e23762587d303013e083c2e0908500f612b416b82c70946126c2548b0f03d605b468a818528aa22ec9678d2508c635ac21d925916e534568f8946f1ac92c3e981802d013e083c2e09085095a126c1ec8d2f1b8a2c3c0c281a71af60154a2c4b0f823a046c0998d8315fa257c014804b029a34540758b0e9b0706349438d7a9a5f00b404f820f0b82421403d80571a5e21643e18083030a06346c14d359bb234d46744d83895a128c1f783f125b2080c3938d9a9a5f027c10785c1210a34bc03d4d35840635da697c057005a06c46978d351aae4a4499e8d769a6b463402b85471176399c31f8c2b1a6a3442697d18d0362015c42687c3010606346c188bb259e38d4697889d1bc1360e08d8d0b0212043c6948d83272204046cb84330aca521271ac057108e21bc0d885470ae24b3c71a4e678ae225942db872b074d38d63e484052522118431f84670aca16dc73387291c694c0e04f807b041e170484281cb095a128c24d83d927660fba943c8bb231a34cc0848d14a40735948c68d20a10b12b408d849b023a33146438e0f1be600b41bc8057250e480c0e88d5d02660f641d48dd113ca00a40258d1b210a1ef4041818d021247e46c35203998a321c7078df3250e0de4256811b093604749018d5d02660f641d48b6713ca00a4025814d1a3603ac5ed520380ae0de40169202a50f0f0c6e85203832639469bb8f948b83027c1078e511c1e321c662811d02360cf42e08135005200ac6e88cc11aba012c68d9203021234e2901c11d02360cf409a8029005633147078cc11ea23572660c38524063302728c5c100f60b5c1638547250e171432d86d5034e07ac72846d58a8e0cf42e292890cb612b424d82d309524df496c86d507b219f434a8606a50f170416b82cd035613fe82784ff043148a69148dcd070a382a914c389071e37228e8c1a70b6d33460f5860c9737031c8ff45c1813e0b5c16693030b8231bc668945d042a323c0fd8c6f18fe317425682cd09360b4c1ec8c7707020f0c64192211166)) (q (ReplayFast.packedGroup 6 0x47949088d3324aa0ef405981cb03d2226c6cd816c9a670fe4a464b4780f6171405580ad0092011c1fc904f0f7a020c02b805500a635ec5a38d32a09f0fe403d9211263a3444a478d4d0c7e14e40a1860b049a15346ee4e3f87f2368c02b8cad01061ef48f2948128fd389e1de8da724aa367a6cdc3f928a133160e580b2995b00cc6cf48b7805649d245ac3f9013e346c6cd806f250e389c45a8cad1af647c46c748b587f2027c6cd806f250e346c71388b523de157404f804f07f2020c3dd883f0e9222dc0fd92751b4522de04f804f07f2157404187bb107e4aa4138925b059a01b42518dfb1a7e413c45b83571cbe10cc38c86ef27ee1db245ac09f009e36bc6628d871c7e00b445a5287813e366c0378d1b250e4cbc6d78df3198a361c0168d2ea65f346c6cd9287013e013c1fc932f10024b948f78082a65f0fe468d8d9b250e4cbc2ad91ef24e94cbe1fc8d1b1b364cbc03d809f00da01bc6bd8d3325e2380c2b98e511c0d4cbe061809ea50f4a1c707837f1bd54c0e9758e5124694bae25182cd05a612a433e87470ed5477e29b9260917f15a445f4e518b8a1d8432e863c9c4f389c1bf83791c1d389e6f983911bd5366e68d90349a73158c06f8169040a339268fcd871b1e4c246bb4d1b80f2027c03880d49a1b477c3a143f980f606147138d1b1b3634346ea809f00ee06147138d1b1a1a375404f8d9b00de0fe2686cd0d1b5e065c6a44d0d8332064c6ae43f99a3612b42518d0d07f1346e7138d1f030a327c6398c871baa06546354d0d9c4e06146cd8577065e34340cc81931a7235742a78dd5013e003c0ac82650212346a686ce27030a34ac6d781971a92153c6ea809f001e51e40848d0c9c4f06147288dd51c4d1e663cc8d72a58f0a6c0814dd580923752728cd1f030a384c2b88e511346326a728cd1f1c26061472885711ade268e2a389a29ca315c42a38185032637044d1c7271345384ea2a8d731a9206246394df7884a1d3a3d5c7ab27b136ce6d98e0e9bab153c0f481569b6739446f94d8b8e2e4e926b0c3a10746116227fc11b023a13fa69ec11b023a149429380289a3f347c69ac0d3013d347e25684a300ca34d267dc36b26dd33261b585129917225492b407b80f6384a1edc11b023a04d403b802881f7011c059407b87b635846ea8545007e126c25683d701f633ec03d8cc91a7a322c1c280511a3e395a69ec2d7058e047402081ed0165347e1ed8d61032636ca660c545007e1fbe3f7925687b701ec664811b023a04cc02483db1b16330468f80291baa0cf46fb8db31a7a03346458e55806634ba69ec07b1992047402484ad0236347c09994670051347e03d8cc91a7a347c0678cfa9c7702d41f84d3d809e33041ed8d8b00f6332402484ad093604740358071191633ec6ea83d7006602cc0e58db303f2063461e80831c761eec3df854b0ade20fc40c81690462159c31f8e550e2e06c42db4cc1a65e34f40358cc09a7b01ec66480490266046c08e8029067a33066ea836d1bed0f6e25684a307b601bc99c43db80f633240248133095a046c251811d00520cf41f880fb80f6033c664407b813a4bac67d936d26ee4b1c645930319824b1c64592eb19f602749c88e3b00f600b402a80830f76496c41f87bd026212b424d809d07b601c40368df71a7a0cdc2b4903f06ae06c407d8a4f01421e929c8d2c7191600b402a80830f7a47940cf8dd4a6ef362c037809e998335846608dd4a6db4b1c997d32f191533069638c8b005a33046d953638312020a963d2eb19f6027496352eb895a02749758c8b094602d41f8806b00f54bae05a84ad013a128c975809f267301dc1f8417b80e60a2c0bd52eb9b164c0c975932f870a3752975c09300a2362c97587bb27a207e46d951e3840a158c8f15303831a36ca0f0c189072215740f052c780ca01ea943c37928e546ae8d59260a42f14cc0c8858ea10b162c8e9819e9aff369c70b80df1afd413e69f810d1c5d3d8e25e82f30e85399e03b904e9c4f12b4251809f1c4e34d406a4e2b86ee4b1a713c0c5013d366e6cd8d730332361a6cdc18d032236ba69ac06b07e1345e25684a307e9335606280d4996b0de48f84c9f813e327c0628c60995307ec9e680de994f151c00d801d05a612a42b59216993f02d406a4b038a8e16e24bac6d908b125362b483588dab19244f545c1807e151464f88b089ff145c28c80288467157477341a780b64db204fc1a700f625d427f8233013e383c0d686d4813f069c03d849b09522c0c04f854f008a05649198265085d027e119809f09fe2c0c0d3807b0b8a12b424d83d905ae0b1c25481eb194e00240ca894d00861704305854d085d2c0e0d381a912e908ce0d38975026a027c08d811d195208cc0c281ad034a366c5818dd11aba37cc1e1803903a2151492b836d193f47749304b03895a128c24d84a90ca62ea4581819f065a21342ad87af256605b2581cdc51a9a156c95985391ec508ce65a8b0304662ea61bb83831b8908ce5818cb512ea13fc2bb817f03ee32a4309815d0466371469a855b265d08ce08e811b12ea04d45d480290a2e2c0c04f8cb50ca613fc2bb817f03ee4d4c1018ca9095a126c0d383d9094612a41e1819f12be211c0ca881910de103426f812b063208cc967832f052e072c231815b00152ea604f8cb50ca601ec4ba81a709fe) (q (ReplayFast.packedGroup 6 0x328a194c32909f30d3c5a34329869e01ec0b68547013e007400d83290b8a196c2b5852f09f2083e10785c5058e126c9758761246913e603d816d0652151c2e2865b24b2181a194c05707f2020c3dd883f0f7a027c19b81e102da12b4251849b09520ca43cc807324ea13e42838561199a33fc69f8f9501261e9406c92028f330d3c3cc94491f3d0ca604f806f1a5e0ca245ac4a3059a0b4c25486d10ed6492433e420f895a128c45a863c83c305b41fc807b03c2368c1078cad19b636dc5b9809f119626fa66dccad03c2368c10783f920ad316e93091dd24ad2dce0f08b47895a128c06783f0937f4d1c6de48cb8ad6370425684a31ca222d606583f0841f0de46d341e183c2083c6cf41e183c201c419e80b107b635cc02a816d07f201ec45a8dab073a329c6db8d39100232b497b48b583c201d446541e1867a02c41ed816d023604740148d9f041e078445a48cb821a34aa45bc3bd198922d66d59075289d07866b982cd05a64884459839d1b7a0a546958277137d02c60588d9f03c2083e1c28da683c302c40b6807b03c202c41078da3001e027c015816d07f201ec6b983551b6e464c0678ce486ab15bc007809f05ae0b341aa83eb0425083e007809f016201ec0b683f900ae07846b9820f0ad60d540fb88b483c315c40d589a31b8102c6007816d05ae0b34058857103c222dc10c81ab02fd22de007861b819e027a0f0c07b02da02c42b884a3095a003c04f8355042207841f840b181620784007809f00f605b41fc82d7059a186c2b583550fef031c109461b9aee35ec1b9802b0653415c6c740b1801e027c0f0832928d601ec0b6854700f20fe430d83a70b8a196c2b5815101610ca602a81e1001e027c015807b02da0fe4194861b0ad60d540fb87f7116a380c2b39092916b15a48e047f780f60fe40f0816d0652186c32d856b0026151c00a85c5001e027c05882c709364fdc91a461b8056015404187bb107e496c06f8d571bf516062b5944486530ca41b983851bd50ca6a388dc483c3003c04f816d00f612b4251856f065207841ce94450525078602a856f0092011c015800f00f60fe491481e10b02341c0418cc10f7a1eec0e591e5107e487c06f83bd276634822c0d22900aa012401583f900f6020c3de87bb23ca20fc06f858120d249846ac8e2f077a33040e593b28b0301241fc807b09f215140b48d6503ee0d5600980150a8e0b1c24d85c50cb614bc31e93030163181c0588608865301ec0b6832906aa144e254849b001e027c225c04708510d562a381e8865305b4007809f008e4e7a149c0cf07e907a60d5907e83c334440878e1f1b9905b603c816d101605b46e883851c1d05b61fc816d0526361c1948df303c215a445b41e182da0a4c6c38055116a374401983f900f607840418d5d0f7a153c0f4815b23ca099c9808e42865305b41498d8700aa22d46d78dd100660fe403d811d0652003c03881e119ee020c6ae87bd0f7607a48f2883f01663f7c1de933c86530cf40b688b5023604741948d5d069704cc024802886530a4c0b68d8707f201546e8803301061ef48f29036852705b445a8329067a0f6c149805323f10a4e0b688b51ba20ca419e83db009235742a282928653374401983f900f604746f98057065235740f4804901660ef45b943299ba2151402b829380660fe472b41e19ba2151401983f9023a020c66087bd0396479494080b282db07840b680331b9105b60f0816d1b9107fe02a834882db0fe40b6853703c2144c29b8f9b010607fc1f58e172612369a0ffc05119e107860b688b507f22d1c465800f008e01240f081ff0ca60a4c1f5834b0a6e3e6c98492f30b26359469085590dee397c14692ab03ee0ca4423884d10321ebc11a814306321fda194d30926020ca472d858108950d2e68881091aa10a4e3298049008e0cf41fc807b052635346888ce90a72014404187bd25ca484445281430b1e09342ac85571bba37841aa8dd88527194c1fc834b109a47943e188a101064bcc02880530ab2336c681829325990d562e286730a9a4a220ffc8b5168e0fe46cf9481019e33940288e5683c322d44658047001e2d1c0b683f903c2020c02a80531a1634a4a29861a83c322d4465804900262d1c0b6809d07f24b944528ced03fe01540f041ffa5ca22943de91e5067a0fe403d8d731aee347c32985c50aea4c049798d930ab215346cb86730a5d078629c83f90f7a48440a1889b05d24b9445287bb107e0d540f0874918b6191c0dd81ff057d33b66a68d491a8a14dc329855d0b1d232e5a3816d067a0fe408d811d07b633b41de8d331b36020c3de87bb23ca20fc71392551a9a35dc09988cb005201c46744d9b823604740278055005204cc6a24d33916a2d1c676816d067a0f6c1fc8d33077a0fe43de92e523ca2294713925506aa35da676c16d067a0f6c5a388b507f2047405981cb19da226c3fa92e51a67020c02a8051019e3382676c07b023a02cc0f481cb067a0f6c1fc8d491a8a194c02a855d1952020c6b287bb25ca20fc45288cb25e633b25a3c8b500f600ac0198031005e2d1a676c3eb19d12d1e5a38d4c82db22d41fc807b275638fc0b6802b006600bc6e48653291e2d1e688854f03d209940ad416d82da366c6f5416d968e0fe40b687bd0106015c02880cf19d905b61fc807b095a128c24d84a9023a) (ReplayFast.packedGroup 6 0x1b9c6ac4daf898a0f5a45cd1c511720b726d5d1b90645368e31484dd062a4f4c3b74d9f847e0b726cdc33d0749365e35885529b27145428886f09a5334a41374d8f91561fc26c3c2dd238a070c2974cdd867e33726b9c2f91ae535fe0a781ee8cf319e42974b7396e6469a6bdc1bf05f200bc8d881ea840f0af41034d77829a07ba6b9c1ed1ad7095c16e4d658d1e230c43f4d5d8c6e14ba6acc6e30a5d354677f81ee9a9b104c2134d45860246ea69fc7b9063d34f646780e50cfe10b269cc4a507ad34ce2ed93fa9a57055c02283ae9a530b440f9461f8c3e18942974d2189b20fd268fc1bf03d9188631086270a5d30ae1b68c2a9a37018c9c24d178e6648ba68ac4d518b90f6e1bb83da9a23016c8f14d0b8aba485a609c3771825341e0c78f4c9a07156c7af432d87060cb261ec383187933fe18593c89007155c40144ad8a6a12b2225c543089513e627c8db299ef015c9054cf585d64a4a142c197050933c6036810099db00fc7804ce980b63f7a672c2ef191d31fe1848c7e99c313549c44cdb89aa3192352c2fb0d492be61798af88daf137436b4ccd89824d9a65ec03f243d32e60318f9e995b1544a1c4ca787124d3a651c067256d327e0c7930a913b018444e478d85ee1e323e8c1b30fa1325e03b9072992712cc1ff84e4991f12eca1b4c8789760c7c8dc9436990712dc175846f09c64784a174c7f89a2462a63dc4d1060a1af4a07832298ef135c18a876a98e7133c2714c6f8d5210aa635c7811aa9319e26684b709c5319626084f698c30b2c16081ec98bb0fd424b84f698b7089c46f4c2989c648b43ad4ba986263f32352c6a50e992dce16882c3028e07b25a3c215043202549864af9897a049236bc6350dae1d9a4dfc1250fd623a43a1494f88ea13da465c06f255522de2e8866885731b5c9af427f8a9a510213ec27f057209f23a4c0550e9122d68f2934a900714cc40148af898a0ec47b047158ada1c542dd48a781f22aaa3ccc47108de11ac614434b823604741a54513889a1bba256c5590df21642225c24d02850f6e0318c1286ab47948ef41e1807e229a0b6d36102d100be01781e10f3222bc63d844b00f605b41ed835520ea51da1aac4ad09460d541fa43db83c200bc3cc88af18f60cf428983da915f05b4457444b8f3200bc63f816d18c207846418c7307f2321c329838d089631ec02e855b25223e8463b444b83c200bc3cc8c8318fe321c1c68c7302da31841fc833d08960f6c6378c3d18ed112e64f849b0952112a0b6c02f0f3205b2405c80b1bde37ac1c08dc49017202c6e683751b91202e1b7836d1c15083e2a2820e83c307843ccc8b700d634d22c0c0af0c0d078601783f90b020dac45b8c77073a321c19e879907b6327c0238c6518e631fc32981e1197a323a0f0c02f193e22dc19e83f90b021e641ed80ad023601dc09a93c300f60dac63b839d190e14dc015804718ca012463581e1192615342e28dff0c151e6663b839d190e14dc6398c7f0ca60dac637855d187a4bcc630889f107e0fac0388c6f0aba0dac639811b191e0d240fd805f02ce0d6c9b48c668b0300bc64f807b0b02321c405879918d5202e0178c9f019e00bc03d88b70b02321c6398c9f095a128c630880b1a2a0fd2405c8b318ce016403d8c77007e151419e83f9039602ac92b83db0fda31bc41f8fdf01be159c6478c97194e48822c0c80b005e327c45b807b116a321c06784ad0946232c2c083f491973184639833d095a0b5c08d84a3059a04741ed8c6f042607e44ce8029194e0fd245ac02f193e31fc63b8c73116e0cf41fc8653116a0f6c63780cf187a318245ac537001e22d445093090b1e323c2ac92ef089a325a45bcc5d005e2d1c64f48b5a3ca14dc015936e89f32ea46f583711b910ca60078041013d083e01f8c5a83c34c041268f5c82db033c64f415188ee3a1a058c03f0a8a495a017c07b02da00bc058946b06d6151c0a8865b0ad61cac2da4151a75602c6058816d00f612b416b84a3059a0cf41ed8151013e01c410984f907e90546067802f06d601ec19e80b107b605b42b7854705ae128c16682131a2e171432d84f90c7a16d4914872524421daa017c151168e00ba0a8c02f019e0cf405883db02a201540288ce082a30b3419e80b107b60b5c10981e1023a046c45a8029026634f495c802f02da01ec1fc820f0cb605446748d771a9a07e4018899d129e020c1ad85b30f76379441f8e871fbe159c6f0415182660cf405883db03c20fe401980830f7a1eec8f2883f065205441de921f24c22be47a0415187f202c419e83db02da01ec09983290066020c3dd883f059a0b5c109856f03c2151c08e80b30c0e072c0a88cc106b62be44a7816902ca16cc2b382710de235aa194c11d1a8a0ca445b8cc0916b00bc0b6807b067a02c41ed81e107f20b5c166804f00e2084c27c820f0f3306c46ea44f9803615bc19e85470b8a196c31e852f06be22d42da420f89f2083c6e48d7f0066516a27cc11d1aca37640188cc10106072c3de80b323ca489a107c11d0c96083c0e580b3077a0ca406f8f530ff90ca66a28d770062517c90f420f995235146608d76805f346c1fc81e1005e027c92c804f0036007403d816d0a8e32e401680830f7620fc81a806f1af6037c6fd85c50cb615ac303820f0a5d00be0b68329005a00bc27c8cf5231a)))) (q (q (ReplayFast.packedGroup 6 0x6ec26394050e9e174433f880f03b10af615e8a94903b0bcc3f1919715f2380c04e91d4857b0af426e83110ed6355431a862f053a0aa440e82f7125a24c4a3748d38d0e234a15ec2bd152920765538ae723962ba215ecaeb055252b4a5782f704720c2439982a915ce0bac40e86bf11d60af44168a810eb206e418780c7240d52be573945915d152b614e8aa6903b1f8440e82eb01d633d412984b10cfe1d3a8d2d1a5154d1fde0b787f697d32fa409e8b84a95706fca54c2dd0502084aa53d3ef154d47362a391cca94b15443594245853a0a8c12254a38c9a43ba33cd1b30cf212ba99dc139004a006c08082948d431804350874c840f057c103933aa51744140af928aa337466c382425194a6094457354a18322427a96cd2d924d215243a6475f86121d7a87fd0ff27e21d32a4fc2f70e355276102909ea93711e4396549985c20c82936c3c11845315e20b84ae98871b4c20b8458970f1b4c36e85ea901b15e493647a783760ba43d34249901a1e9c12481d8970747342e2944c96eb2dd46228b870bbe315a5bacb830bb62dd25c1cc431705525e6d58cf4a92b0bf416e54938a9e181a8eac5d103dd19ee8ea8cf4883319ec20c82448863124c21853c9860a4f22169c2d31ea9524617a85fb0f16523e26391e6a34b08e48d245b38b6612141d7548d85c251e23afc4d10ebd522e308845ca91308e415e548386b60eb2a40c2ed1a6551fe8448cf48e37131c38d544d8a2218f2951c0f92545469607582eb097a51348d242bd8e661afc15e5479860a0c7aa3bc83511d64d427afc4c91ebd51ce2e89404a8e306e40ae82129ebf17fc350874a8d130c547af40b789921d443a785ed0bfe02da341c6830d12143a9f2c56f0a5d37be351874a991f4f946f78c8ea8df131c91a546d8ba2131ca02546b862a1b6c3be876aa6bf4d7c3f2531d813a4c72a2cd45928a94a8e18486cd254631fa3abc6130d6a1d5a77dc54d1df551a60758252a8cf090416e546583da01242a58158a8c72a548de8ae6a12703ac849545f8a9210b2a2ec54b03dd516e8fa84a5249551663f588e92379515625e8cf4a8a720dc7d051c785e612f43f19197238d514611c88ef11e2207c41587b304a609ec0858702a89f010c078544d8fca1fac41088e9049e1d0c09d85d103d9512628886b2a38f2be48e38742a88b1524359543f813a0f7a8fcc8e7064a33d2353c6a70a5d357625e82f323f22be2349c1f103da012412c468d8682109a27ec69309fa1a32318c6311ab950e63bb8106a86f0bec3579411898e1d4aa07c0ef23e9500e31693889887178c6215401876218ec1fa53fb86c20eb27efc35b09b23f7a9fcc613042d4fbe07c8adaa7db500410b53d588ee10448fa53cd8a9a18229e4ce3f0eb94dee09b813504290326064937aa7570edc7b053a589b61dba3afc6cd0ebd4e7e31986390a5d4e6e2088477098a109a9c8c5470b6e146c3045385a6f201cc109537b842e50940bb80289b3f1ce46cf53798432084c9bbc57726a54db697988b5916a22829b4c331112121de34087a0887b21dc21e5367883212ba9b0c2e306414d7e3ed8114a67f0fd41f983b7267d27fe4ff8a0100514d3e46e8742a68f0c549f7533d80ea0412955c3b125554ce6450858ca65f1e2c44841dd9bde077298ec5d107bd4c361828320a617058c0b093d4857b0c1c4758827057a20b2981c47923314bde8d188cea5d70f0465e52b98af21bb28fcc7eb23f14a4e1889292a5570fd431285e907ad4a86253849908514a4e3c08e56a3bb15ac8ee5089a3720c7a74ed08902313a2e745904326f63a72745ce8b0322065c815528ba726427a943c8ab11454a06032806904250976168825d03d949d639a82f91ae607b424d82670ea53d4e1838f52a45f034c8f8ce9f213e0624826425785f2095c8f84e8b9d06062c745507585f2053483a52298eee2242913c5770c7948862b885b6a43f0bcc8d24dd986ba0fca34cc4170da61a646ec4dbd8bd636f429752179da60654744520b86e23aba901ce931d3e063c7694e1f85e6387a83fc09d20fd26fe17984bd137d47e64748744a3e3078c16e51ef8cbe0fca8f1d1c92349477e93485b723bb15b43b751c1a32e233a8d8c35b09b20fba8d3c2d103d53e7e9508f9ea31716dc934856d0ed144d61859350a1270bcc89a91a4a0ff0c9457c5075808207aa839d39328161da2834c06926a5415e35a86130eb1413e18a8e569f9b4e4c7e6503789720f1c3a14fdfa41a116a7e6c50d28060fca7d0c301063d36ce0728db29f3f03e4366827c9f374a2c3474f9585ce1d027afc6e90edd3d76314876e8d4b17ec3c186a49ea71afc9f642bd857a1d627a6c15f03353d060a381ee9e030d741d34e5f838e36f272dc35b074d395e3148e0e9ca313749c44e438bf21d4271fcd3f11ed38be1ad83f29c4f16bc3324db7827236da70fd1970fc612f457c8743013a17447ec4e178e76070c16e4e0f89ba1db2701c4bd0e850af615e820104f1032606580c89bff046c11e91a69bf712f417981232392233a6f9d4111bdf20443f34deb8ce21be43d54d978b46053c6cb4de18cfe1c0a6eec31526f122e616882c505ae22e26ecc23f0cf91eae3d59354944f262c4c6852e944b2894513852e96eb17745ba4dbd876e173a6dbc23d005134e62628d39084d36ce33f826e9ab3) (q (ReplayFast.packedGroup 6 0x54de39c87370dd61bb4219827124d527be35e8e68938727bc35f89c2a4d749ac94753e58e761ce419e93e4aa6b0fac64852e986fe015c97455338a6e0e2c9ac55318e7612ac16d84a10932378c6e3952f867a2032a96c3cb24c154ae37b924f19092e8622686f4973f496c3e04b9d973e2e7435e8ba0aa5354a46e783831c1954a61c3838d1b95549ea9383770706371aa93cded06e2372aa92c499094e5472a91cdb92a43191c6d4551f8a760f041a2551d8aa2109aa8dc55b0aba35f2a8ccdf51ba60dcc64451ab8a6e14d46ef440d878214f48d5840c912b15a40c38ce9112a02c2a8bc18f00c605b2a8ac1d324ad544e02d818f03f205b277cc1d31df154461ff85db1a19543e2b58577036d54362ae8590a9db0db41e0853d25220004930470b8e160a22991c4c5264610ba0b6c55d02d90ade18284b529d90826181822706420adc104550b8c2a345aa84c2f5238d4f8617d84c327c134061d88d009c9b151472655078076150c0a2550380ce4f1a3fecce9288647b43fe514faa06452488b8381229d540ea8395032259541e1a783752a0d4d8e0189362a8af01540c68082a51f15a494748c9879600e4a2b88c8aa0f44941b79148aa0b194487a550386da459a71fce3f279d540625f8426a9ff129424b8426a9fb12fc213849d893a13daa7dc0d307bd05fe034817ea9f312946d754f7815e07baa7ac2f70e9953ce23784e6a33312fc23a91989a530be40a38d28a9e302041cd54ef91124c763f1919715f24c747b152a384724a8a9b0c22d26c153b61738c731a7f34fc44953b185ce08b42ee93b126c153ae3c39404a9d317e425854e5a9ca0c7aa73c2f70f16390aa72c98b1079527e3c3949ea9c70c5c3b444b18f0612c21d9c5ed07651aae2ff86ab0ea55386170831e80df01bc90054afa95e0fcaa6fc30b185138ae02e8e2a987b063c61e4b6585ca2d92350c2fd0d41112e01d844aa85f0baca174e5f8c66397aa6ec2d7005e174416381f0a9b700c400442bf83220afa427c063109d2d1e9bd8b46a7a301649e848e585ce2392a0bc4d9282d1f261b687c8a56f01b495b4d0d896a3432a63c2e5298d53660ca8187216952ae26794ab09c5535e22794b4a34b13648d254d59d4a0e0c76554d388de119c5bf54d188de29baa67c2ff05b92d961778b64a99b2a7c63f8abea99717f47d154c9802e003c05954c7a1120492a62c4cf099a2b8aa61d0cf1d320dcc86c54c189420fc2a5fd1c9113152f664b83f2a977128425583f4a973222427254b789b2116aa5ac07506d152ce2be852ea96311bc2368c38a95f34841b448cd919a11626dec52f038636f2a56c2fb0ea552ae9c08886a953133c9e7523f899e0c1491f539582664e52a39c3051a2d51be19e9207894212ac1f74b6585e62d9211ec415047908fe11f9206a8c70e2c88c4c8785de321aa1dc5fb286d4fce1728124a72b04dc0f6530d85ce4c329a3c54f0c1d4b6663a92c5821a34b2945c5d1005d323e64790e6a4fb074c0e88f2c84bb0be412e479786621e5a356c2fb0d5a1d4a5f4c49317d130a62678c28a48313241eb414b829601323eacce514c502b60568028847b08f43ea441f8a9e107a91bc5112875481e34f8f54a31f11bc233846d185909b6214826d084d1086210918e9b0f0be46c351e38fc604928eac7e319c9473e89e915f06fe3af28e5c2f924f946969ca83eea1ff0b041374d6b89be1e04095425f84be35aa7f9c73704764902786c46f08da2c7a701c5570b1d37be16882c504dd323e78583cb219d30768d1832297d3125c1f74b89a16607ec8b14b859e1a075c8204b4b8c5213740328cdd005128a65148a45043e290a514c223045229724c6cff31d3604247d8498b90ce139a496c46f0e09234e233846f1839203e294851f0de11a9e34b86a68fd30fd42578413273d19de67291b926c118e626384dd246e1d2c8f39245058218d43b644b1898e37ba1fcc7e919fd0af605185df191d094654a83f9020e0af4188825115ca13743b582af258a086ca538a53150208947fd425187f213749a388451aaa18bc31a83110ed61ad412882f5125a24c456d8ae708d6234c258425195ca0af41fc84dd268e18e417b8a6b04a22ba231cc2bd07f213746aa862f0c6a2b949a3892d126229ac12884b18cf62ba21fcca9507f22baa24dc07308b50fe631c82f509622b9424d82bd13161cd41fc898d101e0c3c06381bf05ba4de4109801926fa19dc836874e931b126c553498b85ea2a9c40781bf234a2ba2407ca81044a1854945463989622b9424d82bd0c720bdc38d82ae8c73472c53544b1857a294a24dca9515d60c348ea873505ee12c415e8ae5053e294c1fc849b0c7216145c28a808937031ca5543f9893651cc1fc4639853e2b9a258c2bd23aa0bdc87f830d053e2b941758a531452262c5c4813d239e03ac258880f0a8e2f242db80c70c71262e2c28b85178a26344c58b4b018e18e48f1898b131a0864319867a978b04f4115904c970b1854112910525b243ea514c2eb061a0bdc14f8735145628a45c28be901d608ac4078d49178a031c70151e3838e19ea8e5c13d0456472a8eac29f05d62ba4a3180eb23c5472e82693f327e24b041ef8b749c0752a40e386390cf7131c922874e8c7305e431c821689630bdc07582eb0e9a501433f84b10cf60952407c2f7043a) (ReplayFast.packedGroup 6 0x25ac6e985330ab637c46e5864d0b1e227c95c834f035e12ac25087350e6e15eca998d790d8f080c1f8415192d60d146e985330ab637c46e5864d0b1e227c92d92b9035e1cd439b81511bc6227469895330af635e42bb832e8af7496c41f8337026240fc94786c70d9a1e845a185d7165d05461a2896b1ba614cc6e5873b0e7204cc0a8852f0af615cc6bc83db1bb505461a7896b074a0d146e98dcb0c9a17440d7873912ce19b4333871102a125ae1a292b91be206bc39d87390e6a04cc2a58b2b164a25ac6f1856d0a5e25bc4af85db12cd2cae1a7873b0e72256c297856b240d25ae2a583451b9606bc39d873902662cac4b586511b412cae0d78df1068a152c5928dcb0e6e1bdc6d086511682488435f86bd24d635e2592c34f1bd2197c903496b92d6259c9388b3e92d716b42cc896b0a5d0d169ac81af2a564c542538499084e4ae46f887390e6a1cdc8c6953b1a0617441e08b19165e0d142428477090247945958b2511421af4a598e4b1c8e1e4c7438666a967156c32692f29a0706bc98a918d2a7637c4942854f1c7a36d468188a1113e479492d94b2aa7714dc2a08e44a6b354ac9ac918d1c214d66a958da92a7e38542ad81af262a38742a08df10c9e163c45091e526b254b4a9d8c80aa7f06bc2a79284aa77034c65f552d807254b2a9ac6070cb6481aa99c34f240d54ae24c84a7085e1c8e39192a09b3716b46cd5519a4b61cec39c895b0a5e15ec6ab8d78a9674dbc00087c08de71ca43795319831a36c2460c8c11ba5318e39c87370af60a3437648c1a6aa210c92d88c10af6355c6c448c18e721cdc37586ed08660a349478d888d1714dc33886f90b1622848f288c12a664dbc1a2868b18c63232942c04b250938ce37c93191c65529672586f91cc92efe5df9319835e4c5495052d79b3a06346e152718b3a14ba6f8cdf124e24b5c1bc83731b954b5e640836d18f149c66f8927118fa371c1c28deca57306bc255849907b237541eb4df19be20194250927109560fc2818d5271ba60db47084df186d606bc8184dcf9b9e4ae46f8836d1c194ae61c0836f1bd9373e6e38dcb06ea373a938c36b24e24b5c95c4153835e0b64164815302b2153c0f852d7835e4b5a938d27120ee374c93883911b95483e37b86f9241e377a320c5c30c82179295cd27118f149ee324818f00b632a2938d27107060e2c1b581af25ae3202938c1af20ee5464644836b25ad41de099854b27c92e8639c87370af22e827abc64d0b1e22848f28d951a2604246984d9580664b4a634c73b0e720cf4a5941af834606ba631c5d7000a4dca3ddc6530c8e36e2289c7390e6e15ec37541af835e06143dd85131aea31c46bc8b9f1afa31a445091e518c531a629b8d031b01318e28987bb035e31c4a998d78973f0e2c5cf8d850e4636546098d99100212b2609c7390e6e1c64a524b9f867a0e2c39d84ab05b6128424c8133173e3664406854f0aa236346ca864f194e1bfc93d4bd19142164a5cfc38b0a6e521c400c8a123ca54ca289c7bb035e20042899271100206bc3dd8c13113e144c63e8063173d144e40081af18ea1eec609889f107e327c63183eb100206bc6488c9d035e200463a81851826227c41f80df0002144c5e888a123ca1c7464a930118f12f4640081af0f76144c5e88c850e523272289d20f0a262efa5e8c38d19012efe24c84a7084d1e8e39c87372571144e3dd81af100206142ae8c751826227c41f8c9f18c64c647ab925b0a2632649788c69177e31f403187a320ed2efe22783eb18ea0b641678737042a32440fd8bd10d9a2efa98cc167207e07eca9a8c7c9eaf304c44f883f035e200463a87bb030a1bdc9078c950df21bfc64c8c850a27144c138828f259231a2289c7390e6e144c45e8c7d1eae3242609c1af1002304c63c5271a4e23202907c7390e6a54ea609c1af100231d43dd855d030a14dc6098c95241e16441c18c80a41f06149078c850e721cdc37b86f91932327498c837118fa52962bc844d0dd54c660c287390e6a1cdc97993090c7e32443ca829d1179483e37f924e982720043dd855d035e061439c873504ce5294391952a9003304c41f889f10024b943fd91e50f76061498c920eaa7b377c37f8dcea6331ce439a8267294a1c74a998de8a5eb380437c8e04a41f46ac90783910716372a907c55d0b1e483c6d086531b95483e02a9318982701543dd818518260e441bf8da9193e037c8e9ce191bda0fac67947238e721cd413387232949304e3dd81850e721cd46098267294a1c746f4803323a5304e0c287bb1826483c97a8055030a1eec609889f01be327c6ed8ceb07d616546e352f5830a1eec609920f114247948d59358a41f46ac0c2805501be157495482710b1e164432986f71c3a12b4907803328ae4bd43de520f8e721cdc6f188bd1bb5304e2ae8055255209c439c87371b4200cc29b91d31b76483c2c884ad0dee1bfc6df8dad0dda144c6098da4a41f14dc90751d38a6e1ce439a8267294a1bdc9b791d32a19304e29a84ad1b7e15cc6dc8c131b51225e2c7889728ad54ee13394a48de70cc43794e558aea37d23ddc1b11b1206bc6448db11ba600cc72a951928ae0cf40d78c8900aa061439d873902661ef43dd91e5107e037c72085750a5e14c49ac5519870a384272acc891ba636246d88df52a323952a9cc6451951))) (q (ReplayFast.packedGroup 6 0x174424c84a71b42199c1e08c23073e109a391c0050c86184c2e8833d257237c439d8739026614bc6d0866707820d746114641808a06bc0ab81cb0a6600140018df102661c8ca988cb7241e0f1c40192870c811c8e02281af02ae072c250833d0266126439d84ab05b620342ab853300d600146f883c10c8222b445492131142067c969921519ae00f437e8e33194a0e7c9e346cf800a190c2e88dd3078236c430992b91be21264253866718460e7ca8e8df12572308c30981af059e04cc6348d2b1b1216fc0fd8bb48a071c9c2db44fd8aaa15ac2b685711bfa38146be85c30ce204c43d04407a3ca1bfc450880284cb099482c436183ee07ec7338c7082cf4a0ca2b4065831a01548479456800b000c6f881af0e760b64255873905b6128416784990e6a1cdc09992b91bda372c19e90771c2201940028e150a9e181c2f58c69101a36a42aa85751b0208547108e19031e07ec9848b0d160e227c1b0883f16161b340b34005800637b483b8e1102a238740038dcb0a6e37c40d784071b024df403b8f5104e20a3469b8e210ce215640028e19040636a4679864f00b2162c44f88a5118e4b94367843308724bbc706839f190200cc0cc8082800b15643388537066a170c40188a123ca4dcc002936e880f000c6f690771c22054470e80071b9641dc70885371be2101c45091e52a5a32fc6d4864f2a26033c67944078aba162c3278da882a306bc98a872280cb000c6f690771c224ae40328cbf02a638540a888c11c39054e39d8735268d05460038dcb079619fc24c84a71c4a0544394842682a32de40ea8da880cb000c6f690771c22372c95c8df1035e375402492c11c2a055c12385511c3a001c1328d1926aa1eac03288490ce2230c7108e2509fa1c4c2ed85dd16f1019629b93550f564794281905c800f1be437f8e2118263832001c15100ca000c2038e110f9238740038df1035e37542a78da90332063c6408d81008a4c4c94281531c42256c68c4007800638542038e11164a38642e1815100ca1f2470e85370ab60cdc6f88da90332063c6408d812626388433886f91006228444f91e526e6496c9aa800706ae22748288d19086634dc95b8cf2964b000c70a815100ca101c70887c91c3a14dc2ad8df1035e36a40cc818f0c9e32046c093130aee388419786f91a6e162c983889c8f931f246d448c1835e32b23e4c19924663202203c34f240e000c1a784070cbe3892203c73b0ad612ac25087370f91000e032815125720d3c6f881af0e7612ac39c84a10e6e04cca9984070a9615ac29780151faa140400187c98c7a15ee06383f080070b64164863f0cbe07c42bd83c11b86000c682820325ae033464e457b9b6a15ec1018d8d031a033464645018e761cd432d8606880f01940d7840707820f0c2808e3d1baa331a280d53300ca101c1e18b7a880f54cc03292b9069e37c40d7850112ce101c71e83451b6202d43288c23075203347258cc716862d022f2c7290f29101e95c850112ce54cc032834f1be206bc1a28203167e067c421884724b621bc6ab84070c9a3632280d533035e23042808dd5198e2c9459f8ca08a03230431f953300ca05446f881af19c638f46d88cc7000633e41018d89031a033464440038a7a017420387c910da21ac00188a923ca496c3e594ed0176140410e85e499c754cc4608b7b869e12ac25083f1167f05440d78203167e2dec6ba8199019a31c25bdc1510322063c0668c74967f32cc0c78cae964b0d3c25584a11c752306a99806502a223045bd866d0c7e2cfc6f881af0e7236d46d88ce70a7a54b4592820310861bdc6ba925b03224a3c63a843324663a1c9394b7b9182019431f8b3f2a664ae46f881af0cda2d049998b438dee027416c82c903e21ce439b8e3d19f214f4a9681d50406210c5bd8d8924b64a3c21986bd1d0e391a5a0c09d05b20b240f8834f164a38f40ea8b7916ce1ca41d248c180ca18fca998df10cba23047258b258ab614dc84248c18a9e54cc0a881af164a36744608191263123066ce81511b86063c64486f702a237c40d7818f24664a1472294a51a3a23047234b3f80ba30aa595ccf919ce063c6714b25869e25be25584a10d8d259e39d87352925256e1238dea80cb4ae41a7873b0e6a01946e9854b12b654d46eb495baa6615ec2e880651ba6152c0d7873b05b21ce416481330ad614bc00a815703e206bc1018d7902a236840c680cd18f115ee1a7834589565302032cdcb02a237c42ad806519d6259c42b88a51b4237c40d78199031e194c63c8d79246601a496791ab1bc6483c2c540658ab6372c0a88df1035e36840cc818f0ca631e46bc806524664b3c8d58de3241e162c44f925b24be227421984471a6105466f881af068a372c0a88d13262a15ec6e9855b2356256c65b8dd51bae19342c7889f24b6259c4b5c0cf19d5259e02e87c092b702741a281511a26012c13281528af70d1495c873b0e6a152c4b58dd7164a181a0a8c34525721cec39a81511bae153c30395330cba37a20a8c0e5068a372c95c8df1035e1cec39c87350e6e04cc2e8896b1ba6156c299864d0b1e227c0a8895b163a199c4b395192512378c2bd8d7892cf1264253926482a30d144b58dd30a66156c6f88dcb0c9a163c44f883f069e1ce439b83a50752054428889671bc64c4c6bc9537207e11fc8f94967868a) (q (ReplayFast.packedGroup 6 0x1efe06987239e5200240e890e28e1315641c385370dfa1f1a2e4c5c50b920862379c5110a36182a363c069278d1a2e02883910105190602b80310fdd170629c858e8b170bc42ee84b50e850a26384854d0e8e0a22299c1d1006e0f1c0a09253288513f61e185c086c30754a9c4349869229542c18a568693161c2c48aec84cb0db49ad92ea846b1714a26860683ff1b7422c41af85e646ec7b141679b4a36fc21a8dac82a3018c338932d25321a3a032c4f50de5001602a818d2a71000e099815100ca31a4298800320ee0d840028df102ce374c6d8803307824984328929c82cf04cc0a8806518d2154429881af1cce07dc9be800306c2001495c8df10e6a1cdc32681671b2a479445081ff1b760a346df85590df2162a0ffcd9523ca22844238819078200cc3268199046a2cbc5968593081a11bc15b4167800a0d846d0819900061934099815100ca31a429881af1cce07dc9be8df11ea20a346f1920f0ab220247ab81cb04c90196001815120ee0d840028df100ca193429981671b4235e4a89805519d60d241f58dda82cf00140018df106c2054483b80650c9a36548f288a11a1635d40cc8b9e80cb374c6d88d89006614f41e0816724c1000e0a8907706c200146f880031bae38f4019853700ca36346da815383221574329889680cb000c09987390e76054419e80651c9e15d429785511ca60d846eb803320ee38f40028df1035e399c10181f709fa36d467e865300a2020c3de87bf25ca479440c88a5194e08d42568e2d06324cd40e44065800605440d782d9059e184c0328d8d25f6399a032c0031bae054483b8e3d0a6e0d846f88055069236d2001c06502a241dc19e8361000a4ae46f881af0e7204cc6ea854f12ce054c2f58c690aea000c1e18cc7199e32cc657853703fd000e09981510a9e31a483b8361000637c46e987232a6236846bc920f00aa2382032c151257206bc16c82cf026601946eb87230a9e184c6348da109fa08546bc81fb161101960a89077067a0d8495c8df10e7204cc01986411c7a153c4b381530bd631a46d885550aea362472081fb00c919061b0803300f2054483b80050c820ebc95c8df1035e1cdc29b92551086479441f88a109fa2cbc3458967101a18fc701468b8a6e13f40a883611be21a2c6c6855d00aa543495482710d7e2e840e4468b89fa05446f8813318d2154472984ad18260722320d2b91be206bc58c84fd89fa054483b8361026636c46da81910a9e31a46ba44fd82a241dc19e836125721ce40998199031a38f46c4896702a615f42f5415186c201e400292b9000637c40d78dc709fa37d41d481511bf2375465d8da50786066458c41518006371c27e8df50a6e00141b0807907520cd495c8df1035e12ac25087350782365461389df1632210c8f28191114235f40a886c71c0237f42e1855710ee200a27ec3610006371c0198079000a4ae46f881af0e761ce4099854b0d1637e429e83c124c2211c45584fd039619046fe856b0f9214bc31f89e524d2382439283a68c83190c9c344fd8006371c002868b1bf20f041b080331be214f493088430a960cd40d7873b0e7204cc76a8fd5002a14bc27e82671c010d8600292b9000604cc1b0854b20ee371c320868b1bf20f0490387c98e761ce42b5852f140e197c704468b800641dc95c89670cc23822320c00306c241dc6d28005257218fc32889671bf10d86001836118fa00140018dc71bea1a2c6fc8df1035e36943208cbb0f9235f461e80cd19dd1f2690381af12dd1906326853711924c9c3208dfd040633ba345c0031b8e14dc00292b91be206bc6ea896702a632ec6d2863f039600e41e1819f108e47948f688a1288633bc32082031bfa155c2c5815126264bd2320cd7d2a361f221b0c005257206bc09983610c821a2c6468c791baa153c4b3880d18be31a463a863f0aae1f24638468b8d162efa406c33d000a4ae40d7873b0e7204cc6ea854f12ce31a4297863f0aaa15d46678db91b221f260c7832c8e470cf439d87390266375c6ed854f0aea14ba345c06b008a06bc345464186c20cf400292b91be206bc39d82d90e720b3c24c84a7026638f46e98c891baa153c6638c690a5e36c41e18d890aea390410a81fb174e0e7c0a8842686c337c41b086410e46374c0688cf901a636c49938cc68e4701ac02281af0e46376c34581330e721cec19e85752a4a14ba391c045035e1b3c09987232a4a31a2391c005078219342e8833d257206bc39d87390932129c09987230aea14bc2a8842700d61264253839f278e10ba3d5d51f0dfe479445092148e4736446dc8667031e2ca2367c06b0d170e7c047464186c20cf40028df1035e1cec39c81331912324463c85330aea0f042978551192a101c3208b6924291906644855d0ab231c464c8077259d101e37c86ff1932304c6424361880e31d4002840718f20f0419a8c890aae190c30985d1257237c40d782d9059e0d843338bb50f92085403892cf02a232643458c94880f001432186130ba24ae46f881af0d9e14cc39186670f560f044648c23073e1f240668641198615442038cd28f932ca430982d9059e08647338bb503fa2caa3d5c5330c86184c16c82cf0f56033410c8ceb1cce544c6bc47ab8ba20b6416481f1196e0f1c0ea8b768e47001495c8df10e4615443d54407880e547a3d5c6430c26) (ReplayFast.packedGroup 6 0x446c39285b51e7e198488f90cf223a15842e1836103aa428c77f800903de04bc29f8141144e264c3f684e70f42222434091c0873713e4892811106d6147c00e833f01a20e6c404865d295d20261cd84f9219e034478a912511c244740ea880909ce22243f19197119e19fc90f80e51401202617984bd13aa2324a2c8a2a873713e486780790222149428f85170a52202488e885d0fce1f8c42f88890735217690f80e509f2202488e811100f2433c42e88cf0cfe0344500c33d068241b421749d58a4a147c28b8529144e3d044dc485d8a4a147c28b852911c6239c42e886707370e6c273864f1449202639e85250a2e17443038f63077a239c43384e70e0113e6088873d0a4a145c19e833f09f2445c88689d5221e0e4475080d301a2433432988091402492c3034a01867a280432e911290130cf478991171b8a371c88883c7101128061b5851f003a0cfc30994ae93ab13e419e8111221a445c4ba8ea10a2e0dac28f87250b6a198479f91131402033c4ea4a01867a44448668dc51b8e007400a8f1307be0f1c0ea8005130e354485049d589f20cf488b851702220dac88687250a3e258e8f785b489f323840c2811106f20ddc27c8ead2266034c0d680d11e3a42ac86b8f7b0ad23b9a27cc11111c2258c1bb8379067a275427c8ea720620344498840107f62026088836b067a0cfc8368809282e04ac5038791090d275608888e112c60de41b5851f0a2e0cf439285b51e7e19844ba89d513bf033c1f949d59d520f7c73583c7124925d628b836b0a3e1c942da833d01a247ba4b1c37706f23a940da912692bf034c78b48e182220dac00e8015011e044419e895f11c2256e4ad8ea106ea3a8a4adc38106de3aba470c36b0a3e145c19e88e11d7a3a8c7648eaf06e2256a470c36b0a3e145c19e896306da0e0c7588ebb11c23aca4b1c36b0a3e145c19e8ead1d4a3a841bb88e11d4d257e088836b0a3e145c19e896312be22243e484e7070a0de41c89117221a238488747c987121f224afc1110fc6465c4ba8af91ec602742e883df0102257a4b1c1110102258a4bac11106d6147c28b833d12de1d8c3e4912522160dfc88c895ba83e238639285ba9183230490f48c98ef21e4451789d5060a51fa454d4bf19c921de26584e49067222427347ef844e48623cbc4bd10663d8a387c4f509d613c47118e25236514b606883a6822314b408888e1123914b608888a9126104462968111124a1c3c27384650fdd1c3e4ad811182221c3c44487638fc6465c57c83cb1ec51c3e296891d097a147c28b833d09ce139423284cb099e1c3c4a48763074e277c1d24763867a0cfc456470f899e1334265833d068224ac4ba8948822304442968763123a0cf41a0912522161e5c2429119074a1c3c8918435258628523cbc52d0222247425e879709ca222424288c88f2f0cf41a084cb099a133c495894908fe25d2088c52d0ec612f419f81110f2e2be43f387e30fd6219444488e909ca3d8c24785d1079e36bc5094797867e027443b87972496282a3cbc8770a5a44943b181110e7a28045188d6b0f2d21de29687630222247425e833d067e21dc46788e710ce139c272846509962c3c1d348778a5a1d8c08884bd067a287466e8be9099621dca5c4a1d8a5a449448e851f0a2e0cf450e8465074e0e9432f81b50b6d287629691250ec62474294911908ee2874743865f22461be488d4a1d8e7a2866198879c942753cc5054a0185e612f4a888d330bb6123c4194763a24a372c6e4875682231d8c48e833d14560e9c1d288c900f215fc3ec88d1022127ee072921e8ec7247423b852d0d1a0cf419f91250ec60fc46e48dcb004e0cfc67882911ffe3ee408480d11d451d8e19e910b142a009c00e8763224610ec0808ffe8ec7147c29487630dd51a3627a91248a5b2474296868d11c31204498468d8a5a119425e88e112de222434648e18a5a12f4470895b91121f8c8cb8af91ec602742e883df12492386232868d88ee1a32380ca01098a2022346c95b09c514b6454833d074a23842d6852d119223443ec857f074e01e451581118e02039490f811102321fac079846b11d2285446794350cfe124c3464701867a0d0421684290cfe124c38087070d6a11ac22c8a1491c30cf41d283a70a3e145c47089df811a16da470c52d067a0e94454873d0a4a147c28b8027003a00542948023144a1fbc30389ff118e176c39391368eaf13b427991b28a5b14b447087568a5b0cf41d384cb099e277c4a4852d067a009c00a833f00462d2c1f849df89960d0419e895b08b20e941d3851f0a2e023438b85b692b713344954757867a0e9425e84e30eae256c2d687ef13be119c4fd49df87fe119c50c495b8eae12f4271846f08ce28723abc4bd09c61d5c4ad496f85e6259e3f19197206e2be24adc33d074a0d043f7895b0b5a4b0c36c8a1307fe28da4adc95b07fe0cfc8d8846f147e18a4518495b88de282a3abc8c911de0cfc1a092c30eae46c2470c88911931f8c8cb8d3d243d231e1e183c1137d23068e48f62915b18a41f748a9868212fc45484290cfe03946fd48a98682540244bc73709ae46ca43bc3410fc6465c90f88cf01ca19fc217480da9de138a404c33f28460f642e88803813a26fa3f7c33f068213142138daf07b219fc2e8809d1ab91f2619e838f06fa442a3e3c7210d65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e432c8341098e4a2ca0246598412149428b86091372119432c84bf098a20cc49846598cb204a44984659841226e4232833f1b5e1962463c4dd004d196629285170c16501441945958b2a1fb44634209804e18ec01384a31262044449b89b90c26147c28b833d067e13741f882090b6a03445a5891c841324c408884dd0412119427384dd067e0cf41f8865901a22ed232cc88d0f6a15fc32a85d11f4624945928777019e28aa104c33f067a0fc4498846509ce22343da820901a22ed42bf8b7b0cb1082605a851f0a2e16d45d382091399225e11291be8af7130c44b44a3804e26e426b833f067a0fc400e80cf09e2027c44b4027804e147c292863d1372184c28b833d067e128c063906d07e20f641eb84d5015e1824a4f812a8947119419e833f018e41b41f883d909b2135404e80af126224f42518a231332319c17784b723c62222251c92b111e48b463343ed800607b2013c02716490a0620083fb140d0916a0e941a804f149428f857b09aa24c41f684a3092618f44dc86131962119448a87350a4a147c28b8027003a14a418782f7280a182c0df82dd04260a041229352922b24542598924922b252448a94aa933f0bec9ef457b8a3e149431e833f067a15ea1a0c33f06820a442108b08922b0c1448a42bd85de0af2409c4cf1291082644987b9110e204c4f58209133d26e64dc870f022224c25dfc4c90c112ed619e83a8974f03445a54ba185ce34ca5cfc7e3285d2dee49b8907044e2452088d2db0222527c4a14b4b867a2d2ca0f837116f30dfc7514b4b867a442c27c913e96870c640954b41805e4eb259fd1d511112cbe3b9904e965b17eca474b2b896a12cc507480f8f020c44635876909b6203a594d091220e061c8654b258222250a58cc0eb022922b619e833f09ba22b2587c0031df91d3617e85fb0e99261e2648986961b1ddc1284b0b8bf6347a383c8d70e0d28de1828a369613131c2174a3f8c5219a251bc2e128ee51e2518c33f0c0a02bc8ed4a2fa372048a515d12507963cc2513c2e71f4128968639101031a3b5a419c111141e149428b8015004602cc30789970146339478e8f3d0fc60f044194a1da3c2139a50ac9e50146260a509c9e507fe27aa505c30b295528061828c2893ab37a41b68e24932748b4270470f897e1c3a4c3c33f27791c3e4c3899309aa1c3c32f84f682b306cc0ac498789aa0ccc292851f067a0cfc4dc83f10e1e031c31e877b09ee03441d389869373264c28f8517067a16d42db808d074d26d626184d70eea13da4c9c33d074a262e199891c930f130c08889f292eb25d450385e3131d25d62ed85dd130d256e0ca81872179116e269845a91c3437c81e81d71e111c46187926e87370ef41a643338e22256c1cd833306d6238428f851712e91c461cd833306d6007400a836f07021c440474975836a1c9c2dd49638a7e54524adc33d229d238619e88e1221e0e3488548e186f60dd488d47fd89861f2626984f687370e6c3fe8333036a1f22464c0d11f05231e0e980b090bb074c44a480b81a63c821cdc33d221a1ff4199913d07060e6a3fec33306d6007400a808e8fa7074479a47c98f9244641b8915e8f930ddc1b691268eaf262c473433386661d5a3b1c03f1c991d5e19e87571d4a3ac41b68ebc8eaf0cf43ab8379070a44323abc33d22320dcc89e470f89aa3372088c11102821c06380833d067e0d043ab870f09ea13ac278836d1c0e38242574757867a1d8c40587568ec70cf46e74757867a1d5c8a74701867a0cfc1a08701229e13cc2768dcf101612ba380c4f509d613c46f48de523650506088833d11c2050419987010e220e041c681b5221d1c46199833d22160e1c0da913e8e030444199837506de0dec0da911a86671f2419e895a828323840c2811106d61cf428f8517067a0ccc0a08385118e0db41c187010e223aec75987250b6a3cfc31f86611d6e3a5c75a853d0ec63a1401f81d324ae363c9c34763867a0e141c1836d03623aca388c38306da06142928517067a034c068885d0ec606cc0d28f7f1e46455c85880931a2200e48a98711039607543e991508e2307e402d851f067a14a43fe94430ace1f148aa883f0ec21c440b2880984e21bb23b1c36d070620243b1885d867a43844ba90dc90130cf4832897520d51d8e06880d307060db40c2833d007e15140da8f7f1e46024c0e88e1b1a4d1c06199811102820e0c1b6838511c20cf4758839b836a452a0a0c33311c2044419e8141073644f41b983711d7a457c0d981ad001242cc87180d10f7e22547c1439b82220dac28f8517067a0e6c06984f9283e1c041b98ec90e4a16d406791ee8e03027457c87eb11d23d8c088836b01a6238428b833d22923abc3928f3f22861c04a618899000a06ac85644f98716482a1cdc8e10222149428f8517067a14a4380839b0fd623a47b188990ba20f2c5138f1f06e60dc40f78e6d03663caa1cdc8e1097a33d44dc8361854604aa0a0c18502220cf427388890fc6465c3b1921f15f2233c7b18035013a15042e883df069a21343d78141001251544da8147130e075486c94c306e206cc872433389f2449419e910b223204441b5851f0a2e0ccc06980cf1d460dfc88d872512c50cce27c8dc91b96449419e910b223223840c2811106d6149428f85170666007400a85291e2a0e6c751805706fe) (ReplayFast.packedGroup 6 0x91c72c863f1df524c639a873718761afc5ff492b800635c439d8735279a072c6768de8923b10e47048dc3002a0dfc2ad80031ae214e42bf8739123a4aec2e094a50c92193c730827f1cb124761bf80031ae2015c018932a918f24046e1891d1bd2231c712491d8872382448ac3711bd1240600189151ae110e60018d71087224047258915832a370a480c4391026061424c84a70ade140696e842e8873247464e8915000635c46f48545007e10e471c8dc31202392c4598d4300a6020c66087bd03a6479472c9261077a10e471c872b0ade1cec39a85470b6a07a4280860f0c7e367473081cb1951240648e8c9d1c4a370c48a80031ae237a42a2803f087238e44808e690ab2054c32992f31b3a229464b92e5089e020c0298d42923b24546f48e251b86231e0018d7109fa231a48acde9122a392c1c18e24922b37a448a8c9d070a389248ac56f087238e424c84a700d606d445ad3c725be10ba21cc9011cd2128416782d5094e11946f488b51a86117421c8c971b3a0a5413b8bf9070e0e24725826b193922d66f488b50702389245ac01500ea240473488b51c9615bc232873b0e72128424c891d0a5e13dc48a491d88ca12642538549084d22d60018d711bd2156437e8387116a493a48ac02512ae279c23789ed054203fa480cc130af21f3c6a189011c9638e448a81b5021a327248ac499094e241e96e84269203304c71c8901071a3892480c907193a4c4c6ce80031ae2062c29c89152a1a228490889011b8524560018d71120e32749898d9d031614e43e78d430dee1e8c13892c90ff6479466f8de8920f1f3c6a18c13021a38e2480d2b3118f034c66c48ad8ae61ce439b88bd0dea10cc1ab837b0e2e392a419c5110dd5204e6e18185000635c40c98187193a1b1c6ce480f882211d421347b186224e9238fc19503a2360a2f2c7350e6e17920edc13d03b502b600a80a901591b56114822f16ed196600a854f28810d2e00a834b013d15ee00892ca8a5b14b42bd8f2907823c5a2bdc3c707964462296d1611e6a0f0c894452985ca3e82292c89128761e6a28fc4b7004f31cc91d801c802b0054013812a8a2f0b9ca3c428189ae1d9a00ec2e528f1005628b851f004e24c4292881309ca221c4758281002a00744a48cff25aa241a292c8c7003a4fd2140c281126d147e01384b71261145e0138931050200545928a31120113ee23794de89c3133c67f434188de082219fc30b2a150cf67b7949d22090cce2d7866a83bf264c0ef4281964a524400a415b8eee3552011c0c7042d005600a801d067a008c27d41418b5a19aa011c01d067a277a00ac027126200742928517067a0cfc296801507de2fa426c8023122a0504307866105ee1d3c4c5871f090d050601389310a5a0054011833f003a0cf41f784d90cd21e4448e84870665008e1408a12802b14b400e851f0a2e056c00a80230b7216ec3c886688047050400a911d067a45040ad852d003a147c28b8529036a0aa414e8ec10b6a203c376837313ee270c0e44015804e149428b860b0c1e056c33080230b5e14b400a8333028200bc2bd848709b20d02011c52d02b6149428b860b0cc2183c00a833305ee007428f833d25be2fa43a74015802a008c0598a151e61056e292851702b62454305415b828214b400e833d228245c488e916906e2245436a90e68283050449e85d1003a056c32792ac82b70504296801d0ba213843d88943127a009c4988517002a281c32c892b02b51ec63c5866289c3050448a883282831744013801d12ea19a43c584e10282265a270c02712ea174400e86690f1613840a08a0e89c314b44ba85d1003a19a43c587b1066611940138931165622b42f18a41099e13824bac5d10a5a007428f8517067a20cc2da8be929d524f648a801d22d624f48724943930627942ef89ea927b20cc2e88517002a19144c781d302b70024a1b815a9257074c327898e924b075c0e890e6920324941ff89368a5b0cf400e833f07de132c2968465004e24c425b84e311121f8c4928ce51201245600e85250a2e19ac333878b0c1d14b600e833d0a5a0fca3d8c9e51306178c4f9470f8f621d0a380c0030012074c6d4457b803a51ba1f6c2d907d901ee1bb83911d41007600e8931004f1c3c38084811239007600e84b7004e15ec3098d17061601ea013c027124a24541fd891c922b15ec013801d0c2618b4492890709660c2ca5584651b3611bc49e4765a24a45241b98ec88cb30cf41fd90e5219e0dc486c457b803a22b44a44505a09a128e843818f20710f761848d1684132874a174111813a492a03dc62d120d009e00e89871286137c0a0401d867e009c39b801d164a132492085d11681007601384a3126201ec4dc801d0282044200ec4dd0e6e007419f833d07e2033c04f83408223283c1ff8a3480f701ec48a8209004e26e400a833f004604442bd83dd0a0a02ca2bdc4c30af60b1c8f34111922a08244dc846512622404592833f248224aa03dc9150cb2082401389b90eca01ec27789310222131c3ce492b89ce22243f18ce5124901ee39b91b300f6508c49289370bbe240248ac027041224542e88737168124562928517177e182a1eec73709ae13c429285170c120cfc8d983dd106601ea32cc0270cb2231e3bb8b2489c32cfc270483392ea28d44cb85df141d196646380270e6e)) (q (ReplayFast.packedGroup 6 0x6a419786c700d2029c9a445138e6a1cdc05782348a1f35e40018d4f0a720b6416781f704260fac6e395272a2d0f5e0018d4f032a194c1eb8c790a7a0b641678b6b15f619740d48ddb1af208540fd8b4487af000c6a7839100622dac44d865d2422376c45085570b8107260b5806d00060b6425582c909321cd439b81ed07ae07246e58d4f1ba6375c329812f0a7e074c0ca85130aa61c742ec8b6f16e22d9c4c08afb16da175c1e38cb70a1e06dc63c8c630062378c44d85590d6e51ea287c1a90a1d176629e8dd28a27374c289853d80ca54a2289c0151ba6000c6a781951bae074c29f8dcb0ca6126425583d705b20b240f6873b0e722d9c5b5897f15f60f1c333852f2a1e32dc944850f819a35e4a898cea8393126425583d702d601b400181c90a7a144c2a985d90d72193c37c80091c3a1c0401f81950a1e226ca939211000e4ce237cc0150d72193c001873b0e720f041c18c230a1e27843338d690a5e1eac2b98d5b1ada1ca437c8c248d73005400182d9059207b439d87391abe38440e983c10ca22d9c5bb898506da199c72a852e8bb3005424c84ab07ae000c16c82c903da1cec39c85550a5e17646af8e1103a60f044c245d9826a15642ae86b91b020f044f0451380da05ac0e4849909560f5c00182d9059207b438e85d90a2615642ae86b90dea0f045b381d31ada318c6a346f59c42318c6c046b98706549ca948c131c411766036800305b20b240f6816b1abe38440e983c116ce16561c080651c51144e29e849909560f5c00182d9059207b4327851306e20e0ca93838b00121c04640803f032a226c03587ed0fe220fc4558595079632fc066804119e6023c67481a91b0116563808afd270e06a48e98ce91b01144e327853d0006143c00483c116ce075465585130332034c636451396d2163a287c64f0a7a00fc0e994468393000c70a8d631c7a194c2a281950706144c38e850f0ab215740e48c631b19144e00a8e3d00061cec39c85530a2615542ae852f026a3632289c00326da358a287d2f306a30784450416b80da1c9c0b581ab0b7a0d4403784ab09424f8a1edc1d519550d46036816b03561c9c2de865f297505ae036873b05b20b3c39b816b06a215bc1f5865f042618f21a8c56f0932129c032890700ca1c9c00182d905920b3c39a8737036a0d4410a81ed0b2a143c6488e311c32393c1ed838f0ca225fc2898b6a8a1f000c2ec850f1ab6361464285011c59176600180091b0238540e981fb0c8a1762287c0030c96143c6388c6d191a07ec0e985d9969a25cc289450f830a000c1c7850f1b1a358c0fd856300aa423c9b1450f8c9612ac24c85d927ca16941eb926d0a1d1766001897f133a074c0fd8d468b2b06d40c280030e6e36b46ba8da91a9636e463a8db50ac601541c780310b8614fc321919319ce01c483884330b2a1f3c6df85d90d721bd437d86bf1b7627d42a493e48deb27b42898c328d7304c495489c118022ff43fd86b726e517660da8c7500aa061439c873504e20a6495494450ffe36ec44193c08b2b4b146d645138b4a4f92287c0031af2375c63c8d4f1bb614060e9800488c735d46d48db504ca368221cc0031aea352c0c48c7482d701b439387350e6e481c32f816a87b7000c6b381d31c9d0d46393866102d70cc43ca406d80da392c0b58813030a000c6b88499094e370c0c38d9d0ae21402146c1871b8505ae21c8e0913aa01b472584391c121cdc0b5843308c60a346ce81ab0a262c8c4f78b1e851b005421c8e0900da392c0b584630e761ce439b828d1cc215ac6e183510a5e0f6c4fa44638e2e1cac73484351c710f6e21987390e6e1bac4f789ec86a3000c6b885471bd2165472c428d8872184c903416b8872481c00a828d00da392c21c8e09000635c439d87390942129c2b5816b12ae14bc2988de903c221449478d9d1176118c38b8c6282d7000c0b58d70851b01b472584391c12000c6b88b1b02d706ac0da8d9d193a370c947803110b21f0ca2b406d887238240018d710a72143c71c837b00da39a421a86fd12020d42036c0031ae201b40c581971b3a4c4c64e406d82d6398421c8e090a1e38e40368c631b3a10e4704816b1cc2000c6b8853907b501b61bd855b000635c429c86f70e1a164473288a1113e484492d844b017a41446918d431a0a036c147806d109e04146ce84332626521464e416b887238242878e3906f6156c0018d710e72128439b84a702d636742bb85d920c20a34989870d0dea32747328433032e5214983881a8bb3005439d84391c12143c71c816b1b3a15dc09a837b0afe12842538e6908b210d437e8c2d0d4e1cb20b5c37b000635c429c818b00c605ac7349487260e4cb20b5c063000635c40c5837b0ab614e42b995370dee54340b5889f04e2496c456450f8872382448a850f0e32318c6ce8901000635c429c84391c1254dc2b98e6107b70f6c712450f887238244638c9d06fe000c6b880311cd224042ad85390afe0cdc09787350e6e24746ce92e925761704a5288570c7e09c4495903f24d639643fd938d0d7a1ae4908850f1876176444d4857887238241bf80031ae200c42ad85390e6e24c449b86c110ae521492e9256926f49ac35e8c0090af072c2bf94a50dee0dfc0018d710062156c29c8337025e1cd436086bb290a214442b921126e622940a185d90b82) (q (ReplayFast.packedGroup 6 0x38c0b38211050a08dc6ba827304ea157439787350e6e19c435d86c50b2230e461d8b23113e1c74154883f1cba305c3a4820105ce499c18e41bd80da001c03b816b00ca038c0b38211050a08dc6ba816d00061cdc0de8293836e2c8a0dec55d00061cbc35f8591113e229441f92e50e92185c0de8e191ace00c40a1889b0d160ba415f4285800606440cb8d46846f01b40b5800700ee01946dc821102ce038c0038003046e01dc0038d74846f01546a58557255220fc44f95210b8108460b6800718e9078638987a282db059c071806d02d6001c03b806501a2000c6ba8da91a9636e467387bb0a72062c102805b02d9059e003816b1b61038e0b580071b62001c11b40659b6236a4032838d050901966d880031a9635d40c58da90e72038c0f082111b4a0a4c93584331d0e01940b342939b6236a407181e10e721cdc13888bd1b7e1bf4142c0651b5908460018d4b1aea062c2ae873b05b21ce4167873707d615d41098ce70c7a016c31f80650b8236b444f86fd107e36fc40492a883c300540718db10006352c29c8d750316157439d82d90e72128416784990e6e30e42c889ed113e20fc92d81e11b4a0fac2ba82130c7a4aac32e8c251b6a0f046d041e18e72018c1ab903f08661b347438dbe81c736c40018d4b0a7235d40c5855d0c261bdc38e87130b2236ec6df88a1113e484441f844b25e2343c69680e30086540c153861081c72294972889f107e22849088db10006352c29c8d7503161cbc39a8c75036e00c43a48b210d16226c0a181bb05e20afa03bc00702d601b40718db100ca00540f087390e764a242988dad00ee080c76e81a905164b6203bcda91b5a12ac2508ce7042201dc1f84211871a000c6a58185035231d4018868b25ca22942c994870dee318c6df41e1802a000c6a58da90e721cec25584a10e6e18fc32692271b6a084413f83f119ce36ec6d081e1070600fc149807718ea06141a9868a81c7001c0b580e32a4636c2071c06d02d6001c9038db91b62155c1428077030a06a463a8da10006352c40085c080ef01dc64b84a1094e4bb496780e2850b36c411bcda907063682107c4bd298d07260ca81871b11038e032845c80a3000c02883db1ac501460e981d11995001e0b58003000e357c7088dd30a8a038c0e581c919120e140c98cc10c82013c028805300aa37d467c8d3b1b120a2c2be8b9a83930b64164800301a607aa071c16b000e374c708806d0b2a038a0a9c65d1705038e0b5800700da038c03280031abe064c6448185030e362436392a081c705ac0038dd30006357c2a2803f039201b439d873909321cd4253806501c6183c1de8cbd109a1ebc0a18247084e1c7435940e38932129ca194007839201b400181530012372c2a28195041e38641428003001206541078e1901c619242ab8dcb2a4e0e2c6408007256632fc06694ba800f000c0048545007e1cec39a87f52422484c450858d000e38742a6839b0c1d038e3248003001206546e5803f05b20b240e581eb11361fc4908881911424c241c58c8101c636040fd8230841f372c00180090e761cd439b865d046e32041c5820f039618345c193cd077a07dc70e8cbd1086479441f88a10e9212b471087130de9083e1c5865d0006002401f873b0e6a1cdc107889b077a1fb43fa9211046a181c41f9213114207dc2a687491c3a329c2568e0d0e521bd211bc29303c3000c16c84ab0592126439a82b682a70724036800305b212ac16484990e6a08dc0a981e10cba0a4c15bc3d919a10a4e16c84a1059e129c0208293019a0d141098c9703524c4c30c86cf08b90a4e39a87370a262e0a0f0c383000607846b3819501a60ada0f0c653000607841498185031e351c36393131a1235b438480651ab50a4e2ab83830ca61264253829300ca109a149c0030e721cd438e854d0d6609a47d38d0883c3155c1c18653032a4db20a9c06d039208dc1c185370ca6000c16c84ab0592126439a815307b207ac306865d0526066415b855726120cb445081e119550ade0018d6709fa333a149c2b71921054e00a806d02d6072411b83830a6e194c001873b09561ce4250873702a60a4c6368195056e324432e827f244e325410883f103c2101c5e842b7800631b40ca82b6852701b40e48237033201b40b581530706194c2e8873b05b20b3c39a873705aa2c7461a8c370526489c3fb8bfb06620c240d78c1485ab1974149c4ab09420a4a15bc537050b0d4498441538706194c00184ab094206dc0a98d47032a2c7432e829282a70e0c29b865300060b64167818f163a197410a8b0703f6359c648803f02a508de32980031a9e14e411b81d1196e0a146bc82b718f20e440188152856f35e40018d4f0a720adca8980cd19d50ade6bc9529019a33ac68383190bca1974a5d42858006353c11b81d1196e0a140698c78850b04d40018d4f032a194c1428dc718d215340018d4f00620e44032953d0b262294972868b12d508de00a80031a9e14e40ca86530e721cd439b83d705aa31e41c8803102a60a1444d8d791b8e1fc490881350afa31a440c886f114217ac2a682370b2630d461b840b1bbe1bfc15b42d585b20b2400183d703d6194c2878ddb01c635e4066927b19d5038e00a804105aa129c09a81a90d8e01a497180e32785143e00a82d90592000c0f58041094e1974289850f0aee) (ReplayFast.packedGroup 6 0x2276028812b0e5e1d443578051025613d42618013004a03c420884288f931abc15647c7860224323a8c4a711fa073449c805102561d443e388390f6612fc290801b004a1f24080892708d61bd44a284d709ee120448c8369092e43bc7fd90e106ee10ec3824497845a087c24b47c989a6253a3e3c2e3063e0c8c18187ff045a125e481849712651d4617184f309ea1d4441b831f06461ffc116877f12651d463f1919719ca24843a8893f1ec6487c57c85d101ca02749d4475199ca248439a8775128a1bd449388af058e4f74017472f88ea1f22376c0e52331173e4fd9198894f014448844a1840a07f484a41cd854e073224cd42f136110e6a7f924a86571c0c46b8322851b0c5c09a81371c69085618f88d70e09073602887b70255014619380508393184c19e81fd03f63d9a0b3c9390d0e2422036c48127710146195805100da009400980f10a3214ac39a86b30932129c217406d86560aa4198806d02ce252a036c32b066201443db82a9053e01b40b3c135026636741468d7080db1cbc39a8737026625444b6897112c2254c17684b504720c246b88dc3039a074c416934e80a30a9415185cf0a4214642dd85b70656128439b84a7026a14ac14b86ed0392059c03689911476271c3668a1b00a2358421c4051826a04dc10e89a90426085432d805082cf04d40998dbf1ada061c6cc406d865601b439b894480db14ac39b85210dda14642db81350266059c0368d9d030e35c2036c7350a4e146409a81370266197c03682150ea2359c6a38d6d03f61afc4cd4751826a061c6cc8d8d0d7e074c4bc41678a4214642dd87350a4e04d40998d4b0872370c1d0806d02cd173e151832b054a01940e4c29712d2254c29587370a421bb44b886bf066239a2032c135026601946d88d4b031635d2032c135026601940e48d5e865704dc09c832b05ee0b7401785d10026008400d809f01660cc43a8432b8b9e04dc00d813906561f1a44dc13502662ca2441c75d0c8613923e3cd3505b9173e19583311106146409a81370a5604e409982dd1c26226c47d81b705461f1c0998dc11ade398c0e985ce91370aa447d4883805e0cac8e24857a066063c83d4505826a04cc282484f826a04cc84090c1030e43da40dc4bd23f23d8a40cc13702720bd49ca928b05b9204e30282fd27291fc626a87f090132074a2945c18fc6465c2e0480189064ee23ffc30512891fc63c784f68f6f1edc3f4c0eb12111ede09487b712122444175893f0d5a487c4a287e30ef6179441b8fa112191f2625f87c88f87135c3e0c4bf090613da3dbc4830f6d1eee3c286388f6f009400980f10f0a130c351849d08551eae2618c650bf24efa3d3c2eb28fd173e4c889770d0e265224bc4d70c550d4e4fc8a09139e31ec50842c58bce0d4c3b68493093e479c16285ce86a70b0416591e7092e173a08ec11b023a00a430d9430843308641a982128737000c16c83ed03d619741cd47a389b20d6c95f4749897e47ac24084a5085119de18183b3843e19da0e3c1c707651ca63098d168e3b087c46f47198c764a9a387c46709c51c362f4876a8e131b94370827a8e03119c63346f9813a46da37ac3050db74d443db801c8d9f0b9c9da46bb86b652da32cc1bf23ee084c8e1865903d51ae61728a2f00391ade20892c28d5b0c14353c2e10cf712f4a3f463989864ee2318c7e3232e487c8d787408c5f0bec3a741e789ae130c3b585e90ed9062631a862f04f500c6018818900aa322c95441e383c6079c16e46218ada1c5c2da461fa41a4b0a06fc18d01bd185e1bb840324ee1f022f5c1d50149025604a80470029107e20f83de8bd315cc8f385c50509179636d8c768bb317142ba827a8b2b12f4a638595035d170657c8f630b2b02742e88ccc84b7134c12d459389ba0edc31783f483cb227421d9370802b00540f24591802a361a2c6c0151b79156600a86ac8aa700546db453d802a19ea29ac0150fd114be00a86388a270054353450f802a2e1a05bc015016d032600a80c889fb00549cf44ad802a18c2255c015267d118e00a861e8897005445c4407802a35621edc01527a50f5e00a8da2873700545a342b9802a0ae21a9c015288109fe00a827e86a300542f54345802a1882196c01528410c7600a85e885ab00549e142bf802a4e3a15bc015252d0a4e00a9244850b005491a427b802a14ba014c015005109d62ac853525cd0566022815884e712d4267870e80a3033c0284237a4224aca108c2e71a8a3e52100c2e71a8a233a0f0c8e7064a50ba0dec8f70f723e820b6c16d037a2d442ed8b54837b178c2ee8be282db2f945ab85df17d905ae2a3806c80a3000c0288d4b1966075c6da416788c63692071c0430c2101de2b881ad20d101b6330860880cb000c0ca818f1a8d001e001800702ce019429c8d4a80cb0844036800700ee05ac03280e302ce0a1411b8d7504e2000c397816d037a228444f9211107e496c3a48307066207846b680310286226c12382390f4e20a4156827b021a1ca471b41e180061cdc38981e10dde10cc9478d5300623f4a0dec55d2a46163a0b6c167000e01dc0b580e304220a1411b8d7502da000c39b81bd1142543435f8292837b09cc1008167000e01dc6ba855d026248440de937284e701dc0b580e302ce0844142816d000606dc4ac420180da001c03b816b00ca)))) (q (q (ReplayFast.packedGroup 6 0x4cc9908050929f276c2f189ce92971f1c08e4949814637cc672494587823c7246bc09311ad0916a0d824522de0e2c76449438bb606ba49fc97d0146273a367c4b90d9d24f647584e0927312fc24084f6926f184c9c048cd8c523942389c4b50d9d0326064862d05521364063841108f2085c389937d119a4d12389c21708f21b7c19792f88553104423c84d906ca07fa0b8c4bf0fe1032e0b880cb042d03262d7862d01921c4c33540c989b203241db93e28193136423c92f9082211641b382a90c5a009400980c901fd0aa620884d908f211641b285af0a261cb4154878f025523369be88cc92674e4ca058766926319ac2e2866c92571af49a8846b2335249e06c80590f3d003602c8093001905660ac87d10a9604cc135856f074216e42dd869908951d564b181d30ea91a8e9e887ec8963131c3518783096217cc2f3874f0e5a0b0c2cb8f5504f524962098d00924315242a3874a820b00440078104923b01147ed491982360b54a6e4915899e4f22096c12d285d196618981bf042605dc39a82fd0cb20b5408d94668cb30bf439a8313037e537490d8658921b0b9491e4909924a3c2a064c3130191229624f88a483c7000c0f147ab8f121eaa483c03d069913e61c184f880db12fc03640df80aa037a162c7730589240e32d91cc84b711d412d480f897e203a480c0470c211b1e0d486c68d571324355470b8a921c2a47ec24d2a0d0b6616582d88bcb1dec2f241598a9605621f6c2c907d923e60018d4a84930ba4124458d82624c2a103c307040d03269bd80c889571364255444b88c6163212bc00304ad097e001825e85b30b6422548c7915e40d408d8367015a4962384c4db0e121daa456c4db0e1b0bdc18885fc8cf7104423b86ba8bfb1ddc386815a8b9f1364a0144998ee6390a10dc3110efa086a214c41508510b7e69f84e283cf1dd40f3428d85fa22b2131c8fd026e04e413182f5272a1744017828d064e16020e4c1c91f2e07e4864428d927e04dc09982f503d602749ca85d1137d098e47e828d272a0bf4131813303de02749ca82fd13b62be43f588e9026e465448484bd10822764467867f103a22243db89d300260094078870113a211e4216428d851a23f409b81330ba224442e782c105fe07ac04e849905be204c46388bd1341126609b813303d602742e885fb0bfa22f424c45cf8ba200bc09b81390b02173c16f45818e6a525216fc58105be0be448488f90606089c33d8a3291f304744d589a503c23d8a2e7c5d1026e04cc2fd85fd023a12642e789ab134a26fc7b1809d11ce07ac19282f91201173e2fd813705ca0c0c11188f90b9e25b445e831f013a20dc8db87e3120350bc48448f9860617440d74499826e0474009801b004a008450689a113fe26fc7b18223013a239c4ae8325236e1262146c28d11fa04d409b813312220bd446f8710851b23f41468137027204cc47d88f90e6a0bf4409939503d624842e8809d097600bca6794c691f30b940998137127e202448687f786261fda146c2e5026608bc49988ab051a24fc3ff881d1e75237e06781ea8b03149c28c8137026607ac2c0939491af00dc70d9256918f089c50188bd8976531a282c1350a0a22e484f818b21f522e60c381952185140e29085190a05206640c8050915b17ec9ca48ab85fa2c2a452c4a507c2116244ec135026648ba30fc35b0c3d1fa613482ac8e93492c00980250e9203c435794fe8f8f4f843db46c385ca12ec09145cf823a28b2131c11d168504b63f188890e01047609684750d8604b408e87b705361edc269801b097e1044354930323f6117208ec12d0a32004c012852b0fd204b449f85cf06060bfc009801b0ffe1cdc13191c5023a240a2e7c2e5063e125c41b867f0fc6173a376c67f0dd91b0e3618713097e4ee2361c93f025a146400980250a561fa4172813902661b0c37482630f8e0c7c24b88370cfe1f8c4fd826e8d872514361826384c2098c8cc47e98d6603c48cc41678ef6086a096c12d127e22743f4877f0e7e1fa417281390266059c4818303092e0c7c41b867f0fc6487c07290ff1cad1fa64528167897a0b943f488e902ce1d023f4c7eb0fd2487a452c137026622ac57c809d236a2292455c7eb11d23d8c2e8813702664654452c93311fa227e1168c1d1109227609686db8ef61f0a364c48108591b0e18286c2825b04b43db829b05ca249c3ff8945063e20d44758c7f12191b0e1728139026612f424b8db30d7104b6172812d113a251418286db11f228e450d84d10d5a00740d78497106a14ec475875d279e170c36486c31ac91b6e4a28305113e1b6c50f489f928a0c1429585210dd60b9409a8139026612f437a84970d7219fc34380e5136e09bc160933a913b2514172813902660c1400e8835106e23ac3f19197113a4d4450f81af092e487c57c91bd0ba219fc072809d136e09bc66682f913f2028c4c4489d943631fc4e3475189ae1d4239fc4d70e7d1f2635a92c28d6f1b6435b47518efe3192100cffb04ee44220e6c201039a24e224bd2f7063d08063a8867f00a2146429586f7092e1acc14c82011221147e2379182840324fc100890c894f11bc28f449780a21484009801b004a129c44e87c9053204ac07888fd1212249c0758a3708d625143ba84971f6212047d78fab06d224641b68fac8f931d4437b80510f91) (q (ReplayFast.packedGroup 6 0x1f9c43283d30ba20b5238dc94109ae13d421e862b120a0c0c45e81af078e0cd4892443d866e24d21e7c465090611d41e6c93b087a24a21cac7850e350cde2f483cf079a12ec2f48335066e1c344a0894712360c143d3890b27c224ec2c18471072a00721e6c3cd0bd20f3e1fe891a879b0b9425d833506721c341e782c105fe0c5c4a0890509861dd411391e7079a0c821e7c70d09760cd419c894103ce213c17e885710d20f3c05188fe90af0b943dc87eb19ca3e844bd470d866a0ce4386484f817a23fc3e3c22d1b5633921cac83b10be0e521e6c8370ba20f322f4c8630bd218fc4098319128e0b94182885712761bd400e8929106e1f8c25f872f0f2a213c49184bb0d861e9c07287c71215215e24088570f76250242bc8130bd2218c4a38305097a215c38448638bd2204c24089b51282227c2c088ff1246176c0d787ab86064f2c48245e98bd2135c49a877f127117a649a8947102617a44a087ab0912215e268881912511eae409873306760ce425e882f106e00722f4c81325fe23fc17183050f12130c24084f709a624a437a893b27c2242c0758c870bd2248c04e87aa909f50a49cd80e50e8e50fc090443d860a0cec19b84d10d7a10f49a845818b0219fc69c94ff0ba2200c9254819860a0b9c35c86ed092d204e09489128fff19fc3a185d11a711f1e35791988f6f18147d143cd90c60f323cbd3a3236116ce04685b28ef701ac01247498ba24762389c5db1ec51c362ed87968e131cc419d8339092220c447287b911ea4c34322875c8d9f135c3bd84f6806309dc018467989ba3d7232cc95b10ad183e2b783f2848308bc1914049837e0b0c12081ed2386012401245fd837e04dc71386928bd3422409045d985e634322c0c4c51bf6233c07288e720fe4c922acc5ed005114f603890708a6b130c3a9452fa4fa2422295c06b036a0e849e34527898e117a18dc31b024914862a385ba89570c4417b84c90955146641e8867106a23ac18284cf096a220c38942818ef60a02289c5db0d9d05960fc805b02c9143e12685059f36050a0d2c1a51239140e2a685c7005112c60ca81428027004c25844fd80261962256c013123112ae00985fc88c7004c386445f802622b2225c0130e11101e00988c6812b004c04a43db802617620c4c01303110f5e00985e883cf004c0f340ad802602b200ac01300290d4e009844a86a3004c2ac4345802619e2196c0130a790c76009853485ab004c29742bf8026144a15cc0132a5d0aae009850e816f004c05b4293802613f2146c01309590a1600984aa8507004c231427b8026101a131c01307b506de00983d682af004c15c413980260d4209bc013068904d6009832c8267004c18e411d80260b5205ec013057d0196009829280a3004c1424029802609ea012c013005100860f181568037017c9a6401380a204ac00980250272061402885030efe1ffc0128139030a140c3c4877f0a42268c099813700a21c9c15991950a3216ec2bf80bd023a24ac010847b273609a4131401385060094009878900a22572009c139030a014414182ab0566019409b81b7017a006c0098133026a3a2c047802509ea034c04f8ff30f2a50dc0288025055604e40c282b3026e019400d809f1fe61e5414685270a321d2430541b78272061402882ab056602f4293851905f20bec08e860912fa275c4ed85dd036d0aae032829b0f6d0a3609b813323690a0e028812a817b014405e41b7827204d4099884f208a062c84d40658272061402882b100ca01444a5812a80cb2444028c02502720614290805105ea06dc9ca89a300c9098e6d784a523e9098644882b283cb064c7494151831a3a22012c02500a2072c4a8813904c62272012c025017b04e413182291221009609c81850a42146409a8137026602f40f2802505660ac41308dc11b8614148f88283271616ec1d183a1050e117a012c0bd002600940a880f083cb0a340f28139030a0ac2146c28d03cb02f409c8185026a006c012813304e20aac37b8101213e14148f88ffb0e421c5c9e383a1113644241b590e10ace19c40f242ab803600940808139030a148428c81350266427c28291f11ff616ec2db83a100be227431f90e121ae43bc6158f10851b02f409c81850556054613482470dee04e40c28135003604cc826909f0a0a47c438b889b0a861cac9e383a1221243d41b5815121c1008629385190026008430780b3127e25f44a78f0e839b042c0878e7c817b04e40c281350026006c0998fb5209a14148f8803b017a1bdc39087171136442412685430ce21a3c4629213011e0dac98090d6817b04e409a813323e2141484f904d030a148428c801b004a16ec1b583a30742435c87a90e12696018c2b4884324b602f41ab932d1ff610cc9cb9108827304e4198813912b2370c0dbc327103104e609588fb039a14ac17e9395051a1d1c407852b051a1dd409988fb026a04dc0e682fd03d6204c06981b70afe1f1c0948139272a1744017858105fe02744ac892b117a0d4a146c8fb039a14ac099813705fa07ac3e3828d0a42146409a80d3036e01b42da452b8252146429589610f6e1acc4ac811d13b626b44ab8013004a03c40758fb292c323ec151895d823a24424acc8fb039a072c131492b93ba276449589d092af276434389ac8fff1ffc48849538642207441b4951826e) (ReplayFast.packedGroup 6 0x62c872404982ee01241a582dc8093090c0bc804884bf097c0f5495d8e6a131c7b0495b8a8e5172249c493262d1a2626d868892b315b49d1492f950e29d4a048a8483e307c4497860691b70d6c83643f189b20fcc1f893a3076e15cc94a4659871233b224dc4db11b6143424d42bf8cb2410484b818b21e107fe208866b057e15d40ff472da8ca07c215fc66d12620aac15f872c850b171414244a9a13e43ec0c5904c883312a420c49578a223f3a4a7c94f2559254618781bf05ea476449785c90c0d253e32791690c9245c2327c6450c9e45aa4a5d05b03dd25262e38d20928f136423f85ad06b619ac3368c430c4a04e24a0d1fb23fa4c0c70b82be927f3a64747818f1d7d24ee2e5863c926b15ac28e8284925f07c42a781ea925742ec0c68ec88833105c20c8e17005124a620c845908ba0d9c8fe4927847251a2492c393070e3a8a491c66b0cd2165c09c491d8af215b41d6491b85520d4a48cc30506022aba489c0eb14e9244623f835b0b5a0e92487c3e125c1242e16b925092130dcc89242b782364d9a0e1c1c303e1012e0f881ef00960ada438c49510e1241611d82948be3180c2f880288b4f507c27c8b79221516762ce85a7005107ce0e181f291ff105c33e48fb88ee1e5a47ac47f0f2d081e35f82068f634e4ca0587b091cb47744d141e583ca40e246ac6250cd5231e2378ade918b12041d346a185321bba2fec78305fa17ec3a686a10d2a17f2456c3b700c90c6e172831a82af055ca71489d8c0217bc014489b989e4a6c6034883910a4af446a47df8f0218aa347c3050602302a29dc53b0d1e230c3ef48818e72486a43fc739124921a61828ae290af1e7c3f64215842a249a006c21500191a0e10a86828b1b08542c647ad842a1eb23cfc2150f3d20c610a88808fff08549b947df842a21fa3d0c2150f411ea610a87a88f4b08543d247ab862a1dfc72b477996fe22a461f470d8c260f7236bc7ff0e810cee3bc833a8da322148d19360809304e4024451985fa079a248c5e31291117e357842c87f30c1411383f8879b0bcc2ec923f0c8a51ca19dcef70c521b4436b813906a6168433141bd85ce06f48c343398a324c3219acb3f192505c62418170856b1f8444388dd15f240dc2724215842a124415a88570fbe11bc3d542b5856a251c42b84b706760ce419a89410e622ccc266873712524a4c49a861b12460f34386433590ae12dc19d833908be124419a846309962cca248c2b5128d117e15a8857293e117c2378a3c88bf131c42b845f0fbd0f4e0729428842b08540954335866a1ddc6f342b5856a215c25b833b06721ccc2678b3308de24ea15ac857096e12443f58cf507a6215c25b84910fd60ad4092809d0246039443484cf06760ce4a15888909ca1ccc59984651062239ca4f945b11060a5c4de90371365220e42b84b709221fac15a81250612133c19d83392856222427287331062239c4e4903713890f4e42b84b706760ce439984cf166611b4434942b1112139441888e711de1d741e9888313d2527c3218f6313e1220e1e9889b06760ce442b942b11de133c3ae84b70e6612443f58cf511121c0443484e51062239c44186431ec62274a4f8a20913b215c25b833b067250ac39984cf1666119447787969107285c4dd8a050d524e6a1e9c89b06760ce442b942b11de133c3ad86b5096e1ccc599846d10d20c6441888e70c7e220c33f88cf113a0f4a44dc33b0672215ca1588ef099e1d6c35a84b70e662ccc23688691062239c44d88830cfe233c44e949f13e12276434879106760ce442b942b11de133c3ae86130281226e42b84cf096e0cec19c942b1112324c3998b3308da1c0423288ef142e1e5c4f4488390ae12dc19d83390e66133c599846d09221fac67a886908ca1e4439682a50b5a26ba434c33b0672215ca158837003a244a431c2f70659218626380650e95124642b84b706760ce439984cf09211b7636e86d300510b1630e82c490af0854497484f91d61e5a3d1c4110f460ec48fa809524951e5e1ad875d0eb6184c35a879690331d841eb481386ce52da3efc46712511eae10d893a8ddb104423b92c2880f031c20345e98d7a1c0a231c4c708c512ae26e84aa8843137423143d3939627a44f194e713e10f3610a892f07fe4a4c49a433782be09f210ac21510250b568cb87e3243e1bb44674215842a17a448d421585aa1eac10a8337076213d4278846509aa1bdc9f183d308ea0f344a387370b2a108210ac7ab09ea119419b86f7126a160c23a8929079a251c172810707a6085435a86c118ee243a16ac2d512451eae16a87ab19b6248a3d5c2d5124617a400383370dee11c43ef83cd128e1c6c3ba89351282227c2ca87ab11fd1f7e45783351b9910864a08e430bf20b1c210874a866f0cdc49d40998d5e026219bc483097e1b3c4a382d5066e248a384c7850e5d0cde26084830e120cdc3f88934866f24a4268830519b61e1419b89408e1317a4003861b915e101c062861a879f1f7c4304337897a1c2216ac337126a0f3c3bf872f079e0b542f4871b8efe135c3148ef718ba13dc5f4857928250f3e19b8935079e12fc16a8789277110f625d87a6879f12fc16a8337126a1fc44a385e91236250425c893b08e220641e642d5879e251c21e871b25fe13d416a88fe87a70c0c48242d589760cd419c80a319ca))) (q (ReplayFast.packedGroup 6 0x29ea1ebc2a5136d068e96d8035043612cc0d183d7135614e21ebc21b07ae14e62368acc87af1e441858d170c2643bc33581fb03fa16bc4d641a3806a4b6c15283d725b600d41b2821b03450f5e29c92db006a12cc152821b0c921e441eb4539a5b60a7c01a41a389ce22248cb84b30346140e57b8a9d29022bc20d1c33f04122a5a01ac977205e4b6c0d183650966139c44487e30d1200d432a8a8703be339457c8a8914ba027426d8d550b1a062a0bec14f103900d634484e711161ecc44487e3205e4b6c0d183650a0614e401a84db062235543b5818b05461ad4998817d0b1a33945218a6512da29ba2c6c5f71afd05f60678984806b139c444919715ee2abc57a889914e6465c3f18f63243e2be4467881d01ce17442eb85e1006a0f2c0508681028e16340be90aa8a73140c2738889232e190426d8d550316223446588990a7122362fb82af0b4a19b2320c4e71112465c25986408d1340bc96d81a306ca0a5c32a8297108a139c44491970966232c32082f3061652ac1398613116d077e53b81df150919562738889232e24ba320caf515ee210454e453994be0d0453741a392ee269496d8311205e136c3b586b51aaa184c0d185391266139c444919706ca19044ac898501a224aa320c4e711161ecc44687b5148a2a0c48987050caa176c5e74539a5b612cc817884512d2268a0d1c97725b6269426d902f06221dac2738889232e0d94151868922ce43bc22691d52292068c4c290bb019e03447988ec9005a242469741a3830a068c0d581a9001245bc764853906fe19024d2d2db13470d9448ec4e71112465c259891d15ee1c4c578497788de11b456444a1934a12847b581fb1ec9256652c871314a9244e2c385851759232e1048a9a8edf176c2ef8a708d1308245cb8713172517ce87184db0d121dbc8b189a903f6232c8594365a5b6527c1b2450389660f5e18594ab0c2625dc877941903f647fc85d4365a5b6140c3c582f70e6a0f5c23284c723ce1d3c2e885e70be61a6c431802f1ec20a0c1b289590cd50f5e96d850307ae268c259891307f626e4566878b0966133c18584e32956222430987e30cd217ec6728a6493732ec45d684cf23062e6414b8c83171d244e48992db0a06268c27388890fc61e2c17b84c72922479c3a785e70be61a6c01489bd09660c2ca5589778c2619aca0c90ef0b3648044bb4913a5b6244c28149b7841229d2489c78b05ee459c263932f0e9e10944898fc68a074b6ca4f83d7134612cc281896907f60ffc2378c3292d352c44b489ab867e11b4563450387ae140c1fd83ff158d140e4dc850292e312cc4db450393462a242818af08c93082454e450393460f5c4d584c725b60bdc8178e2323ce1d3c4ae89710d36140c877864922f20f9491389848c9319240fd916f0ae242ea4d5c3fb07fe30da47dd2b51e7d0f5e1eb83f1a93e4b6a1ebd2db05ee0fc43c588fb08ca0146263841123ce4b0c2f383d700a216662cc866a91f74b6c25989a307e252444e184cf09c622243f188fb061626aa47dc4cf09c6221c47588fa938752443c589bd0fca1f6c448867b153a03cc58c49ab99ca2972394c30b0e5226aa4decce514e50fc61f889bd07fe270c4e2c46f15d9270e1ff84cf0966138c44388eb15060c2c47d49bd87e2133c25984e5110e23ac4de84650f2e0c2c4e0c46f150926f61f889b9896626e24ddcce514d926e696d891d923a26de54281df068229dc4d9c29714e9247619f94df15da1afc1a08aa90ae70a5c54b43f1a5b6268c1f889af1c4626c42328573098e10444b880d12586247443149b188ee459a1f8c9a307e226be1ff8af087e3268c1f88a8914e60af457843f186b6268c208867b08ee4b0c1f8884b018a12b457a8a8912ba11bc1f28b8921c501be87a81fd03f63e4403790be935745e44d590ee935b42ec0378f8a935707ec0fe866b21763e2c2d8806e9353458c87181fd1f05269687490b903f23e224d1c52725b525ee3bb889d1bc253d2493cad308022b023d1c4770f4500862a78020920f4c3c4bd418b8f02062a327c6510c9d1a962fb8d9685d70bac49344b18a7212c22fec6a50bf90e6e2a0890682b306cc0ac42cf859e0e6a24bc2e5092d268656a84a715b124ee1818a7c8ae738bc49d85730c3d26564ca8796933b0c0c1828a88933712cc25387a7190e2a74a1d8a7293330c0c5414997896a0b9c16fc46f05bd13ee53c8abb09f62afa4cac96f11dd259e17989671111264e0688e2e932311bca5546b79a66239c43384e729e611942368a850d6e29ea4c7c8a914c526264c4881c931733d45464989828e0ac24c3cb8d1152311a4c2cf8b217607e4877479b89be1e6c448498388de53924c0c223064525fe17282de8e3b0b8c38e497d88de077e26781de92f74ad41ed4049837e01224bcc95b0cd925de0fd90ba92eb184c7174197832e41320bbc177001125ce30a8a0a92e31cec9d5493b86b640d449d41c3805222740e1493b86b6136471788db241a24ea018c567006119960cc818d21850cf60cc8193210d062e30e818a82fb05f49c985710cc907260e4833c925724ac877496d8b1224b24b5c66b0cd20fcc2a3835b06ca16ea4b4c46d08de2eb24b0c5a5005117162e2856b0cb618f20bbd4d902ed112e2a6826e86973f1c80c81091d910b761f68d7283170c442254177a12a) (q (ReplayFast.packedGroup 6 0x25aa08ac2f7061e06fc3a688ab0bf6140c34981b10cd90146154801500a20c3c259811502b6086419a846f07ae0ffca79888911161f8c3d989bd19ca16b426d87770ed60a8c35a939d14850f5ea1c8af0866b50e457a421995de2bcc53883ff07ae33920adc115061e0bd40df83350e6a126c237852707fe53cc44587b302b6086432445278a4e2bc224dc52715e90cd608a833487af1f8c44494f2866b4f2c57b41158966133c24d811507ba0f5c237918315520cd453043dd8e6a133c18784b305ea06fc1ee846f2306320c10c8a8a87bb12cc5768aab07fe0f7430992d4822b12cc5778aad022a2bca24dc4cf0966077c1eb846f09c622243f183fb852e16b21ebcaed066a29ba1b2caef066a29c20efc29703be2a6c6418af2843337fc93a85d10c0200bc6bd8d9f023a030c10c415b861e136c3bb815b0ed618dc35a86e112f5077e06384fc80a3005424d82a900a22bdc2eb9491137a1f8c44484e707f60d9456640518966133c0ff805111121f8c67285ad14de53441eb40518966138c23281df12ee0bdc3c580508b5b33d46728a5e8a0717ec93a4365818e18b471742f1852e16b2154c36505e2005410d873d11520aa45398a6d099e0ffc3b785d88553086c39e82a50552133c28181e115390aa617a91c711120bcc18784b32a22138c232846d08222b1c063835b05521aec961871111b640d403986df12810ad617984b3056916b667a8ce516b114e667a8bd686cb0bc4064c0c900290bc600a83650a720bc49e585a388de22a453683ff0eae1c4a178d3cb05e114e61b280150a7211bc2d188890fc6465ca848af90e2640822d1c4b309c6139c26789ae8a7314e44c384cf0b1b22a41799511171514e639e80c712a202744df85db15d90d9600a83650937136c3ef4365802a0d940ff846f096622a4a2c8a7314be0f5e8c1829714c10d9600a81ff05e322a453741ff861e06fca0a41dda18a210208ac3ff12f903063d6884c80df0a0c334403599ca028c0ee4015806a29f40ff92db09b200d456c801508c62b5a00ac03525b607fc56c821b15aa01bc08a867b259a5164548835b09b2104423b82f108b2030400a86e10dca0d943588189232200a21b2c4770859045610d8ad528b20452037c03525b6086c56a846f00de2b4c56089270b0653cc44587b304362b5418884d90e0a1ad4198876a85e313641ad841108b21b8471788db03121ac421341ff896e0c2c96d84d900de00d456984e10c2a0cfc47889912956249c4158ad508ca0d6c2089345258603cc35a86df1546467c1528a9082c718544c8406f806a29f496d9293006a2b6425b816325b600d40374163a5b600d40b0c4b7099e2b54237918315460a5c6418a9080df01bc2368911158101be3c8830b2956184c33585af0e5601ba08ac297152100d601a83ff02c62a0c1b28163006a0ffc96d816115de0ffc08a821b15e105860b18161006a0ffc1fd836506162bbc26782f11132178c46e827311d611943cb8ac682c74b6c0ff83d703fe4b6c0b0803507f60d940b1891111522eba0ffd2db02c20d940ff88a90b5907fe96d8161006a0fec1b281ff1152244456541ff861612cc2d184cf05e222642f188dd04e623ac232879712ed058601a83ff02c22a0c0b092db03fe0f5e9498a8883ff4b6c0b0803507f60d940b1879114ba251c53d41638966133c54289c12306138c53b83d71111058601a83ff25b607fc0b0821b15e205840ff803507fe0d94577830b099e0ffc1fd85e1158d05860ff803507fe0d9424d8aef022b0ffc1fd89af138a2bb4563896f0fb220a4468841108ee19ec96180f30d6a1ba4554827d022a045c381870502c605840af80e90d0a41ba24dc1ff006a0ffc1b2853915dd07fe01a836525b616340ff821b07f6126c4888b7089371e4410d83fb128e2b320ffd2db06ca00d41fd858d03fe126c4888b6e89371e444a38aca83ff0c2c96d8365006a163426792db006a0fec24d81ff14ca17864b788ef11e907fe23284d90f220a7c0ff85a112361a643698697125223fa2c6c4b30b1a168c2d6d29315ed168e0ef84cf09c622243f18af323062ab4a1782971535163629c85a308de16322d1c3fb0b1a4a4c566835b12de1f64468841108ee19ec96180f30d6a045c38280790afe0eb22c6d29315e914e624d84650616133c4ca89768937133c259896709c5077e2378af282fb2bdc44c8a72806b00d40be836515062a1c2ed82f30bb21adc2678a88806b077c01a847f06b6104496187170749077e0be803506ca077c23289c508de1044579871311ce0c941ad92c3243e039472d83a5085a023494641df82fa00d41b292db123a0c442088477258617cc3b091668347232c1798d3303172bb41a08a9682fb00d41b292db0346077c0be821b151105f64e081df09ce22248cb8a87151224bc44c84db18d6062c0be8a5c83bf12cc0ef89c10b5a1e4414f866b0e1a29da1ebd197061b0a5c49741df89660f5c32a829703bd068e96d8365006a12cc0d1821b08fe16b43c892470e52174457b89bf01463d8c53988e703fe219c43b41a3a5b600d425985390b1a068c23285d70822136c188878118d6062c24d85a3130a03441d741a3861a175c26d87810345175e2378af48b1b1194267830b09ca213c4434539a5b600d419889b083471ba43b54035a5b600d40d183d708da) (ReplayFast.packedGroup 6 0x1a3c60582e51f42531c41b883d013a1f8c8cb886709d203940ed8c550e86066c2e891c31785076ea1d8c4f07fe139c232845e83370b947d088370fc613a4072883d10ce20ec4039197096608444b787430cfe260c27385d118a6043c15391cb166e04ec1118f4c804f009c266846709c622243f1897f060214e2013c68f004d03260648ae303360c6426f829b0a49066e25984cd08ce138c444819b05f22bdc8e38a8883370c0c4bf40c989660324266846703be138a064c4b310d2009e3d38be680270454013819b060e045400a83d7099e032441b883d0fc6219c64983f10966032441e886718e611bc2328305099e20d4475875d0c2652a435a84e5106e1f8c16f81db061a3394009430d861a0a9c2d742df8966032441e886718e611bc232883511d652a435a82df0cee004e0098b7e819303242948b5a87af0c1c08a801507ad0fc66728b7c87af0c14259801d107a219c6398c870536534a16fc4cf09660b7c41b883d0fc6219c2728ce512de2e0216fc4b305ca0b7c38e898116fe0a9c57f419b860e045400a819b07ae0fc4259846714021b3463988892876224c3dc87e307f62aa41208441037e292417286f9024911065ce82a716090fee259846714021b34639943b11261ee444388eb063226042708b15054e1e6a1f8d43b099e007441e886719262b721ebc19b060e045400a943b07ae00721eec1bf0fed0f5e26784b3107a219c6398c9305363d6a0cdc307022a005401384cf09660f5c0cd801d106a20dc41e886709ca12cc1ee830d07e20c1426788eb0eba184c0c2896f0b5e2f020cdc4b30396133c00e8835106e20ec41e88eb100e219ca548c7309ca12cc1ee830d03360fc64b782a71669066e25983dd061a07dc1238185044625bc60486c502be1ae43548fcd021e03a484e88ed03350f7618284cf08de265c8c18c0887af133c259801d106e20f44338c7309ca11bc14d830c867f0c6496d430d92de3142183c115002a0c1c013c4b308ce009a183ca93060a12cc3d342f18d9a11020edcce5169105f611581da822b045426f817d0256005425994c515c6119c2718889232e2bc43898af726d2077e44487e319ea2a720bec115002a137c09584cf096605f423384e3110e222447587e3232e31fc0ef8aa919ca0ffc19f871314c229dc55683d707b9077e25984cf08ce138c44491970fc633d42b9871305e20f5c0ef83fa85e312cc267846709c622243f18cf50ae60ffc19f829f12e105f6267817d05e211bc56e8c931112465c389830682fb133c2598add192622243f1829702f90bc625982f10e7a2a948c1830787ae2b7a178c4b309c622248cb8add056b1c4c57041ff8e262ab20beccf515250586062808701a9056e2378c50822b00540b081150666056c55a870111121f8c3ea415b89662ad4380888905e216b208ac16109be04ac0ad870111121f8c67282b502fa1e2c08a8a7282fb22248cb81ff02f90ad638088890fc6339444388eb096631fc0ff83fb14c1056e00a8ae3002a531425982b50f16045418387e31112138c0ad918e860f12cc67a8ce529a62dfc5a99183052e2d6a15ad4c5096607fc293846f09c622243f18ce514d105860b0801507e2531425982b515c61c0444487e319ea2afc1528a9c856b12cc15a8701110e222447587e318fe33d41788a8b054a2a7a178c7e3053e0a6c4c542b585e22ad43c8830d08da2b845528a7f15860ad4183893702810c3625984e311121f8c67a82a515250bc626f829f025505861868015096653140b082f108de320c271888711121f8c27d849b292226f227dc8eb08de460c2ce8bf5265e2f4a178c59915e90586a6284b302c211bc27188890fc6339427d8abf0966524417844fba98a058423784e3110e23ac64185fd0d7a44d44d984fa8bfb17f45a9932f16c117f626f94910255058656f870111121f8c67a8160861b005418686ef020653142fe8af515c62abc55f80f90d82189e19890288bfb12cc2cc846f2306138c44388eb154a167689a8a768b332b7c380888711d631fc55545278ef2314223fc46b0d7a537a186c015298a0c3457a8abf19060a5c54e430d89660c342718701118d0c36443888911d61f8c8cb8cf502c211fc89a830d14f111fe55a82971525058655d82971531041e1828ad881930b8ca3c405193422aca00ad2db00a2041c10d8ad900a20054064810709b20584493833506b611fc3198c430b3a0e920b0c4b7099e139444487e3054a17ca083c015018e0584064805115a62b64083863b0eee1c6419a8ad714ce249c293416180a20582199c791053e0cca0adc4c70b310326064833102b600522fdcad50a3e2a8a2f9ccf51521178e5488c8315a91786207887c85bf133c18282de8a4f162c47388670a4e139a2ccc599280a179c43145d994da178c57741738f164cbc431817902e60aba2ebc0c726c90cce31683330b5d166631385988a4f149c4bb45af818e4fb2024c30515e9000e001804880a3014496d45ad8bfa222444985ad0f72246493145ad8fc62af470f898a8a4f18ec19a450387fe53ca1a0ca570682291a24dcaaf15ea2afc180899a866b031c71742a999ea33945ab405180a2086c154833507ae527c57b43d7899e527c5778c93054a22245cf8a9a866b03240284219818e18b49f6415b818e18b40ad8217035619aa0adc0c70c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bca6e87370622121463388af14fd12165418421150e118c52e80af29ba222440e82571f45118e2ee89bf02230ec40884421896e11bc264842108bf2a248c1844b852e29da221c4650b01110628e944882c70c2c0b1442b915e001c3d1867a87ff18941d8887f026636ba1fdc4850dad0fc625b890c87a33e8c43f85f085d70bac19ac335124a078219ac381071a0e3c75342f79d7e473c1bd8eae85d7535475e42e982123f12162c08b010e00920e7c1cf0f3231220e6c98d039a3e640868e7684a702ac6bb406580ca32c44484105820a1842032c065025652441294255844a0a02103c00f01e101960328207265e04aa011c62d0045068e2fc8773058a126443082c10c461da42b6866282e702fca12403585de00d2032ca6b00ca081c09594e705ee1e2c263874f0cfe2a541758825064a33945684065840e04ac0b98bd529ce300c17b878b01d633943f28821098e50143a785e70cfe01949ff8b130b3623520b9c2070256068c3c582f7053e131ca02874f0a9a179c34d8173026e008a0d1c207025629ac3c5829d29ce068c5888b9117c206ec10e82ef28da00d20d1c78b05ee539c17483f1027a131ca02874f0ba219fc075825510462094408832519ca068c5d94207840e2b92169d4510eb509265e48c0d02be2cf2103ca6b02560fec15283fb040e0924575812b15ce0cd41e88aa70d7e0b4c37794a70206189a1e8c12b052e0fea19acad10bbe339425d80a30fc21f9c4758865052e2a9c35f830918fe1d643ad8adb0c26123c19a83d107fa2b121fdc12b293e2a54174812b040e0c3c1248aeb0e661cd457383fb154e08e435f830925462b6c2038ad119ca031c3f08827105a51c413c43fb952a04ac17b83fb09920ffc52993e906622f121ffc29d02550fee56885df19ca028c3f3881102fa0fc614e8a52840f04ac5408253040e1e1c4cf84c9057a2b42103c25304922bac540812b15ce0a8c30a822114a60a5c1038aa685a71cd4203425382560cc4128424f818a02b41ec4249849248a40954249961a04aa090c30105c604820e7c46908d630c2090c0eb293208e441b881f0fc6048c090824f04a612340eb81cf049109ee35584dd09924e242c986351032062403282d310fd071e13d874a82af13740639400816f0c5c3b88f5f02ae02dc16183f1051a071c01443f18ee21a5491841578a3618dc0ab427b8bda17fc13d43d7a7420a521dbc13d16250dfe0628024840f081c7a9431b89760c6a1b2c615044e44121a0c1c127ad0cfe1db88d885031614140433b882a009217dd1590e09079e17d81e6861b040c7fd420791e62054478882b040d0c1e29e83f485e348dc29042df897e10aa15ac11d03dd0aa6179863084c70c5463b876d04c61b8c373861d12c219b209ac69d026909be11d826e8503195c1e3889684bb0974349421185fa18042a4875283c3446c8af83891d7d077e86b8f1103b30f0c87741b792960b4422541918d0e125a08bc6d9050103a60db8cf480a34b6c009c01300a2077a009c1d9096e03a40f080130336224c3dc8ab315ae289c55140e981d20a940ef40e9896e005400981e1159e066c44587b30fb622248cb87e3110e21d44138467099a0844551891f15ae2b54179921f0e823d8c36080e90d021a1413e8443125a045c2b4806306fe0644041906f0f7a174c3ff42298a86143a108c0f915450146914805083ff4a4c02841e1a5b60a5c0efc4b7002a004c567819b11121f8c2f941db88ce133c18486cd03b6122c61441db98fe03e4178405183b2004c02884b70336221c44488eb0fc617cc56c829b18fe2a8a028c013096e01440ed85fb15b1076e0098015298a0a5c2f141d9802a004c56741b781d64d7a0d1c1bb043a07620cdc4cd0e1d0636536822914a9062e18a81b70cf218a433386e70dc6256c1a9416d950608b452e411599062b7a009c33f00250326198901880274b6c0098115019205b491481a3054a13341b285a30b1905b60cd811589be04ac064801303b612cc00a80132526045423384cd09c622248cb87e3055233d40b68f62822b076c08a40c98192062c96d80132796004c91481a3002a040c259819b08ce1334271888b0fb622248cb80130622077c07c83311ff60a8c08b907312b206347f641df83fe2aa20d1d2930025066e0098015252648a456e8ae107fe1c4c473832510ce487ca7984e701ca2b7c232942c831700540c584b303362ad20c5c0c90966005400981a308ce133427188890fc64a4c0ef87770206062c1ff81e101f240620f0ccf51515077e00a801303464a4c2598467099a138c44491970fc6062c1ff87131195068e0d181db89ba118a0d1d293022b2b7454981e10569032696d829701924f2c00940c98026005425980c903360a7c08a419b899a119c27188890fc6262a08ac4b3099a119c27188890fc604541ff9293031733d454b41158966133423384e31112465c4db81150346062c3bb829d06820894877411585ea12cc26684e311121e0408a8b2d119504568cb87e309660bcc0928743013a28aa064c0c9022a132c55a929328d62b742818ade822b12cc2718c93022a0a7c19d8c1a822b234c9498f5a819322243f1942f1525009e4ce94e08027004c08a8015004e2b8c25984cd08ce138c44487e31379009e25980c9004e1334233891912fd009e259802705f2) (q (ReplayFast.packedGroup 6 0x4c59343b780262ce219cc01308110cd600984028667004c5d942ef80262eea175c01315d10b3e0098aea804f009c47b87b90a2d09ee7dc8fc306e23efa139d4590d5a2bd2107c305041d082633686250b7507fe2a3820a83c3130c3c284f682fb1ce439d802882f3152c8e8416385823bca09bc3e325c104b62a581b30b7104963d68872822b02bc66640ad8bbe2aca04cc2eb066a02640f08385224d02661c8946280a313542574027860a4d4200ac013076e2d72009c0ad004e014400984c50132004c22f8a928027014404c8027025a004c54b801515360bcc08a844304e504562e885dd022a297a00ac0150132009c028847f14be0bbc25b81251525004e09680510132004c5f7813702c62224380820882c7026401380130fc6465c57c858b1ec602743a48b58826f00540098099004e01445f9847f16b20bbc25b8be7024b1c0444487e302220492096c099025a133c09b82f3152e2a341678339122904de04c812d099e01440138a97151a2a6c18282e508fe245452f8613018e08b477783f108ce2a4a096c01315390266096805108860262096c051025a0264013813708de50bc3f18837098a117c0098c5518a252341998c1e826f0144233846f08da04dc16d8c2e826f50bc3f3881100a20b6c0288c51189a16cc59a927f010a174404e80af02fa2e02096d2db293e014404c812d08de0b6c56f4115815e476204cc051096e50bc3f1888909c60b6c00994c4800706fc1898881026e06fc18988810b7e05e4001813903d9009e00980510132108454484cf096e50bc64187e3150a20dc444802709c629e4232949f0b022a1a04cc09900a209ec0b184b5022a10ac22f846712e62a5a08ac16305e612d413d84cf00a20b6c08a81ff08be515498e87eb111223a427183fb080107fea2a812d0fc224f456e416384f6133c04c805109362a6c25b8163151a129c1728a9907f253a454b416383fe527c54b81631531126e26f8b4300a20b6c255849b293e0452255c12d15c1045613d84cf025a045224dc12d156910ae16d8a92880311b4561427b80a202640098a9d05b604b4571420985b62f9a0c4c4dd023608240ad81892711082608d815b04f5004e96d801302ae0142009c01309560142009c0990412004c54d849b08562a4a104c20904361334a1787eb11d204b4009929315ba22142038a68841313340968013252650bc3f588e91ec617440758dfb0cfe51645768885041210ac7d194d28413082420084cb27362b22266c12d099a086c57044cd802610ac265cae128b22b7a264c0d10015131606385ce895318b401180c729790ce6325833888ff02bc30282fd2385117e23384cd095211fc22f812d015a2a6a23fc467099a11fc254c4b50992138a23fc12d015a11fc0ff8a9a88ff04b40568a8d025a02b4028847f29d22a6a23fc0ad153a1bd454c445f8346014220fca83150e2e8453e4407815e02121e6c7b121310ed6263842686ff0d041bf425d85a20972170c2e127d50cd623283348237131408d424f8156093a062c0c508bd026612380988683029c1a042cf896e0f32164c5430a0908a616482ce807700ec114426d8a5e002212fc25f170a075477c425fa0fa1f4c87941db8a9a1aca0e2c303150d066e2f082a8832f4ac4483920c83130b1c43f81890bfe49fa0b9d3c5106105b6225816c8237046c20a819a81970c0455640ad89be091c04c80ad00a204ac17c81bf061e02bca6e825e815b014496d8297015a0b6c081823d048e0264187862d019616ba056c4df02560a94028902f09be131409582a3015a16f40b98465231e3c340ed841104da065c7ed84a282e7091c04c902f09be04ac15180ad0b7a07dc0b9848721ea46040e28ed101a2034c20f800b1e6e459c329871e838b43d40cc8a4d0722459a0b9c247013202b40038406815b091c04c902f09be04ac14b830f0952040c11e8891010a02b406784c506be11fa0a5d0ef0012064c76440a9838a02fc1da80a90135032e0b980cb015a00940778089029512a69cd826927a9128e25484a3117212a219ec3792295065e0cb833d242d065e87d81971d3d12ce9018665294243ea16cc217042615ac16c44998b3e16ac014448fa8c242ea246c0ed004911fe95f849f09260f6406985c90752151c304424f837e0be4a3e41db8822503a0adc4c50762093a04cd2db0842056c152809883371cdc26e93da8133014404c94e7252612dc0cd94ef08fd026614b848f08ce10cc26f81030dde12cc0ed80990f26123425a8973155e03e43609028813310cc0818051013212620edcaab03b62bd2259caa903b62bc224cc467093212dc4b94499955e29cc1108498891f12cc24744c991124c7402844b380a2126e25a94ef0335126607c9204891f48a45778297091b10cc0818aad01f2481411282a314b111fe57b847f15e5056e00a92db091a4a4ca6281ff054a12dc570805102b62032246c42125b60054246415b88ca16040ad448d854612dc1528add14a2089456f846f12e62b8c1888297154a057c1988485a0e6427a00ac2db002910ae39b861a85b710ac16d861a88c71fb40a2445f89b2501a225c44b044e087c536444b9572088453141ffa9ce07fa210ca7508420a9496d4421a5b610845429293096e2a2428f844a88434b6c542801308de12dc22f846f15061084543846314ba) (ReplayFast.packedGroup 6 0x4fcc04e81eb02760b8405b822703b2435a05bc12105022d0c3ba82fd274e02dc1338b8e832304841408b43017a14a45504121804e02dc5658121174223a43dc87ef14f50486560802716860b941318303044e0c8441b85c11595009e013828b038e0a040f38191158e2d0c3ba8891016e4bfc0d18b2f154208e4090827d171d071e0e381e715962d0c05b8a6514f612442ca8ac0838f2b1c10f8281038e2b2a140c0271599087e0138acd16860c643d582b083cf0c0c1314191816e0a041718ac903222eac61a8303043e088c1738b6b03ce2c720c8c0b7032229ea131c0b714f5071e05b8b43038e098c8d0419183220c0c0e38aca84c71dfc26b8262838f2d0c3bf81af0ba228fa0c8cac9016e009c5d88c3b0606087c11182e716e22c8c0c881c717bd0b8e013828b959a2d0c145878f0f850a2e0138b430db630da140cac7016e08e410f8a7a84732d0c97f8a6483cf0a2c0e3c299028e202455040b7804e2b341408b4309ae1cfc18b8ac7045a08e456587750986079c3b58a8f0d6a1f1c56080b7159226d4232832b024219fc0e38aa084732d0c368830104722a82145cc3503222f72140c027159a4f2c53241158f0a1f02013c11505ca009c1828b4315820b8c53d82270c2a0c6c190828b106a20dc41d845511d61f8c3da8ac90d860a047a98a4d154203ac14c8a8e85c70b8c0138a65037e045456082e5060a2d0c06389431596115417e84fd15922a8435f8fa1117a20d404e88eb1a4a07ac3ac81a527f104561718027000e2d0c26084d50762299408a87b7015e180c56594dd0b8220dc3f78a7b018e0c72171c2e3004e1f1c56042e3804e0c149b0883511d60b8c564935105b62b0a171cb430906009c18286d1168613540f08aca804f2b1c013844715922d0c3c492ff14ca0b8c13c872f1585009e5658027037b0b9c182831f106e0b545a14027804e2b2c48b8ac30d5a134454781bd05362a82013cac91596009c56141bd860a0b9c35381af092e06f42b9853b27910806100909e88ab1e1422a4495892a1272223c73d0a26167213dc44704f5162e081857b00ce0a8404745138f0611562618800888f111c7e0836d1f75111e1bb83831f6d0ece1e583c71f710a2e5658513158109f65a783b317b509e6268858a8473227c5328239106e1fbc1208a7b07ba293211cd1971742170456040738472111c45d9483047222ec04c807281c30f842ac40738516111c03980e10956114c8fd8fa481c30a2c039844702ba03cc07086b508aa12ac550827d105620e425f84f7066214a455840e181fe038422c84d3095508e6145807303524ddc30c8447262646920dcc6bf06121ccc11c88eb104e5224416875904f2133c0dc940c8a7719c42e186cb0a7512de3c487fc86471abc6f742f785e6254a00ac015096d0a360da85bc84df09bc17b828d06463ac22d1cc592536303a297c52f0c8a190c876459f8a2a20ca2cec06505d5056e094806502b60baa2cdd0f70c8643e20f2c4c300c9056e14b847f053e056a0a8c1e523e2061c0a8405189820ec4028459986264dd22c9c3f1080222a41f143d786260f5a2c6c5632651156625f8f608a3f147c3b28ead06da3aea0f2c1e5213d13e62ff85588777176c40d41b785f206dc0f7425385f2094c0a681b7836e07aa17fc2ff0a3226720f9c2b10d5e07ca1c9c40d0b790d2626a87c0867b407c76981091f950c8e17b83771d950bde137828d071a0dd4759428d87220e3c19e426f85ee473c1c9837d227d07ce17c826e83e315ec971407b83e2169c27c807a83e3169c0f8838506da3aca0f8cea706f2443a0e0c2fd0bde07ca04dc1c1014e026c1dd81f0831b119425e873d05ca119c0c681af0f4e531c24b831f152e19fc41b883b0fc6217c2418481243e2b1c0728595013a1744569851707960f1c6948a55069253c20c6c32315e21cdc233830113322aa42f28aed28b22a5c2408ac7031a2b4c4548a6d07ba46a41a485bd09ea39220c6c46709ea063423384eb06462bc42c682ff060226643fc876d15521b8c14683df0d62174499180e5118116362ca84668647119c00e883705aa120c56e86f515d9063604e80af097a2be4a6387e3060220dc5548323053206320cdc4bd0e6220d40cd88368b171af42b9c3051c7d1536261862e88130efc41743b7876e08bc115840888bf117c11384cc8a874404a5190fa8a73089411084008a5f440c32891768a4f1e2431c452588d617a2290c4c12485147e03c876506f20e1488b451b8ede299c2ee8ad68a2f176456943f981f22aa20add45908d9046e08d815b11990ede1fc8401045a0eda287c5db118114161f480d48a07193c4a7864b0ca6461227dc2eb08ce1c4c253440d8b6e49a46ec42c38586469a0e7c3850819004e00981ce8493004c124406580260192274c0130c2d1036009840c89cf004c9f744e58026529a128c01304a1138e0098b7489c3004c71544df80263012267c013150113360098bc6880b004c20244cb80263112262c01313f9102e009840a88e7004c23944b780262f5225ac01315b512ae0098ac4894f004c568449b80262a9a23fc013152911be0098ab688db004c573446780262b9222fc0131841110e0098be08857004c5f54421802629aa204c01316c5100e0098b308803004c58043fb8026294a1fcc013162d0fc60098b3a87c7))) (q (ReplayFast.packedGroup 6 0x5ca1c4c0cd1de10e1e0da838100110e161bf839d089a121a1c1c65f20990e06741831b20750dfe392904c86270a1c9c5423b8d82168a102c15f010239ea0f5c1eb040a07f40fc8fea840b3d0c0fd8f4a83d73f8c7fc82051e8903be0778bca804308ec17c94dd037e093c7ec8313004207aa1bec65b07e50dee34c806e86f311ec25b437784de1c121b9d1410526447219ac86f06690dc61b9837114ad0dd6136825f059a06221b9c26f04c629521b8c32b15d90afe86e90b1030e41920bbc2bf02ee09ec0ec836ba14e434c0c3905481070dac041436f86d6163a1b6c36b08090d961b5840a868f0dac1a3435d86d649821abc36b08e50d561b5835686a30dac948434986d6497a1a2c36b08c10cd61b58334804f0e640134343872e009a03fc07f004d0cb61c480268657161c01343238716009a190c387004d0c76238802686370e1401343198706009a18bc343004d01f603e802686030e3c01342ff88d2009a17ec37d004d0b8e1bd802685c30de401342d386ee009a166c375004d0b0e1b9802685530dc4013429386de009a140c36d004d09f61c8802684f70e34013426f8b12009a131c583004d00061bb800084bb197c47d41cf8066073a06ec4c701b9096602d858c83ff196c0ff41798ae205e210dc1e506a108462a68064840f0794a5641f3897a0aa20bec17d0689079e7e283b31dd1071e05794dd07a1006600c820682cf159c0d34117838e059c166811708fa1b6439b88a50ab107661c08026838f086c095416d889605b453c41a3834606e615183fa8347019417581a30b0a061418893cb099e089414b849b02be06e41e681c6837312148b981b92136176c7d184a68373137447241a388da1df40d140b7816e12243a081b911b9075628d851681fb03f411e41c38a06253c2cd894f0c8e193487e41c189e204da0c9c07b07d619aa0c0c56f02eb04dc1b441638ad6130c27a892109d612042da865b0e96218420e85ca8293018ca1e41158e420a32078c01f01e103be5de8bcd0dea2e92008c0110032023a06ec69b1a9902ae08681930cb23ffa04cc57d0ae201ea044c099075e009a026c0dd015604540a481c103de022403284d503ca0bf402681630e9e03bc27a8427075e104c24c416383ca01943a3842509ed03be06e811502920bf405581eb01de01940948395011207bc30092ff055a0b2c16181e50e9e203c27a857b076a104c44e8175284e188414a40ef81de0c8a08ac0dd00ca13540948163029a0454159416381ba01940948163056603bc0f9416388aa0192074c3fd004d037603284d525fe03740e180d501d202340ea81e102c614441ae840d0749058e03284d503aa26d40f284f701ba070c06a80e9011a0d0497f82fd02c61d4c3008181084d058ea6e82fd0e6a1d1c0f7816304ba154412c869d0b210756074848100c903a606e81c301aa019426a92ff03ca0bf4074895b03aa13dc3a7826328ea065e1358238830348340cb806b08360092074c06509aa03a40f284f701ba070c06a83410226109c3a3923303dd044e20a877b241903a601380650252079417e846509ea479c3a785ef0c0219fc0f3847511220cb420e84250d3603a41ed829304f603ac54c92ff03b22a5a074c06501ba070c27a846501aa1354094834107e601ac0c0857d004a1d9c10b826f01e6019497f87b7025203740e180e907e60d3c17e81e50e9e19fc06a8079022608440ecc58303b22a32089c0eb02261f5c3ec87db10ea1f8c41c8cf50912122c25d843f1566523462040e995a62a5c25d80e884df4d0c15641e780ca13d41a44197832e0a4c95841c380ca135408a80d106fe0374a6e81e50e6a070c03d841507d1070e13781c30ade019426a81e509ee079c1f784a506fe037421484270e8e46340f7426f838615bc03280d109ea01b410fc51f004d070e06e895b00ca03441bf94dd25fe079417e8735038616d420d83e91189076638381d884232e545ec836517e1079e068837f01ba537403284d503ca0bf439a83eb07ca01ec257895b0ad6106c0e141d985fe498a06ec0cf01b90756032878525fe0794108827c81bb037403281e505fa07548f3834101a613d40ec826f06be10a401240dd80ca079417e81d523ce14d426a83410e6a033c06981d9043e09bc1af84ad004a037445684ae83b301943c292ff03ca009c16982110501075606981d900ca1e140ea860106824bfc170826f06be009406e81e685c3033c169c02704fa0a020ecc1d500ca13540f282fd03b107562f7806505fa075406980cf00da0cb4122828b8ad6183a122c245004d075639a81e500ca4bfc26a86010eea1d1c0ea428189ea026213ecf3f0c1e16d2137c0d3270507562e8802f085e09bc252837f03a909be20a842e84c724d4a3a42398ad60fca10fc35d1bb215ac03d41e780ca13542e8802f0e6a0794257874709ea53fa0eccdf709ed075618e8196838f040c2728ff4834718fc12882a508d9064614b825080030cd4274886d00020d52099c5f5026605f462b418991c2062477a81d31e4906260e881d520cd048667a80eb1d3902060408026817b0eb4137802680f70ea403d8026816f0c241694027804e2ac409484aa804f009c560828103120482013c027016e1f1c53240b782420bf45a182810a320b2c3ba93a70cfe02f455084bb004e064441b87e3103e) (q (ReplayFast.packedGroup 6 0x203c6254381a1ae13d48684377a29a13d48ad436b85c20c0418984f52219097e2a385a504261484233422d83b20c6c76b84f51d99084e2a3927f0b5603a42d48ad50b5603a4253825f042616ac074854b0a8e15241b5837714ce03a418e837f045a08845d189bf101e031c04e81d1001603521bfd10109ea43ca1bbc36b0426200c4ad436b842616ac074854b0a9217743288001063a51643b1880f21ae4934868425f842616ac074812928b20a8c22142138b5603a412f821300ca132a109c1290425097e2a3927e842716742d580e90a96151c2a485a90426148456b804d244a299c27a836b04be0c7456a42138a8e14842d580e90a9615242d4865106ee08b41138a6718c2256c02680cf177206fc0d5821286ef2af460c804d244a0c745af84f504be0bb40698ecc86d713d4069821086cb0d642b48e8f0586428a15fc36b05020afa0b5c08902d60f7a1abc549101d0d267df824d228905ae8f585c702d50d1e161831b22850cd680a831b20090c567679163063644aa181c303127622a452e431386260a041708eac86273aec18d9116812f025c8a28ec50586448217dc59f0e2902b653180ad15710bb618d830122510b0629f854522390a3e00494db007e3a8a04bc097222a0b8475540978636025a041c083113509a627a916084c745848a094d72025096611e912d22ce0c6c768423d847a44941808eac847b07641968ec884770c548ef417781124bf40bb421d9ed63da40ec8f6c8423014c86890e306363a6a101c31d06ed02de35f868705da02da0d1c49b00ca0bac27280f30c7e104416d84a709f6176c45488e9118226fc21087b901ca03ac04e8341144e11fc129846f047a00940d1881308f211b407982cf0d7e080c33d8262840703cc31f806505b619ec27d831d05f504f610e813c837706ec110888283eb0b049cc413d827a000209bc1370a7906068f79222826b3e141908f72821b3c5479583211e510416891914705863b1a04bceb905023b1204ac1350421020e2d1823b0d7a3042039c1b50ade14ac4aa405380a60c040ec8e9480a73a6419690ce807b01344ab402d825e158c12c85c30ff64e343418eea8003000482082031d060d5c01e86f704063a0c0009041021e04347ce8fd1005a40f4029904b0dfa1bec7eb9043209a412442c88bb066209a49c6902b0fd20acc1388185207d014e016820300020eac029802d207a00f40c080012082080c741810d1fa222ec815856906aa21649c6828f021e3e7437b904d06620ac400481850b6205a40fb9311208e32d412c8ef1012a3d3a016c0012082080c741810d1fa2043c7ce80db005a412c22b828f267900b61018e831a9223e4000904100a6043c7ce810d1fa201d404b8ef1005a00f437b86fb209a412419882692076002415983c3030a0d1c941808280a7080c741800100a601547e88073205500f61018e83007a3f44000810d208100f61018e83000241040878f9d066a080c7418313207a40ec1a49043000241042198435209615b438b81f52092329c42488c3007a1bc433793d9048e041219ac313207a0d2482188bb205615a41018e8300ae0004820903b066a0cb2189c0012082080c741903b11f2352403a8009021e3e7404b8ef107860d9204bc0db008e24040128097062603fa1b2c2031d060004820903b065a0024019836d06ca21b21b7c86f06d90d5e1808008869315fc101800101110cd61ab8354840700241018001208240ec1c083490742410c82685370dfe1bf4824904b0a164c4c7e8902b0aba042c7ce8269051241141e0864d06fe06141b7833511450dfe00090410702080c1a483a120861bfc824904d0dfa412c2858fd102163e7437b922a869340f41a485650ad2412c989902a869340f4069903b00123bc41e1803904060dfc1a4435790aa21ec1ab434987060d241014381a66e40ec1c1800904060004820803907860e041ab434580ba073c1a24383886613221c0c879068d00f60009041086a10dc01e904a829315a40a442038012000482081d920750606000846b208105ce24a845a807b0a3c7e84001830240ec0b98001207a0e7c7418033007a410c29b820307022282101c3830406000481e803d208640ec29b800902e60fac28490470aae0dba1c1c203207605cc000903d073e3a0c019803d208614dc0048f4f19921a2a1c0d1e519f5080e0b98001207a0e7c01e81851d164df40cfc15b0255000681d8009007a0d3c03d838100160e241c1803d20860f0c0cf82030a1200020cfc03d2086067c421925b0ab605cc815806306a10e0e0468172870311dc0b9c03d2086002418c903a807b05cc74183a3007a40f481d8281001105ce0b9800886ff21441b2d1e5068d073e93b836c82e705cc0c0c4f5209905ce0b9904d0e4a41340328a1882e700f481e903b0c7e0b8402b81cf06ca4114435865b24b6411c2b08350807b00241ce8381007a0e74135847d051a09ac01e88f91a9205cc278890e82e7352401e88f900d60e740b9818109de41320b9c03d04d606d423e84f512d500f62b7839d007a05cc135806b088a0dfc1c18431070e22d21bfc17306fe0e74146417380120e741c0403d80120e741c0839d0a7a352447c88af20760e14825839d07d6411c2af807100120dfc2b781b525be16ec9e390490a62151c7ce8671208a00f42e183c1098a) (ReplayFast.packedGroup 6 0x1f41b981d9059a444203ed16122520a048a6405f81c24bba02ac6670386119a029c3b708cd00ee1e5803183ae299a00dc03f0699004e031894c800b004c0d581b500fe152c2a385490b5616a40c28009051e017c00d8053012e00c44b187ed107e496c01d807d030a16a42d5807f036a06ac009854b0012017c00d80530a92025c14785470062258c3f6883f24b600ec3fa921305863efc002839a80773a8c851910b1f72015481f827106ca10cc6c981050ce21b0401d405380be006c03f81b51166014c7518fb902123ffa029c05f069e006c232807f0a8e16ac288807d00a60ba4131405380fe152c0da828f0012004c298818500a501f602f801b0a9601fc0da80090026151c2a48ec11d8a39e40e9824d000a1d8a02fc54b00fe06d41478009002606ac2a385ab0b521454298818500be01f4760805392c61fd4909805280fb017c013832d216645844b187ed107e037c8b183eb1f06059467482710ace459494f825880bf009c88c911d1d46428c4b181d30fda20fc06f911f07d63dcc674856722461f3c0554027804e446475182fd2215009e013832d058644f2013ceaf05263af200dc54b00fe06d41478009002606ac2a385ab0b5214c40c2801b0062258c3fa9213004e121c21980530062258c3f6925b1d46442c03e8364804f006c2a5807f0012061400981b5051e16ac2a3803112c61fb441f80070356017c6e48ea32146442c06f88bf004e3dcc26a83e50521017e2a5807f0012061400981b5051e16ac2a3803112c61fd4909853100a700141a6403182864472013c347223d006e2118547248616a42d5802d000e009c00d402d88924dfa013c54b00fe00240098547058e0b5c0178dc903da074c0028a668037152c03f81b5051e002400981ab0a8e16ac2988185026e020c1fa84a1077200b44598027223a3a8c00d8ffe805b42dc85c86450ea9009e4598027202639fc2808334804f0d3c23280e50afe00b401383cf023100b600d8f8722e2037c2b187fb1dce484479680b1008e331200dc05f03a61d54a9c80310a5e45e4226924c802706d403f85ab219e014c6d390e31d3236a400988b31fe204247d7801b07ce020a00dc07f036a16ac02990e31b4e433c00985a9030a152c000854921d63a644598ff102123ebc2988547035642542118da9003604dc7b590e7051e12848748217005a00145db408387c20a4200dc1b50b56014c03f90e3219e3a6400988b31fe204247d785470846490a009ce9905864362002c01b00260a8c14c85490a8e081c00285ab00fe020c1e585db157a032c2a48547040e22f455e401b8b5216ac2d280130546001c2a48547040e001403f854b0f3a0ef48ba8e2321de176c271845f18c22dca009c0050b5606d403f854b0a8e15242d285a90012004c0328127030610b40e081430036176c21541c180ca22cc50c834a830701940c14127802601942d2807f0a9216a40938183943245ea093c5a90b4a151c03f80050a96002400980e500ca0ef40c185db09c610ac12581268307019450c9174824f01942d283bd12b6027425d81270fd623a427d401386ae004a00dc349049a0b0c73c4013800a06ac0da807f0a8e16ac2d481850026019400d8083836a3b0419681c08037144428a85490a8e019410886eb009a0ef41e585df0baa006c0828f2f299241c200dc5490a8e01941088535244a152c0418645030600242b385110a6204bc05887ed107e006c3d08671202e52d404b4183a172097406381f48107000409780b10fda425429885670f4219c4875401380fe151c2d58511002606d40418143a2820b0c7604083a0e252d400c901305d23b02009c5a9000a004c15683c90796176c55e876f07ba0714a63401380fe16ac2d4829d020604a4243801309ca403a002c5a503f600142d284670b56151c2a485a90afe020c14c8a970286084457784b915da0c7434381dc8287169414c8a9702862ae44cc843c828716942338549101e0a642d28467035606d42a485a90a22145437584bf018e349490683d7120210ba041c0050b4a16ac0da807f0b52144428a814304261bc40c180830209084e2d2835708cd050e00285490b5606d418b80970a9601fc00485a508ce16a428885150a62061440786f1055a0414123867102860b243f988c30d22084c60d86c117ed084e4cc81af079622f2108c775244907ee0948466800b16942d58317035606d403f854b0a92061410981fb08ce0024002821109ea43bc4c287548423119c407853c800b084475e90b303a61d5400281f922c60fac7c141fb842616ac18b81ab036a01fc2a58185065a014c0048e8f0eaa07e40fd8e7307d63b0a109c5ab036a01fc2a38213065a3b02109c5470b4a119c03f81c184d245d203fc5470a9216942d5821304be2b4c03f846703b20f041408377045a0704233407f8b56152410985a500fe16a40da831308ce0dac1c1407f84261694233854900fe0706407826a80ff16ac2d485a50a92151c2a58213070a01fc1808467030a07041c082ed09ea44dc82f8f7b0eaa07e40d590aa85db119c1808381000e061417690531eea37343aa81fd03f20c5485283e10ab2325a0e0c5ab0b5216942a485470426097c569838506020704067852c838316ac29e82130b4a097c5698467000e151c067944b03810e16756838388ce13d475282ff063a)))) (q (q (ReplayFast.packedGroup 6 0x71e16a800083831b3c00041bb8e3600020dcc939000105c60b8800083471d44000419f8e5e0002036c06d000106663f880008323096c0004183a77200020bdcd15000105e6407800082cb26d4000415ba33200020abd4fd00010556670800082a33194000414b99b600020a1c78d000105062698000827b1204000413788f60002099c4d5000104ae25f800082531dfc000411989ae000208bc78f000104463c28000820713dc00040e389e60002066c4f1000103262768000818b1304000403d807a1bca061c4eb000102fe0948000816f158408240a98002130490480cd20f1026e55985db157101de838821e80cb3ffc80482a92021018e7dd90010216449a02ac47500010056241800180ca0bac00a82db0001005600a80b708ce11fc1dd84a68003000400a82cf096a11fc951819f093500060cf801500020ab400a813c8003000405b8467022e1394081812b00aa1df404d401582560a5c2ce80b708ce068c0318077002a0194054802f137e230404e80e5036e0c9c1988257204502a603b80b708ce176c25340638152018c15183fb00ee000405b846700ca0a5c0bd8331099e050c11282350a8502a619880a9052e040c26d92cd05460c44000876b08a2115c05e83a525c502a600080b708ce0a5c19881a31ff6026e80f8653019101de1b0812b054a02dc03280770f260a5c0318fcd002a000423381a3099e0fec11284b309460314902813701a2053446d92e280ef005426e80770c6a071a03bc3110662383a031c01505f202dc0328063015202fc04d406382560a8c00a93cb016e019409582a50f26119c0ad81a3061e06fc000806301864a049c28e811ff6407c0cc83fa80c70054095830f02b6093c0df82f9095a154c9bc82dd03c6237a02ac77d022e04da00ac0b708ce005403284210bba0baa00ac001016e119c032801500aa1e4c031860d22024624329917480c7021404e89bf0b3901560a8812a802b005400080b700ca18ec0ab860d00a9005605b846700ca108400a84cd0bba26fc454809d010a0cca00ac421002a167405b8467022206ea00ac0b700ca138c2338421044218346589100800300540d5800102560a94000812b016e1c9c128400182560cc400a8571016e48e40bc812b00020bd40f681bf032245ca000c0b7002a15c42db85312472014c0bc806500c6000488090d709c600fc1de835d21de0dbc4234063802a15c409580b702f248e4197846700ca018c14b807701c6138c0d1902281c701941ef809d01c626fc17540e3816e119c09986510295018e0ad82ae80a716f400285b4802b04ac0a880150282034c4ad80d101c602dc1c94015828206d40cf8141002a1f4405b80650b7a04641d080870746059408191fb00a60004158818302a9014e0cf8141002a05940818433016e16f404391fb07460e8408c87d108ce0194029853900c6060e3c9831109b6517c8ef4063816e119c0318651091e04ca031d0c722b6422c0c3856900c632e498d835482cb050400a8119033e1f440b294fb016e019427181831fd23f740c38592830702dc0d1846682cb050400a80b70b7a0e8c1d08119033e1f442338065000205543c9816509c6068c7fb416585620c4405b849323be152469c4155a1ae427c88090ef04ca438200ac01501c706d40a040158e4e05043e8815500021c5c09587210e560a7c1528015085a038c1004155816e119c1fd822b08410506095814102a30cc405b82a504a1050605b8331064e05040c281510a9649a48c581550322050a0aac0b7030a152c2db851d24d2019416c85bf019e04641ef84e31449050e2678185016e119c112909f220a18541244141837204f619880b704a104ce03283f1016e119c2ed85dd07c653dc2004119816e01949c840f380d246b205bc12b252602dc15280b70f2204640a08183010203cc2ce909308fd03ce05b8791023205940798669038204cc49182ab082e11e434b8871084d04ce23f8143099e060c05b8791023219ac2d0813302aa04f421041c1854a02da0c1c13307f505960b280b7053e126a0b2c143099e02dc3c881190cd6050c099827122e6040c273814102ca0bfc1fd815f0e563f9a0b2c0b70f2219ac0a081430266100c177816509ca040c8b984df040a03440f54119828604cc309811902ca0fec26782cf096a126c0af8f9f0ebd059614f80b6823302dc14f80b7054a060c099811927e2059208cc0b703060aac32d87912936167417984bd0306174408c4183816e1e44099866d0b42165c0c181c105ea1cb416882cb0b9a106436e80290e4219f20e0c1331daa05920c1c0b70f2219b42d0837a82cb050c09983fb084211fc09e84ce828704cc0cf821882674dac05b41198cfe1d14473832528aa11fa05bc133059e067c095859d08da126c35f80b708fe046416d84110286129c232831d06b619ec96185d701e6212c26782a306620fec0af8337217625bc4144119825613940818118828711b40cf849b0b3a04ac16d84a705460fec10c8fcd099e057c19890bb217e25bc23b88d1040504ce949812a81ff0ec426c8132818b0ec46e181371ff6136406282b701fd04de272830c824f036c16241198dde189a082c1cf06a10386261878909ed037e18082cd03b23a82058d44503b619b2055c1ad0419025e04b81d90642439204bd0cf04f6434a03fc07300fb) (q (ReplayFast.packedGroup 6 0x42c7ff81b5051a1c9c0a8858a81bf018c04b800100f9036e000822d00fb15bc03e4091836601140ac92e31f7e042c804405b80be025c01f81f90526016c0c380d301b615542b7816901223c7a06dc06301be025e031805f0426025c098806b02164bf400480f90642036c3e7901081f300fc88d8c9f01a61fec11b810c81b7017c109806b25fa002401f815d02ee025c0fc805b064245b42b380d302d20434048c7fb242222c2031c05f007e010c0318213012e01ac047818501f21f3c06d802501220454190816722d90456021821300d6036c0128091011e061401f911b0aba069a07cc05f00c6084c0358097007e03e488d8c9f0ff6034c97e9211021a4acc00440f98086017c031821300d6023c0c2803f012e07e4190901101a64bf4086800901261a8c458405f80be018e0008115051a1c9c0ab405f80c6010c13d81d9007e084c6e98dd100d6023c0c280d31e32024c688805f225d018e13d81d9007e057407c8213012e018c03587cf2262034c0bb85671dce3c6207cc2cd03b2000401f815d016a037c2b7856b0ada086410b911303f2192c0c840df800201f621681fb2492078201fc001007e01f406f80f903b209ec16690a70346428207cc00101be428c1908293216a068c85640df81be428c1968e8e81bf07641808e8c80fb000403e80df04f6076400086c701f215c40d6945f0b7103e6109861900c5037e06f80f902a61b1c09841538426042c30c8fff06424042098cfb906423f0a07cc0010261037e000807d8112054c013403f800201f406f90b3192e15f407c857d192e000412e81a5192e382c706803f201e114c02880d30012438c8af819522321514086872311ae14b40648234807f0024871915f032a44642a2803f00b2034c3df810d24ae024c3f687cb0171037e03e80df06320c6c0b981bb217a069483d803f034a41ec097857d00d61b1c0d486191f92023c0bf901b008207dc06c800d1e6506ee000807d01be0c6c0b981a38ade097413541818a8a074412d41738002022474881538132097464b40df80fa00048528c970afa037c07cc25d0111037e2be8c9721a200040d2905301be449c32980f90a1a034c0428f1715a61c7c29681fd0192082c8958845256903e686891270ca6069482981f70e3e257a06fc00104b901f60008213004e08640a98173214a25942b881ad01be414c2dc8b03017e01044ad83df00fa14b41ba80f916be1b54299417382a6009c1098001050204c48574153804e084c00090b3026315c40d680df0b72010ca2f40f99e523c5c1408f2081eb03e407a919c81f304c43d293ae802701740fc8d1b017603e496888530025037e03483f680030004069826901bd000613281bb018a00040c040df8376037c01341518282009c00881e102e611640339304800300040a081510cc2490a011c0ff24fd0006a6581a301a6009c0678c970266052c93f8155004600040a9426584ca06ea134c1bb030205e2132c179004d08c60fc809300b618fc118800903a21d54654911d0cb6447a118c1f90fa206cc02281cb25c608c47ff93d1102d0886110831921a106ee109808900d606ec069809f000e098c064805f0ccd098e099812b020508d68c0912d0632459a0ddc0890333034c04241798ade097c0cc819f02f208d4064865f0a92001c208814102560d9c19f80290d3e19cc22e890101b6027ca2785048333097c095856f20e209ac29e8133030606640dd8017001e335432f80b307ea4ac4a7f81fb0a924edc00c823f06a5097e095856f00a604cc393810284bb067c924817884b315ac029419185fe06445de41ed858e0b5c27f81ed2991072680382812031065e0cb8052838701e41a5827d067903be0cf8c97018602fc1b492ef20e205542bc803d0386085c3b381c901dd092e86790d305a643320bad0d90552433a08bd14722da0aa48914111a15a0aa4851407180e205d2064c1110496151c33080c926ae182c026860682230444035811704b2174401780c901c64fdc0038411046a420c12e82892915044608893f70111045e08893f7011209643a380c901c64fdc2e8800700d60da49778957022e1104017825d01a24ac212ec4af210607ec1dc848c84b304449fb82590a220224035817906d1096e1e188d6846704348af90e31f0608cc85942598222038c9fb82590cba022406892b1084d096608893f70112082e03580d1007a0da4105804d0c16148c142420b8c0e082c4a44111819215bc2a386612492014c088860703fe171c0bc830684974fdc109c24b042508661168218830303141ef83d90cc2127c08140df81a20602013c02701be009c12c8ea505023ac212cc02705c20c6c886424d8ca619448bf424b849a09ec125424d849a0b340ec910e849b093488d4251842a3ffa126c293227d092e10982e30642442a124c7c714e508d620881fa845b08b416681d9219908b686c8293219d088604b90f08433436c871828121a1084e1099119221a0b4c8934213842644f4154915e84270a0418c914a81c30024140906280030384000416b82d60002108d1e9000108161bf800080bf017c00042038f7600020b9c173000108061bc800083f73e940004181830200020f5c5270001058e0b1800083c70b7c00041e1892a0002028c05100010776384800083b7078400041d78d9200020e7c68d0001) (ReplayFast.packedGroup 6 0x11942bf807700ca023c8668ffd06863dc47898fb700b2216c04980d9232e1e7c3d287c50fda1f3415980a511fa091c1e383c5023e04fc05d874504462af2047c13d002a4fdc071803701a601540488069008a02fc03b80650992023c3b18247056501960e581890a8e0192047c015017e0154008813d006e07c406980e327ee0244159807700d20ca400783c1078601fc65d80e10a8e15c49a0806480ef00541304069a7ee02fc00a8261006e04f4047806927ee038c02a809101a603440f88011002a01dc04c8097047216ea050c0931a35025e05091570502092c85390011e32025c7bb40a186320b4c88b40998bee25e203bc13d27ee038c00a806500ee145435880b080ef04f400a93f701c6019401b808f00d20154048801100ee151c04c824b05020c6486e409980aa00dc09e801527ee038c008808f00d201dc9fe84c900ca151c00b809101a202fc23280a10132293a050c195057d026603c812b09762d94089842f01ca423203bc09101a603440f8866d1faa132403b807b00fe074c4a28a6680ff3c6c1408f2480f707440188a670786028485490032222004c7bc407780ee037c018c3c7006101de78382811e11019603292af0411019633582f10cd100de00893f7027a0c4c09e8015017e4fdc02a80c301c601ec64b853d0ade22cc83880d50b7653242a3854b147e318417d807e802302fc9fb80e3002204f402a8015018601ec01b80650a7a15bc459907101aa16ec00b80b30a8e152c1f6866903da020c1a54065a7ee004409e821e806f015409e800f00ed004609e805501c64fdc04880d301a207c40088037011e4f1c0158045099204bc03282b504da0b0453381e701d605143f68f31014602647be80611e91026605082510796028410a901280cb005405f8065027a01540f880d101a600dc9e3808f0056011426480db0132151c10640db825e43948088f851e56446c7e1809303a215141598215048e118a04cc13d006e023c02a80e327ee024406980d103e2019405f8015013222440708f85227e017406d90e481c3005409e85470e2a16ec91b9075059601fa01bc0e327ee005402a813d00d2038404880d301a219b4334856b0b76152c4ad84c904da299c64780f51e2a3dcc8518037030e08c207ac0f500763c7c77088951e0903d68a08f87112a42da070c069009e04f402a80e327ee024406980d103e2019407090e51fe23dac78590cf212a436432d8093007215a425080f481c3019409e805503e2034406980e327ee0244027806906fa036e8088f851e56446c89f90b50ad2024c0fc803901e9026605f82b2812301ac0704065817e0054159857f01c64fdc335866d0ba200bc09e805501b607c40328099002a0244047806b039e03a615491488123091c2bf866b0cda18fc05f800f0056011407084c9012212c43f69211107e22841588271259204449898117047e09d413f917a81b74fdc071857f017e030c00a8055027a01ee33685d1005e24c4335812b00f6064c15983e125de15d406a8017001e02cc2fb8139057208fa04cc57f00aa04f40408099127e325c03d40998afe026409e826f01d2020407193f70cda1744017866b0186005402a812b08ca034c0328adf15aa229c25d812115322244579805f15ea1cdc315818b01b628a40484065827a04ac69b80db00c903a605f8015027a292c1378aba813304f4040805503e203e404c893e81c74fdc00a813d01c603a207cc055027a07c4a6b807a81d316f41b8916e81c7005409e85bd27ee042c07480e3065608bc87d40e381f2038c08540e9949e03a452a410b817e04f408580e91565042e05f8ab881f300549fb80bf04c1039e336866b0ba200bc1ff40e3831a2bba070c26b25de19aa06fd0df0502435206dc06b121e4bba064c653134d028e09780e7014602843d487f5028902d605a82d306323eda05acfc105023eea057cfab05023eb204bc093002502460ba90e480ff0acc48282b080e702fc55e8abb28b22a3202fc305035d016e9ae87170d4100fe32f82628003016c01f80010122034c0688ee3043a3dd47c183c3010a2b4c3288f9101923e3a02dc09100b601cc02f803f004e03447be82931ee5017e02d803f00020764180805f004e39c42b7825d0a79017e16681d900b600fc00080d103463dc202dc03f0112016c02f81d904f603447bb405f80b6022401f80d10269016e044803f1192022401f80d11f1a0c647ba403f80b600fc11a803f012e016c110800100be038c90480c9049a036a02fc0d300bd00fe00080af00a61c9c00080af00a6017c01f826b03ba025c02d80b502f6052c06981ff0a5a01fca828ad281b714b4569403f80be0004057812d00b600fc10c80db20a644340c385691dce257a06dc21900be0004057812d012e016c01f828101c2061c0c0880a815f02d41454097816a02bc14580af00b6438c88c800100be00fc096800901b6025c89e40db815e01cc02f40af807e016c871805f02ba02d48af818f01a608ca04bc7bf1129017e05a805f00020224013856f04ba022400080270ade014c06a8369040600640958179205a02bca7c807d9206055202fc001011201f4013405b8002016c04480270ade017c02940918002022412f802680c71c9c390815680bf1c9c11e405b80be018c04b80db01be03e4149805b0122002207cc0011f72))) (q (ReplayFast.packedGroup 6 0x7c18d8de5000e00dc04081091f7a0334038808307ea3dec89c83b90cd218fc2a381e921ae42ac93c85631dce072c07d8f1c806f15bc062927f0762196c07f83068067104c1414029863601a200dd0190036401a011c05d0209006e014801b018a01246a081d90636011480e8e810ade005401b802300a500a600d80c5077a01246a08d4300963a04019803f073a403402a90250ad604cc93f83b100a2151c9ab802902fa19d481490270aca150467b931f06b9015602b801b077a02da025c01b00920e8c0a5404980da015201fd01d00da076200dc06d00363a0418d9006803701b4022900700aa00fc0ac8fe10036034c776401b8a8a0f0c19c886d23ca006a01fcffb026618fc328864b204640940ff856b03ca01ec03b8052802700041a78019002500860a4903e80330d3c054802100320046008800080430d3c9dd400383d602fc0108abd00962acc4c78021017e000c55a8001012a2afc01f8309153e0c2c53c81bf0b3212b40b8819f00e6093c8d480fd0451000e05f8021157a012c55984b90002025455f803f06122a7c1858a790092016c54682991152298c17c86a50005016e343884122b21492025c0bf0042160455e403f817e008455e8581017e008401f8ab50096239c19280bf00422acc55e800102e2067c20880730faa487c57c80e5013a078c34f805b0cc2197409c899327f5016e20881e304ce07ba025c0bf00422acc01f8ab500022af402491bd119e3d8c44c8a8d0cfe1744531819f02b603b402580d3019e016c08e404b81da0be40b0804a807f02fc0108abd0e62000404a8abf009213449a888ef0fc6465c25e82f31ec62be409581f30dae103c2048ab2804301240318021060a00041728279063e2b8441a841111d600fc3e4830512ea1d62031c2e700420c14000831f106e1f8c24b921f0cfe03940eb405b86c647bc05e40218002025457b8001012a01240b88273153a160456c88a914e60be4010883712de471c40e8a89028e296c0e3822315c611ac8714021800202540b88273153a160456c88a914e61a9417c82e71f420c7c557899d0532000e01081bf014e16642568002809305c402481eb15e501260b88001012a02fc55d804915ea160456a805b09a22b7c01f81c70c3e38bc477905680b704ac173831f041e023c02f403f840206f409b82e5060a0c7c41b87e301a2033c095819f007e532c56b83d30d8500fe5388ce502d62b5a01dc00d0001009e1d38026803f15bc0294019803e07fc01f813d001a001400c865f00de18a402d823e803300fc006865f036a04f410f865f017e018c156803f001a06ac0d881b50076001409e812b003e07fc1f5907101aa01bc00c94c90826090c630842f0e160a5201dc01f03fe197c01f813d1166087c3ee80d301a2002c0f7804700623cc401d9124806300c478e82811e4d011e8ba915b050244da00fc04d2766079400f865f23ce0b1c2b5807f0286018c15985b102c6000200fc0630ad6014c09e8063009a4ecc2b580a500a6396c031804d2766028c0d580050ad6029402983a703ca04cc0b2814306be0fac1f080d5003e18f4014821b03ea0ab4a08890b1751007e0a1804d1cbe007c2bd80470161007e0a1804d0166007c0809437014202c60b681cc815f2b641248af0814715ac0a180a2814b050c0da80a3a43a081c15940a1808e03c4059409b94b2293c4548a4280c700540314099957a26fc04bc09b1579025609481190371023e1df819a810b45748be82e11db501fe04a821080fb1abc072815a80f700540ed4077827a040a03ad14922ae0c6488b40699d5a09f48994065a4fe021420380cf00f900de03592ef01a20552008c011006d01661fc8adc80ab406418c901e806f4fdc01b404583924032021c141026e040a008d3f700220a0418c9156806f073c074916e80274fdc10f4011839e445c1699132801b0034042800d0256490c008813d002a033c9fb80550186003400980e701de01d400380d30ba20f54017829106960cf40e1802b86323ab2009c5bd0952046c9c485c524fd004600680cf01864afa006c01500aa04f405f93f701c6004401b81f101a2034c0488069001e00ac0228043099204bc02c800d00ee4fdc00a80bf027a038c01b80d300220164140801300aa07c4048806900860acc44880d11dbe3c1c0158045099204bc006863f1e0603840c381f90eaa01fa009c13d002a02fc9fb80e3002200dc02a81f101a2034c04880690056010c02284c9025e01640068281001e004c7f78f4700ee3f942b481871dcd004e09e8015017e4fdc0718011006e01540f880d101a60244034802b00860114264812f00b20034007807727ee005405f813d01c600dc00880d300aa0244034800f0056010c02284c900b207c4068812f001a004c14082b311223da407081ef00f5004e09e8281025e01540498065015e004c7d4807789524802032c09300c203643d287cd0171003614082d30cd60ac405a900104963c647bb827101b2028400690a703ee03ca02cc055006e01a402284c9025e010c015813d27ee038c04880d301a207c40088065016a01dc18c85451efe3c8c80583c30126016406c80c1069901de097824b221e3ff47b88f1300b20364959809310ad019602a803700d20114264812f008600ac09e93f701c6024406980d103e201e400880bf002a) (q (ReplayFast.packedGroup 6 0x141018001027a001402680090006001c006801d106e1f8c00589bb15a5002e0038001027a0034004800b003a20d4475830505ca09e40078acf0dda0d6c35a80270eb203444ba400f800a0034004800b003a20dc3f1830505ca09e402687c7087a1b0c534807d14bd0036000813d000a059402680090006001c057400b800204f40028003009a00240038ad515da1f1c5374005800204f405f8003000a002c3ca806c80170034000813d00060024003800b03aa003c7b188e90f72090404d808d23ad003e003801280170034000813d00060014004812b000e004456b8af7001e12ec1828a9b0d7222f4072809d06820584129800a80230034000813d000a0024095800700222b6408386ad15220a9c5278241045e20dc10782f703e602740a6834102c20cea008c7130a1e23a407587b90482289c0088a8b0542291a008c2a705362922006c001027a000c0028009000e2b4c5778af111521ab45368a97001a0a9c52a805f041e17441e3809d00223f6454140119302088c41b81c705364b1c02c8ff0801b000409e800315e2002409580bf0f2a2bb402186f515b9001600482e5000204f4001812b000e02fc08c81c1001a2b4c5778aed115251645368a9727962664541831f092e22f40d788370cfe02742e883c7103a26247a0814f000a295411192a4801b0024003800d0022004e56b87c714e10046000813d0006001c00681d5001212f47b189bf11d202743dc82410fde026c04680d5018e001c18193b114b9003605f8001027a04ac0e0811900120b94003800d15aa2b5ca2c84bd15224f2c49d8a7d063e06bca638227106e174404e82f7038e26247a0814f159e293c002846b27cd0036000813d0006002417280070976003407281230fc61fac41b88e92796316c20f400d800204f4001812b038200241728007001a2bcc0078a9b27960714543831f117a089c41b883b013a1f8c40387b5036e1b0c09d8147029e29642c281a1033a0954087815f0c2643c45568d8b1bb9003e25d843d292e032c0e2822f07ba2962006c001027a000c00485db0e2626fc46088e9013a03ac3dc8241144e1fbc0068a4715160f7453a400d800e06dc9e5814714890026000813d000604ac00380bf15662ae40048abd012e026438988c1115200bc04e88e301ca03ac5318805151a06dc09d8147149600340e093cb157629e42c282250342067403c810f02be07341028a9f050e095a006c001027a000c00480bf000e025c55e88c101d62a3404c809d01ca2acc4548a6304a604ac0c1834102c21e54005c025082a31ba004c0bf000204f40018ab9000e2acc026816514c602b43ea82bd005e1f8453c88eb0406031c55d8009156a2574208835b1fbe0ee4013812703f5002605f800715660af453c80c7157e4d44a66888f0576184c01a8217045605bc5254007801249fc000813d01ba13e4780800701a61d1c21c40098332000409e8065011100160008095038208ea000c001001200049fb800b000a00049fb8244800b22cc002400b80024fdc003821e80134fdc003c0070016005c0f081fa800f003c00f800d00ba001c1d1800f22de156c8928e230116021c04680d300123cc2007c0d3002a003400381370746021c0688101001e035c02e801122663ce401c83c30126008c009836c802b0344006801b00c2001c1d1808b010e0234069809f002a45bc8928f8b1e62156c004c019077a0f2c8ba800910b20d42004d16f21de4e343d78c9f256642ec004854f161e15dc335803c8033024c01c853721de0d74423884d23da1ebca2185eb2566072c8ba93fd00110056030800f002244cc79c80390786024c1a2802306da03dc009c507024900462ad84e103be008a007cf931ede3b940648f7a801b001c1cf83a32292438488b91570192034c7934007800a00a40098007050201d43ee906b001a03440c280d3001d001e002800700520042003c0050052004c00380d1002a445c86b8f7b00ba008419c886b24b60a3400c843308a20d642b2913a804318fc32582592271001e0028029077a001c88b4013a24a0014014914921de005401082a922de1f7400480d31e62007c8a482a922de07441e58895008e42ec2a380aa800f00143ee8029002a067c068800d0026034c0d68053007a001a014c067002a113c04880d101dd00868a490ef000a019c154916f0fba00242a28f591176010485d8f31030e074446b801f81a23e2a00bc19f1945002e0368005800a0344002800b033e01ac0008015012203ba005c001002a00140cf8011007603440c281b301a6002c0078013032d003e88b914921c23e040c08f26800f011c1ef81ef000e3e2c85d800921de21748924007850200c482f4005800a001c0158ec8800f0c8c13e9124800b000400d801f1da600142b8856f0ada3a4c75d8085087609dc00681850041001600f8c9b1da6000400a800700a618fc01480371d7600b40cf800d20e214f464b8185002e003c0278e751d2600141f08ed90ac63a7c7738ca9198a39ba002c00d000a04ac1838033095d00de0cf80128053007c76483130002005400f8ed300a6326c0168036803f00a48b78001002a087c00f863f0ade00b47118007006e02041a580cd00e2020c7c583f522f20ee487786690a8e07a485d856324f23b9c0e580fb1e6100a6000801b0052087c00a856f005a) (ReplayFast.packedGroup 0 0x1027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40576 : (runProg 6 (evenMask 217) (s40576,get4 s40576 0) p40576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h79 h80 h88 h92 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7356 u98 98),(R u1 Z3 1)⟩,⟨Z1161,Z4604,Z1161,Z1161⟩,⟨Z2047,Z5671,Z2047,Z2047⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z161 12),Z3739,Z7552,(R u12 Z161 12)⟩,⟨(R u92 Z1388 92),(R (R Z5230 u15 15) u79 79),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u106 Z2279 106),(R Z6000 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2947,(R Z6778 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4196 u15 15) u79 79),(R (R Z7681 u64 64) u88 88),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6156,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6957,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z986,Z4331,(R Z7822 u64 64),Z986⟩,⟨Z1829,Z5497,Z1829,Z1829⟩,⟨Z2633,(R Z6420 u104 104),Z2633,Z2633⟩,⟨Z3299,(R Z7144 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7390,(R u65 Z29 65)⟩,⟨Z1205,Z4687,Z1205,Z1205⟩,⟨(R u106 Z2174 106),Z5745,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2817,(R Z6624 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u14 Z256 14),Z3794,(R Z7588 u98 98),(R u14 Z256 14)⟩,⟨(R u92 Z1448 92),(R (R Z5248 u15 15) u79 79),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2320 109),Z6032,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2983,(R Z6839 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4218 u15 15) u79 79),(R (R Z7745 u98 98) u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5380,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6218,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u92 Z3093 92),Z7002,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z1015 u28 28),Z4386,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨Z2665,(R (R Z6456 u88 88) u98 98),Z2665,Z2665⟩,⟨Z3318,Z7206,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7505 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),Z4732,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3843,Z7618,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1484 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6074,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,(R Z6858 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z906,(R (R Z4247 u15 15) u79 79),(R Z7771 u104 104),Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5414,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6290 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3181 u64 64),Z7054,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4475,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5575,Z1936,Z1936⟩,⟨Z2681,(R (R Z6490 u64 64) u88 88),Z2681,Z2681⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3660,(R Z7531 u104 104),(R u1 Z103 1)⟩,⟨(R u92 Z1345 92),(R (R Z5210 u15 15) u79 79),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2240,Z5958,Z2240,Z2240⟩,⟨Z2877,(R Z6700 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7659 u64 64) u88 88),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),Z6118,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3037,(R Z6893 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z953,Z4294,(R Z7798 u104 104),Z953⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6382,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3242,Z7093,Z3242,Z3242⟩⟩,⟨⟨Z1127,Z4554,Z1127,Z1127⟩,⟨(R u103 Z2015 103),Z5620,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6562 u98 98),Z2751,Z2751⟩,⟨Z3451,(R Z7319 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3514,(R Z7362 u104 104),(R u1 Z13 1)⟩,⟨Z1172,Z4610,Z1172,Z1172⟩,⟨(R (R Z2054 u8 8) u39 39),Z5696,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2782,(R Z6600 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z179 72),Z3759,Z7559,(R u72 Z179 72)⟩,⟨(R u92 Z1393 92),(R (R Z5234 u15 15) u79 79),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2961,(R Z6805 u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4202 u15 15) u79 79),(R (R Z7687 u64 64) u88 88),(R u12 Z567 12)⟩,⟨(R u29 Z1566 29),Z5331,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2499 49),Z6180,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3079,(R Z6973 u88 88),Z3079,Z3079⟩⟩,⟨⟨Z992,Z4346,(R Z7836 u64 64),Z992⟩,⟨Z1833,Z5502,Z1833,Z1833⟩,⟨Z2648,Z6428,Z2648,Z2648⟩,⟨Z3304,(R Z7148 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7397 u64 64),(R u65 Z34 65)⟩,⟨Z1212,Z4698,Z1212,Z1212⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5774,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u103 Z2821 103),Z6632,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z277 72),Z3811,(R Z7592 u98 98),(R u72 Z277 72)⟩,⟨(R u92 Z1457 92),(R (R Z5254 u15 15) u79 79),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u106 Z2988 106),(R Z6843 u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4231 u15 15) u79 79),(R Z7749 u98 98),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u92 Z1639 92),Z5386,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u92 Z3097 92),(R Z7009 u104 104),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R u92 Z1023 92),Z4410,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5545,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2669,(R (R Z6464 u88 88) u104 104),Z2669,Z2669⟩,⟨Z3325,(R Z7217 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7509 u88 88),(R u65 Z67 65)⟩,⟨Z1316,(R (R Z5196 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2220,Z5854,Z2220,Z2220⟩,⟨Z2847,(R Z6670 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R Z7629 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1488 93),(R (R Z5274 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6082,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3016,(R (R Z6862 u64 64) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z921,(R (R Z4252 u15 15) u79 79),(R (R Z7775 u64 64) u104 104),Z921⟩,⟨Z1735,Z5425,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6354 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3199,(R Z7060 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z1091,Z4507,Z1091,Z1091⟩,⟨Z1941,Z5580,Z1941,Z1941⟩,⟨(R u113 Z2714 113),(R (R Z6538 u98 98) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3375,Z7272,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,Z7537,(R u65 Z117 65)⟩,⟨(R u92 Z1349 92),(R (R Z5216 u15 15) u79 79),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u12 Z2251 12),Z5968,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6712 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3879,(R (R Z7663 u88 88) u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1505 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6130 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3044,(R Z6909 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z959,Z4302,(R Z7803 u104 104),Z959⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3259,(R (R Z7108 u88 88) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z1140,Z4575,Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z5644,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2763,(R (R Z6568 u64 64) u98 98),Z2763,Z2763⟩,⟨Z3456,Z7327,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5704,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2786,(R Z6608 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z194,Z3763,(R Z7565 u64 64),Z194⟩,⟨Z1400,(R (R Z5238 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6016,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2971 u42 42),Z6811,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4210 u15 15) u79 79),(R Z7736 u98 98),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),Z5347,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z6194 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3084,(R (R Z6981 u64 64) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z999,Z4358,Z999,Z999⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨Z2652,Z6436,Z2652,Z2652⟩,⟨Z3308,(R Z7157 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R Z7493 u104 104),(R u1 Z38 1)⟩,⟨(R Z1224 u8 8),Z4712,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5780,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2828,Z6640,Z2828,Z2828⟩⟩,⟨⟨Z292,Z3818,Z7599,Z292⟩,⟨(R u92 (R Z1464 u76 76) 92),(R (R Z5258 u15 15) u79 79),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨Z2329,(R Z6054 u88 88),Z2329,Z2329⟩,⟨(R u106 Z2992 106),Z6849,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4236 u15 15) u79 79),(R Z7757 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5403,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2522,(R Z6256 u98 98),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7015 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u92 Z1030 92),Z4434,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5550,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2673,(R Z6472 u88 88),Z2673,Z2673⟩,⟨Z3331,(R Z7231 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R (R Z7523 u98 98) u104 104),(R u1 Z89 1)⟩,⟨(R Z1329 u28 28),(R (R Z5202 u15 15) u79 79),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2225,Z5860,Z2225,Z2225⟩,⟨Z2856,Z6678,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3859,(R (R Z7645 u88 88) u98 98),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6090,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3026,(R Z6868 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z929,Z4262,Z7782,Z929⟩,⟨(R Z1786 u39 39),Z5434,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3208,(R Z7085 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z1107,Z4530,Z1107,Z1107⟩,⟨Z1948,Z5585,Z1948,Z1948⟩,⟨Z2734,(R Z6546 u98 98),Z2734,Z2734⟩,⟨Z3386,(R Z7308 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R Z7541 u104 104),(R u65 Z127 65)⟩,⟨Z1360,(R (R Z5220 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u12 Z2262 12),Z5980,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u49 Z2895 49),(R Z6738 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3883,(R Z7667 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1509 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),(R Z6138 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3049,(R Z6947 u88 88),Z3049,Z3049⟩⟩,⟨⟨Z968,Z4310,(R Z7808 u104 104),Z968⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z6400 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3291,(R Z7128 u98 98),Z3291,Z3291⟩⟩,⟨⟨(R Z1145 u88 88),Z4583,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5651,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2770,Z6576,Z2770,Z2770⟩,⟨Z3491,(R (R Z7335 u88 88) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R (R Z7376 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R Z1198 u88 88),Z4680,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z5722,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z6616 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R Z7572 u88 88),(R u65 Z227 65)⟩,⟨(R u92 Z1441 92),(R (R Z5244 u15 15) u79 79),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2316 109),Z6024,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2976,(R (R Z6821 u88 88) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4214 u15 15) u79 79),(R (R Z7741 u98 98) u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1606,Z5373,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6204 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3088 92),(R Z6995 u98 98),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z1008,Z4368,Z1008,Z1008⟩,⟨Z1843,Z5522,Z1843,Z1843⟩,⟨Z2660,Z6444,Z2660,Z2660⟩,⟨Z3314,(R Z7176 u88 88),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7500 u64 64),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z4722,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z5787,Z2199,Z2199⟩,⟨(R u103 Z2832 103),(R Z6652 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3824,(R Z7608 u104 104),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1473 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3002,Z6853,Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4242 u15 15) u79 79),(R (R Z7765 u64 64) u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5408,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6270,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7026 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1042,Z4452,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5557,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2677,(R Z6480 u88 88),Z2677,Z2677⟩,⟨Z3339,(R (R Z7249 u98 98) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R Z7527 u98 98),(R u1 Z99 1)⟩,⟨(R u92 Z1336 92),(R (R Z5206 u15 15) u79 79),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2236,Z5870,Z2236,Z2236⟩,⟨(R Z2865 u64 64),(R Z6688 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R (R Z7652 u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6100 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3031,(R Z6880 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z933,Z4275,Z7789,Z933⟩,⟨(R Z1791 u39 39),Z5442,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6374,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3233 u64 64),Z7089,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1117,Z4542,Z1117,Z1117⟩,⟨(R (R Z1972 u98 98) u104 104),Z5605,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2743,(R Z6554 u98 98),Z2743,Z2743⟩,⟨Z3433,Z7313,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3726,(R (R Z7545 u64 64) u104 104),Z141⟩,⟨(R Z1382 u28 28),(R (R Z5224 u15 15) u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2271 106),(R Z5992 u98 98),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u113 Z2933 113),(R Z6756 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3963,(R Z7674 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1531 93),Z5313,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3054,Z6952,Z3054,Z3054⟩⟩,⟨⟨Z980,Z4322,(R (R Z7814 u64 64) u104 104),Z980⟩,⟨Z1825,Z5478,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z6412 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3295,(R Z7132 u98 98),Z3295,Z3295⟩⟩,⟨⟨Z1154,Z4598,Z1154,Z1154⟩,⟨(R u103 Z2029 103),Z5666,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2774,Z6584,Z2774,Z2774⟩,⟨Z3498,(R Z7339 u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7357 u98 98),(R u1 Z4 1)⟩,⟨Z1165,Z4606,Z1165,Z1165⟩,⟨(R Z2051 u39 39),Z5675,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2779,Z6594,Z2779,Z2779⟩⟩,⟨⟨(R Z164 u8 8),Z3741,Z7553,(R Z164 u8 8)⟩,⟨(R u92 Z1390 92),(R (R Z5231 u15 15) u79 79),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u106 Z2280 106),Z6002,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2950,(R Z6794 u88 88),Z2950,Z2950⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4198 u15 15) u79 79),(R Z7683 u88 88),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),Z5323,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6162,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6961 u98 98),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z988,Z4332,Z7825,Z988⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨Z2645,Z6422,Z2645,Z2645⟩,⟨Z3301,(R Z7145 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R Z7391 u64 64),(R u65 Z30 65)⟩,⟨Z1206,Z4692,Z1206,Z1206⟩,⟨(R u106 Z2175 106),Z5757,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2818,(R (R Z6626 u64 64) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z267 14),Z3795,(R (R Z7589 u98 98) u104 104),(R u14 Z267 14)⟩,⟨(R u92 Z1450 92),(R (R Z5249 u15 15) u79 79),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u106 Z2984 106),(R (R Z6840 u98 98) u104 104),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4219 u15 15) u79 79),(R (R Z7746 u98 98) u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5381,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6232 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u92 Z3094 92),Z7003,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u92 Z1017 92),Z4388,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1864,Z5533,Z1864,Z1864⟩,⟨Z2666,(R Z6458 u88 88),Z2666,Z2666⟩,⟨Z3319,(R Z7207 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7506 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z5193 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z332 72),Z3847,(R Z7622 u64 64),(R u72 Z332 72)⟩,⟨(R u93 Z1485 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z6076,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3011,(R Z6859 u104 104),Z3011,Z3011⟩⟩,⟨⟨Z907,(R (R Z4248 u15 15) u79 79),(R Z7772 u104 104),Z907⟩,⟨Z1725,Z5417,Z1725,Z1725⟩,⟨(R u49 Z2531 49),(R Z6292 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3182 u64 64),Z7055,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4476,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3359,(R Z7266 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7532,(R u1 Z104 1)⟩,⟨(R u92 Z1346 92),(R (R Z5211 u15 15) u79 79),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2241,Z5960,Z2241,Z2241⟩,⟨(R Z2887 u104 104),(R Z6706 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z455,Z3876,(R (R Z7660 u88 88) u104 104),Z455⟩,⟨(R u29 Z1502 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3038,Z6894,Z3038,Z3038⟩⟩,⟨⟨Z954,Z4296,(R Z7799 u104 104),Z954⟩,⟨Z1800,Z5459,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6384,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3243,(R Z7094 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1128,Z4555,Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z5621,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2754,(R Z6564 u98 98),Z2754,Z2754⟩,⟨Z3452,(R Z7320 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,Z7364,(R u1 Z14 1)⟩,⟨Z1186,Z4612,Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z5697,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2783,(R Z6602 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z180 72),Z3760,(R Z7560 u64 64),(R u72 Z180 72)⟩,⟨(R u92 Z1394 92),(R (R Z5235 u15 15) u79 79),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2298 45),Z6010,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2967 u42 42),(R Z6806 u88 88),(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4203 u15 15) u79 79),(R (R Z7733 u98 98) u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1568 29),Z5334,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2501 49),Z6182,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3080,(R (R Z6974 u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z993,Z4350,Z7844,Z993⟩,⟨Z1834,Z5503,Z1834,Z1834⟩,⟨Z2649,Z6430,Z2649,Z2649⟩,⟨Z3305,(R (R Z7151 u64 64) u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7489 u88 88),Z35⟩,⟨Z1214,Z4700,Z1214,Z1214⟩,⟨(R u106 Z2185 106),Z5775,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2822,Z6634,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z285 72),Z3813,(R (R Z7596 u64 64) u98 98),(R u72 Z285 72)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R (R Z5255 u15 15) u79 79),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2325 109),Z6048,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u106 Z2989 106),(R Z6845 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R (R Z4232 u15 15) u79 79),(R Z7750 u98 98),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5387,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2519 113),(R Z6246 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u92 Z3098 92),(R Z7010 u104 104),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u92 Z1024 92),Z4414,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1868 u98 98),Z5547,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2670,(R Z6466 u88 88),Z2670,Z2670⟩,⟨Z3326,(R (R Z7228 u88 88) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7510 u88 88),(R u65 Z69 65)⟩,⟨Z1325,(R (R Z5197 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2222,Z5857,Z2222,Z2222⟩,⟨Z2850,(R Z6672 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u103 Z345 103),Z3855,(R Z7631 u64 64),(R u103 Z345 103)⟩,⟨(R u93 Z1490 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩,⟨Z3017,Z6863,Z3017,Z3017⟩⟩,⟨⟨Z923,Z4254,Z7776,Z923⟩,⟨(R Z1736 u42 42),Z5426,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2552 113),(R Z6356 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3205,Z7064,Z3205,Z3205⟩⟩,⟨⟨Z1095,Z4515,Z1095,Z1095⟩,⟨Z1943,Z5581,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R Z7538 u64 64),(R u65 Z118 65)⟩,⟨Z1350,(R (R Z5217 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u12 Z2252 12),Z5974,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6721 u98 98),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3880,(R (R Z7664 u88 88) u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5306 u15 15) u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u80 Z2468 80),(R Z6132 u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3046,Z6918,Z3046,Z3046⟩⟩,⟨⟨Z960,Z4304,(R Z7804 u104 104),Z960⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6394,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3260,(R (R Z7110 u88 88) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z1142 u88 88),Z4576,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z5645,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2764,(R Z6570 u104 104),Z2764,Z2764⟩,⟨Z3458,Z7328,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7372 u104 104),(R u65 Z22 65)⟩,⟨(R Z1195 u88 88),Z4620,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5711,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2787,(R Z6610 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7566 u64 64),(R u1 Z195 1)⟩,⟨Z1406,(R (R Z5241 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6018,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2972 u42 42),(R Z6817 u64 64),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4211 u15 15) u79 79),(R Z7737 u98 98),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1590 93),Z5358,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R Z6196 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u92 Z3085 92),(R Z6992 u98 98),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z1001,Z4360,Z1001,Z1001⟩,⟨Z1838,Z5517,Z1838,Z1838⟩,⟨Z2653,Z6438,Z2653,Z2653⟩,⟨Z3311,(R Z7162 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7494,(R u1 Z39 1)⟩,⟨(R Z1225 u8 8),Z4714,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨(R u103 Z2829 103),Z6644,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z298 u78 78),Z3820,(R Z7605 u104 104),(R Z298 u78 78)⟩,⟨(R u92 (R Z1465 u76 76) 92),(R (R Z5259 u15 15) u79 79),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u45 Z2331 45),(R Z6056 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,Z6850,Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4238 u15 15) u79 79),(R (R Z7758 u64 64) u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5404,Z1659,Z1659⟩,⟨(R u49 Z2523 49),Z6258,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7016,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1031,Z4435,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,(R Z6474 u88 88),Z2674,Z2674⟩,⟨Z3333,(R Z7235 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R Z7524 u98 98),(R u1 Z90 1)⟩,⟨(R Z1330 u28 28),(R (R Z5203 u15 15) u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2230,Z5861,Z2230,Z2230⟩,⟨Z2859,Z6680,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3860,(R (R Z7646 u88 88) u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3028,(R Z6873 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z930,Z4266,Z7783,Z930⟩,⟨(R Z1787 u39 39),Z5437,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2574 u98 98),Z6368,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3209,Z7086,Z3209,Z3209⟩⟩,⟨⟨Z1108,Z4534,Z1108,Z1108⟩,⟨Z1949,Z5592,Z1949,Z1949⟩,⟨Z2736,(R Z6548 u98 98),Z2736,Z2736⟩,⟨Z3388,(R Z7310 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z7542 u104 104),(R u65 Z128 65)⟩,⟨Z1375,(R (R Z5221 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2263 u42 42),(R Z5982 u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u113 Z2921 113),(R Z6740 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z3884,(R Z7668 u88 88),Z512⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5310 u15 15) u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2477 80),(R Z6140 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3050,(R Z6949 u98 98),Z3050,Z3050⟩⟩,⟨⟨Z969,Z4314,(R Z7810 u104 104),Z969⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z6402 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3292,(R (R Z7129 u98 98) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z1146,Z4584,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z5652,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2771,Z6578,Z2771,Z2771⟩,⟨Z3493,(R Z7336 u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7377,(R u65 Z26 65)⟩,⟨(R Z1199 u88 88),Z4682,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z5739,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2810 u39 39),(R Z6618 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z244,Z3773,(R Z7573 u88 88),Z244⟩,⟨(R u92 Z1443 92),(R (R Z5245 u15 15) u79 79),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u109 Z2317 109),(R Z6026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u106 Z2978 106),(R Z6822 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4215 u15 15) u79 79),(R (R Z7742 u98 98) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5376,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3089,(R Z6996 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R Z1010 u28 28),Z4374,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1844,Z5523,Z1844,Z1844⟩,⟨Z2661,(R Z6446 u64 64),Z2661,Z2661⟩,⟨Z3315,Z7202,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7502 u88 88) u98 98),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),Z4726,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z5788,Z2209,Z2209⟩,⟨(R u103 Z2833 103),Z6654,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3825,(R (R Z7611 u64 64) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),(R (R Z5265 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6068,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3003,(R Z6855 u64 64),Z3003,Z3003⟩⟩,⟨⟨Z883,(R (R Z4243 u15 15) u79 79),(R (R Z7768 u64 64) u98 98),Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5410,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7029,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),Z4455,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2678,(R Z6484 u88 88),Z2678,Z2678⟩,⟨Z3351,(R Z7251 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3653,(R Z7528 u98 98),(R u1 Z100 1)⟩,⟨(R u92 Z1337 92),(R (R Z5207 u15 15) u79 79),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2237,(R Z5907 u88 88),Z2237,Z2237⟩,⟨Z2867,Z6690,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7653 u88 88),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),Z6106,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,(R Z6883 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z934,Z4276,(R Z7790 u64 64),Z934⟩,⟨(R u103 Z1796 103),Z5448,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),Z6376,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3234 u64 64),Z7090,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1118,Z4546,Z1118,Z1118⟩,⟨(R Z1974 u104 104),Z5608,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2748,(R Z6556 u98 98),Z2748,Z2748⟩,⟨Z3434,Z7314,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3729,Z7546,(R u12 Z149 12)⟩,⟨(R Z1383 u28 28),(R (R Z5225 u15 15) u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2273,Z5994,Z2273,Z2273⟩,⟨(R u113 Z2939 113),Z6766,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z528,(R (R Z4190 u15 15) u79 79),(R (R Z7677 u64 64) u88 88),Z528⟩,⟨(R u93 Z1533 93),Z5317,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6150,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3055,Z6953,Z3055,Z3055⟩⟩,⟨⟨Z983,Z4323,(R (R Z7816 u64 64) u104 104),Z983⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6414,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3296,(R (R Z7136 u64 64) u98 98),Z3296,Z3296⟩⟩,⟨⟨Z1155,Z4600,Z1155,Z1155⟩,⟨Z2041,Z5668,Z2041,Z2041⟩,⟨Z2775,Z6586,Z2775,Z2775⟩,⟨Z3500,(R (R Z7342 u64 64) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z7358 u98 98),(R u1 Z6 1)⟩,⟨Z1167,Z4607,Z1167,Z1167⟩,⟨(R (R Z2052 u8 8) u39 39),Z5693,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2780,Z6596,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z173 72),Z3756,Z7555,(R u72 Z173 72)⟩,⟨(R u92 Z1391 92),(R (R Z5232 u15 15) u79 79),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u106 Z2282 106),Z6004,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2957,Z6797,Z2957,Z2957⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4199 u15 15) u79 79),(R (R Z7684 u64 64) u88 88),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),Z5328,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R Z6168 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6963 u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z989,Z4334,Z7833,Z989⟩,⟨Z1831,Z5500,Z1831,Z1831⟩,⟨Z2646,Z6424,Z2646,Z2646⟩,⟨Z3302,(R Z7146 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R Z7394 u64 64),(R u65 Z31 65)⟩,⟨Z1208,Z4694,Z1208,Z1208⟩,⟨(R u106 Z2178 106),Z5758,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2819 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z270 u8 8),Z3799,(R Z7590 u98 98),(R Z270 u8 8)⟩,⟨(R u92 Z1452 92),(R (R Z5252 u15 15) u79 79),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2985,(R Z6841 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4220 u15 15) u79 79),(R (R (R Z7747 u64 64) u98 98) u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5384,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z6238,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3095,Z7004,Z3095,Z3095⟩⟩,⟨⟨Z1018,Z4402,Z1018,Z1018⟩,⟨(R (R Z1865 u98 98) u104 104),Z5538,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2667,(R Z6460 u88 88),Z2667,Z2667⟩,⟨Z3320,Z7209,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7507 u88 88),(R u65 Z64 65)⟩,⟨Z1304,(R (R Z5194 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨Z2844,Z6664,Z2844,Z2844⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3848,Z7625,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1486 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6078,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3012,(R Z6860 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z908,(R (R Z4250 u15 15) u79 79),(R Z7773 u104 104),Z908⟩,⟨(R Z1733 u42 42),Z5421,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3183,(R Z7056 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1082 93),Z4479,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1939,Z5578,Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z6534 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3372,(R Z7267 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7533,(R u65 Z115 65)⟩,⟨(R u92 Z1347 92),(R (R Z5212 u15 15) u79 79),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2242,Z5962,Z2242,Z2242⟩,⟨(R Z2888 u88 88),(R Z6708 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z459,Z3877,(R (R Z7661 u88 88) u104 104),Z459⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5303 u15 15) u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6122 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3042,(R Z6900 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z957,Z4297,(R Z7801 u104 104),Z957⟩,⟨(R u103 Z1808 103),Z5462,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3245,(R Z7099 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z1138,Z4556,Z1138,Z1138⟩,⟨(R u103 Z2019 103),Z5623,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,(R (R Z6566 u64 64) u98 98),Z2757,Z2757⟩,⟨Z3454,(R Z7322 u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨Z1187,Z4614,Z1187,Z1187⟩,⟨(R Z2056 u8 8),Z5701,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2784,(R Z6604 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z186 72),Z3761,Z7562,(R u72 Z186 72)⟩,⟨(R u92 Z1395 92),(R (R Z5236 u15 15) u79 79),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2300 45),Z6012,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2969 u42 42),(R Z6808 u98 98),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4206 u15 15) u79 79),(R Z7734 u98 98),(R u12 Z574 12)⟩,⟨(R u93 Z1580 93),Z5339,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2503 49),(R Z6186 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u92 Z3082 92),(R Z6975 u88 88),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z995,Z4352,Z7846,Z995⟩,⟨Z1835,Z5507,Z1835,Z1835⟩,⟨Z2650,Z6432,Z2650,Z2650⟩,⟨Z3306,Z7152,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R Z7491 u98 98),(R u1 Z36 1)⟩,⟨Z1216,Z4702,Z1216,Z1216⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5776,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u103 Z2823 103),Z6636,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z286 72),Z3816,(R Z7597 u104 104),(R u72 Z286 72)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R (R Z5256 u15 15) u79 79),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2990,(R (R Z6847 u64 64) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z830,(R (R Z4234 u15 15) u79 79),(R (R Z7753 u64 64) u98 98),Z830⟩,⟨(R u92 Z1645 92),Z5388,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2520 113),(R Z6248 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3099,(R Z7011 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z1025,Z4426,Z1025,Z1025⟩,⟨(R Z1869 u104 104),Z5548,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2671,(R Z6468 u88 88),Z2671,Z2671⟩,⟨Z3327,(R Z7229 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3641,(R (R Z7511 u64 64) u88 88),(R Z87 u98 98)⟩,⟨Z1327,(R (R Z5198 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2223,Z5858,Z2223,Z2223⟩,⟨Z2852,Z6674,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z380 72),Z3856,(R (R Z7643 u88 88) u98 98),(R u72 Z380 72)⟩,⟨(R u93 Z1491 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4256,Z7777,Z926⟩,⟨(R Z1737 u42 42),Z5427,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2553 113),(R Z6362 u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3206,Z7082,Z3206,Z3206⟩⟩,⟨⟨Z1096,Z4516,Z1096,Z1096⟩,⟨Z1945,Z5583,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R Z6542 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3384,Z7285,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R Z7539 u104 104),(R u65 Z125 65)⟩,⟨Z1353,(R (R Z5218 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u12 Z2260 12),Z5976,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6723 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z495 106),Z3881,(R (R Z7665 u88 88) u104 104),(R u106 Z495 106)⟩,⟨(R u29 Z1507 29),(R (R Z5307 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),Z6134,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3047,(R Z6931 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z962,Z4306,(R Z7806 u104 104),Z962⟩,⟨Z1819,Z5470,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z6396,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3261,(R Z7111 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z1143 u88 88),Z4578,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z5648,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2768,(R Z6572 u104 104),Z2768,Z2768⟩,⟨Z3488,(R Z7331 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R Z7373 u104 104),(R u65 Z23 65)⟩,⟨(R Z1196 u88 88),Z4676,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5713,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2796,(R Z6612 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7570 u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z1412,(R (R Z5242 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6020,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,(R (R Z6819 u88 88) u98 98),Z2973,Z2973⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4212 u15 15) u79 79),(R Z7738 u98 98),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),Z5359,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3086,(R (R Z6993 u98 98) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1002,Z4362,Z1002,Z1002⟩,⟨Z1839,Z5518,Z1839,Z1839⟩,⟨Z2654,Z6440,Z2654,Z2654⟩,⟨Z3312,Z7165,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7495,(R u1 Z40 1)⟩,⟨(R Z1226 u8 8),Z4716,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2197,Z5784,Z2197,Z2197⟩,⟨(R u103 Z2830 103),Z6646,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z300,Z3821,(R Z7606 u104 104),Z300⟩,⟨(R u29 Z1468 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),(R Z6062 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2999,Z6851,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4239 u15 15) u79 79),(R Z7761 u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5406,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6262 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7017,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u92 Z1035 92),Z4436,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1906 109),Z5555,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R Z6476 u88 88),Z2675,Z2675⟩,⟨Z3335,(R (R Z7237 u64 64) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7525 u98 98),(R u1 Z91 1)⟩,⟨(R Z1333 u28 28),(R (R Z5204 u15 15) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2234,Z5862,Z2234,Z2234⟩,⟨(R Z2861 u64 64),Z6682,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3861,(R (R Z7647 u88 88) u98 98),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1495 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6094,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3029,Z6876,Z3029,Z3029⟩⟩,⟨⟨Z931,Z4273,Z7785,Z931⟩,⟨(R Z1788 u39 39),Z5439,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R Z6370 u104 104),Z2575,Z2575⟩,⟨Z3211,(R Z7087 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z1111,Z4536,Z1111,Z1111⟩,⟨Z1960,Z5593,Z1960,Z1960⟩,⟨Z2737,(R Z6550 u98 98),Z2737,Z2737⟩,⟨Z3390,Z7311,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z7543 u104 104),(R u65 Z129 65)⟩,⟨Z1378,(R (R Z5222 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u106 Z2269 106),(R Z5984 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u113 Z2927 113),(R Z6747 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3885,(R (R Z7672 u64 64) u88 88),(R u12 Z515 12)⟩,⟨(R u93 Z1528 93),(R (R Z5311 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2480 80),Z6142,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3051,Z6950,Z3051,Z3051⟩⟩,⟨⟨Z971,Z4316,(R (R Z7811 u64 64) u104 104),Z971⟩,⟨Z1823,Z5476,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R Z6404 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3293,(R Z7130 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R Z1147 u88 88),Z4586,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5657,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2772,Z6580,Z2772,Z2772⟩,⟨Z3495,(R Z7337 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R Z7382 u64 64),(R u65 Z27 65)⟩,⟨Z1202,Z4684,Z1202,Z1202⟩,⟨(R u106 Z2165 106),Z5740,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2815,(R Z6620 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z247,Z3774,(R Z7575 u88 88),Z247⟩,⟨(R u92 Z1444 92),(R (R Z5246 u15 15) u79 79),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2318 109),(R Z6028 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2979,(R Z6823 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4216 u15 15) u79 79),(R (R Z7743 u98 98) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5378,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z6212,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u92 Z3091 92),(R (R Z7000 u64 64) u98 98),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R Z1011 u28 28),Z4382,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1852,Z5526,Z1852,Z1852⟩,⟨Z2662,(R Z6448 u64 64),Z2662,Z2662⟩,⟨Z3316,(R Z7203 u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7503 u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z4727,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z5803,Z2210,Z2210⟩,⟨Z2835,Z6656,Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z3829,Z7612,(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1477 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6070 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3005,(R Z6856 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z894,(R (R Z4244 u15 15) u79 79),(R Z7769 u104 104),Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6274,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1057 29),Z4463,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨Z2679,(R Z6486 u88 88),Z2679,Z2679⟩,⟨Z3352,(R (R Z7256 u64 64) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3654,(R Z7529 u98 98),(R u1 Z101 1)⟩,⟨Z1342,(R (R Z5208 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨Z2868,Z6692,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7654 u88 88),(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6114,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3033,Z6887,Z3033,Z3033⟩⟩,⟨⟨Z936,Z4278,(R Z7796 u64 64),Z936⟩,⟨(R u103 Z1797 103),Z5449,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2579 49),Z6378,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),Z7091,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1119,Z4550,Z1119,Z1119⟩,⟨(R Z1975 u98 98),Z5613,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2749,(R Z6558 u98 98),Z2749,Z2749⟩,⟨Z3437,Z7315,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3733,Z7547,(R u12 Z150 12)⟩,⟨(R Z1384 u28 28),(R (R Z5226 u15 15) u79 79),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2274,Z5996,Z2274,Z2274⟩,⟨Z2942,(R Z6767 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z554,(R (R Z4194 u15 15) u79 79),(R Z7678 u88 88),Z554⟩,⟨(R u93 Z1535 93),Z5318,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2492 49),Z6152,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3060,Z6955,Z3060,Z3060⟩⟩,⟨⟨Z984,Z4326,(R (R Z7817 u64 64) u104 104),Z984⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z6416,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3297,(R Z7137 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z1158,Z4601,Z1158,Z1158⟩,⟨Z2042,Z5669,Z2042,Z2042⟩,⟨Z2776,Z6588,Z2776,Z2776⟩,⟨Z3501,(R Z7353 u98 98),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R (R Z7361 u64 64) u98 98),(R u1 Z10 1)⟩,⟨Z1170,Z4608,Z1170,Z1170⟩,⟨(R (R Z2053 u8 8) u39 39),Z5694,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2781,(R Z6598 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z174 72),Z3758,(R Z7556 u64 64),(R u72 Z174 72)⟩,⟨(R u92 Z1392 92),(R (R Z5233 u15 15) u79 79),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2293 u76 76),Z6006,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2959,(R Z6798 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z4200 u15 15) u79 79),(R (R Z7686 u64 64) u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5330,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z6178,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6972 u88 88) u98 98),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z990,Z4336,Z7835,Z990⟩,⟨Z1832,Z5501,Z1832,Z1832⟩,⟨Z2647,Z6426,Z2647,Z2647⟩,⟨Z3303,(R Z7147 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7396 u64 64),(R u65 Z32 65)⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5759,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2820,Z6630,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z276 72),Z3800,(R Z7591 u98 98),(R u72 Z276 72)⟩,⟨(R u92 Z1454 92),(R (R Z5253 u15 15) u79 79),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2323 109),Z6038,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u106 Z2986 106),(R Z6842 u98 98),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4230 u15 15) u79 79),(R Z7748 u98 98),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5385,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2517 113),Z6240,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u92 Z3096 92),(R Z7008 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z1019,Z4408,Z1019,Z1019⟩,⟨(R (R Z1866 u98 98) u104 104),Z5542,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2668,(R (R Z6462 u88 88) u104 104),Z2668,Z2668⟩,⟨Z3321,Z7213,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7508 u88 88),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z5195 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2219,Z5815,Z2219,Z2219⟩,⟨Z2846,Z6668,Z2846,Z2846⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3850,(R Z7626 u64 64),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1487 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6080,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3015,(R Z6861 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z920,(R (R Z4251 u15 15) u79 79),(R Z7774 u104 104),Z920⟩,⟨(R Z1734 u42 42),Z5422,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3195,(R Z7058 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1083 93),Z4502,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5579,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6536 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3373,(R (R Z7271 u64 64) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7534,(R u65 Z116 65)⟩,⟨(R u92 Z1348 92),(R (R Z5213 u15 15) u79 79),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u12 Z2249 12),Z5966,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6710 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3878,(R (R Z7662 u88 88) u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1504 29),(R (R Z5304 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6124 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3043,Z6903,Z3043,Z3043⟩⟩,⟨⟨Z958,Z4300,(R (R Z7802 u64 64) u104 104),Z958⟩,⟨(R u103 Z1809 103),Z5464,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z6388,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3258,(R Z7106 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1139,Z4570,Z1139,Z1139⟩,⟨(R u103 Z2020 103),Z5642,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2762,(R (R Z6567 u64 64) u98 98),Z2762,Z2762⟩,⟨Z3455,Z7325,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3530,(R Z7370 u104 104),(R u65 Z19 65)⟩,⟨Z1192,Z4616,Z1192,Z1192⟩,⟨Z2083,Z5702,Z2083,Z2083⟩,⟨Z2785,(R Z6606 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z191 u76 76),Z3762,Z7564,(R Z191 u76 76)⟩,⟨(R u92 Z1396 92),(R (R Z5237 u15 15) u79 79),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2303 45),Z6014,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2970 u42 42),(R Z6810 u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4207 u15 15) u79 79),(R Z7735 u98 98),(R u12 Z580 12)⟩,⟨(R u93 Z1581 93),Z5343,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z6188 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,(R Z6977 u88 88),Z3083,Z3083⟩⟩,⟨⟨Z996,Z4356,(R Z7848 u64 64),Z996⟩,⟨Z1836,Z5511,Z1836,Z1836⟩,⟨Z2651,Z6434,Z2651,Z2651⟩,⟨Z3307,Z7153,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7492,(R u1 Z37 1)⟩,⟨Z1219,Z4708,Z1219,Z1219⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5777,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u103 Z2827 103),Z6638,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z289 72),Z3817,Z7598,(R u72 Z289 72)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R (R Z5257 u15 15) u79 79),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 Z2328 109),Z6052,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u106 Z2991 106),(R Z6848 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4235 u15 15) u79 79),(R Z7755 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),Z5389,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2521 113),(R Z6254 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3105,(R Z7014 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u92 Z1029 92),Z4431,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5549,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2672,(R Z6470 u88 88),Z2672,Z2672⟩,⟨Z3328,(R (R Z7230 u88 88) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7522 u98 98),Z88⟩,⟨(R Z1328 u28 28),(R (R Z5199 u15 15) u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2224,Z5859,Z2224,Z2224⟩,⟨Z2853,Z6676,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3857,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1492 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6088,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3023,Z6865,Z3023,Z3023⟩⟩,⟨⟨Z927,Z4258,(R Z7781 u64 64),Z927⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6364 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3207,(R Z7083 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1101,Z4518,Z1101,Z1101⟩,⟨Z1946,Z5584,Z1946,Z1946⟩,⟨Z2731,(R Z6544 u98 98),Z2731,Z2731⟩,⟨Z3385,Z7307,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z7540 u104 104),(R u65 Z126 65)⟩,⟨Z1358,(R (R Z5219 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u12 Z2261 12),Z5978,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2893,(R Z6730 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z505 106),Z3882,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u106 Z505 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5308 u15 15) u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2473,Z6136,Z2473,Z2473⟩,⟨Z3048,Z6946,Z3048,Z3048⟩⟩,⟨⟨Z967,Z4308,(R (R Z7807 u64 64) u104 104),Z967⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R Z6398 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R (R Z7117 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z1144 u88 88),Z4580,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5649,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2769,Z6574,Z2769,Z2769⟩,⟨Z3489,(R (R Z7333 u88 88) u98 98),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7374 u104 104),(R u65 Z24 65)⟩,⟨(R Z1197 u88 88),Z4679,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2802,(R Z6614 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R Z7571 u88 88),(R u65 Z226 65)⟩,⟨(R u92 Z1440 92),(R (R Z5243 u15 15) u79 79),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2315 109),Z6022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2975 106),(R Z6820 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4213 u15 15) u79 79),(R (R Z7740 u64 64) u98 98),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),Z5368,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R Z6202 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u92 Z3087 92),(R Z6994 u98 98),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z1005,Z4364,Z1005,Z1005⟩,⟨Z1842,Z5519,Z1842,Z1842⟩,⟨Z2659,Z6442,Z2659,Z2659⟩,⟨Z3313,(R Z7169 u64 64),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,Z7499,(R u1 Z41 1)⟩,⟨(R Z1227 u8 8),Z4720,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2198,Z5785,Z2198,Z2198⟩,⟨Z2831,Z6648,Z2831,Z2831⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3823,(R Z7607 u104 104),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1470 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6064 u98 98),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3000,Z6852,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4240 u15 15) u79 79),(R (R Z7762 u64 64) u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5407,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6264 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7021 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1038 u88 88),Z4446,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5556,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2676,(R Z6478 u88 88),Z2676,Z2676⟩,⟨Z3337,(R Z7248 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7526 u98 98),(R u1 Z92 1)⟩,⟨(R u92 Z1335 92),(R (R Z5205 u15 15) u79 79),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨(R Z2862 u64 64),Z6684,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z406,Z3864,(R (R (R Z7651 u64 64) u88 88) u98 98),Z406⟩,⟨(R u93 Z1496 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6096,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3030,(R Z6877 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z932,Z4274,(R Z7786 u64 64),Z932⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R Z6372 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3232 u64 64),Z7088,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1114,Z4538,Z1114,Z1114⟩,⟨(R (R Z1971 u98 98) u104 104),Z5597,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2742,(R Z6552 u98 98),Z2742,Z2742⟩,⟨Z3432,(R Z7312 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7544 u104 104),(R u65 Z130 65)⟩,⟨Z1380,(R (R Z5223 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u106 Z2270 106),(R Z5990 u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u113 Z2928 113),(R Z6752 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3886,(R Z7673 u88 88),(R u12 Z516 12)⟩,⟨(R u93 Z1530 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u104 104),Z6146,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3052,(R Z6951 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z979,Z4318,(R Z7813 u104 104),Z979⟩,⟨Z1824,Z5477,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z6410 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3294,(R Z7131 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z1148,Z4588,Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),Z5659,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2773,Z6582,Z2773,Z2773⟩,⟨Z3496,(R Z7338 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z1203,Z4686,Z1203,Z1203⟩,⟨(R u106 Z2166 106),Z5741,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u103 Z2816 103),(R Z6622 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z255 14),Z3793,(R (R Z7577 u64 64) u88 88),(R u14 Z255 14)⟩,⟨(R u92 Z1446 92),(R (R Z5247 u15 15) u79 79),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2319 109),Z6030,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u106 Z2982 106),(R (R Z6828 u64 64) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4217 u15 15) u79 79),(R (R Z7744 u98 98) u104 104),(R u14 Z688 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5379,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6214,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3092,(R Z7001 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z1013 u28 28),Z4384,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1853,Z5529,Z1853,Z1853⟩,⟨Z2664,(R (R Z6454 u88 88) u98 98),Z2664,Z2664⟩,⟨Z3317,(R Z7205 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R (R Z7504 u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),Z4728,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,Z5804,Z2211,Z2211⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z329 72),Z3830,(R Z7617 u64 64),(R u72 Z329 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5267 u15 15) u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6072 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3006,(R Z6857 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z904,(R (R Z4246 u15 15) u79 79),(R Z7770 u104 104),Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5412,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6278,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3180 u64 64),Z7039,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4474,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,Z5574,Z1934,Z1934⟩,⟨Z2680,(R Z6488 u88 88),Z2680,Z2680⟩,⟨Z3353,(R Z7257 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R (R Z7530 u64 64) u98 98),(R u1 Z102 1)⟩,⟨(R u92 Z1344 92),(R (R Z5209 u15 15) u79 79),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨Z2871,Z6694,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R Z7655 u88 88),(R u65 Z446 65)⟩,⟨Z1500,(R (R Z5300 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2435,Z6116,Z2435,Z2435⟩,⟨Z3035,(R Z6891 u98 98),Z3035,Z3035⟩⟩,⟨⟨Z941,Z4280,(R Z7797 u104 104),Z941⟩,⟨(R u103 Z1798 103),Z5455,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),Z6380,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3237,Z7092,Z3237,Z3237⟩⟩,⟨⟨Z1121,Z4553,Z1121,Z1121⟩,⟨(R (R Z1976 u98 98) u104 104),Z5616,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2750,(R Z6560 u98 98),Z2750,Z2750⟩,⟨Z3439,Z7316,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3735,Z7548,(R u12 Z156 12)⟩,⟨(R Z1385 u28 28),(R (R Z5229 u15 15) u79 79),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2276,(R Z5998 u104 104),Z2276,Z2276⟩,⟨Z2946,(R Z6771 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4195 u15 15) u79 79),(R Z7680 u88 88),(R (R Z559 u76 76) u79 79)⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6154,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3066,Z6956,Z3066,Z3066⟩⟩,⟨⟨Z985,Z4330,Z7818,Z985⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨Z2628,(R Z6418 u104 104),Z2628,Z2628⟩,⟨Z3298,Z7139,Z3298,Z3298⟩⟩,⟨⟨Z1160,Z4602,Z1160,Z1160⟩,⟨Z2044,Z5670,Z2044,Z2044⟩,⟨Z2777,Z6590,Z2777,Z2777⟩,⟨Z3503,(R (R Z7354 u98 98) u104 104),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40576 ok40576)
