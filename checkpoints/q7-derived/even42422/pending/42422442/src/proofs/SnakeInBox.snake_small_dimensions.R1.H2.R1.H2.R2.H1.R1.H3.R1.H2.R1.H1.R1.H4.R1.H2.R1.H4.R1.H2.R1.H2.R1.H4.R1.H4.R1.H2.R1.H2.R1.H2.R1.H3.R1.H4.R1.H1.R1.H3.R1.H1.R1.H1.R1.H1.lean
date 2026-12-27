import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s41228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 107762206408726) (lf 57349)) (node (lf 31337759301653) (lf 13087801408) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 900814489111822380) (lf 417835) (lf 417835)) (node (lf 1558297153620230170) (lf 16846258284) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 13356032135) (lf 3457353) (lf 13288128568) (lf 13356032135)) (node (lf 10773348923200854310916) (lf 6715389541134645952528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 7896107283534492270646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 1071953478740197424) (lf 1990891) (lf 1990891))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 972868784883367974) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7896071238244798824472) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 1062934733338279944) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 138005084799080) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130538755930636302) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134936) (lf 135249326424076) (lf 140753999134936) (lf 140753999134936)))) (node (node (node (lf 1204363) (lf 3326251) (lf 792716001547780118) (lf 1204363)) (node (lf 119307280507017) (lf 117660831105108) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056363) (lf 7379517380278345973806) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 137999715598372) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004103) (lf 3490133) (lf 13288210502) (lf 13490004103)) (node (lf 10847144912193109418018) (lf 819734302656217104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 134148203675675) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 810727102260609040) (lf 1062957271447371844) (lf 9731956875)) (node (lf 61026184060943) (lf 7379409283991684235292) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 675614716265152520) (lf 1958063) (lf 1958063))) (node (node (lf 99516071190675) (lf 918828892922937388) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 972862741596012564) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105537) (lf 82472901722126) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 108862657576996) (lf 4630814725)) (node (lf 1279038238836817932) (lf 5829855753602429288464) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 1008901980485746734) (lf 12953559197) (lf 12953559197)) (node (lf 70925010329689) (lf 137999849816102) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 13624254603) (lf 3490145) (lf 135254426697816) (lf 13624254603)) (node (lf 11812520100) (lf 123154966773776) (lf 11812520100) (lf 11812520100)) (node (lf 12027736550504384708614) (lf 117661166649416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 1130537660042870852) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854093) (lf 918823944382414872) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 7084333436405832597532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1071941932861472780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 74772159856648) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 11677491246) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 918821191039942686) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 7231862345302922264590) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 130853024677926) (lf 1543626759)) (node (lf 999886538786652302) (lf 7526974222785304559632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 109963242962996) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1130537658029604902) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3244399) (lf 9076545771971115532324) (lf 86321394720907)) (node (lf 1417261) (lf 94568200896536) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 10402988040) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 10402725968) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015049) (lf 89620667334684) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460911) (lf 7896071240443822080028) (lf 12953460911) (lf 12953460911)) (node (lf 122059348295822) (lf 137998239203342) (lf 122059348295822) (lf 122059348295822)) (node (lf 65427854778423) (lf 81373255860236) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118209782161559) (lf 1008906378532118582) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 810742496564248620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 458779) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 140747555733526) (lf 548871)) (node (lf 48932092846103) (lf 13423108168) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548467) (lf 7896125292435443646508) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 16375832692) (lf 2056413) (lf 2056413))) (node (node (lf 13745036271621) (lf 3440973) (lf 15838576696) (lf 13745036271621)) (node (lf 15369347237) (lf 774698306382430224) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 138001863180344) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 882802289357127728) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 900803493995544600) (lf 130303739076749) (lf 130303739076749)) (node (lf 972888033719779464) (lf 1098963530357309448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906480301) (lf 1130538762373087342) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004465171) (lf 13087522846) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308953267) (lf 774706002963824670) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 1130493676355878932) (lf 64327135158293) (lf 64327135158293)) (node (lf 17181868248) (lf 7231862344203410636812) (lf 17181868248) (lf 17181868248)))) (node (node (node (lf 1597587) (lf 3506477) (lf 7969876227838769135638) (lf 1597587)) (node (lf 118757524684948) (lf 1335380) (lf 118757524684948) (lf 118757524684948)) (node (lf 4362575925) (lf 7527136368864564609070) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 972867689868099620) (lf 1826911) (lf 1826911))) (node (node (lf 10268778629) (lf 3424599) (lf 140750776959046) (lf 10268778629)) (node (lf 11745419399) (lf 7527136352371890192400) (lf 11745419399) (lf 11745419399)) (node (lf 125907840311429) (lf 112163071557696) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671497359) (lf 79170474893328) (lf 108858631127110) (lf 10671497359)) (node (lf 91276186993368266130636814) (lf 86871887822876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 137998104985612) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936113) (lf 9127264264) (lf 17248936113) (lf 17248936113))) (node (node (lf 99516071190661) (lf 11543085091) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 8264961087021922041886) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1130534358286712852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 9529917454) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 129753378816036) (lf 13221568645)) (node (lf 121506572181645) (lf 6715299469142098378768) (lf 121506572181645) (lf 121506572181645)) (node (lf 864795044384964764) (lf 123156980039726) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585337444088922200) (lf 1130512369261789222) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 1155085) (lf 3195235) (lf 17180917864) (lf 1155085)) (node (lf 11812503688) (lf 7526974227183351070744) (lf 11812503688) (lf 11812503688)) (node (lf 118210990497927) (lf 123158993305676) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 138001997496390) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 10201096216) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 95667980976156) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062962225558880396) (lf 1107970729880502284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 882780300735184904) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84022336846697872777953286) (lf 864790088998453300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 963857187447930910) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 137998776467478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 792711605111881742) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 11811618864) (lf 4764917767)) (node (lf 1335331) (lf 85771570872336) (lf 1335331) (lf 1335331)) (node (lf 70922862583865) (lf 963869282075836468) (lf 70922862583865) (lf 70922862583865)) (node (lf 843843) (lf 138000520904752) (lf 843843) (lf 843843))) (node (node (lf 112710479093899) (lf 3178869) (lf 972867685371543588) (lf 112710479093899)) (node (lf 59926672416805) (lf 7895990173451506008088) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 747682759421771784) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 130852286480464) (lf 15906726091) (lf 15906726091))) (node (node (lf 792713258540826760) (lf 774708756708950046) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450157) (lf 900805693018800156) (lf 1450157) (lf 1450157)) (node (lf 1071978770662473870) (lf 1130512367651176462) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1684411688424226870) (lf 7969669056758351577100) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 100615985488007) (lf 900825489529700416) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107989974220062870) (lf 7379517379178834346028) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384969) (lf 13154607172) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 135249863294996) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 7305649325995941199894) (lf 1138821)) (node (lf 48932092846089) (lf 112155823800387) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 1008900880974118956) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 16846340214) (lf 2056415) (lf 2056415))) (node (node (lf 9740205143286557491204) (lf 3178833) (lf 17180917816) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 7379481334988652527632) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 12214501430) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 16844980280) (lf 7852597349) (lf 7852597349))) (node (node (lf 25839664226315) (lf 3383707) (lf 107759119401016) (lf 25839664226315)) (node (lf 8707709976289488486540) (lf 963853888913047576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118760746287240) (lf 698139315498287116) (lf 118760746287240) (lf 118760746287240)) (node (lf 201218077835366) (lf 78074452492296) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 46731190542357) (lf 810742495423397932) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 6715398556030482104350) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 85222083723284) (lf 64327135043605) (lf 64327135043605)) (node (lf 208915800162412) (lf 738667311682322444) (lf 208915800162412) (lf 208915800162412)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1071939182068891670) (lf 1409359877)) (node (lf 237595) (lf 14362632278) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187435657) (lf 3473755) (lf 15972810832) (lf 110511187435657)) (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 8265105220901695832128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130522266879852612) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 13087408144) (lf 1062968266563715152) (lf 11745222795)) (node (lf 131403519221927) (lf 7084324429206577840156) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124497688531386436) (lf 85221547048972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15973843120) (lf 118756383326216) (lf 15973843120) (lf 15973843120))) (node (node (lf 810733705035423890) (lf 810743601377476654) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 846776247694688404) (lf 864777995511398430) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748119) (lf 738675561106538518) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 118756785979406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 140748495257636) (lf 11074183301)) (node (lf 990895282651873420) (lf 684626313834856464) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 7527136372163099492404) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 1130522264866586662) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 15944059559941) (lf 3260777) (lf 140753461313646) (lf 15944059559941)) (node (lf 90068884478223274941366282) (lf 7084261376612771282968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 878296495806578716) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 98966515908636) (lf 11879702701) (lf 11879702701)) (node (lf 16040681671) (lf 10403037198) (lf 16040681671) (lf 16040681671)) (node (lf 7852564565) (lf 972852292208951304) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421443301523) (lf 1008905279020490804) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 1130537656955863062) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 82473304375316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 118759067680816) (lf 10134560903)) (node (lf 417827) (lf 6715326490739862650896) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241712) (lf 123157382692916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1130512369932877872) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787525) (lf 3211639) (lf 7305793448880598712356) (lf 112709673787525)) (node (lf 90673421238059478307651620) (lf 7896017195049270280216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 882790748243132424) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 810734798842003486) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 7896125283639350624284) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 1130522263255973902) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 9395699724) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 105564055699520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 8264961094718503436332) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564270233) (lf 16845946950) (lf 14564270233) (lf 14564270233)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 9076536757075279380502) (lf 1138823)) (node (lf 10330573028832560988168) (lf 1008918479804039244) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667))) (node (node (lf 9731907719) (lf 3375445) (lf 13154189380) (lf 9731907719)) (node (lf 8412526040113556504708) (lf 7527082309176361648144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 129749620293659) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 774708755769425936) (lf 1153051255569743928) (lf 9961376916589078724614)) (node (lf 26941189349415) (lf 117657945423896) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 16845471756) (lf 15772262603) (lf 15772262603)) (node (lf 1958123) (lf 82472499068936) (lf 1958123) (lf 1958123))) (node (node (lf 46731190509573) (lf 864785690951942188) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638464533) (lf 95668115193886) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 891797948303196180) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208914994790460) (lf 9076536751577721241612) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 91270471270436) (lf 2483134469)) (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 109962840309806) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 1130537657895387172) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3375457) (lf 14496366680) (lf 1006739467)) (node (lf 11208532105) (lf 918813494458548240) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504451858498) (lf 112163608428616) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1130533261996294212) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 774708756306296856) (lf 140746079141968) (lf 11745353871)) (node (lf 131403384938639) (lf 7895981168451274506268) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124497688531337228) (lf 85221547245580) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7986913395) (lf 135249057988616) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 95668451049518) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7527172388865490616350) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130500273559961622) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 134149948997646) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 108862791794726) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 6346382602065745772560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 7527172400960118521908) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 1130533259983028262) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42334217707533) (lf 3244397) (lf 7305658340891777351716) (lf 42334217707533)) (node (lf 11745452171) (lf 86871619387416) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 1130481580922486792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1130538759688732742) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750792) (lf 864780749122306076) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460911) (lf 100066027552796) (lf 12953460911) (lf 12953460911)) (node (lf 14966907023) (lf 747682759824424974) (lf 14966907023) (lf 14966907023)) (node (lf 16443662517) (lf 1152996279988125704) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985504407) (lf 12080144436) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 95669054717996) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 11141341222) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490065) (lf 96766955749396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 134152230699056) (lf 11208351879)) (node (lf 1466531) (lf 711647911599128592) (lf 1466531) (lf 1466531)) (node (lf 11806492703664571351088) (lf 8265006136212335362102) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925351) (lf 96767425970224) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3309943) (lf 972867686445547556) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 8264961083723387158552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745161) (lf 85221278613512) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 1130538760896692312) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1008892084881096732) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1071941932995690510) (lf 1728595) (lf 1728595)) (node (lf 17249001717) (lf 118756651761676) (lf 17249001717) (lf 17249001717))) (node (node (lf 7896026205551489900678) (lf 1008911876090257472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 778267) (lf 16846094424) (lf 778267) (lf 778267)) (node (lf 3490077) (lf 972858889278717972) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 10066984982) (lf 155653)) (node (lf 48929945346069) (lf 918844288233209928) (lf 48929945346069) (lf 48929945346069)) (node (lf 417819) (lf 7896107278036934131756) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 15973179502) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3162443) (lf 655416) (lf 1122313)) (node (lf 10773348927598900822020) (lf 7084324422609508073488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922736) (lf 8265042165009354391606) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 1130537658700693552) (lf 1925315) (lf 1925315))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 96762392412208) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 8265006119719660945432) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 1130533257969762312) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 138005219033192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 698140415546802196) (lf 14430134419) (lf 14430134419)) (node (lf 17181884660) (lf 140746884644876) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 1335435) (lf 3375405) (lf 82468741251094) (lf 1335435)) (node (lf 119307280490633) (lf 123151745450051) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056347) (lf 7896026214343152943150) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 882795697320525860) (lf 15101304989) (lf 15101304989))) (node (node (lf 84122371432581) (lf 3539285) (lf 118760544075846) (lf 84122371432581)) (node (lf 10847144907794593103878) (lf 8264961079325340647440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 918839882737614912) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 138005084799032) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 900809545336029200) (lf 1153029265336959044) (lf 87420906365063)) (node (lf 25841409253391) (lf 7526983236581629083676) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 792718755963994124) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 675614717875765256) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 918841537910636588) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 8264952079822667284510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1130522263658627092) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 90169483231246) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 11006509092) (lf 9463472261)) (node (lf 1279055281468424212) (lf 6346364587667236257808) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12685058221) (lf 11677630510) (lf 12685058221) (lf 12685058221)) (node (lf 70925010280529) (lf 882796796832153638) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11476787339) (lf 3514795) (lf 140751984918616) (lf 11476787339)) (node (lf 96768164659336) (lf 6346382606463792283672) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430052551) (lf 123158724870216) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 1107993270875504708) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 783712102706954268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 1130534357749841932) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 74773770469384) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 13087653934) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508531) (lf 7896125284738862252062) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 85222218137622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 7305649321597894688782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 134151559610406) (lf 2617368583)) (node (lf 999903581552459926) (lf 702640712344371216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 918833285667848244) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 1107976778201088038) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3285391) (lf 9445480653445977653284) (lf 95117487743115)) (node (lf 59926672416811) (lf 7084333434206809341976) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964745) (lf 16845438984) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 16845176912) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316510998665) (lf 10940022812) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702673) (lf 8265006121918684200988) (lf 11879702673) (lf 11879702673)) (node (lf 130855441318030) (lf 882790748645785614) (lf 130855441318030) (lf 130855441318030)) (node (lf 1684411689229664342) (lf 6051198665889813790732) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161190) (lf 8264952087519248678956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 1269816) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 9932963860) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 6125057705276382412822) (lf 548883)) (node (lf 31337759285257) (lf 13422362691) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 16846323828) (lf 1810587) (lf 1810587))) (node (node (lf 40133852274697) (lf 3457357) (lf 15972810808) (lf 40133852274697)) (node (lf 12148056197) (lf 7895981161854204739600) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 108862053597240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 891809488611885104) (lf 7527046286980976582788)) (node (lf 6936768500368374268044) (lf 8265042148516679974936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514207752328) (lf 1130537656016338952) (lf 110514207752328) (lf 110514207752328)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190509587) (lf 783720904101576748) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308920467) (lf 7895981169550786134046) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 747682760227078164) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056435) (lf 7305649320498383061004) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 882787997316579350) (lf 7158066364012550996100)) (node (lf 972861642219094152) (lf 688195) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 7896071250339426730030) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1130522264732368932) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 3359067) (lf 14496235600) (lf 110511187370117)) (node (lf 15503581351) (lf 864770298930003984) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878649893058) (lf 963875879145603136) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 107762542051396) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 1153030364848586822) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 6420241642551826022428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919729) (lf 107761266884616) (lf 17248919729) (lf 17248919729))) (node (node (lf 99516339626117) (lf 11544059948) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 100066161770526) (lf 134702859460773) (lf 134702859460773)) (node (lf 103366625961301253300994070) (lf 1130537656821645332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195139) (lf 107761669537806) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 130852890460196) (lf 10000375941)) (node (lf 846763051944411276) (lf 7084234350616960499728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922192) (lf 91269867634726) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 15944059559947) (lf 3178857) (lf 134156257230956) (lf 15944059559947)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 1008923970718318676) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1130522267014070342) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 13087473688) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 7379508363183486566428) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062970472097464460) (lf 1130538755796418572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007157) (lf 891787498379329544) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279848181778) (lf 918833290969448500) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 30239992635415) (lf 10603888670) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 1130533258909286422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 78070694739982) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 107763951239216) (lf 4765048839)) (node (lf 303139) (lf 6346391609265000529936) (lf 303139) (lf 303139)) (node (lf 70922862583857) (lf 1008905279020630068) (lf 70922862583857) (lf 70922862583857)) (node (lf 942187) (lf 882802294390292528) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3277173) (lf 90166933258276) (lf 112711552835723)) (node (lf 59926672416781) (lf 8264925054926368129048) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1130494775062216712) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 138004682096720) (lf 15906726059) (lf 15906726059))) (node (node (lf 96766755192972) (lf 774706001822973982) (lf 96766755192972) (lf 96766755192972)) (node (lf 106114751766673) (lf 8265042150715703230492) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 85221681266702) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 90169349013516) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532423) (lf 900827140743299136) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 7527091331768779194412) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 16845930564) (lf 14564384921) (lf 14564384921)) (node (lf 3424537) (lf 140747421515796) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 7969732112650693017622) (lf 1204357)) (node (lf 10330428896601853558792) (lf 112163272949836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564843) (lf 11543412780) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 17180917787) (lf 1826971) (lf 1826971))) (node (node (lf 9740205143287027277830) (lf 3244369) (lf 108864805060676) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 7527055287578597376016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 138003205521464) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 684626310546522128) (lf 118753162035256) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 1008889885857841176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 6493893499862860808200) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46730922074117) (lf 819749701120606252) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864371) (lf 7084333437505344225310) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308436063486623812) (lf 137998641856532) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1711438234930479164) (lf 8707601870102859120652) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 1107967979624726550) (lf 2483101701)) (node (lf 253979) (lf 14362001475) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 900815588623450158) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 1071946881670430756) (lf 1843423) (lf 1843423))) (node (node (lf 13490069641) (lf 3490139) (lf 16375513168) (lf 13490069641)) (node (lf 127005875364007) (lf 900799095949033488) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 117660629778496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 107762542248004) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 734172511369134104) (lf 1071975465952673872) (lf 96217938911367)) (node (lf 96218744414351) (lf 7379472334386467536924) (lf 96218744414351) (lf 96218744414351)) (node (lf 12248998395249496195084) (lf 137998105182220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753462198448) (lf 9127657480) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 810731505810817156) (lf 819750800632234030) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 7896071241543333707806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610110881991) (lf 1130493676490096662) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293443) (lf 9530310670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 96768163708966) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 7895891089861657165840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 7896071253637961613364) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 91269867831334) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740152582149) (lf 3309929) (lf 135256305746036) (lf 24740152582149)) (node (lf 11745468587) (lf 7379409281792660979736) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 698134917183275016) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 1130533262130511942) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10035244958226898321416) (lf 783715955829489692) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751783085) (lf 7084369465202851627036) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624729743) (lf 16845488142) (lf 13624729743) (lf 13624729743)) (node (lf 7852564533) (lf 74773770665992) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 1008913530995081268) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 783720898799976492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1130538756467507222) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375377) (lf 6051207677487115059220) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11812012080) (lf 11208302727)) (node (lf 1351843) (lf 7084261372214724771856) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 7379562420672666271798) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 96767425773616) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3228023) (lf 7969876235535350530084) (lf 95118293082253)) (node (lf 90673421184014633310388236) (lf 8264952076524132401176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333810761) (lf 1130511267736879112) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 1071975468972752984) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 1581233) (lf 8265060165114212745244) (lf 1581233) (lf 1581233)) (node (lf 1513254010118275088) (lf 85221681463310) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577650871) (lf 107761535320076) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 105558753960000) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405154423445291032) (lf 100067101294636) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1008925627905540248) (lf 1269840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3391773) (lf 7969732111551181389844) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 7305658333195195957270) (lf 1204359)) (node (lf 10330573028832560971784) (lf 13691543628) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1466523) (lf 6715425586424339398702) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 792723704772952100) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3391829) (lf 134153572876356) (lf 110510650499207)) (node (lf 1368103) (lf 810727103401459728) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 900825484228100160) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 138004547862584) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 774698305241579536) (lf 1153055653616320568) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 123155503644696) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 738675560435449868) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 878307491996762156) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 6715425577628246376478) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308436063486509076) (lf 1130512368053829652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105473) (lf 792710505600253964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 96768029491236) (lf 4630618117)) (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 918829987132964910) (lf 499741) (lf 499741)) (node (lf 1826975) (lf 1107975678689460260) (lf 1826975) (lf 1826975))) (node (node (lf 2885787659) (lf 3408225) (lf 129756868477016) (lf 2885787659)) (node (lf 11879637129) (lf 112159850332176) (lf 11879637129) (lf 11879637129)) (node (lf 12027664485213765386246) (lf 963880277192114248) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 1071964473856475204) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 864780748853870616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 8264916049926136627228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 137998105378828) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 7305658325498614562824) (lf 7852679219) (lf 7852679219))) (node (node (lf 17044108140563) (lf 963865988708352046) (lf 17044108140563) (lf 17044108140563)) (node (lf 1098981675319459988) (lf 900806792530427934) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804250415255) (lf 137998776074262) (lf 135804250415255) (lf 135804250415255)) (node (lf 3514795) (lf 135249460641806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 11140726822) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 6641530507245635469328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 900818887158333492) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668568) (lf 1071947981182058534) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740957888517) (lf 3260781) (lf 7969741127546529169444) (lf 24740957888517)) (node (lf 15772016811) (lf 7379472332187444281368) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 698139315229851656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1153059506604736582) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605734408) (lf 878307490923020316) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702673) (lf 7379562406379015110684) (lf 11879702673) (lf 11879702673)) (node (lf 16040648847) (lf 1130494775464869902) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 972852293282758664) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171548823) (lf 13087703092) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 7084360466799689891884) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 16845684774) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522833) (lf 9932570644) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 135251742343216) (lf 13355835527)) (node (lf 1351717) (lf 86871082516496) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 105565330604086) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990887) (lf 138000521297968) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3342711) (lf 8707836070477622345764) (lf 112710479093893)) (node (lf 97318390292645) (lf 100065759117336) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 137997836746760) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315497005) (lf 129752774836328) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 89620801552414) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 10469670940) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130534357884059662) (lf 5839167571) (lf 5839167571)) (node (lf 16577896665) (lf 9396092940) (lf 16577896665) (lf 16577896665))) (node (node (lf 7896026205551422750854) (lf 1008913531800387648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 8265006130714777223212) (lf 516147) (lf 516147)) (node (lf 680011) (lf 1269864) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 90170020102166) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 118757322850326) (lf 155655)) (node (lf 31337759301641) (lf 109964249694280) (lf 31337759301641) (lf 31337759301641)) (node (lf 11584834534455200006170) (lf 109962706092076) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810643) (lf 16846274670) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271623) (lf 3375437) (lf 14496235576) (lf 13745036271623)) (node (lf 12148121765) (lf 7379472327789397770256) (lf 12148121765) (lf 12148121765)) (node (lf 140750441906352) (lf 109963377180726) (lf 140750441906352) (lf 140750441906352)) (node (lf 1925283) (lf 1130538758212337712) (lf 1925283) (lf 1925283))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 972874282441310256) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 105563317338136) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502109321) (lf 1071941932593037320) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 1130537662727225452) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 16845537300) (lf 16309182611) (lf 16309182611)) (node (lf 16510779608) (lf 6125057699778824273932) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 1597579) (lf 3391789) (lf 82470351863830) (lf 1597579)) (node (lf 84122707067016) (lf 123158389325908) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461))) (node (node (lf 9731907717) (lf 3359063) (lf 13288407110) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 100065222246416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 138005219033144) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956871) (lf 918841536031588368) (lf 972885278631592004) (lf 9731956871)) (node (lf 61026049810471) (lf 711654508668895260) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 1130500272888872972) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936173) (lf 90169080578056) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321931657349) (lf 94563637682220) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 98966650126366) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 137998642249748) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 91268994875406) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 118758262374436) (lf 10000343173)) (node (lf 1279055281468424204) (lf 6420151563962208682000) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12685058205) (lf 8265105211006091182126) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450662480) (lf 1130511269750145062) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 13624270987) (lf 3539297) (lf 16375513192) (lf 13624270987)) (node (lf 11141415048) (lf 6641530511643681980440) (lf 11141415048) (lf 11141415048)) (node (lf 15503794375) (lf 13690896460) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 1130538759554515012) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854089) (lf 1008913529116033048) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 7895990175650529263644) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 1098963530625744908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 819754099167117364) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 8265060166213724373022) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 137998776270870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 7969732108252646506510) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 135251071254566) (lf 4764852231)) (node (lf 999903581552459918) (lf 7895909104260166680592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864796144030826654) (lf 8265060178308352278580) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 876647) (lf 1130538757541249062) (lf 876647) (lf 876647))) (node (node (lf 112709673787531) (lf 3342703) (lf 882795691481956388) (lf 112709673787531)) (node (lf 59926403964941) (lf 7379481339386699038744) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 738675560167014408) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 129752774836304) (lf 7315742763) (lf 7315742763))) (node (node (lf 792713258540826760) (lf 10469531676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 130856783528078) (lf 1130511268139532302) (lf 130856783528078) (lf 130856783528078)) (node (lf 1684411689229664310) (lf 82472767504396) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220161174) (lf 98967589650476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 2056248) (lf 15101272279) (lf 15101272279)) (node (lf 3293463) (lf 129752305074196) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 738672806019235862) (lf 77978150488493595035746308)) (node (lf 48929945329673) (lf 13423370312) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 16509747227) (lf 1827027) (lf 1827027))) (node (node (lf 9739988966106397196292) (lf 3490125) (lf 16375513144) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 94567664025616) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 963870381587464246) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 138001997414456) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3506557) (lf 96764003221552) (lf 1171471)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972888033719779464) (lf 1130538755527983112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1067481769849749676) (lf 76974940848136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496389) (lf 878297596391964716) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 738667310071709708) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3457327) (lf 972859988790345750) (lf 1089541)) (node (lf 118757524684936) (lf 1597524) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575901) (lf 8265006131814288850990) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 90170356203556) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004101) (lf 3391835) (lf 852048) (lf 13490004101)) (node (lf 12282290311) (lf 8265006115321614434320) (lf 12282290311) (lf 12282290311)) (node (lf 918844288368394372) (lf 1008911876090396736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 138001863278660) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 10939924496) (lf 972886378143219782) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 6641602571436743295004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 891797947766325260) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181819116) (lf 108860778528776) (lf 17181819116) (lf 17181819116))) (node (node (lf 6641530511650192507012) (lf 11543273516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 7379562407478526738462) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 1130538756333289492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 108861181181966) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3211577) (lf 134151425392676) (lf 11074117765)) (node (lf 990878240020267148) (lf 7379382255796850196496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 100067638165556) (lf 4362592311) (lf 4362592311)) (node (lf 1585337444088873040) (lf 137999850012710) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 24740957888523) (lf 3211625) (lf 135255768875116) (lf 24740957888523)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 14362001492) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 108862053875782) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 7527082315773431414812) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 698140415144149006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679253) (lf 7969885227341442498568) (lf 7852679253) (lf 7852679253))) (node (node (lf 84023517546404981246148614) (lf 918833285130903604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 8265105202209998159902) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 882783597659455502) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79187223900077411688054791) (lf 3195205) (lf 108863462883376) (lf 79187223900077411688054791)) (node (lf 319523) (lf 6420178585559972954128) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 12080283700) (lf 70922862534705) (lf 70922862534705)) (node (lf 942147) (lf 1130511270421233712) (lf 942147) (lf 942147))) (node (node (lf 86321394720901) (lf 3309941) (lf 1071946878650089508) (lf 86321394720901)) (node (lf 59926403915789) (lf 95667712540696) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 792718755695558664) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 138005084799056) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755192968) (lf 783715955963707422) (lf 96766755192968) (lf 96766755192968)) (node (lf 12953460909) (lf 109961632350236) (lf 12953460909) (lf 12953460909)) (node (lf 44535388905489) (lf 137998239399950) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 91268860657676) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782210711) (lf 918839888039215168) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 819749695819005996) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272265) (lf 13288128539) (lf 15101272265) (lf 15101272265)) (node (lf 3490073) (lf 6125057704176870785044) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 738672809240461334) (lf 1335429)) (node (lf 10330573011789929414664) (lf 1008918477656555596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564827) (lf 8265105209906579554348) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 17181139072) (lf 1728715) (lf 1728715))) (node (node (lf 9740205143287027277828) (lf 3293521) (lf 13153992772) (lf 9740205143287027277828)) (node (lf 125905692565637) (lf 783705505637187600) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 117659958689846) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 6979780635) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750411) (lf 684626312694005776) (lf 6979977272) (lf 25840603750411)) (node (lf 8707709976289488437388) (lf 10201235480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328511995280900106) (lf 698140415009931276) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 201218077835310) (lf 639585917635510280) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 46732801155093) (lf 819749694678155308) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 7895990176750040891422) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544182333624451366932) (lf 882790749048438804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 208915800162364) (lf 8781388846397831544844) (lf 208915800162364) (lf 208915800162364)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 972859989864153110) (lf 4630585349)) (node (lf 1286299) (lf 14362894422) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 7896107279136445759534) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 1130534359360454692) (lf 15101321375) (lf 15101321375))) (node (node (lf 13490135177) (lf 3539291) (lf 16509747280) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 8265042144118633463824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 138001863475268) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 734173610880778264) (lf 1098997064119550032) (lf 10671480967)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531386380) (lf 972862741059141644) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17181819056) (lf 129751499767816) (lf 17181819056) (lf 17181819056))) (node (node (lf 810733704834072708) (lf 864786796906020910) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098981675319574676) (lf 8265006123018195828766) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610110881943) (lf 747682760361295894) (lf 122610110881943) (lf 122610110881943)) (node (lf 3318163) (lf 129751902421006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 11140530214) (lf 13221798021)) (node (lf 1302559) (lf 83572547584016) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 8265006135112823734324) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 137999850209318) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 24740957921293) (lf 3342697) (lf 747687701855387684) (lf 24740957921293)) (node (lf 11611234443) (lf 711652309645639704) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 1130480481410842632) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 1130534361642156102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389073414974177288) (lf 810737553593761820) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318524526737) (lf 819740899725983772) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040681615) (lf 738675560569667598) (lf 16040681615) (lf 16040681615)) (node (lf 7852433461) (lf 1062924286098538504) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 12080021539) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 7895990184446622285868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603545) (lf 11007123492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408145) (lf 90169885884436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 129754184122416) (lf 13355786375)) (node (lf 1368227) (lf 7379409277394614468624) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601584) (lf 7527136373262611120182) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876163) (lf 138000521101360) (lf 1876163) (lf 1876163))) (node (node (lf 112710479126669) (lf 3252619) (lf 7969885242734605287460) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 98966247473176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852041) (lf 891797947497889800) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765))) (node (node (lf 3422724115) (lf 864777994370547742) (lf 3422724115) (lf 3422724115)) (node (lf 1450129) (lf 112160655638556) (lf 1450129) (lf 1450129)) (node (lf 1513262256791060496) (lf 137998239596558) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 135805995245751) (lf 108861046964236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551489900690) (lf 963875884313002048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 778323) (lf 2056272) (lf 778323) (lf 778323)) (node (lf 3440925) (lf 738671709728833556) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 747680006884605974) (lf 1335431)) (node (lf 84122774184073) (lf 13690830915) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130500274499485732) (lf 1663131) (lf 1663131))) (node (node (lf 10268778631) (lf 3424597) (lf 135253084520516) (lf 10268778631)) (node (lf 56628003266567) (lf 98965710602256) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681079912863791333380) (lf 7896107289032050409536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 130849266139163) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 878296495001272336) (lf 972885277557784644) (lf 87420906365067)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 1130493675819008012) (lf 1925323) (lf 1925323)) (node (lf 1958119) (lf 7231799291609604079624) (lf 1958119) (lf 1958119))) (node (node (lf 83418980840614172431630340) (lf 900814494413422636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 85222083919892) (lf 1761367) (lf 1761367)) (node (lf 8657838145) (lf 76971183112204) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 11006312484) (lf 2483200005)) (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 112161863598126) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1130538757407031332) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3440993) (lf 130856380121176) (lf 9597722763)) (node (lf 11879620745) (lf 9664364560) (lf 11879620745) (lf 11879620745)) (node (lf 12027736542807803314182) (lf 1008916274136907848) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 878307490654584856) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1062934733606715404) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 792708306576998408) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 1008901980485607470) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 7896107270340352737310) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 882790749182656534) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 6125057700878335901710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 118758396592166) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 7084252365015470014480) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 7896107282434980642868) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652184) (lf 1130534359494672422) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42334217805837) (lf 3342701) (lf 747687705076613156) (lf 42334217805837)) (node (lf 15771984011) (lf 774702704428941336) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 1130484879457419272) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 118757658394704) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 79724190736521) (lf 918823944650850332) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450159) (lf 7527136358968959959068) (lf 1450159) (lf 1450159)) (node (lf 16040845455) (lf 792718756098211854) (lf 16040845455) (lf 16040845455)) (node (lf 134706416615604) (lf 78074720927756) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615582834823) (lf 918834384642531382) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505322663) (lf 7379508371979579588652) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 11812429872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 107762072190996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 140749300564016) (lf 11208417415)) (node (lf 29140078338053) (lf 6420241635954756255760) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151792) (lf 7527172402059630149686) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892547) (lf 1062946279485440048) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3449251) (lf 8781623046772594769956) (lf 112711552835717)) (node (lf 130303739125901) (lf 7379562404179991855128) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485861384) (lf 1130522262853320712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 138004547862632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14161191059) (lf 86867056287774) (lf 14161191059) (lf 14161191059)) (node (lf 7717969971) (lf 117658213859356) (lf 7717969971) (lf 7717969971)) (node (lf 7718232147) (lf 1130537656418992142) (lf 7718232147) (lf 7718232147)) (node (lf 17249001689) (lf 129751768203276) (lf 17249001689) (lf 17249001689))) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 105564659515436) (lf 516139) (lf 516139)) (node (lf 679963) (lf 2056296) (lf 679963) (lf 679963)) (node (lf 3359007) (lf 96767089967126) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 135249997512726) (lf 286727)) (node (lf 48929945346057) (lf 963880284506996808) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564861) (lf 918828887621337132) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 16375513115) (lf 1810635) (lf 1810635))) (node (node (lf 40133315338247) (lf 3391821) (lf 852024) (lf 40133315338247)) (node (lf 11611185285) (lf 7527046280379342618640) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 918834385179476022) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 107762541953080) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 96764003024944) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 7527172385566955733016) (lf 130304007577741) (lf 130304007577741)) (node (lf 118760746303684) (lf 1130534357481406472) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676909) (lf 1130537662861443182) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944596496403) (lf 10603749406) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282388627) (lf 7527046288075924013086) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771729391762) (lf 738675560972320788) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17181884632) (lf 738667308461096972) (lf 17181884632) (lf 17181884632)))) (node (node (node (lf 1335443) (lf 3457325) (lf 882787995705966614) (lf 1335443)) (node (lf 972861642219094152) (lf 688163) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 100067235512366) (lf 1548349) (lf 1548349)) (node (lf 123160135041180) (lf 1130512369127571492) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 110510650499205) (lf 3408215) (lf 135253218738246) (lf 110510650499205)) (node (lf 12282355879) (lf 7379562399781945344016) (lf 12282355879) (lf 12282355879)) (node (lf 125907571875973) (lf 8265060184905422045248) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 89619862028304) (lf 972886377069412422) (lf 96217938927759)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 85221546852364) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960177) (lf 96766150443016) (lf 16040960177) (lf 16040960177))) (node (node (lf 99516339658901) (lf 1008900880973979692) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 7379517371482252951582) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1130533258775068692) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 96766553096206) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11006705700) (lf 11074084997)) (node (lf 103914386137229) (lf 6641512492847125954576) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 117659421818926) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 891803996086911014) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 16509747304) (lf 7453250302387237781643)) (node (lf 11812520072) (lf 7379400274593406222360) (lf 11812520072) (lf 11812520072)) (node (lf 13490512007) (lf 117661435084876) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 108862053679174) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 10939990040) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622125) (lf 8264925057125391384604) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 1130537656284774412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 864790095440904244) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 112160789856286) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1130522263792844822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293449) (lf 9002749776382260445198) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 140748629475366) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 8264843985735028801552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 112162266251316) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 96760781733915) (lf 942183) (lf 942183))) (node (node (lf 95118293049483) (lf 3482023) (lf 891802890870915108) (lf 95118293049483)) (node (lf 26941055082509) (lf 783709903683698712) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852101) (lf 1130493675550572552) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 138004547862608) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 13087506460) (lf 79724123619464) (lf 79724123619464)) (node (lf 11879686289) (lf 7527172387765978988572) (lf 11879686289) (lf 11879686289)) (node (lf 130856783495310) (lf 891797947900542990) (lf 130856783495310) (lf 130856783495310)) (node (lf 1684411689229533238) (lf 6051207673089068548108) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 7084369473998944649260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509721) (lf 13153894427) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326231) (lf 134150351650836) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 7231862349700968775702) (lf 1106053)) (node (lf 48932092846101) (lf 112161125466188) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056381) (lf 963864884029325356) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 16510050422) (lf 1827019) (lf 1827019))) (node (node (lf 9740205138888510980100) (lf 3539277) (lf 16509747256) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 6715398548333900709904) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 1008906378532257846) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 10402529336) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3539325) (lf 107757508788280) (lf 17043571204107)) (node (lf 8707655931444491223180) (lf 112160387203096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118760746303624) (lf 698136016963354636) (lf 118760746303624) (lf 118760746303624)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130500273425743892) (lf 64327403610133) (lf 64327403610133)) (node (lf 8658002029) (lf 7969732107153134878732) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 872488965) (lf 3506479) (lf 82470352060438) (lf 872488965)) (node (lf 118757524668552) (lf 1008923977362178134) (lf 118757524668552) (lf 118757524668552)) (node (lf 532541) (lf 105564793733166) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 1062939682415673380) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268844169) (lf 3440987) (lf 15838576720) (lf 10268844169)) (node (lf 15503646887) (lf 105562780467216) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 12885590080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 972885282054144068) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10671480971) (lf 9664225296) (lf 118754235842640) (lf 10671480971)) (node (lf 97318524477583) (lf 6715389547731715719196) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1130512367516958732) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198448) (lf 9127460872) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 702645114753925252) (lf 13087637548) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322458773) (lf 7527136360068471586846) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 16845553686) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 9530114062) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 135250937036836) (lf 13221601413)) (node (lf 990895282651873428) (lf 7526956208386795044880) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 972868789379727398) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42333143932939) (lf 3228009) (lf 135255903092846) (lf 42333143932939)) (node (lf 7181033515) (lf 85772107743256) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 15033172052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 138001997692998) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 774708756574732316) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227842879504) (lf 8264952078723155656732) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1062970472097415308) (lf 1130485979371716622) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679221) (lf 891787499989942280) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546408279848181766) (lf 98961684193332) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93694038668630720082395158) (lf 117658348077086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 972855590743834638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 11811815472) (lf 9597689991)) (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 117659824472116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 891809493645049904) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743109) (lf 3162487) (lf 1107975676205924388) (lf 95117487743109)) (node (lf 90671650296583557193433100) (lf 7379508360984463310872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 137997836550152) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 138003205652568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96766755176584) (lf 810737553727979550) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879686289) (lf 918820091528314908) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 972862741193359374) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 96766418878476) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 918839882200670272) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558553) (lf 7896026213243641315372) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 13288824902) (lf 15101272217) (lf 15101272217)) (node (lf 3522841) (lf 738671706507608084) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 8781388851895389683734) (lf 1597573)) (node (lf 10330573028832560988180) (lf 1008918473160097859) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 17181925504) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3342673) (lf 118760409858116) (lf 84122371432583)) (node (lf 125906229436549) (lf 95667175669776) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 16845176888) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750407) (lf 878285499884830736) (lf 140746079141944) (lf 25840603750407)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 10403020812) (lf 1679563) (lf 1679563)) (node (lf 201218077802542) (lf 81372987424776) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 29139004465157) (lf 864785697394393132) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412501) (lf 8264925058224903012382) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308436063486623764) (lf 1130511268542185492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915800096828) (lf 9002749775282748817420) (lf 208915800096828) (lf 208915800096828)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1107967979624923158) (lf 1409392645)) (node (lf 1302683) (lf 15033172003) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 8265042160611307880494) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 1098968479434702884) (lf 1827031) (lf 1827031))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 17180917840) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 109960827043856) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883271) (lf 918844280784126024) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274567) (lf 1062957274601717828) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 878288798956634136) (lf 1108004263508508752) (lf 11745222791)) (node (lf 105015105872015) (lf 774704903452196892) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124496039062568972) (lf 1130522263121756172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17181802672) (lf 134149546344456) (lf 17181802672) (lf 17181802672))) (node (node (lf 810733705035423876) (lf 900815593925050414) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098977826827436180) (lf 105563719991326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415303) (lf 1130494776001740822) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3506491) (lf 107763280150566) (lf 1105927)) (node (lf 10551816850382935736334) (lf 5829873768000938803216) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 1062940781927301158) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143965709) (lf 3178861) (lf 7231871364596804927524) (lf 42333143965709)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 698136016694919176) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 1130537660177088582) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10035389090457605750796) (lf 819744752848519196) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879702701) (lf 8264961085922410414108) (lf 11879702701) (lf 11879702701)) (node (lf 16040845511) (lf 1130493675953225742) (lf 16040845511) (lf 16040845511)) (node (lf 13724904574675183108148) (lf 1098953083654373384) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301511) (lf 12080930868) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 8264925065921484406828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 16845668388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 130853695766576) (lf 10134610055)) (node (lf 1400995) (lf 7526983229984559317008) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705568816) (lf 864791189650931766) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876131) (lf 1130522265537675312) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3277175) (lf 891802893152731172) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 7084369463003828371480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 1130537661385048152) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422740499) (lf 900809546275553310) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 963856087936303132) (lf 12953460881) (lf 12953460881)) (node (lf 1513262256791027728) (lf 1130533258372415502) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1112522164304265398) (lf 9395896332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026202252887867526) (lf 1008911880586788928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 864785692092792876) (lf 499763) (lf 499763)) (node (lf 778315) (lf 14496235547) (lf 778315) (lf 778315)) (node (lf 3473693) (lf 9445525680646158417940) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 747680008495218710) (lf 1597575)) (node (lf 119307280507029) (lf 13691805772) (lf 119307280507029) (lf 119307280507029)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 90170355810340) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370119) (lf 3473749) (lf 140750642741316) (lf 110511187370119)) (node (lf 10846928735012479320070) (lf 7527091316375616405520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 8265042170506912530496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 138004682096696) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 783715955024183312) (lf 107759119499332) (lf 96216999387275)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 747682759690207244) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 900827139401121836) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 7527082316872943042590) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 137998642053140) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105569) (lf 1062926485121794060) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 107763145932836) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 5756068777307456864272) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 963865983540953134) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 1130500274633703462) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3473761) (lf 134154915053656) (lf 11476770955)) (node (lf 96768164659336) (lf 117657408552976) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821732469624815622) (lf 13422461000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 1098986071620747332) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 900827138058944536) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 6715398554930970476572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1130533258238197772) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 882780298319167496) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 11678277678) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 1130511268676403222) (lf 135804653068487) (lf 135804653068487)) (node (lf 3358983) (lf 738668407972724750) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 11140923430) (lf 4764803079)) (node (lf 855771350710796430) (lf 7379400270195359711248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1098969578946330662) (lf 843877) (lf 843877))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 9002758795676143108132) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 138003205521488) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 97316511015053) (lf 918841536836894748) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783057) (lf 864776895999770652) (lf 106114751783057) (lf 106114751783057)) (node (lf 130856783528134) (lf 1130500273023090702) (lf 130856783528134) (lf 130856783528134)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 100061195821110) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968320663) (lf 7527082324569524437036) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 16845766704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 9932767252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13153894456) (lf 13355901063)) (node (lf 10773348927599370608674) (lf 6641602564839673528336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922748) (lf 900819986669961270) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130533260654116912) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3187075) (lf 9076770951952484466724) (lf 112711552966797)) (node (lf 103915728511141) (lf 864774696976515096) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125765) (lf 137997836943368) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726093) (lf 138004682096744) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 12013723795) (lf 12013723795)) (node (lf 92487031301390908245950482) (lf 123155772080156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151123) (lf 1107970730014720014) (lf 5839151123) (lf 5839151123)) (node (lf 17248985305) (lf 134149814779916) (lf 17248985305) (lf 17248985305))) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 7527172396562072010796) (lf 516123) (lf 516123)) (node (lf 614427) (lf 15838961772) (lf 614427) (lf 614427)) (node (lf 3408159) (lf 10066788374) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p41228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ee1dd887aa5131b042d384bea50f499402f928591a602443e3c8b70f8d0fa63668075099d0f9e1f3841107d14a0e021815d248147ce13591f28fc709b43f1528183ee07d40098129016d49fe13683c7054a486c36e527d91ea1f3a343c6870cf616e4267527b8026003c0f847e38d72019c15243bb91c61f8a1dbc3bb08120eda93cc6370986170a93bc1db0c72171a478c6330cb11d8e3378763119224044784fdb885e10e45ed41f983f23f6c106908483f3082c1088fe083eb07e400d81f491df1ad434887390daa232c47f88ef0ec949d6228862d23c1401628b85609fa33f447f09085040240127e8d2751fb608247e85275841e080c7ff527382f206b2938c5ed24df1e7c32d526d804203a48b3526b81b2479c37d926985ea499e485882791ce209a062c5670abe031409d52658d6e1b6a931c2cd065949863568298a4bf02f4080525d825e00aa15ac46108c60ad292dc48f0d5a0a640d1802b01d212ca92cc45f07c1495e0bc81f2a4ab1e8c32d488f8fb614e4434888ea4a708dc8f68262a4a3216c46a524f80d6493636d924b8f52232a140c26b00720bb4140524982f206ca923c7a10e6d491605e813aa48718dc30f5241817a04128bcc23722f2187a91fc275247b1b3c15a523b8c06181c2af5239891e1884259523786ca120a131c63b04c519761b284808cb71974301865a90b310144348858909323f44245235891e1aa4259426588c60992128c23504a148ce05e8102a46309dc16a802aa433017c90c522f878e0a92916c7c30f531ea443a84bca457007434552298d8a12f624484bc91d7184c2b0480f901e238c475522787021092912c2750d961a2a911d15d0f8506060c085b10b0d4886047880b9016487e48087c4906723d4419521d8db20a8c90dd15d1195225645b8894a433122425e808f242f21d447f87c2a42b13dc26e8cf6a4273a8c1cc8daaa423164c907c909113b23f444e520d891e1414905c04909614826345878b0e86187a903c40510ba24444284471889e11c2902c42d08e51276243849ca407122425c5201901247fe47f8874a3fb09ac14051fb80e202da524c2c105920aa405b4a4194a629240e38a408e7f1e2c39f51f9890e1a4c274849ca3ef1f2c40651f58c66195239fc73f0c3d47ce1cc8695007a0a0a8f8c69309da1b6a425c3f3102a23fc42551ef85a6030c09d51ed82f206ba085c1db0c72099a083c1070022042a8f5c56f02ad45862309160a3c3478432451e9846611540de825aa3af113c8eb51e788721bec3cb51e5885e18ac8f1c64b23c311d48d8c8c111862192409c23704c516b62ee8644890b16b4121c7b9100106de11886490b1e090a0d8c1b1002606da241c485080e120a3d6c05309591eae00687ad0f551fae1a99188865f23f43f5400780be053400390a0810f1a541404007829a016c801814d00be01640038faf236242c2003c14b029a021c02e805900ae001c000906f1f5e416c19791af215a0f7c15b86b32106410c34a88130db6425446687ad10160a0c140838f07320bb47ef90af02f2014c0d9872b043e1e1a8efc6b30db90cce0618333027547761c48424a3b70e041f151d3a3a604ea8ecc0530365475e2178474a3ab470c42651d3804207ca8e8c8ff119546fe11a91be909f238c42751cf891e09cc02a802a8a7b1a9429e84b2a39b472c36d48ed9196237e47f88de8f6b1ed44764d799af635e430f51cba38623328e4c6ad00aa12ba8e3c43d08f9471645b8870a387240440551c182f246ae02883af0365204e3598693000e00048d586db01b2235414087b78f6e204a063c23b018d46fe30f840f04a546f631091b58a2e151a3dec8070c961ef446247fda36a1ff28ddc275056905fe0bf81f0a37305e40f851b782720d028dac911117146ce0d2802aa363156c85042658c7608dc09c8264a34308d48d051af84ea1b4415a51ad888212023e5c8f50f9546ae3599198a33f08d48cf47dd91c61f7246cc8f511b1210e3de8842a353240443651a79172229648888a4a34b1fcc45d4825920e20928d1c905117522a6452891112051ee63dc88a8a34318948cfc44104a1467643888b71021452e312914aa33720fc47e87f4a33300240008693093a465e36d919590da2404466519386b211ea8c8c83f11fa24228c7c2d3067946368a3890ca31703243789182a31310fc23d518781f609428c2c27704f210928c1c2d306211f063e0884507a5458e2269162a30345ac239517f90be1fce48387f2a2fb45ac23847d990ca055c3ddc7bb0fb145ee1428443061545e60c08262907b0e8442f8907107945de24984950c3d45d62bd85aca2e703f41488312a2e30e048b7c2d3088610928b6c231048545ae482885ea2d311140d3824ea2cf0944126844503654596227844d1841458e1bd83d2a2c308dc0ec8262a2bf1aa4258515d91fe2052433c7bd10cd231e3d488c70cdd20b6473882c90572444415515b82f200aa8acc23704c9455e14582c4920b241c482515590ba454e48887fc900b230c402515181920c428a7c43d08f54536221830ca29708d407f844704a14526227842d04620d1c23a80d510ca09148a3c7bb0ff145160ab84798fe6241c3ea424f846a093a23bc47907ea11da8a1c231085a090a8a0c2330c5a114412d513f816a08ba89ec3ef089a11da89dc51d0abd) (q (ReplayFast.packedGroup 6 0x43f295ec51f005543f682384dd208121fe038904321fa0b048c3887ea1fb01c415d887f257e43f42799046a547038401552978f4a120a8f2c63522b121fe8f290f509ba43e240fd2290d8a0c7443f881f05454a3e03286b709ba4a2698784bca50f1e8424152818d1e1b5a93fc633200949ae3ee800ca1ff018c48850fd9f8a43e486d90ff00c643f404a525b83e607dc90ec46122cf18ec8ac50fd8d72018c40e887d21fa43d426e84bca1fb4574465881911c21ae426786c922ce43f28f2c4f309b643da8c3c6d1099d459e19393008acf018c2b3516380ee4a02488c6b924fd241e2729286920309cc92d48ff8f3a479247ec23522cd23de35c921c91eb1ae497748e7846e4baa471c6bd2545230e02e92c0918301ac94b48b7887249aa45ac4e1258d22ce02c92cc9163057c94748af891e4a22456c06b2579021e135808684af08cc12b425d84660972455c625230d09fe135827e850709ac14142458462091211fc231047d090611882408937121c24d44a1890e128243dc3eb22c5096e119825a84b308cc12c429f84da0a7a25fc489097d0a8e13682a2854309b415044c189121302434c4ed10f5201e43488068ff721a43fd47ef90d21fba3edc8690fb520e646188389143230c460488d9186228242dc8c311191fb646187ec85a3216c16847c990b61f223d9c8b70f6521f645b887c8fcb22dc3f247d1916e1f42445c8e71115220647388808faf239c3eb483f91fa20fa41bc907106d20864838820910f241c44348539222214a036c91100d9211648888448f63238c3d8489391c623da441c8f511250dfe480837e8a2b23fc28a47bf91fe1efa3d3c8ff0f4d180645a860090af22bc300485591621802429c8ab0c0120e64598600906f22b4300451591061452202c857080920d642a84049043214c202437f906e0dfa3dfc83506fd1ec641c837e85a32084168406d8f7e01b2006c7b100191ebe3d7800c8f4f1e9c00647b38f660032464c06511911a1e03f8686a54f01ac95343e989220fa215ac27505694986139926085031a6c1404181892a0602914c06b2451042e11b810a8f5b123c3d647eb88b61faa29ec48f0a790cce03c8332830708e40c147498f161d2216fc27705bd092e11a824a849b08d41264253846a094a14cc273053112b624784ac8967123c25946ef8f1a1bba267c491099d0e3613c838c8b0f12542c34261846e0982133c23704cd097e11b825ea62b10ec3ca44af891e12ba255c48f09554afe36692bea35f02048d751c9891e4722989c6b910e14c4620c841307c54c3e43e88b711a61b72949c6b70973122494984b8a61b0744015487189da21c2985c6b900c6235404a43158e7a1dda152c6b904da4bb4152430f861e102c18a53098ee61e12983c6070ac94c1635485caa6071c8439853018e26198633086d6a5ff1dcc2e352fd8e421cd243dc03f10f54bee095816aa5f31ad497683cca5ef140c24885b707d14bd60248506a3a3180c3038560902b1adc40a91d124c948be352922ea2e3117c8b847f98ff21014461885690eb0e3c0d9481f90b6207a40ac26d0912205443a82a5097e0ef42ce81f68f9f23d43e78118a5e7145c2a5521d84da0c7c90e52f18d6e492a438c03f23e2465443d47e790e21f9a977c09525db486c36d52eb84ea0ad412f45a78792169a974c6930d6e4932973c6150b994b9631d92e38a2e157a936c62524d94b8634886d69137241c44d487b890e1a4c43d52df84ea0b1296ed17f08dd4b3e24492ce893f121c24f52db84da0a92958c26d0d724ac2951c26d11920c9c951522d8d6e48b296cc13f011d48f603e827507be48f296bc6b709794b5633086d8a5a700c41068090a5a304c401552cf8b4612fa946c26d25194b3635c92a4a5971a4c964c6b30db14b1e3489264a4a31f2492886d891f749443e445bf8b7e23ea962c5590c3d4afe248807f0b82133a2b3c26d0d7e0c9c37092bf0549158e2b1860f0acd4b0e34e85910ead4b061e3884b0129238647a88e0a57f1c4c472c81f10b62392428c91110a21012952c26d25494a5e2d192968977122425d529789121b1494b92bd878a4a9a95dc2232573011405b52a180d64a8495352b78ee60f9a94fc06b253d4ad6035809525434a8440f44b1891e12c294bd297097d4ace30a860f0b851f7e47f87dea5630f1415252af8c2a170a917c48f009e48ba94fd29f252e0252956c5170ac90256136809484c7098c9225297a52e21f2917c541095d23ee2de861e91931af425e43d987b20f74212487190b623ea337c901119219ba3dac7b510e11b0e136805d012b1b0c91740938126000404a52ab8d8a486290fc7f30ffd21b616d84248ed3487c43647678ed2199c3b352a9806a482a953c26d0d8a0a92952c31d05454a8e43e929705454a8642d887f24514a7e24486c10b4212fa94ec8d30db5235646a881e8fc70f141ce884b0fc54a6e35c83c50fc6486c2da5299a35221da94bc8b710394a563d4886a8b6b1a3c36d45b18b6a16c430f52938db64a468ff88caa51f0c14123925ea51b0c7c151520b890e1a742c5849e8b971244280920a8b93172430685caa5131cf4354868a90f7163424f45a7890e01a426b85a7251221ec0e6528b8d5248328afc48f22bd000e02d81cd000602421e6c3cd0fc5235642d88d50dad3e36019802f1f19) (ReplayFast.packedGroup 6 0x41041cc88730f6e0a0a820c58d093d1b7e27086dea033473404341bb83761e9a80ac6b9202747cc808c6952399403e31b92aca01b1a54805d1f31ff7470c46686d69fe7470c1414ff18c76204a7f7c3c524b53fb60d38fd3888a3f1e312824e9f8b010434a86d9119a46a48e1849d23fa148417092829f871a5436d4fc18d724c7243ac04110ea0a0a182c6b90609153e02e92d28a931524303854e9f7f1c243984fbda36a145c301855e9f330ce47cbc6cb23753e5601581e302753e4e99590169f2311841f24f8f80d24b3a088c1111f450bf617e88e78dd6239a7c5c45908f93e26324883711753e1e0bc91d89f0b0e041d84f6785b61a2a520c60d0c2a15922bbc8cd0da90fa6309861d0ac10446823811100ca0fa42689288822304442bb904091cf02fc16f457787d2140c8224111a08e41048218f6702220fa428086d11f0a052403984d1016615dc0a48643207e40f482886dd119a233c8d4888310d215cc7ea8529258e41244738ffb0412290439282a720960c845224f85816a0fa27b3cf670221245680b852b12293d9e15d903a9ec711742404a538a5247e248ad0190ae5244e3f9914290f3102c12847cf80ce4ac2088c11105810c1699492cc8223411c08883e909a20c147de8fbf00ce1ae495883c5103a21f415284d10d221a4c7e38fc1251614047e292cf1f850c1608883e9208640e448987cf21ca1a4c7108e1f0d72018405a80b3015a134436d82a525f2233446583bd21de46a48ae91ff202e0a8c9148f87064e439c876850310f21b342a8855706091f3e03084d10f9d244e268850112261b7c873491380c21f3e3e792b0822304447d1471391960c568ff922882230fa42689043022240548058315202248a48ff88cb09a21b7218ad01520161ae40318db11b6602d405980ad09a2140c2809013201a403c366925b10e247c41de8fd3119a46a438990170aa2155c7b38305860a244c18a861e92271d0c3bb4315849206ba182c02102fa05ec30f824902020c140d8831507651ece91491ff11964c72088c1110f660fa405080b5016602b4268891321ee437495083bd03ee07d4010863b200a0da4082491389a2244c97790d89227134482086dfa45247fc36f41118f660fa405080b5016602b426885030a02044243cd0eb0d723fba088d043208e044481c4819a35205c646686dc822309b403186b9103243cc243869324b60ef40fb802102e205e47f9803f10f21274435886f22ba1e9c441857302220a8a43cc5210a52041418390fa90331ae4031903f24b621c41de81f702f23f523e7d15d0dbd1ece1f480a1016a134482188191226294c3d988790f9e436494a90d68f9f09b493e87cf090e43c243ccf8b1f0a3e24914869323fe232c93247cf8172018c98b927d21e200ec87f47b389a202d448980a1016602b428289150f66083c3e78f8b1f0a3d8c0bc90fd25411f3e0a180b91f1e43647f680650d6e12f492b887904aa1f3a7c7d27d2081294e87390d524fa3e1a48ad0f521b649f47c74913a1ee437493e8f908f671ecc7c58f8500ca4a7c35b922911c64a847cc91ff1f2a0ef436388cb03ee22d42da80271f2e3e4c37388ae8f67050c48a8a5312263fc403193170f6605e40fb83bd25b6206c427887507e53fc686c80650b421adc25e90f921c247fc87188cb0ef222d486f47b38172018c93e8ff1006e4b541de81f702e21ecc980c8d30db94b5601b931700c602e40a192db102e1eac0b881f304aa4c9a93ec0630172050c91492a110f20ef493e81f504aa046240cc3e9014202d405990430a06140440c525b8d260a9287fd01710d645743d392db02e243f61de81f6a1f3190c2bbc577263e1b7240cc819258e3f5481e8ff5841e411240cd32d24b6244c48a817102f240fc40c8fed1ec63fd403180b900764cba40cd03f1226245401f90fd21b63e3c87c8063103143f681f858d14a10fa687e83e900e6461c98050e98d221b6a80bc03b261d320634e849e974f2e9c5de81bd19012e9e0e081bf174d0fa61f48fa290ff232c8ae92da87d30fa487e887f21fd206605c932e87d343f41f490e88e274054805901700c60c9c151881922ba238446592d50e251ebe3d7811aa67b1c842b153178d721b1487b50fda08643f48219317267a01d4267867124194c5e98b9042a1ff41047fd903d21fe40e29a3c441049d4d1622e825ea687118412f50ff878a4a82874d0ff2079030606081029fdf43947f790eb10e243a29a0c38303054cfe312824ca65f4cbc987533da07e13a482347afa4fa1eba94ac6b700ca00ec94a930ea033220c437500da02a4034807901920161a4c03188f4a677201c30046df91961b7636f865f0db94ce635292f2a66f146c06353359c4a389c30f53338c760982998c7b310394cbe3d3886aa65b3e8c0a18f6a90ff01c443f80130152496a995d19526394ca690d931ca64f018c08c927d10324b6c95386b921ed4c9698e8693007e23348d4849ea647147c2b252cd80c64b32990c6b905454c7e44a88d2a63b1a4c36c531b8d92133a98cc8cb0dad21fe43f903ca62f411c2799044a61f14ac8fc52eb8f121cf43c3487f90fe4bac980cfa3208e4104977c06525131adc94452eb80e24afc8c38fa321ff411c81c90ff209d4b1e0bc925aa583183430a856090ff410c43f8071044202dc1ba82c1230e))) (q (ReplayFast.packedGroup 6 0x38bc15c8d011df6052c27889518d6e486248ec48f1d6e00ec11a82e71346254406b8efb123a1244768848f1d6e135c043899f102202cc3e38d011ff7017c0474d278c161874247854d0922349c174869b13463fec6958d2d008234e435b84d720313fee24780390a5e3acc1748491091e3a9c34d86b71ff6021a693c491091e349c17589a30a5e14b47554d27847208d46958d2d1a361a6415c8d2719a634e401a84f100be1adc36c88d30f8e02440fe820b035e34424c6c239047626344c5802aa8df0ba468d546d837e0962a35c0dd048951a615382c6a8cf0b0c139802b051e1a2aa32c6ff0e0a1a2aa31c79d23021e5aa30c6390ee607b42e3533d898604e499e545f90922182a2ec4a50a21516e0f281eb005551661d78522a8af0b641a05455891e124c2a2545388c218e40f68812a8a318ac659544f88c2076412f544d8c72076c130544b8c72076c409544988c207a412f54418a2e51042a25447a87646943245445a876510e8d2864a8fb71f6c46254418d524a64258943f81f6094aa1ec6150c1e171a1fcc25d05f31ff432442f385f20fe4179543786ba50da973c63725ce15a2a1dc43701aa0912a1cc62d176d50de153833ea86b0494266856295b71bec56d54338eaa1e64907942ea8630d6c0b6542f8af617542cb542d815e0dd4164542b834e0edaa14c6030c0e4f82a13c42b068e506aa12c0af06ea05ba291c6ab05310d0e2fd85230b290cfe1a18413067d508e31b81d50bd6171a9fcc44527f15086095872106c60d02a0fc07b099d50769cd91e6a8370b3417a5419854e0f9aa0bc1df0459505607a824ca82720ac194541184f60bc2a07c2cd069222daa06c7550741502e0cf94098b06060aa03c7a126f950161b99286a327116c8c95403899a4012a00c43d08fd4ffe95f918707c54f769ee8908a7fb147c06353fb81920bba9fcc1a704954e8e0c293a2a7d3116c9f45383886e4e0c3aa87fb121e4f9a9fbc3f7079d211e4108847079d20be402882ea7eb1e8479d53f38c4623c29f8c2a706794fbe14d82c0a7db0dcc24153eb81ea468241dc45b06c212022fec3a110762104428888d0bfa165a9f4c35f229d4f9e37d8798a7af188c9eb53e58a2e15128d9c0af045a0594117817900ee047c8d953e387f60e829f0c721025615929efc497030a16529eec89d0b2d4f1e28f93c6a7b70ac492c53d98e0e1c0434553d78f3e23c29eac0f3015e05ba9e9c5ef24dd4f4622c847aa79f10d43aa8794a79b0a141c183b0a79303bc9e453cb850a0ec29e4c0e300554f1e09080c6a78b0d9c14282bea78702bc11753c187020ed29dfc853113a148c2c953bda2d61e529ddc6a509614ee615683e0a76f45ac3cb5377a6ee14c29dac0f702dd464621a91910f294ece4248800a75b111c9d653b18e420cf29d7c7fb11454eb63119372a75710ec3788796a753069c1da53a7850a0eca9c3c43f06a64e1a9d2c4cb0d154e8e3a583b4a7430db4943539f80f200aa9cec09d05914e4e3119392a73724344508644a7330dac94b53978e1203dc188539580fe46e29c9c7a511e14dfe231937ea7231bc4188538f831e45b28c8d19107414e3620c830ca71717dc29a5389913a164a9c3c45b09014e161bd8850a70710c406e9381833608fa9bfc12723c94df61b88482a6f7049c1a04213a6e2084a9bcc88b0fed4dde42d890ca6eb242c4458534a6e703cc12853718fe61fa28f5c2a70675467e311919ea037188c1284f3b88b211fa78fc0d902260d2412e91eb0fae200a78dd01b1e3e01ac0348f1a9e3f406c79d80671e3d406e02d805d00be406a9b7c05d09c61b140489217097d4db635090f0a6d71c5c1cd90fca1df01640a2808c9017082c877880b01254da60208717233a482a8adc07722b54d9e0a88092a6cb1b14151417b82f60e327ccc0791f3120d634a80330f8a1f0c8e1915d010e0a0c9908431059a20d2910c0330296488499540078122001c04948358d72017499092db06f6114c196882d10694d8e35c8fc2a6c301340b74c818b2232029afc035120d4d763e388d326b71ae436d535990a2208c17a5357806213bc820535589ee1b72977c6ad25dd21d63508874a6a718e48ac535182da041a3a0c74107194d3e025848f005612cc07481b4a69b213c1f9534b914e16a29a4c04f09594cbe27f84b0a65b00bc993532b8d2a43c2994c6ad00aa12ca993d301011d4c7e22c914ea62f1adc272803325a71a5496946ed8dda0b7a987c03501214c063e39300a5931a5496451cd8d2a1acc8e690f0a5b300bc02c92d8a5f316e427f9186a5df015425852d5805e1acc0a692d3a4a2023a2d9c5b30b5e187a967c32726414b164808100a56307fc048524d8d66493294cc05322bd4a5629a888b10a94a362a992c4a4b71afc94647178736496a38ac7150cca1c5a944c6a1093949f64878798a4b71a7c14146bd8d7a00bc0a69218a3ab146437750ff87020f9287ed1d507e543ee26e86d8a1f308848fd50f78a4212f494c849ca1eb465c24e50f380de057411080b6a1e300e417391fca1df00fc1cc8282a1db019c1e292daa1d701ac35c869309ae4932873c89d10ad439614190e3a3961b7286ac04109ae435414150e19fe6233286fc38108be0f9286ec6030b8d436e2219182a1b307540c150d788b6453a86ad1c3119a4992825c0410d42) (q (ReplayFast.packedGroup 6 0x336e4d08ddd047608dc66d8cd31a0a339467c82e72656053c406883319da0d3c66b831702de04ea66dc239047613e427884f709ca35e47558edd1a623e3477490431d8e123c173932b101a204441987c7069e0c7c725827525f200ac6e18053133e36724d0cddd19c2336c3d48d111a2a26841644d419d4e387c71149a1805e35e430e82390c1608ec8e785470a1626844a88ea6934300bc6a08ec70d6e26826a0c273005e08e411a823b202e14ac7c9887314062d9c35b87c900560a2c003805118b2063c6cc4d1599c21ea46ee8cdb1a2200bc30e8239046a182c11d84911a2a3b746a08e2904e6473c0158eaf0a8e144402890170a5636844398b67196e06447684d41a442473402c8ef30ab635ba68ac7a91bba336c6708d111a8237543d48ddd19c2336c6888d151af235042488239047609cc8e7802b00a2352475d8d951a8a477a6d8c6810e19351601788cd11a646a43e38007133e07f4a398d449a9312440178db1119a234c8d487c71a92405c003899f03fa51cc6e14db1a59624547744d159af24c0468a4d49847208ec13991cf005601446ce90171b29351611c823b1b62370c8e790171b793456017800725b2023c0fe805b28e634526a0c02f265648848e6881100b2016c3e3800703fa51cc6e68d158ab63532688cd791a6a438c6888d1b00664c04a3d808f03fa016c68a4d11a1c6124411c823b04e61a9c8e7802b1a5600b40288d111a8251ec4cf81fd1a2b51cc68a4d418f8a1f1c8d488d319024b2c98e8d451a821ad435c86e71a92347c39e9224a1c708e411d8d2d21c61adc02f91cf1a5600d44af50e39a3634b470fc05f262d378e047805f1bdd342630e86130abd336e6ee82390476336c6f18cd319e2473c6848ce49bc7378c69586dd005e234c3e3800704223a1a6f1cddd047208d411d91cf1bc6346c34a80330dba233446991c30f8e0a0ca3d838f03fa081c1068d151a22014c9394de39a1208ec11c91cf260200bc00382111c3d3426871932a99b7336c6ee4ce980be12fa66dcde30d2608e411a8ce90db621c446688d32352470c3e3947d19a6336c01d936d241633946848051036b0ebc0da4ce982e21ae435b8239047646a48e188690dba234c3e3947d19a633d46748cdb26da09d46728051092200aaa3ec035042251ee049800702a234c2a3cc6e7244951de1398275058151d624784910a1951ce11c82370b7207caa38c6930d2a39ac02a8e1aa8df1ad436d546789d23e4a911c05f1ff708440484efb8cf21c3275bceb705013b463e480068f531ea46ee4e7d829e14ac54347a98f5237fa4cfc05b03fe023248ec0b90282037a3d4c40d083e0c443d4899f19c224740248de90c161874024854d05d614bc73cc0a5150e053c6f9491d805a334c02480471a56247468d8d39010e20448e28a531a61267e4cf8d169c5f14bc278849c933f052c17580830e621ea4016840d083e0c4430e860b0a9639e473e852d133e3b847638055208609ac995880910221f1c2ad81691ad6016471790ee9cfb1874305854b02960bac041840d083e0c4473e4eb790221f1c0034e798c3a182c2a5814b05d6020c3d4840d083e0c4473c8e7d82de2a1a73cc05f029614b44cf8ee100aa4c5c8214e2f805a08d45438a59123614b44cf80cf00a61e9c0c38d9c8ed312743b4808e9063470c4184d7982a2052c6984d3d8416387a691c62d07f133b61908141069d268e27b8eaa9343017c4afc08f11f64c723d4c7a90e61253e2488568923b2474a378d3c923b0b9c1758e2e903f207c190831d1cb5207e30e86130c1618646ac831f1af11ea6206841f0622187430587a91cfa348c40f854b1c360bb44d0852d1ce5207e6918e7d081a107c188861d047208d4305823b04e6473c015854d1cd612442978699007639bc4d1895f01aa249440f8a03093a02cc4398ced0f923fea40fc4d71cf11ea6206841f0622187411c84150c1608ec48e894f0f520cec75b8273239e00ac2a684911da2347c6878d2b1a5a018c40f84d71a713b461758efb13193ade20a840d083e0c4448e87a90676253c30e82390c1608ec76882eb1d6e2634015848f0a9a3bee4d0852f1dcb390c18e8d629da3347c6878d1b063a0ba44c64eb7929e0bac206841f0622253c3d4891d0cee1874309860b0a9615844d08ee5133d1ea64a7840d083e0c4448e861d0c16152c2ad823904763adc17589a1133e14b424791cf1c963b1c01590430d8a01ac33b8281095e202426887a89d6f08e411d82371d6e346c17489a1133e123c01586890cee19fc34284af0e42519c059813a9d6f156c6968d31047208ec11b8273239e00ac695899f09a6280c390813b1caf02cc2854d27a446023a680c45108e5268611c823b1342268c015499f933e14b42948d2a933f34c42978eaa929f103420f8311123a08e411d8e57133e00ac13986771a4e3adc7728ed10d8a34f41398e2f05ce08d44a780390cee3bec4d084af01ae134448c92190166340277dc61d0c16152a772c61d0c163b942a584ae9dcb14041614d27881a107c18882731c5e34f4173861d0c16125c2a68d271341267e206841f062224744cf4d278a563b924cfcefb1cae1244768806b0d8a123c75b84d70d26267c43e84bc933f1b1446990fb1dc9247630e82390c1608ec13a802b091e12442a68d271a7a3adc768803b123a) (ReplayFast.packedGroup 6 0x47e47118e4304e622cc015807b0fa1355611c823b00ae017401582731c31342625e84911a0a020c13d82c290ef37fc11a823b027a05440808d45233a3522405c4bd092234141f480831bfe08d411d810906120b0a3dbc4bd0922020c0168d05058d12f61f48dff1a1212f43db802d006a00cc40585411bd1202e11a823b02120c2471186a509651ede6ff82350476202c43b8d55027a040c0808d1f05c20c2443987b72085355643b89511d8d347e2908d391a5921de405815110ee1f146f1487782a237fc30e82350c26182c30c823b2352470c43b8de923f2148408482e10612021c4a8933490ef37fc35285410965202e6ff800f009e013468f880b0a4203c443b91a91a723a9c6968e231a83054470f4d1f809a003c17080ef10ee470c0438dd490ef347c43b92d71bdd347e11d823700be017402c8e471ace0ce409d480b809a012c0278235020e04f46a0869312a23664712880b1d1512f66ff8235047639bc02f84bd1a3e023c3e287c72352470c4698d451a920424a3892649a9314842a08e7323f239aa6a2cdff05c20c240438e1a9a3f08d411d8d1e897b017c6ff8235047604f425e802d006a040c2a08e6a897b04f46ff8235047612f408181010a42150473982e1061239ac8fc8e1b10e61ede3db8086897b04f435b8235009a386c25e804f1cd651c435b90f6897b041c1708087240212f2698c1090612410a696c5411d551f4611a823b1ac61f446aa4d1f805a00d40198e6b1c361f462a0830902110fa61f4802f1a2d0fa63e8811b00ae347c1f480791a5a351469892ab1ca534b67668d2d1d8e00bc27b93269a8b1adc27287d1243134e6349849c87d3347c1f44d3189be3b82695ce531cb64b2c7214d1f8106046c04082c69a37468c3cb47b58f6a4b0a68ac1e1045134460ae81610235343e03783e89a0b08e411d8275010200aa67cc61d046a182c11d81070202013c2a24cf5840a024a678c05d011d339635f946699a708e411d8cd299b713dc35c92d292bf268c4af8eaa99af10ec3cb4b2da2aa11ca53ec4f70d2a4b52501c79d1c2920c69958831069d27ae47d85b48d7b137c35e499d8d22493a4a9d26b0339246e10385a326dd1f4608d8ddd1a2e05040a58d5100de33823d4c0410d42254c9b641bb88da27aa08dc7a91dc206ec08d8275133a1ea475586931a62187430585471bba107c11c840d04760ae418587d1208643c48e188cd123600ac2488ec7131b135c35b931c9237410c747840d046a106c02280a51b3a0ec473c8399165a035c53f47a98c3a182c0dd811b04ea26742a38ddd083e08e42068235083608ec68b814f05720c2c48d84910056011405280ad01520ec4676898d09d21ea46ca8a591486063c53f498d9d6638b41738e7c9237246c7598e2d1d9a14ac01d82e70d4247f42698953a33a127248dc61d0c26182c30c891b12a6405c7c988730d6e1edc995933492a73a9c71186b7124b4044995491b89ba13a475348eb8922157a3e8cd3105ce410a3d4ccdb1a551b160f0891a882b0654a19411b8376377420f840d082a08ec11b89250616046c3e886c5067a04ec09e87a919ca345a3d4ca0313191b1608d86c50f511f4608d86c51bba1ea46ec831f1c051ea62ad8dee8237103420f8925061637cc0dd8ddd0f52046c3e882e711d64cac40891c512a6405c772495393562672475cd73063a394a3e8ce19063a355208dcdf31bba1ea40a78415083e0cec2068925061608d4475898b12a60b9c0668e191aaa018c08d87d1103a38649668e2c91d737cc6ee87a9029e105420f833b0d8a1034492830b037608e411d899d11d6335c0158a0305ce388c2748e2c9407029453e499d847208ec2478049005523ae6f98ddd0f52053c20f86c5081a249418581bb0c3a08e411a860b0476151c66b8cf100551ea63628df30376377411c823b1a5a347c687849111d600ac0248d2b0f520c1469c48eb9be6105420f833b1bba347c6878149063a05ac48f47a99a5613a469c46c58c3a184c25a85610d8a12d4206841f124a0c2c6f981bb1bba1ea430e860b11d634245018547133a13742698eb2933b053c11a899d19e302b40528ced9562297c06e8a84933b08e411d899d0055280e11c823b009200ac501899d933a08ec11b80b30e4204ea4cec99d19cb0b9c6ea4a0389a24eea475cd1f1a3634e426e871326c51ece342870c8d8b37cc24788eb1a56347c26986c50f6634e2475c8eb083e1874305848f0a8e37cc0dd84152762280a66dc2e71c45280e247823b046e04ec6f4852b09a6280a475c61d096a23aa492cdf3047608e48e7861d0c16151c13981bb008e00ac66b8ddd1a2e08ec11c8273008e00ac8e78de9029e14ac2698925140702cc5014cd7892237ba669c273008e00aa4d0c41f082a08ec11b813b0ab60cf248ec12b02d1246e3b983e48f9736841088d90837706ec6fd40dfa3ee037a135c05128b106ee3d48cdb0dce26846ee841f0472103411d89a30d4a473c18581bb19a6339467c82e700724cac26e880d19ea1f2c2ad8cd7123a148438641bb881a107c11d82391342268c8e7830b19b613446ee823709f213dc2728d791dba34c47c690431d8e09ac173932b0ab64c6c404881102d235ac2dc87c7123629ac05c80591b8606ec8774cdb934208e411d8cdb239e268e67684f1134533b667c84e919e1)))) (q (q (ReplayFast.packedGroup 6 0x11141274edd947228f438d8ed186ae1cd2766c345069a3064763c0b51d870a141644eab8b9e3aac3c44ebf8c6e159275dc44306ae0a4c169830c9d572c6c2e78cb5085e28f451c874b0eb61d6466785d519a23aac42f89050f321bc43c3876f1d6f1a2c759c7190e593abe26185c88e371c6c38f868a9d5728f451c87870ede1dcc3458c9707de11bc6c183450696306462487010e361cba753c4571e3d3a3e27b92d49d171aa49a74e8780aa4b121ebc4d707ad22ce26e88b29d031ae42da4e7d885e518a73cc05d1ff539ce27192229cdf00e475b4e6b89ba4932350c6a121a9398e35b90fa860b13a41824e5f89ae4ba272dc01124d9240602989009af3145c6bc436b88ba0daa6a6c62b1a99394e348946e882b10d420a4e4f8b06508a725c62f28d9267e018899e9c8f11149d44e4388664e3a003c02f000d38ee1b793969c6f110c9d3454f89f2153a719c05d259d38b601f90409c53018c95247bf84e21efa3d8c2710f610dfe138837e85a309bc1684515891614523f1c2010fc5389621b946a9c4718cc9564e1b80824a2270cc06b26c9385603f94729bdf13bc9544c81807e32026f4c43927cd378e22393729bbb014c9974dcd80fe4be2458c04b116122ae11a88aa9aff18ec6bf449f8d4e127a4afc6a912bd34162488d049b8702048c34dbd80aa49826dac45d28953686239917f28d536768e4922f0615366621d87f3120a45b49d193149b2b06446c8c43b22d9362e15392589b0f1db43b894649b0710ac1a6846e9aff118c09c82669af34ce42a34d6f9ade1a2c3c5838522dd34b61c18d2c9ae703cc9fc4d6f85561c7c8c74a5b86de296a6b5c1bd228134de31586489a6b34dc69a861e9acf07b49a146538c42194a242c48504b5254e05c803712a5358e31781bf04b512062ec864c86d70dac2404d5d821a09726acc63b1aab04a48ac4d4d8ba245d26a4c45f23d535160ec846107c134f620c84091a630a141864d2d867a0d0405e939e9a4f110c6934d2b88860a14693d38d274d334e66985649a3f014c9dd4d118c4a0942687c43b0489342621d8cdb81ae0912669d24500f6157a52dc0f3088e0a148bd82c90832026405283b1034648c2483c44d068e0b342378405077e0ca224fc04d06120a621ebc0350d26241c35b869324ca00d446688cb235247fc24f85d519d10f561eb83fb07a9291e15a8812947f00cc34a89069347017499049a1a38621d24afc053096512f60388179043a07da11dc239047612f2471c5e90f0d22ce035924c90ef1a5493242a3a5da0a8a40fc3c505491f7e03b81fa8f6f1a843db420d8fbe083403a8491103e341466982c08c270134164420d841a338468788770c3a184c390855e90ef08dc30e861304761584688813a903f003c021811a8f6f01043db480b80d6238a3efc20d19c11f4602086a123f90ce611d8237067201e409d47cb803e48aa3dbc49d233a47f239ec73d148e064452d473d8336065451f43e990121f7c0e6420d810637fc1f4820d09a248bc4d1820d07d237fc268922f1d6613ac77044bd84e60134015420d9bf60fa46ff82350476083425e802d006a00cc6968d30897b083425e83e90e7a1edc45984910f951ede1f484bd041a1cf424887b70f9734140278eaa8f6f12f4106873d0fa208e411d87b7239e410c7748e731c961a543e547b79c861edc02e8e6b1ac605140478e6b103e202a3e8c057010221da39ec20d097a1cf43e8805710ef01ec73988771c951f4639e820d097a1f44459ce4b00ba39cc2ad88779ad6051469388b28fa31cf43498497041a12f473987b7103e1f4402c880b10e70514047480b8f861f1c8ae88d3264234aa3e8cd591dd21f2e02e88f68f6f020c4d08ee9027a1acc725805d12bd1cf610684bd07d21cf43e5813d092234140268dff046a1edc46691a92386347c08382e1010e410a3e5c55b1ce605146b5473d897a124468283e90096013434987cb041a020c6ff82350e7a1f148d491c31a3e1edc2ad9043010e0b849a8473d89223414025804d0d261f2c047873d0ab61ede9658ee88e7b01646b5420d897a0fa43db87d1009e012c026820d10161cf42ad88730d261b743e5c00f119a234c8d491c30f8e127c047809300b607f443b8d8328e61f2a43bccdb1a7921ce7118d950d2a3aec35986d9119a470c8f98e868e7b013c405804d009612446ff88731c4636546b1869500b2023c3e287c72386234c14186d9073e1ad43598ebf1d861cf475d4873809e202c026804b0922020c6ff823510e647e4290816d020e0b8468487c50f8e470c469808725964c746c386b5190221da684c08f00b23542439c23710e646a43e488cd011e024c98e805900b607f435a8d4d1afe0f7c93d4cdb832a0a0a43bce331c7638dc39ec6e70e7a1a8c912480b9bfe08d409e8151028e39ac6ae855b1d021acc98e88cd2352470c6a48d45020d08363e8800f097a083409e8151028e26846ae420d87d21f44025800f0f6e12f4405808f0126017402d81fd1b1636d4a39820d1c9d202e1f487d1009a012c02780150f6e12f43e388d3101621dc02e8cda90ef1f1c46987c5235212446ff8e431a56362c37386c919024c7472f86b50d46398c39e868a9017388c7e08e188fa31edc25e849107d237fc11c823b1a0a202c290854110ee34246aa808f0f8a1f0c8d4915d1a92) (q (ReplayFast.packedGroup 6 0x3b349ec890f10ce0f5423791171d8e2c6a88bc3ef192e0da414282af05810f561a2834b18920a141ea50fb904e509a755c369050a34f41d84e9d837208a274ac44f089a31248b88c969ccf071c37ac62f04b50c1e30a8544815b32d42178307015a1bc433787971216243c413886708d6475c23a8c4907fa11341ae8c9707020a9c71b82c128223062235c6f1147a28e41a2834b069a08346248c190e021c1c235466f947a28e43ac90fb068a0d2c1a68c4918320a149ec83d585560b02056ccb5085e28f451c919d1dba34ac60c80ad0be23aac05a8c97089a11d442f87f3120a50ec8f38b7f1992111472381a728ba0e0c129822b0a1e03a403f802a815b32d476e8d2b18320f548ce842f147628dc2688b1b015a325c226913d07de217442f886310c21fcc41289050fae0cbca1d8b7f088a333c3cb87950dea1be43a6866f1cce0ecc13d911b06ba41a2733c8451a5630641bc911710a20b34624466f9cce3a5439486dd1d3a2334359866ea22f0e1451e8a3906ba445c39880830e3647ae14682c8815b32d476e8d2b183246748f58b7f01aa4524624835d054e0b1c7b780ad0202497c16c8d48a3d70e0465a8edd1a56467451e8a39088a0ecc13d828d23d6217c8eb9119189147ae60c8cb5085e28f451c88252232446e62482cd05de0324128511986ba117c153873107c61db438d4d2b86d234aa88bc3792232086488b83d2a2330e0c2088445147a28e40dc81bd03822f44668863904ce0434096813302a600ac06481ab04a5445e2e7875f0f093ace0dc829b256e3342755cedd0be21e148ce842f147a28e41c0876d1c8e2dfc7558c1901aa50ec8a487f70fe61fec624882710be243c23a91e707fa3324177827b0766461c2058f930e364752755c3811c8e2dfc21784431b320ecc42f829308ea3aac228823717a10f5665a8edd233a28ec51b84d10f061e243af85f10bd2333c58d8cd11dca30648f58eb3192e44f41f781c110ba445c88d9119108a1a3c36e874d0dea0f5446686b90cdd47ae65a8b7f229241f48e2c35d18913ace76e8783070228f451c844507660a347598f929dbb4674217875b0eb211a4487886723ae11d4624844b089a3b7464b877907020a9c1f1519d868a0d2c1a68c4918320a14169914ca30f128c3574eab888628f451c83811f263aac3c6885f22e2475c62450fb885e28f451c875b0eb211a4486890f228e219c8eb84751892112c228844d17a2325c11b838121e21e343759171084a306422290f7a8762dfa878c68b1f260acc1f150ef851a1a2a871c41906253fee2f887889d57391c6cc8b7e88d31d2c3ca4307996a28f451c879b1d561f042348307089e11346248c971ff61e0c86ac76d20213fee51e8a390eb24042183cccf0bd233442bd85f116361bc451e8a39060e30641a68ffb0f060bcc1f78c9707021db46c38cc901b240446249427104620a48a991471ac636545e88b7f046e118422283b30d4e3e4c3c686eb084940461ae82a705821a9c38d873485e71d7c1a6842f08de217442f8861108a1fcc412832f1b2a2dfc22282f3192e070410b901107a50bce3788a3d14720e046c383b3199209ec06c82f29ff710bc3a58ecd1212242c486890f113a209c8a388670b2e3654237818516fe0fbc2228c9704a60e0406483b104f60bca183c6f1085e28f451c87010e0e0c1c3c1875f1d3231241a58f93192e0fbc7c6c46f10ba21147c64f938eda1dc43454f8d83820f4c1bc8e369d3328f451c8357041a11ae1ab8e37082235ba183c4430af61bc4217874b1d9a240c484890d108a22748a385971b2a06145bf825306120c1c1d883790702325c1f781c127de0f3a234c6f10f3610bc51e8a390f121e1c766890b104e3a641fe844f08d611a42268c49220a325c1ab8d871832332475bc0d905e93a6621786f10f123b344878867121a451c48588271212227466787590eb61d2c3c38a3d14723a6460c8d8328762dfc2228eb71892509c06480d904a633240d38d8716360fbc64b4eb7947a28e438d835d0e693a6651e8a390e021a2c366876f19a215ec2c984970a0d1f063cd8cb50f82113c7fd8c488f831e6c7c687890bd233442f88b1b199e32d47c9875f085e3b9460c834d1d6e1db464b81c107de11bc74c885d08021f0275bccb50f363e343c485e91dca30647c98eb70ce21ddc1c0828d07661abc22284a316fe041c66480d70df63df27fdc7210e593ade3cd87890be22c6c2f48cd11dca30641a68ccf1f2628f451c8ffb18920b3474c83ef192e1dc475b4ea190b620a274cc42f08de217c3f988251b2a2dfc2228ea10f1e3a64178882104f641061bc83b29d43226c750942f104240460c2837907693fee3cd8edc9f271e0c7c6c75b0eb228f451c8f1f8e5a3bce38c871d0d153ba61c08f909dcb0da439b4edd947a28e438d872c9d9b1d2c3cc4eab8f3632d42178a3d1472173c75583fd089e11ac2268c49192e1e243c3874b0eb61d643b8871b0d161cb438086ff0de23064664879901b249a2755c5cf196a10bc75587890e963b3476e8c491dca1bc43cc890b121a209c8a38ec718320b3417a943b01922dfc0d3844504a53b962e787890eb21d6c3c3872d147a28e436387190d153b1e1b48ec69dbb173c3c487590eb61d2c2178a3d14721c6c39686f10f3224348a38edd183250ec8b48b7e9dc3) (ReplayFast.packedGroup 6 0x10bc64b85a718321134a51c7f3069a527aa50c27b076d527e42f8474a91f04e49564d9d84f24d9205dc18b06ae04f41c780bb015a0b4c221949f08da0a1418687091b3a330c664948f20fd527e0c58357027a0e3c05682d308860a1418687091b3a41ac6618cc9291f126466753fb8566463a9a8c1db1afd436e8c68d0e85a324143f98d0f0f2e032437890da8177062c2218357017608d40d38a39147a0b448ce87010e0e0a146b78e9588220ec2168c1a7046a10bc16884751bbe3a5205dc18b085e2dfc05d919d0de21c243cb8cc91a7b24348a38cda81770c5c05d8451089a2f449d88c96817710bc05d8474831710bc0c583811a7a2f5c9a8879b1892306422782cd291e1fc441185a71d6e11140d393fb1991523e62491531056523c5e884611a8a076414d8329021a097a9a8c38126a152662348e46a6a32f5c2178c491832475c37582cd10be33243f988250b4e11140d393fa9a7b062c1c084431a7a3ff60d393ca9a7b3124221818b070210bc7fe879b147228f45bf932126a22f44a4787ff0fe624148b681851a79523e3e08cd1291b1dcc2f58786a6a308dc23081d907ca3e4c9a7c78d05ae1092990c44305261d6c1d94ffd889e0d2c217847510be24141c094930f29062e217838f027a4aa40c58bd7015a312464b8cc318320b347fe8906a1ef08cc8a9882b269e21427fecfed19921bec06c8eb70ada333c414849910b614e2483cc19059a10bc2d38b7f0fe21fcc8a3823128f620ac42f8405120e1bec237810d022633241df8bd10a2e0cac31d870f0ac91e4e92e92ac8b4f43dc60c418b871e04f42218793015a31241a5818b16fe069c99c94950b4d3f6699081588b4f33246618ccf095612641b4906a831731241a5879b03fa0da414288dd291e0b248d7878726a2088c9068221199e41ac8348fd920f641cc8368ffd0316169a69ec44306d20a141db83b11d9a1bc469e4793989210bc1a591d710be2414a4681a70f2552361a591d710be1fcc217948d29315276130930d83ae4c32a46c18522da2dfa168c85f120a1e4a05dc44305c2217ca4687f3120a343c66d93150f2e02ec34b82d0a9371bc469554998696475c42f8905085e1e4e2218369050a1e4a483c42f0fe21fcc8a3882b10be241a99cc0ff2671525e9f3916ca92b0a4c3ad83b6a9271d2c71b53fb8762189413d93fb04a51eee0ab87bb1051497609a925ca9230a14378874b1a4d1e4e1d883b71a7a1d2c3788792a91f0da414288dd273a48fa46ec3690dcb0a1416042d18dca0b4446e86fca91b217c42e82311b32522e1bc8850a913115c12e54878eb61a2aa42cfed194d4b4609b92d0a2df08e41c1916ea90710eca3e916ca72f04cc9cb5481852206a41db543f835650faa3fc79b23cd1f0608984570f8151f68c69314a8f70354a1d9473a84e51c641387f6a8db2d5c66d8c88a8d749140079240a8c7486c3e7545989461522a19c3130e560c2aa11c4430e0e0a4c1895413889e475c166941310b950460d181ab00554f9e8bf8474a76307646bf53a9a2aa11d2808c35d20214e9e8aa825ca64b16449924b97889e11445cb53a3a8b6204a757c5e91d5d3d9e14283b6962f1064205841f1ecd2b5e58b81c715ad4e7e20c840b07654e5e096802aa71f0684015538d851a1aba4a7c493129d324e409917903ed2ea657c8c93037e2ea29b9c1c11ffd4dbe1c287488f6b1ed464047ed8fda21929b6c51d0ddd34c62218d30a6cb0e0c01553518eb61e0a9a7c3290796095a9a1c6b328cd4ce63128252a64f068c01553218f76219298bc6150abd146628c851b05bd33e6305861d19f2152a97cc04f0a214b4e12792d304a13d9e8c28f6708494ba6228844d17512f5e1a5834d17ad4b56026925ea553113c95452d380960412967c44504a2093c0259240a58b45fc23b52c3869a1baa955d1ef248a45ea954c44d18494a960a68f6ea51302f48bd526d870a1092935c48f0922141a934d0e30771498646c880ca49f10948c282d70d1523ae24988eaa49b0a4c187522b965a47a2911c6e11196237c3885201a2aa11ba8fbc04f0965471601081f68e871d0c3455187821a06e412f511b81860b7a88cc291061d445e1a591d6a0230a9c05a82c69f1b3b343c14eb78df63ada76ec2d723a93a6622691808f8318bc12e466f88a20972235c7f319b50f5622380ff06210bce08981bd04ad02b663880ad05e6182c3048cb5085e0f5437887971216243c41388670cde11ac8eb847518920ff42268e9506ba325c60c82a705e209ec16043d5815a0bcc65a842f147a28e48ce8edd07aa30643758cc90c4a2dfca1d80d522921fdc3f98c49104e217c23a83fd05de09ec2269187192e0e0488c46eb885e479c45b890f07fa219c23a43d5996a3b7469542f3815a182c3048cb5085e28f451c879b0f821bc41ea8c19069a3a643c487830b9e17c42f48ccf163633447c682f307de325c1c08d870eda404466486271892036422282cd05ea0ecc41186a722a63e4c6b186eb17a2435623084249f1b1e0c51e8a39089e113462490d5192d3a66304860b07aa3064378842f0eb63b34485890d104e451ca1d8b7f0c4a332438680d90dce509c8e2873487ab1bc42178a3d14721c043838e9507aa1e243c185f10bd21d7c7c98b1b19a2325c74c83ef18920d2c7c643d58de210bc51e8a390eb2))) (q (ReplayFast.packedGroup 6 0x4d6616082c900e646ea28cc5190849216e1798c9690530b34a9545ff85ea4d6441485ff10b614d2a38c34b06922fea8b3d47105e9208e4118b7e920f06a4a544823aa6a312422786e517ae10b4118890729420354166943b28f6452441188510fee1e3c1bc882720f23dfca9182ef080e09ec1db88b11f72044c8b38bd0a9431b9460c41f180ee07c2411c4370fe2208c11fc23f29420bbaa91c43707660ed413d81852a45529ea5382eea9170ecc229948aaa47548c11f54a1830a5282a9ad4051969241e4838b7ea9e745ac23a4907a80a54d43728c191892241c1a480d5071e5304a794907a80a1b9460c8c4902262f4408683490c7645642258461196a241c64b55358e961b9405d8c2d17f610e4a3e943b06920b3406a87f7104e0bd4378879b13ee27ec78fc75b0eb23c7aa97d25d2a5d54ce22e9158aa631fd41978214aa5f18ec956952d8eb61d64779552b887237a49338eb6aa5318ec9565527a8ca132c2af55258c76458287bd0f7192d51f6a3e943aaa4751c4177527d8ff649f2a90c45717a1547e1e08850aa3b08bc11285eb03f5546e0dc8216aa330fbc8345517a2fe11caa8ac57b090b18bc2425371a6e2086aa89d245001e48caa88c1d72665543e2c185ccaa1b10b4a85c19122d954263e591baaa0f0644a1754d188860a44a6854e588860a44a725505802e00a40d74d3d88ba11fa524c0d704811b963728d3d08b6292465a55018c1e538e07380c69a7b0da4a7184430dca104414283b1082645ec025830d1c6e1d2c46e8a49274227dc4fd8d3d16c6068c073802b00f25402a71c4430dca104414283b1082645ec025830d1c6e1d2c46e8a49274227dc4fd8465055a34f45b181a329c5540e0df8f18aa0301f499954ffa4ba4ccaa7ec74b076553ee2628562a9cf16043b594c58eb24dba6b7d3d926da1a2a372c6e529ce2924a6289f713f635baa7bc57b0909539e1a886e49adf0b4c2218285061a1bc41068d6ea9bb17ac2e454d984560ebc3c242d188760b42a62c7eb0dc94aae1c083e0a51318141295053902601dc8ac4ff1888606ac07c824a9f93414c7d3832720ed3d7e92e825e9e273c4c7af814d1f913cf630186070ad13c3e7898f0f02863cf27d0c4c31aa318dc2af46e594920da42218fa10dca0ab423d8c2d13ee27ec09e8ff1176a4aac0898d5129b13fc62218a4908f627dc4fd823729b13e8614282c9088611ec63c82850dca30b44fb89fb027a01cca6e8b031fe22ed49558113037a3e84a6281f09fe33fc4a7b828508865314a73863925124562a7bc2852997110c022804329954a26a2d923125115376372807329ba46bc221847b18f230b409e80a9016a327ca7b8bb52556044c7d68fbb1f663ea41e484e11f4208847d854f9808602daa7bc9f713f652ca98bc637262d53d6008813a8b0f161c30f54f39a1e11e40a942138876084c8b654f1874a1092a77c185045553b631d925d04ce15940eb92bc9a7b10ec37887090f3234f465354b38c76204ca599158a9d7110c14881ab076153a62f5822ca9cf01c40fb54e580860c2a3f4c89b0fd1538e073802aa9c311748a754d9870238dc22193210eb253626b7cebb0e0235baa6fc2c905825376039923e9f2f01cc7cb54db830a0ee2a6cd34f0d163e4c15783e2a77307a49dc4a4988ce2922a6bc58f0f29535624b8594a9a7178410d51b786ae0b4c8db4ebb8e0e3aea8dbc463236d534607c830aa2eb17548ba54cd8ee607b41f24a4986d20a14524844301760e3c09e80ad11ba0b2403980b701f20114a65d17b08320ec2a5dc52d0f2d51b631292f29a634b042e24a49a9960d14524919d1a6145c61c0932122e21e2ca5d519d850a0a9c1604d3187020d2c2218b47050a10bc1d983b10e9606148b687fb121e1e64378919c949302eca658345299a2c6c169813d071e02b4698946d08da5304142917b1e52010c5244d3185a60d14698546d885e1bc43848797121a243c8a3886728da533e22683ef08e55336a65834b1891532e22180bb071e04f458d80ad29820a141b490691e4e23741f78073192e02dc1c094c9808a0ec2a63c80f0ead53161c181790761530e20c83b8a98304f458d80ad0116330aa5fc42f0f2946de39091b6a97b10441c1925d22b152ee1c0917108be1e3487854b98bd6076c11454b78c6e370a871c44321c60ec2a5ac28506d20c3aa59c1d124b952c63ad828d076d52be384830ea95b1d643c242db85b64db298bd3170b894f9e9f38cdaa9570a2c1d854a985160edaa53c27b076543de08990f6a94b1c241865499885a336aa47c06f00ee089a696c4c30ac52e3605485a785160b220c5c7591c8d02ee2d381a7088a02ec0c5838f027a02b45c683811c8e0ec43a582730e4228f46618c191a5a094c0268d8b286e074c9684d2d8c4a34b4664888b121637a25c6c18b171a2cee3cd8b3a9a5b18946648ccf0df603642b684990a712e360c580bb0b4e099497481a7088a10bc51c8a3d18320d3437584751992217c312890504a603ec390835d2932104420c8d2c8b4f169c3cd818b16770d7497e48e58c761c84a4745a78176062c1c7813d015a169c1c0845f054e362c6a281dd03c24ffc39083811b1606e4153845f077a0d7418b9437067a043420588e5069a2cec5c68d9908a21ffc12b48e5a0da41dc829806b0e2a239414f45a78176) (q (ReplayFast.packedGroup 6 0xcfa9c0c433270156b63029278ab571a8c3ae559f8c4a0694acf55a983a6148aad3c42f07d64f3cad2d16b08e1568e0ef806f04594e8e31c93a2a673111c99c4b79831e2de2ad0c4290741567e07d824cab3b10a42158be283db07b46bf559b885e1e5aac9c76b2b2556662c0861eab2f1dac2c085c2ab2b1dac3b793d8ab271dbca32431986320f3aa88d25d2a2200aaac8c5830306107430f52098d9a4822ac7c56d02b556360ca942eab17115464b5589859a10c44104f6388823d8a1eac70907a9561e21a8798ab0b004401081b285e32094410839505e1517e1bd85fea58b0fc49628e4287a30dec226955128be0f42ac1c3eb24015606144830e90f70fac43d557f85120b02aa7c4332a9e554aabec023003a04eaabdc6f1061d55e62299384a81b1c84abb519b8866554c8cd940c8e8f1d1c2c1838ca60f180c983557786a20a9c22f918eaaeb16143a455738efa1dfc3a455718f160e2c21251918eaa06548c853e78de23b320e7c43f06ca4f420e5c42d27cd00160e7800503952de60ca8b78aadf554c8c693ceaadb0da4ab5c7090e6d55a61f895171c850a1e14380a90591559e144875caacb17c46e1554f8336553aab1c28701fa0c3a081c043020546261b2845d231138662448e18aac3113464b47d98fb211daaafc023002a0402200c2c108020b1a998c62f19a1386603593311c3155761b9879b0905556e6a484191b15556639094369047208c3fa555587d6325a376c43b2aa9148e1c38d8a866b0cd43764401808e148a1c8c40107220bba9f7c27b27dd555e3a587828427063c10955558fe624148b6839d262921eeaaa887aa81b066ca0647338e421ccaaaad45f08dd554e219819b22d955462268472a31710ec3f989052315399e22a8e66a317343c8c58796a7671fcc8b643d3838e18bc1e993b304b5553e8cd83a0a4fb10ec93e8d0eaa9b013402583b0aa9742ac79881471f6155260a38f26aa8f064478b51fb88560bc28a7c3b500a20eca789c019001e0412372c5f10a2102b6920822f0efe3c4a042d14f2a8e1b9404282a706ba0e046c5838f027a0b0416380ad051647eaa8cd27b23f51b96372914f2a8e02141ae8c9718322c6c65a834d2a31551e0429471887a464a8a7d4712a8e02141ac914eaa8f021422d9470aa8b1c8495655438c72130c09c9004aa830b640749336aa5f11342375527820a094aa66c4c31a6318dc69854ab8d461c325e6c1c1037a2f32a53c1e927b50a5e0d58297076d528616c93fca87f09dc13a833ca1ef4b4487b5267a4ce0bdaa09c2ab067d4ee62f8850ea74b0e043ad875921e121b63c6886ca64f3c4c92f526d83d2078c01550f7867e515c158802a9f371e2c9364f13809601341db4f0f8c0e147c96946ed81861bb2759cf0f1e2604fc0a38f9a97af1894222943e978b160c30f4a19888a06aca5549fb885611d24fbc80110470cbc10b4793888a08d43128fed1156396c9938ee08dd709cc13c83b288d31d2c0c2942e817715942b1851d2749021662486eb010a1e6c411838f027a52841a482cd087222dcaa08cb5147228f40568cc90176475c312885f120a11a431d879313f627dc770881320a6068c0fb49fb99862c6c66885db08c2325c2f983ef210927de23083810f36111431d881320a645640f1812f13ee54841d989fb04e6189492e94550e4a23aa50ac461299927ee50a8a19005527de3a593b9088a329c4fd89f7115654ba5cbc0b705891e4ea7386390a2e1e4c39295268f2718e4312844525e603ec074945b0f26068c92e82608dd702143cd88230dca55045eb9543172e306487b8c49059a0e04215847510be2414412885d22a61bac5e281130f82504c7598256978b11145e286250f2a09443a580c9294d43de5cb842b08ea217462482cd21ee2f42aa1ccb52a831e84042553f8e52334aa9ec3b10d560ed2a60c74b0f11410623083e2810b1b949f68bd7104611141c7813d1892021465a8c19015a10bc05d844f059a5304a9e846f20d23784794885d057a4104428553d96360fbc64b87830f121dcc2f954bd8c7652f2a90c44503560edc026824a8f2718ec1db83b529620a2c1c283831de61e4aa42c07f03ed0ca69fe802a810b312404286e527da2f5c41184450e9630641668a39147a0ca431288ab049e068ca9753bd885e4ee69de91d6a1ab11849dc485b87024352042cbd10dca4fb462495211046306404294711636044c222885b290a032406c82510c4a332242dc7c110b63344a9dc7730f0552161668bd70ffe200c412882d065a1c3c39686f108720bd2a38c0bb19693c7e3a5875f0f052f5e5eb9471185902165e886e527da1d2c4119485189251c4a908c19059a044c58d808510b6200c416832d0e1e3c7c372874b189251c460c82cd088a0944064872d0de2548a042c6e527da1d2ca42882318922c6ca388c19059a021478fc625065354ac6644085877a548437293ed28e2208c3a58445027a093c128818504d6032478f81131f523ecc7d18695010a200c44f825d04ae333c2fa82090b2d02163eb882d02a60ca4042808b05493c7e222825128d6491400f801d00ee01e478f8d8707cd521641186e5017630b45fd9471059a54aca425539a2a6392aa7bc62f0baa53daa9bc68f116554d672384112801548e21c82f5104e242c3cc54a98bc212642c985fb0a61) (ReplayFast.packedGroup 6 0xfbc5d548b18516014c1db46ef87020ecc15b83e700ee3e522bccb651952035c55743dda0da0d743958373068a1e6c25a84910aa6156403d84c509860f742e785f109fe1df43bf8579235e455c1628273051a22c492f85490c7a22c4313925f021a54e4670962d116e2e4c92e95750d161e343778413192522de21788b7030a0ed4203840f192658245e188bb0fe658ea458d629018604bc9b684652bc115e63bf877d0b9e0d143cd83811f2a09d415b939f07660edc357936d080e109c22288b1030a1a2c1f285492ae606e42bc88b728a2192445c88bb114a1fcc2d5916d16c122de52483fd089e2f6454b88b71879292623a91e110be18ac3f98cc7157e29245be4f9587c60f9c23091d287bb130c262807b0ab2124428883dd2c5608b40d48f95235e07ec162812f04e64c327cac22d22c23e54abe8333247a4db43c28759290d0f7603d85590aa612441a2879b07ba46bc8ab82c504e60a3499491af00f61244b2187850e961e4c92f92ab2c822c02b21ccf9235e12443bb86812412189429f92ab160210bcb1ecb012c5e58f4226847510be1fcca56943b22da2b840c88c12a95b2dec2ef8ace87bb0e047ca8275056e0f743c287590eb61a2c377840b0186104c19983b107ca014c93643dd87021de491e83dd07660edc409844500a656c40d74f95a2ae0b14139828d1f2a4db43458f9329593e5620980c31f292c065808aff0bb232aa580c5df0ba22c02b20d641089a53cab20d3bd184d58f663d8aa517e6309c8a48b58ac6f46bc1625621820e3de2836c10d0f361cc43d082bf058e0b24b10850b0a1e123c99485cf0be217a43be877f0a2e15042af92a50c1a18ec836936f28ca0abc15595392c6d5886164828d05160b1c03c82bf0f421cc4378820d021a1e6c24885530ab21314261963d0b9e17c43bf962124be4a94b18963f8ab2124403c813924ba291c0f191aeac43173c0869629017a04bc0988e5b20da2b8cb10563d8922144429e93290dfe519490494acac772e3ca1d8b28ac732a3454b8347155d58de5c08a72ac6b10bc8f0526980aa49a25e1c6490c9a18b4315856f178558ce22b8c26abc35784345563194f6574c557562f957e176452a55f9888a06ac027824aa54b57e4952562d870658b26d8c6731b6158b620e83850b0d58ae2f8822eac5311146ce83b5076609cca0856278c4a1512a9cc62d1a46192422a88b9192a54e457d562586ea05b2b11c42f1a0154de91e85c2a5bf09cc96f5089a10e42248459055210654dc8405077ac4629aa15fc273057d41b67b7907709fe41b2b11ca571c4a29da58ec0d7163958865c08b92ac3f0d1c5485343820e41cc7b7906f1e4e13dc0a68cec923f041c8388f3121563de485c95f909ee33b248cd343123e0d1c48c5343869a0d2c4c55077a0e63dbc8379077268641aaaa6d54d02112b8e3168d232ba6115c3248c2b15c64366a9c88b881e303c401547b38cee1eca77dc38321b10be63388efa84b318b417c8258ac3b55240a281491e5d41b683790771e4e1af483640118022003c09d4a938ad615c45495619ac322a9cb0dc56f193158668b294f2a49f110c9274be79136164a0fdc22f045a06840fd4b5397ce38945a95617816605b29c7c04b271d0afe13a82beac2b04240b751278fe63892747c5111c074ca41644dfba24e44bc2728f509bb340f4176908899c337fc7018df31bf637646708e8f1a2d4abe957855eac2742e435b90a2ac231a9425551f78d4a47dab07c14502823c32b06cfa92106050c7b8560b885e582693a8a6d14ee295c5359603889e571209fd6032c0e3ddc09f8f2eac0f050c0a38f0cac0b1ff412d56039f5e3d740a68f10abdf3ec482e80632bdd55267d3954920dd580631682f904b557fe06c80d5164557f6033881eabf706a40d0925ca4d3110c027805324d14aae7bc90b9215642f482e90bb1e623a3e347805d1d1d3e5613982b71f2a4aaa549caa9277a2a4aaf6cb812bd957e6afc8f7702963cbaafcc14f02a23c32952d06f254a3c9a5b3cb6722922ffaafbc5072beb1a9438655f395260d1c54355f1869230aaaf7d0ab212e417484290b9218213a448855df888a08d49b2d18526ca10925c9cb852bbe2e4a830c321063a4182af6cb8517260d2453955eb885e11caaf4c74b29e710bca7994be9a2303d468855e7920a479a5c0d5e717020d2c53555e7868e0d3453655e58c5a1144af1c64b0ffa0972af0c445046a1a0488d8f9aabbf29cca078baeabbb115c69155dba81e2e12618c5710ade30c2aecc56f1949575e079816eabab18140c155d38c5a11441fc55d18c2a15a2ae7c8a10c99573631591e09567177c55955cb868e441227dc5e3011615c427d4fd99fb211da2d4c62b0b51471600c91c4ab9302bcadb55c782525132adec457046656f2ae2ce2522fe27eaa18c0af2861570e2308d58ab8311445e855bf88ae358aabdc43b0fe624146878797019255ea6aac63b08ba3552aded153108a214412b8323079d56ee1bd9588ab73077415883e6ab6f0abc1634ba98aaa1cfc3e54ad795ae2ea23e5d57d0f961a2aa7ac06f29ea02da5e6c6a705311f7ead887de83e356c40f84ad7979a2b5aadac0f92b670694125487b889a21eaad8c021003604ea3a1d1770e86187a3e5c7cb004a04ea3a2c55b0a0d0e363a2838c87a711541e955af826e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4e14986ae929f1a2c16b8d6e923f19c42674917922e0b1a15fc63b015a0afc3928565255a147448f80ad057e253c392863b0aca147495685630e1a1d6c353878514ca4afc12f494f8e4a18ec2b2851d255a57d4288891f8efe1c343538ba8857f18ec056863d057e1ca495685650c2a43bc549877d0efe4dbc132863b0aca147c2b1894f123e4b7c1629157051a02eca4e85f2952702b431d82bf0e524ab48778b932a661e6c96782650e9618ec2b2851f0a3a186c3038563068a247c16f8cf9058a041c1d5885b15262a1a967c63b0ac61e1495f8260916358bc45888ff1982177466650ef8c76159428e8615129e53eca9385110efa1dfc9b792cf04e643baa93d329259e1d643ad868b002a12ca967c63b175133e6222891f058a455c1d79526857f18ec05682c9051633e415f877f22b24ccc2088407076a087c8f642bf857e0b1c8f589170c7602b43989303123e1584249952d2bc21e127cfc6fb1f3d245e28794750e624c0ca968719244a245c8d74cf9a3d60b1c31d80ad0c7a4b3c3bf8cf92be617cca738d672a131cc4981871d0e325422af9d2cf05920a2c8f582c70c7602b439895f30a2e401427f9626abe71c7431d80ad0966142c26382b522b1573654b8abf089e5732967d1eb05920afc96792ef2be6145cb1355f385920afc8f592cf088a0b1c31d80ad0e621c8448f8f0f0ac1578691e8260a8830d245fe5343ac724c9e1a5834d17b14b3e31d82370a22143ca3a87312652154438c952d0c4a48243c252539942486e2ee8cae99f3391c20891589927147c2b04ba9a2b229962088407076529261c28ef2948f069c117491fa35e359c6e143398042004c08240ad815a1ca47618338916f143c285877f2652349a199c27306650f66b1c9342867302b439487190e3a155439087250f4222dc19c891f19f23fb472d813b00f20b1a19cc55d021a1e6c31e946b254a0f6431396310b9e0b1c8f583391f322ea43e589178eda1e121ecd46b066a08d422292cf0496181430482c7059247ac7cc83a5075e1f2c1ec95730f0922de05687290ab61554392812f026a22dc48b891f923e486c164491f8ab61c94287850b09461df43bf848f264e4bcc302936f25be3bca48bd44117ae589c287848f0efe58a245bc135025e1e84056855d0e521c7439087250c7a57843138107254a22dc5c98c9314920afc16382c905163e6415a8a4728a64584929926d0be6245c532891e916f156c287850b27721df43bf88b6abc302b419a8729088a4b3c304885b2a733e6416354878b424a4aa20c4450c4a2f5cb139455096219dc491541f8c22186c2af4f0d84ea521a545c2c700f22d02532c5d903f22a2c53280dd1e19447604582189b4313c488e485b846e216a5b3c4371b4102b6056836916cd2ace0d783b6949b2acc5264b679d8602b2491d411049d0f762168244866709dc18640ad87ba0ccc491872b015a145c90d8b67288217ac3bf83b7264e06a42a492f3096248ec338941ea88308bc11681a924be152497992992476422695f878496cf11143129441285502b61ee87a10666248c395879b172602b40838a8706ba2d9c52f40ad834e02b49fc4efb88ea113c5ec492386661e841ee810d0f3642243988efb1fda54e42e7877f264e248aa9ccfed045e08b40d493bb24be3ef495f906b8f0a0ebc1644efb8a2e18ec09c855f22c2249e8d782c692474a94b18479392461774493433387ba3bec28b83330e561e4c1ae906aa4374bbcb1392d50a9141ae67c95b1002241ac03c92450276152472d84b1035e52c2835c2c5178641aa3c9c5170c7604e409a88eb0abe4b7c3c9906b235e514c6e1506ba2ae0b1492f89a3a5de152219bd0af215a416c8588f2f0d1e1acc27c86d52436268a199c3dd1df6145c83587310de21c1437f820d057e0b1c164807906660a2c97794872476157c7de8611248a497c19b844529e23b82a43c4910da2370ca73868aa557178c2ee8a50a0d73bec28b863b0abe0afc16382c90da20a2cb1f4efb87ba2e4c3d0810d0f364224395835d1df651ac54391d319da41aa77dc63b025e04d447592ab17263bec54352ab820e49042228f0f1432455c2af8381235d3bee5c98efb23a722c483651c98bbe32da77dc79b19da297c8e4877f1df5472684b8f31217613ac2948ab0a1130f745c982c905164904952906d215a3cbc84a84f1156d41b655d856b156d41ae55d856b14ea574c5534f9580be397a525ca4b0bbe2aaa77dd5212c51326691d825295272a4cb0c4b41858e1cc4598c2f923752a1e8588f2f1eee425485690af005e14bc27886b3263a465469c4a618b063bea52fca5f150e58e45304a87950e15ac5424a61957615ac55396031521297e530856b14bd2cae5a08b3106962caa5a0c34d06922d025b3c5710ade30c45b38c989f233894793c7fb121e479a676c5710ade32e2670d2ef076d324e08392a51ede41ac8378f2709d633b25e1d2ef2c4d2e4e8e484ab0f5a1aa41db4ae3ac221cc2524d5f3155122c62b78571196e177c58346efabf212b21eec3dd06d23b0a1eec79b20da0dcc395835d07ba48ec285850f091e173c2f885e90efa1dfc45886ef116f22c492f92f3265212cc1db82c50ce206bc8f6807923760e0c7c895b08ddf48ec08684450dde094405e9629026a01e484488b715c62eda45bd53915b2) (q (ReplayFast.packedGroup 6 0x48488d867d144308bc11683af247a1e1233ec7310de20834a16828b0a2e1e843cd85cf0efe17c42f58dc325de02fc91d941f0abe3ef48b4860d019219f41c095c923a6281632488bb120a0fe4213879687f3192445d87f3084a0ed4225818507f209044a6467d817e11948dd867d26ca109c68d86489163158c75f9565116124060b680ac87b33b0c1ec43338666281c2e88a04916f1b343bb43d9815a4b7c16391eb285a1cc4386828b05f21a0c28e83d901021bac4588121005607ec7478dc2916305a475f8a4d0a22370a375c5f10bd6133a1ecc73123d61c3434192df0ac644ec095812502421834545802b1b3a06840e981828667175c2ee8a20857f545c12241fb8342298205fc62d0c562f3a056c63d015a07ec19987290e56158c98388b1017e145c9f28ebf09fe17ca05fc0ad06661ca452081fb0c7a1cac2b188b10efa1dfc9b78491260e0afc22282511dc2548437581a307b217cc2628d6f09fe041405f936d271a1a2a15fc0ad06661ca452081fb0c7a1cac2b187a111621df43bf936f057e12441a285cf0f360d7445b84430dd635bc67c48b7820e04fc53b960b0c92468c8fb48b1815a0ccc39493070ac61cac0fd85f10bd6370c458890127c922c60fd85f106661ca4056877f11621e84983872b0f362e4c8b48d2b020e04fc52f8a8691630d74199c1fb015a22c43928f0f088a1dfc37583330a2e1894b1394551dc247ac6ee8ef325822c42199cf0f088a07ec31e80ad11623acc3d082bf0efe1bac3be83a514ee1c6438e87210e4a173c3cd8649117222ec462890510ce41dc1c08efb264222dc24883331de617cc2c09572916f4c8496088b72ae617cc34586370926158277dd1f7085e4d0c3cb8efb25571bec55d5077a2a64b6453d4f0f91621c8439281fb0b9e0afc056879b074a1e843be8f0f20ee29dc39285cf0f36192495588baa0ef173c1d28f0f20ee18dc49390049e1f29dc32488bb0fe63c3c95e8a68a5b32954967d1e915493ace458872503f64b3c22281a70efe0ed41c083851d654b3e0fd85eb11621c9439081fb0b9e0afc056879b0f420e9483b52ab94d20e043f98d0f1b32032420392f30a920f948ed8dcd23a141de53b8649117629a421d92bd155e58e4ae64f2782265772787ca69157638945464a778c5a29ea458c1fb015a18f43bf92ab116208d4a908a770a2e396c75f85630be61244263962894ef07ec3bf88b1088a1baca9087a125561df42e780ad0f3618f42b1930714821cc41d284911dc24dbc37881a307b217cc26293d91e1e159431492ce916307ec3be877f015a158c9838a410e624dbc53b85171d7e22c438485170922131427f94652abe151a53bc1fb015a0afc3d083a50e62173c3cd86f11d864b645358a771e4e41da96cc62d259f192445d89052b3647da963c4511ac54af63f98d0f0192110c18884191b314aae0fd80ad0be217ac4588562a2a33664687841922a148162289204a3ef2aa48f38a82a0d7370c2b1479382265222339cd0916790f662488ebf099a4af20fdc1fb06d23b0c0fd43378c22186c2b243298c6e17120fdc7a106521ca43908725066e08bc0d381a9045a02b41d281fb0ce61e4c83591d107b2145c2a291eb096141ae24892bf2a5a1e120fdc337045e0afc19487290e32143ca3a85110986131c74781fb094641ac96f8f92865302b42b18491066e08bc0d3822d057e0ca495f87850ce61d643ad83af23ee18dc95680bb020e04fc3c951f79b860b12194c22d0ac601fc2488a41260e08bc0d381a1035253ec28884c303f647dc39592ab265212cc083895f0cee4e7c19452ab8a2e128c2a58101004602fc9b6868b1f2653128fbc7310d4a12cc96f91d3a8ca361ca6251578c1a574285ec07f099d3ec6b02864a9e231b4434549178c5a1fc43f99153117609740a4864a866f02b43d083370e4a1c8439489169d6747aca8482c6922f0e9448b8a491e6242ac85c907109ee2a14b0f8aa6922f144474784a325be245a5e1ceb32c1e3c440a58f5c95232b842f18c049163370c1634337815a158c9838337116219cc52483a5027e1cac08385171d7e15146e18901a5de0b12339cf31215642e427b867291630cdc056856309224c1c3d0879b09a253ec28884c30ce62c0421788b1094a128c48083450e564bcc0808023017e4db434587590f0a3e4c1ae963c92030e94b1748b1820e04fcb174673aa963cc47d890ab21721b7446788d311061f1c2b992d90a42588219bc0ad0ac619cc19b85171d7e370c4588a49074a0b143958bc29163552c7988fb1215642f485c905d09ee0c9c163835d15210cde0568563088a1e8433993071dc209445c991571e260be436884cb0d9a4b1c39883e72bde0d1445891d3062e0cda339d307088a0944770804b046a158c24894fb0a22130c26389010ce6396c96f89228ce712cc4af86730f0a0ecc1c08776a2af4c1c12885631e1e3c4c877cebf099d29362a091f694934aac52643a5aa92587478881511f5d0cce69382910526110c1998491098e292477983a52aea06bc015923101ce0c42524c4430666349c1da8293149133e65d485f3152633e26b7c56329f613fc549894e91db23b436b4b11870a55ca15fc2bf06d235ba458cb01116217742eb85e3162122c68b288b09adf3b0c15f4cf9a9ce132c4a74a938eb62a4a5d4d2690959) (ReplayFast.packedGroup 6 0xaf424d8e7b09224abc8ae8e971caa1e3430d84230c221824139855b1dfe1afc18f82a11a9e0f1c9048f029a9f1a9c39847df80ce22b41e2925b1d9e0a7c8fb8efe89374abc8ff915d057a0ae420b841d1abe1b7446691a90fbe0f846b886b9259a359424d806721da496c6b08e9f1d263e3c2ad8e8c89371e2c30886171b76353c6e38d771ba6126c6e085c500d61ddc92d86c71b9d126e3c6861b08461844304827309221b3490492550d4e1aac6df8dcb1ba2126c6e24d779b8e0f1c94f8d7a9acb4b3435c8d651b76353c6bb8dd3078e4a9c6bdc2a11b820c7c2ad8dce9aef4bdc9148dc09acb1ae487683cd1d4a4bdc9148e8c8fbf0ae436e88cd23521f7c35886b91aca446a3efc2b9057a4abc6af915d0f161f7c6b892cd25b60ef46bb8d7b1b731b346bec5c10eed35ee8ff915d24b64b6c1de878b1af61ddc36392291da935ee2ce84bf1be135de957915d24b635dc6b08e9f0ab60c547464d77a55e457492d91ff012a3604784855b24523b626b8c2b91bb5359615c8491008e1e343c5827324aa1a2c72286ab051a398464093431b191f7e15c82bd255e357c36e88cd235245743c6861b0f16108c308860904e600043ef8d7709221b3497b85c1257e482492a87770d560ef46b28e511c8a482c7304d65a59a0a8418f8d7b1ae235949058d7c9af71d147024d7785722a3a3efc2b90fbe2a3a610c5e90b852a3e6f8806b1bb51f7e15c87df1bb637941e38e108fbf124420e841705720f8c15e92af1abe45743c684210f1609cc3ef833b151e3084966831f1af61b2492a868b1aca1a9c8cc8d770a5235b2610c4910f1a1e2c1398d5b0642397436492550d16391435391991cb214a47264a8f854230846ad80b31c9a052454747df85724abc8ae87df0542376a3efc2b91bb60ae415e92af1abe0c7c20e841707c64ffc30b87df0a0249e42ad84bd1dea3af44388da88fbf0ae418b841d082e0f8c9ff8491008e1e343c582730f0a1aac34584910996458c05794b30fbd357e8ae8417083a38fc73486b90f9e36e436e88cd23524b641f18e85078e025495380631ce2357c9d193ff8a0616e41109162a74739dc9d18e6d27bb1ab42e553a38002011c438920b1b1e3a0c1d79343843a492296cc6dd119a46a48ff878d0c36108c308860904e64b6473b92291ce21244366920924aa1a9c3558e6d1cea39fc24d8e82a5b347fc97b92291ce14abe46586dd1bf949563c6878b04e6123c356868a89371a5c2c58529093547de18e855b1ae9474e2da90e91e09446e35b86b91c9143be7678eb509b233fa760c6930d223b0283bc2e923f93f46031831d05453ef6220824a9e8f162c34e87569e1f0e743da46e18dc20bb437e42a38d720a8a77dc45108520dec23795bd10b93afe0c888232a153ace31088f08cbb10fc32e4e8f815e5892739c4510c5a478a72dc85f10ca1fcc48288a11bbb06dc98a4d6f832236448d28afe9a3706f48f483ed13ed212e42592a699f303d42a44b418066023a407c80f05052c46642877319812bfe2e88d3695fb451c8a14a8ba34a191a543c45d274529860de84552c01297e311825294831e847fd4a218bde4952502cd91243e096a4adce43243e358a49ed1b10c9924de9e7875527b924d6219916c91cf43bc2b1481586ae4672391c0331ce51bfe11a8e5a883f110469e436b887e0daa206c13129410e2e1c5957485b71c8c16d420d883e0834378840d06211a0e03588148ceb01fc9ff43b9888a50446ce83b8892b25fc2ec893487f30fe464d85df15f90fe62f185dd15fd0afe21682be866b08e4ab84333825205b2056c0ad06660dbc7614333866a1ca496f82c723d60b2414583f91f320e042ae855b015a04840928129021a1c843cd86830a1e19d424a861306661dcc2e1467587021c64a968f930ce91a0e390879b0b9e1dfc3be86130ceb3bccaba802a8c27270caee898887f3290419a43db8b7242f219ac0ad06ea0cd21d5c637255d0e9e227844d184d0cd6056816d02420494095816f066a12441fc83a7088a03b407a96291b3a1d6c91a87310a22239c17c87b312b61c34267802b0f1a160c0c182c716820f6caef43a7815a05b4090816f066a0fe4398861302121bfc38285410a223c341634335815a05bc0648563024204940958129021a507c3d083f9066a1e6c28787310de2239c10686750a2e03d42af860d0c5218dc16482c70de209d41d387850d9e48fc8e98381066628121d3c275074e0ebc1d5842508ca0f6c1578fd123a624f449b83332ba519d691d87b314423b84a0886750d061c32510c6130211256e3d994112a9925367a384e91eb524061d9860ba5320ec2213c4390f290fe60568901024a048439892df058e0b2414583f909221b446ce802b0efe1df4aba962928ca58521fcc63d015a0cd439891eb02de293428585f30c6e44ec2af85170e190f6621b8244866b0cd41ec87290e420b1c51082c8866b0f6439487190e4a02b43cd85cf14be04340948121058e3b0c8f582c91f320cd41458381263e1dfc3be85f10bd6391c25880bf02de032408493e50c0a18243058749244a19241fc88b91176101c21391530fe643fc12281b9129a45044ad4a5f87b22906394890087b302b41ba83d8916315ac650467d885e49d21ecc0ad07b2145c7df92df058e50b439886ff11620434094812b024a))) (q (ReplayFast.packedGroup 6 0xc0e356848f05420b1c6f2878d0c36108c308860904e60c0c6758cf7241234341e383cd0d7e33f43c292550d620a841b4872b1b7a09ac681838f19ba4a04107934d11a10f3630886ad04e6123c304878d0c36108c90486bf0f0d0c0e92a82a1058e0f3424d8e491da6017418182f90a823b2469784f7029a4cb224dc3cd1bca0a8416386ad091e1e3430d84230c22182413992090d7e126c3958786893739648668ef100ba13e448843cd9bca0a84163800309360f3435fc4ff25dd16961da83691b790f3692a86c90c221ab4139848f0c121e3430d8423241201fc34786b10b4a0f346ed45a58d1e49543588e651e123be402e84f9042216d415188d3064e1f1c6c0854f000e024c6d686bf1a95126e3478de505420b1c92a86b1000639241e68ed90d8e3b5424d88cb11a645743e38e331ad201dc2d28ecb09f208442a780070126366c69786bf827a0c0405e8e868b4b1dec3be85a4893749543589280879b2354361433d89f239e2046c02f029a023a001c2a10f16105c20e83e1067a000c6778e411d2e36ec02e86b9011a3a941e6849b1d124c7446986bf0f8e3a3440f86cd040e1ddc2db8e928d7f1ae402e88cb11a645748ff87c7254e12fc0e0881e89370a846778e97079a01743c6861b084618443048273091e1ab49048e8d25e20a846778e97079a1ae435f8ea309360c0c2da8e9a8d7f1ae4874449b8c2209cc24786090f1a186c21186ad24123a341358d930062246c3bd8e92879b13c42728e891d1a1b3492a408d8542000c6778e4100ba36ec74b83cd103a45743e388cb011a126c26884f125de3a2224dce531d4609ac6c980312561023619e80031d2e39046dd83cd22ba232c35c830325023a6a033c02f0d1e38ba016c52f0939000e19e8003005a019c72a8dc900ba1b0c102881d0f8e023475a803501220eee2758ee2811b3954361881d0f8e08140468dbd071e230a046ce5500ba0c0469d802f011a05347714067867a000c35a802d06d2019c36e86d709ee198c72683c70d86206c449876480cf232c46888d322ba213c3e386c31b6e016c1e4820507e6207c1c78dbd1c8900b61508cff19d6337c1e6915d1196019c35c82a112221b5c26886930d7d000e19e841d082e0f84150878b000600b467f8ceb19be343435c87cf0d9a457492a8777119633cc2db91f119f900b6248878d0c361e2c21186110c1209cc0168e551b6e399402d82050d9a482492a87770d5639142db8e61103e39441dd87c4805b017401686b10d9a3c0c6e987cf040a20748ae87c71196207c762849b09a24bba40fc4f1261d00b602e84910f1a1e2c13992550d161a34355802d115a207c3bb85b71ae1207e40f8dd29ae31ae402e881f0db636fc6e88dc707762332456c02d0f1637247818eb51e0208143bb8035012216dc3e28eef077746a46f7402d8f1600b47818eb50eee13bc2db8eee805b1e2c27c84f11d8a3ac42db87768007107420b83e1054200b492a800321de0eec27284f11d510eee1508d7119ed000e78d83bb000633fc6758fef19e5000e1dd80031af50eee3c58dc91ba637046df911b0eee167425f92911319000e1e28205000622b43e78ece80071e2c40d881d07761f1c00180910b3a00d43bb8ec49af739546db8e491c8a0814349935e805b0a8478d833d0d6200b472a8ceb1b6e392473284e50d8e39746bd87c30f8e47fc4698f8f21d239443bd8e609af7081427280070122348401883011b1a09ac73086911cd63932016c6b105423c6c19e802d0d8e3c0c6868dd31db213943e78205103a45743e388cb0937001c04890e91a9600c4785830104d636b2016c2a11e360cf401683c519be37246e084e525e2126a6bbd1ff25ad35c626882a119fe135c35fd2ef19e500b635892db22ba232c01682a11d9e3b548ef92151d91169676d878f1dad00b635892db22ba232c40e87c71036213c33882a109360da401685a519fe137467d45a58542081427283f321de0e3c6de402d85421b7467f820507e602441c7802d0531126e66f8dc91b9e13948ef433d858e0a8615c849b1bfa0a8419e85a50d7e1b3492a8d659ae23ac42748ede8d7f169435f4d5f9d26138474645a589a24bdc977911b0b4a135c6df8e451d121f3c8ae88cb0ef63b0436b45a5a236357a19ec2a11bfa126c26882b9067a446c97785a51abf3a347248dc11d52357c3e745a589ae37aa19ec2b90542126c26882bd0c22185c03a8d650b8e4c6c2108417067a184430b85c7083a0f846fc8ddf1bca38446d78ddb1c0a0f1c2d2831f184535d66fc84f31be935961508dfd09360ae46fa8de51c2236bc6ed84e90d6a1f3c6f5915d2516232c9708e0a9abf457434993188543126c26882b9082e10740388d5f257e0f8c15085b927fe4c6c19b42a19aca126c2688d5f257e12446fe82bd05721e343c582730f0a1aac34586b10d920a846b8c4ed1bd50a867288e771d263be477a8eb1078e0c7c34988d5054135969ee8d5f8936357c6fe4d618ede170a6afc4d125de357c26e84e91d51357e76484d71d59353e26e8ede8fbf1f7c26b84e11d611f7e76584ed1d511afe35f8ecb09e63b2235fc4e11bf1126e24d87df0d7e3b3a3efc49b255e0ae418a8e548d7f126c957915d1d2e0ae472a82bd1cf61f7c6e4878b0d7e35d418e80631c520a7c04a86b1077a35f478146bf8572) (q (ReplayFast.packedGroup 6 0x22b42f488951cae225a44ac8950c9122b62f6926a912f24ac04289d2912b18ac51a486f88761fcc48294bb1a1d213e29585290b19206e8c68cd68b231fcc4828d910b224c52407c74b030a520a3e5c6f10192163686d8cd68b17162c2c694828f934b943e544a18b2212823dac04325f11ea680b84e9232d1da634f8041101e3d1a39cc059028e13dc04746cd80b600cc10280908caf18d432b46c38a561ea2016c699005917062e090b92156137485146ab8d563f742c58fe68d57163c2c6909a8ccf1a6c83b45c18b8242b427090a08b8313cc26d90a48aef1b34457449b9f1e36ea1e6c43b2302335a1ddca4d0e610cf635c815107990a86905919523e10a3e3498c810f6a46a433385768077019496b402d807600b20ddc05f25ad00c602f803104160242035cdf119c613646f540678c22186c2b440038542000c033881b0da2495403581bb077633fa0ddc4f109d233ea035ccf3067a3ad2033c81b00d6019c3618003056e09cc32f86a705120a3c24d81ba8ae7016c102881e893704f430d86091cea052c0a285451a6649046b641bb84e6000c32f828f0d5602040dd806b00ce1b0c150849b1dc63a446e2930119e9126e7718eed109e367c36e919519010c0e9808092837737ac035c303000609cc24d40678d860c0c00182b704e6019c355865f1d1a3b3c73881510dba234c3e38cf5012637040fe820b2382366a033c6c300060adc150827300ce01ac40d86d10cbe4954346828f037615cc36c88cd11a646a43e385c11d1239b46df815119e915ce73d8eb51b92054401a852900b61da20ddc65f0d1a0204427886f103206ec74b8e891d464c946c941bb8e7205440dd8573115a14a43e3929d1d6906ee44b88950f92234c04985b503751ce67368e851d061ce46c748ad8ae6024c294820b1b2d1ce639c8f0e91072b6c583484f892205e4015884f10df1444844484f8c22105c2dc821f24ae04bc8ac481b860637c22e0c03514a501ae181800304e601ac24dc6ad0cbe37c2035c5c100ce1b0c00182b709361a9c147828d1d363ae473f8f0523a6054446688d323521f1c6408cf50126369c0358dca8937170403386c30606000c3c682730cbe3b5c75490e9006a519c4668d2f235247e4290849b1da5197e3c6878b09223c422e0c30300061e343c582731d9e3bf424886d10b81019e361830300060adc3c6878b04e61ac492a865f00ce3b3c77e84910b831a9c345406780060adc18186c30d62495415082730cbe17043c6878b081e105c35a86b31036054442786a70d161244746850b1daa1c94033484f9d36433478286dd119a234c8d487c71bde33d477888191b95206e1818003056e1e3430d84230c2218241398e711d0a39fc24886a72411197e32f85c19d123ad47368ea90d6a054476286dd11a61f1c67a8dbf0b821b7a32fc65f006a14a424e886f2352220c46686dd1cf605442b9430385420c0c67148198b761b7a181c3031bf9202e1d7849e8dbf1e2c36783df0eed1b0e1508ce28d7f33ec2798cfc8b4b13c4756449b86121c321e6c6d911f633c2001c0031bf906ee1058da480d707f4924406788fa06ec76d40039bca000c15082c700d6019c6758cf30d721a4c1e6800100c6336436b86b9119a46a41508cfb0542519c8fc8cd50a420134180815f24810f3615090eb19ee1ae43c583cd1196457404a92db1a1a0ef46dc43cd8d261ae436b406780ce0c0e27286dd09ca017c978406780d63794001827300ce391402e830312220cf627b8eac86073aa43c58ec50606170436692bf0d1a1ddc26883bd0549019e27888190006379403385a509e21a4c19e87c711a61b6c9ad86671cc21afc7878d8c867b000c6f280670b4a13c419e849b079a39846408d8c879b13c4349878b00ba0a9440f83bd04160f346cd85bb116d0cf6349803509e2000c6f280670b4a09cc02881790d7e017419e82a5103e0ef40fe81b3051a37c43c6861b084618443048491290a48242dc8ef88d7f05e4028878d0c36108c308860904e639247308e65092237bc95f92091ca217c414681b28b4b13c43498417083a1d7c35a83e30db6233446591a922ba1b0c7248e6100fe37bc6408e511b1a16e40bc821f03ed019e2788693006a1e343c586ab0b4a1ad436d88cd1196234c8d4915d0f8e127436185210eba0a2c14283af0e1a363472c820b00ce02440498d2100b204f49208d5a8b4b1aac27886930f1a186c3c584230c22182413985a509221a2c90486b10db6234c3e3849b075e1d722d2c4f10d2600d47248ed926b6234c3e3833d0ef63b2a24dce651b5a0174105881e86071e3430d84230c2218247628ea909224822035c30300d612d4150850f25dd0f36108820b1b4501ae181806b09ca017c3568de50f160f342d28e610eba0ebc24d8d8c8b4b4954358924b21d10f36035830324aa0a841638003079a1b1c3bd840f083a169427292550d621ab402a8179043e12cc35f8eeb1dda202c3488d6d00ee1a0a35fc4e5062a232c8748f070d7a3a046a385411e090f36181806b09ca017c92a86b11bca0f3435f899d1e151afe356878b0eba0ebc6d6849b8062082c94286dc879b139495a406b86060a846f28ceb00d60f3424d92ef09a21dec4888d0c893749541508d0b0d224bbc03584d111ea33ec68688b30d8e341a1e6c2a10dbe33f20dac0550369) (ReplayFast.packedGroup 6 0x22ec48285091c8235b46b98b06802f123c00b8989141a17042f58a350b9e007c51e8e5908a258040e389e72ba604340dc89310ae228bc6e783452ab512461bf8850802f005c24984910c76157a40dc2d31cd914be44e8888891f22dc247852f133628f2297c017092218cc91d848f0f361962247c48f003e28f2247c52f0b9e1704248848f1036141c49f481b8b82206c506452f916e280448d88b71262252c284842f135e49d44c48e811172231445288670a5e341c23b84751386279c1f8844b13b60e041538a2d1b1628548ed81b9146a287e3af8d4c935f005c1a5834d138626bcabb8cdf13ce287c49ecd070ade24f2740c0170922124c32486290abd244e48988ba9cf710a41f884729cdb118c9bd4e658ee65062724c6391285246e48d8e489cbb020c1644e59916e280272bc6090c2219626e2c10d1b8938be22c90fe9b8b41847e44dc181e60c2a4b3c4372a1524ae3d0878691d704ac19f48b7802e184e3d083730e6900a622093d0804b1084717401f91d6005e3098a3d12ce188c11a8e5722ee007c4788613147a259c311840f04a222dc0018421002e00943948725061a24ac082401f8c2628f44b38623046a395c8bb8e5924de1244014801f091e39744c485ed0bca28340f98a35037e37146df84d31b8139863cf86589cbb39644a54e578c2618cc51e4d718af6065449b49678c2628f44b3862112561c9447849679cae39642479505143e259c5168a0d1ae2252a72bc6131cad396630993d3147939562bd81911ca9395e9388a3c9cab0d0c4294e51824e359a726c4411187117444ac37308f5206e2f4926a8c27230c309881b0f36225240dc81b118538a690092c68c27230c40d88c31336184c4618a1f126215bc00b80251c520db44d7810501b23e7a714c79b0e6d230e4618a010f423932461ce510c26287c72687291caa230c498834b1c51395672a8a0d20de15bc46189309cab1244247856b221a442426b910a9ca3246c5064e4d8c26287c85b856f0ad624c4724c8c31419391621e8f8a9c83276c9e78a2c9c531c844e14d779eaa1e3c7ab46138c2655744cd46138c2614842488493091e1424b1387251aed1ede17487b69aef448c89591391c521a4c35b931d21ea232c0008d768c27124c24786132c4e39042844943824e250a720c6131c82124c2479627002e00942a481010f361e74500836d0e6d39063cd8613112b1e7450083770e6d184e309881b8e4e1c943ce84831401184e44a881b0922123c4b38d6d126215c450685070e42173c5178612912b206c393872512ce3d8c44a899b8f3a280244ac6f10e12206c4b387250e4e3d8c4cd88950f2d266e24784930de21c2440d89670c4a151c06487250e4e3d8c4858827135e2804a1388e51385225621784391335206e39387250de2206c44a4dbb819205aa40dcdbb1402117440d8a0d24d617a42f88a35129628b420a91c713b5225644a86431312390440d8a0c9c831244247926b0bd217c42858a35129628b404181bf1b2a0644a984d71832235c271fc0c902d138ce22784749c5f000c1864e298922123c891912b09ae44e26f9c43705d60912284c50912cd37be2209192940f4b1c8aa8d00927f281c49f491b90361244247909512364282503c5d9140d374e2168e729b9f10bc7394dc988aa071ca8a4dc7aa1606449b84dbb8f3a14226dcc88b117d36de2ec87fd258d36963ce94be9b3f46c42394d1b832a346a6cbc647234a390a3fec7fd0c8d256e22b895a9b1b1dec2f481f307cd11f674a847c9b0303cc0b54d7d81e60dbc1874d7baaa6165e9d785969ae312647ee4cdf8926123c3848cde9adb124c247862501ea151a286c5f10a191aae3558fe09ad30dc4a704d5b8c4a03d41294d4b8c4a505269dc0af044934ce8498f2b09ca426226cc4d91e6534be21a917d279d34868b593ce9a1b45fc8b64d07885e533a678d1a50c9933ae85f90850736411266fc62501fe153266cc8bb19ab24149e74c818c4247d2583ca1f23ce26ba56dc75d0f1128be4c481131385289635b86d69427180c12749d38d664a024cec649234652fa4a2c62d08aa3ec24a1c46322b124ae310945491d718cc47548978c66187a2e0c4910b811426284848f112a4252284c509112a225c48dc4d72159225e24890a1112b142440dc491091e206c84984dd2131206e26984e92149193e40d8d908b2309bc13888208a5f24c488b8a008a1328342c888950a5e193c512956f0b16225c48d8a25047a12440148017091e14240588945035e06447fc491b8a5e193c2c88a0d047a246c7ef85f12a09246e51281910be22512327c591123637cc6fa864f216d246e9358a0c92230d9c142830e8a5f22542c8852f0c9a162c516452f8a5e287c24788bb0fe624146878cd701921bc42a4452f912a244445d87f3120a343c2978cd692231644506864d0b9e49aa47dc5f70c95235644585328a1b124424780b50a19230e248848f1cad22562c8848f21291646506843b24d6164444a85cf0bd217b42f88a2f128a28942bd88c28c9f19443279176916f1244249863b116d230ea858191115b1fd444e8594912b49ac2e788ad10de225245bc1290ac122b693585cf115a225645d85e9112922b6935848f0fe624146878cd701921bc42a48a131b2a17c44a14591945a283493585cf0922123cab785911176)))) (q (q (ReplayFast.packedGroup 6 0x370c2db84170da20f6c1f291af010209d432f83370d4a000c210841706ba0b241a0812b25762c1c6c28df51c1637ac274828e866f000c21084170d5e1bac1ae82c90682012409580b680cb0cdc4a5827500ca197c3548003083a103c1d986bf18c209d432f86a919be266a032c01707ae0cdc35f894b04ea37f4001878d0c361e2c30886090c2e124c99a86b7093616841c785a30d9e1a2c457868d160e499402988cb23fe3e3c67484bf1b66339c02b8065247a0f7c0bc821d1aae4e5c8dc45a38f161e14354875c8b43252c1eb84930c2e186c00186110c124cd424d83370d7e103c20e85a10ebe170c62e860b0f09168600b894b07ae124c30b861b000618443049335093637f435f82750f1a1e2c71e86cf0d161a34949449b800616742d085a31c7a1b7c6d94493866e1afc001840f083a124c94c83b118c2005c6fe869512961afc3c5878d04ea0cdc24986a90d164a6436783d70936521c74683991b35126e51e8ea48927005c4a5833704ea1e343c584930d4a1a2c3678784892737f434a894b07ae1afc2498e9b1da63c1435b92650736233446591c323fe1e141418f8f0002372c25f859d0dbd124e001841d081e0ecc6fe869512960f5c19b86bf093633ec58386b724ca014c46688cb11a6470c8ff87c705023e3c6f2801704ea0e6c3918d471ba2342c03e8179043a00ac24980b68937000c20e840f07661afc63043d7866e1afc4a58dfd0006186c30886090c2e38ac749869507ae3b2c93288cd238647cc6d192991dee347438b827f006600e467e8d35057648bc73b82e91de10f5e0018e2b066e1afc4a58275081e107432f86a90766347463043378d7e252c13a8dfd066e3ac424d865f02e2000c71580410d2a46a48e18e1b0fa20a0c1eb8d1c8937000c71586950f163b2c3509265071e347446691a92386386c3e8875d07af1a8c37d8ef0866f1afc4a58dfd1c2e0cdc4cd8deb0d323a3435b869507ae49944388cef119a232c6c987df23fe126a34cc69526d21a6444183d71dae1de402086950f1646a48e18e1b0fa20a0c1c7875d0d461bec76948838d2a1e2c67b8d0b0d4249941c788cd2352470c70d87d10eba1a8c37d8d028d331a646f84779919a51bc3bc8ed88d33412c9b486950f161adc3509265071e233446591ff1f1e220c6d587790eba0aec3518698910736bc3efc179043a01144d04337866e266a35ac0170846105c05e815d22b6098a19bc94b0d7e37f470b86b504ea197c3ef86dd119a234c8e187c723e60aec13a865f0102370c36880030c36182439587290d5e151419b835d06d20dd48dd89af19e634fc10886cd110607846df49af882e107430b94610d8a0044ad888751b091f7e3468e8900821cac3948e9b1d223a7c29486b321e91ad635f8dfd1c2e1ad451a8e691d1226bc74f87df239a34a24d7ce691d12000c210861b081e18243928e911d360c342a282e90a522ffa3efce9f066e1acc7e246b580060b246fe894b04ea197c34686bf1bd601048728dfd0d7e252c13a865f0fbe37ac6e18e17071e382c82586a30c22185c3bc85c7135e1a6402292488d33369c6c78dad0d6a1a624d7c6170c22171c10e8d848fbf4da46f546bf9bfa35946fe894b0fbe1d2c001841d081e0ecc13a8a2f1c5634746a7865f0d4a3bc435f82bb1cee26bc1748be49a9f353c7654a2f89c213cc76484f30fbe1d2c6e18a2f1dd61e143b98721235d28be35f870f04ea197c35282bb0e611f7e13a87df1d26357c75184ed0cbe1aa474447df84ea28bc27084f309da1f7c6b68eed1a7e197c7644d3f8d521a8c75c47df89e6138413a8d3f002e1e343c587df1dae3b5435492249adb28bc27080030d6635b43ef8ed71c4e4a646cd92811aeb472c8f94d6d945e13cc13a8d3f8cbe3bb43548d64945f3bdc6b28017000638ac34a82750f1a1e2c35492990d16368c358900a9297000c16286090c36385c4a5872b06d20dd46fc8dfd1aea28bc69f854b1c4212b46b64e21809235b269fc40f0c12010c127925e945f28bc69f4df99c2e37f44a58d750e52000c6eb8ddb1c0a354c6c4c695054535b66fc8ddb1b0a4c4c6f54d3f9b5e376c6f2929b1c01347e1f59550945f011410e8a2e9a3b3a4c1cd8ef699bf337c6f24cfb9dae0e6c7464cdf8736382a5a0c0031cd238741cd8e82960f000c5838e211c720e746c44b07a4260e6c1cf8d929313000c4c48e1d1a4a0bb473f4b0196da3184ab78cbe947b000c71e83991b5928d600182c8945f01c41ba80b6864f01745a042a3864e018c15145a58b4a13dc2748cf28b4b169467d4a2d872a2836ac4885e9403000c34a86911c711afe35f84f709f23b7a4f3d5e710bd276e0018dd71c0a37f48e68d189387156c39849898006270c4c48e3093870ba41738d3e935f000c210840f061648bc012499b8006375a34cc69900820ba480c498985d6347245ad291116914360a0850c9297000c160493f808a01c410e80b682fb05f48bc8407049d24c6228842d048a1fcc48b949e92370fc450342418322090245bc54b1a3e46d2418c4cb25cd170620c840b07611436173883081e3005c07280f08a13005c07692a2892703840d6423b9602124a08dc0170476046a249ccad19621754581448f9826177c570401f869a27ea00bc01f147a22dc4cd848f0a1a005c50685c10b9e007c51e848f1d02) (q (ReplayFast.packedGroup 6 0x196c85c89550c860212069c4d101a61a5436e88cd23860a0c38b91f3071e36224aac0c9002a009c0d9933f12a9362633b8015004e1a240d9875d1fcd2e5e96f80d301b204f400a801d016e134413a801d004e09cc82d9043215a1a5435c90f5212a1a0c28090a0827f032409e8015003a09cc0868143172e1bc409f80b71b12410a5cbc273215e0bb4821495592aa24cc1f88958916704f4459814304e6410c1768275002a00741398b971b1309d42689477215e1c9c82d90ad1b1242c2459c46108be55f413a8015003a09cc7d18fa505da0b9c7da8fa70e4e4b7c7d98faf1f6e02dc34a8ce511663eac2808fac941f283c06a8962941f372c06493f903fa034c06c8273077a4dac5078dd11e4a05348214a0f93961d545074dd184ea09e4312933f04a2087420383e09b9703249fc86770d121d74342827504f209cc82682ed21961c34312933f04a242cc203814d07c2087479b4dbf88b211048c249339266035449c4db381b2035c59e4daf80ee01fc8e84dad86821a2c19d4dab810a2ad26d4c341287e1ad26d3c63709864012411c8231b212cb6596825a8bf70e049ed42418322090424c87f70fea222c44e85330bf616525a0c6351681368e22783472b893676228834b27521e4a6cdc5710c99364e2b78e729b1f06fc2ec96009b0f04a49994d8588c6049c12f4d7b88a235d63ce8d6d8df6353a238c34708e13596af388ba9abf160c0f285c68043008400d8a3e9aaf176469b42f185e2561a6a9c0d522ce50ea6a7c42f276e11d26a3c42d01aa528c1ec4d0ba85e342c6b14d4389860ca269fc2d301ce04c49fe4d35830a1fcc6c847ed84361fb42394d29825650c2692d153228127de22889f704b5165e0c885969a3b066c6bd4d13837e53da685c89d1001027e055809f0055340e960927899fb1dcc0f094dc99f71a3434985cb207d207e349805d26ba207a67bc0bd0096005a679d15919df101c128467980de057495d460b8cf20e0433d86710c1533a6031925a99cf1b9c386487380b221ca671c6e70d92108a66fc73f0eb9051e85a8fbb028e3ce23f0c15308f209120e6c17707820dfc3f081cc92a736444a98d0e99bb1e7c39a4547894a03ec2a34c5d8af618ac2d54b418c42196258bc62d2c0a191a543c4df26cd005e00b915a94b7005c5434923802e248a51fc0172c510ee600b83b8947b005c927494f802e253a51ac0171b3928be00b95fa9403005c9b249db802e577a4d7c017271d266e00b94109313005c936494b802e544247ac0172619232600b9592915f005caca4883802e53fa438c01721ed20d600b93a49033005ca7640bb802e02ea3bcc0171de51c8e00b8f5e8e37005ca5946eb802e52f236fc01725a11afe00b925c8d6b005c9cb46af802e2c5a351c01722e11a6600b8d868d17005ca3c465f802e296a308c01727b1182e00b90f08b6b005c38d45a3802e3e4a2d0c01728b512fe00b94648937005c9e44493802e46ca23ec0172461108e00b868a8057005c01543d78d72017434a803307ae4b6c211809107da43849ad44238d2a49421ebc6b90d2a4bb2193c43d08f90c0e02e8835064d0a3e1b1833e844b051c90c406782f2087c2dc948500fe495c2308dcd23b6019a0ddc1510605019e10f8f8680cb019470b877d044a06ec6fe806700ca385c00182c11bb61dfc20e841707c6379470584931bea01ec27b8ce302c24ffc95d8daf0fc63612112cdfd00ce019470b877f14021df46ed8de51aa64c2c70841bb80ce01946fe8e170376000c6ed8dd71bca354c34a806311ea08920ddc067000606ec16242258efa38420ddc06700060b0403780650006103c20e816125760ec46eb8de51b0a0e646304067800606ec16481bb09360f5c70b8dfd00ca0a3c211841700e6089411080af097e168c1318066844b06ec24d83d71c2e37f4032828f044a12fc2d045a393b6377a2d0c0031be2375c7028df51b5e1a540348e6a897f105c308807307ae385c6fe8065051e186c2118561097e057413144bf802e000c21081bb081e385c3c68725061a1e2c912849b1bfa0194147860925e626245ff84bf0b463462112c28f0006108430d840f0c220894392830d0ac216844c48c048b47000c2d190431d923b9c99586b7239616d22d1c003081e1074295852d1a7e3a6c71883b31e0a0e6c5ee44bf9cfe39d42968d24844b01cc1478275000608942d084bf1a4a387473880390d2a499446691c305061dfc5a044bf844a12fc36e88cd1336470c2d0840f0c12473469491f31a26011412891ec8b43010c87944bf80063b5471a8e9f0d2a499446691c3265647cc6a18da900861ad2112ce050dba37c446591ff1192354a0ddc2bb097e126c70b8dfd00ca0a3c3bf8b07044a20640dd42258006107420783b1044a36bc5778ce303fe36120ddc00303763a347138ed71db2366c6ba8e52837728040019265119a232c8e191ff0376339c67791f319b912fe70b80650006103c20e82bb097e1dfc1d944bf9c2e37f403283d7097e1dfc14780031be2375c6f58cdf0d4112fe1478417083a014c2588671097e476400d817923761df41f244bf800607f46f88dd7147e338a24dce171bfa019414784939be213746fa43df8af624da1ebc7211c2e37f4032941f051f105c20e86d11b860f6c2db83e5235e1c841474337809212b2147c77f083a) (ReplayFast.packedGroup 6 0x213c84f46898e96217c69a83b687c306b434493d301a6110c203896304ea00740138279128e26ac1f789e307c207cc31a8653802a00743cf92df28ee0d741ba89bf125a02dca3d85ed0df6194c50d49398766203c1d846898d1217bc8428a311452174c9388a088d1306b44b1867f04ea0074013868904f225043bb80d3080e110c1f081f31356255406e8939143525560698443002a008c49c81091ee12506013801d128207dc51889e326e6251a4a0c27506b20f9a49cc635002a009c1398621168219543bf8ab292670fac48cc42f1d321e52459c6f12b3521fe4aa8f7d12823dac1748f6e87f709f41fd919090970dec8c847b38c5a47a23bdc34708dd1a7e21695172a191a162ef86488b0f265c49c83ef13250f8e3168792875b4694687439989d243d2152c7a326f906b69eb93d30cee00540138689035a1d7415289d7073206540c7896087333f9c3aa8a2886b309d400e802704f207cc82081f6854b4f4c4a3429f86f6466a13ed3cf04d345ac73d42478c5e06fc4fb413f8116534a088c5e11b8d043e219956881a70054013827904e606bc1d84095827a09d400a801d04f209cc01183bd01a602543a592df021e04441f0813f147e0edc080821d1ed63db405b84d10d3e3dec36e82a5119a00047f9413f821e275a088c10f012a1d2c1398a6513ad043e96f809501a604f400a802704e60e3c08780b5022204fc123840703661252123c27504f21dcc1f1413f827a09cc069809502224b7c087874b016a00541c780270366008c00a81050a2e0404312823504ea0074013868904f22c1c24a840707c207cc31d858682233dac1cd8f70821f04f400e827504f24b7c00a80b71a8a025408790f903c20d64139874b19d604f4abe813f0222044c4bb897f0ba625ea088c9b71376174c4dc410f84ea09e496f813d002a007405b8d45012a19fc134827324b255f409f82470226043c4c592b7099e26ec088839b04fa41547ff908103863862088c2730221091e1398095027a09d413c92592afa0f8422c844b25be25a44b9896d256e091c1cd8110848f40f46f08a2d1b0504fe7d4839b1f45025613a8273058a0254069813f027a19fc33b8275002a00743448023016e0a7c1238229256e4a6426783990202069c3ae43999eda3dc47bc8f751eca3dec7b984ed1181091e04a813d002a007405b81fd077a034c123846108be101c33f827904e608740f083b1099e0eb424a8f711ec23dd47b583991095125600a802302023f1c08243ad827a55f413a827320aa40e47d283ad1fad0a7e13a80150ef643e41f34095827e091c2308275003a009c96f80b51b1a04f4123845f077a118496f80b509a255f413a8273012a415481c905d20be3e943e486dd1fae232c3d991ff0a0200ec82c4095827a091c22f83bd08c24b7c268957d012a140414f92a121490a7e35c86dd1196457495392db00c63eb204ac3bd01a6091c230845f027a49c496f80b509a255f400a8023012a1ae436e88cb22ba4b6c0318f5d1f5604142909198812b00540138273077a421c85c90471f66426434280631342205c04a829f218e044c3b9849513011ece268887f00c61ecc283487f84ea005401382732072417c82b89a102e11ece13986b925b6457446586d91f8633ea1d6c3990f65091e09f80d3027a09d400a827704f2008c1de83e307c2091c0808d191a2e10947b882731ed600543bd8f7925be3dec3e48f61075a087493947c9873247cc10790fc848f09d413c83e1027a19dc00a8277003a1a2401183bd25be091c4ed875c8d0b421c85c90472132412c7f1424784ea005400e8273004618242078dd71bb637f412792d30d2a1ae410e8521016e13441529199151e14046f5413f81a604f400a8277003a09e413980231efe38248468e0b209a040409f8a3f0f9241e43428425048e3f9c1cc898f069a271a342c27520c6118422f957d0d0a3ee23e4c023002a007409e80d31efe0404705827520c609cc826908d1c1209dc13c83bd06ba1f242308d4525be431421280b70d72091c26890131fcd1f2613a906304e64134abe8fb900c6431434a86b910fe1b5a3d9c96f022626c2342c919063a26d209fc2351b7d034e09f813d0d0a0954abe80d301925832342c9850c7645843e480d501a603243d9868512c51ece13987b31bb104fe3e480d501b2034c0648265027e261450d89fd069a11444b1862504a211144eb88b31a5e28a2459c79b0f3a23c451c47c981a604f41ac898b0f9211844b4957d02263ea23e4c27501a64154139903d04f20ef41f183e10f9220248e1915d119a4a9c84092bf09a24d8c84347c98072021c843435986ba51da09fc35928ed034e4d580c9002a09dc013827904e6036406a8a0f1166034c3e4895d13960bb46eb8425027e410c2a4814d1e4a1a140d7850512663fd47ea49cb8192005413b802704f23804212813f215e15240a68f350d0a06bc28289331fca083c85d495d827a005400e80b725bd25564a0904905ce41d24a0c2ed05d640ea3e4cdd505da37fa342c015004e189447e413f92ba2504222844113960fc44f640d3941e22cc09f827504f20f841f18b9725be04f400a801d016e0354342867f0cee09d4344827328ee0d741b987270e561c344aa80d320723e8c35c87c928ce140481f4955827a1a1433f86770d1243247d987c925ee))) (q (ReplayFast.packedGroup 6 0x134401880531c1e08440dd907b056e0cc482791af0d2a00cc1de936b21a6257c06f90cd1cde1b747c088cd11a6470c3e382830d9a0e3c80381791d15037e354868b0a7a14ec2ab873e807300c494c90d3211e00e479c92ef209e00cc38b91c3119a0582033c2b9209d00e601c80312532434c847869100a60aec3d692ef277641ec290904f219a0ba41cd827f101a470c46c88cd0dfa199436b403980624a64869908f0d224194977904f007257f41eb90071e72087406f40398062058c977904f20ca423c94c90d300723ce42728033214e1c5c0338809200e45743e74039a0ca00c40b1908f0446037c80387cf102e470c01c40df80a612c433b817900e2037c01540398062058c111906525de413c559907b00a6423c94c90d300720a0405b416380624a643c24039857a058c8278f8100721c5a06fc0530f5a00f637f91ec806300f418190a7211e037c8638fe909a2141479c805f00610c0e06f84ff007b00f4977904e807b00f484790c7201a3fa20ffc2bb20c900f684780df007a41ec8638fe90d6e1ae435990a720ca433c27f82b71b9a370c15d8331209e401c2ce8f39235e47cc02d81ff02e60ef41f442e7811a42d2140c075216a137485340dfa11e0a0485390c72182037c79c84f9007a41ec7f482e7209e0f5c80987c920ca1acc1de90cf066246ba173d0c72182037c79c84f9007a41ec7f482b720ca4c042a742819fd2430406f8f39218e13e402f908f006348b401840dfa182037c8278281007a41ec8638fe90576419480a908e8503431c27990b481bf00f415e907a807b0a0485390c7216a137486380df06064a2c86986910502429c35b86d91196037c01e904f05020b9c853430381be0a04853803d209e431c86084e10dba232c173c2b9062a4192140c0df007a4f7482740df9e72431c06f87c711a605869aa90b481bf431c7f490b509ee05441408092807b037c7dd90c71fd200f40b082e7119a470c8f9908e85cf3ce4863830305ce429a181cf39218e0c0c2ad834e860713dc85a42e789ca21da0b0d0c702c2470c46682e7060619e48534303a19a431c2ad830285cf1a5435290b51cc6172c8534161a656021c3338f8105c243342a0928281bf431c0b0904f0d2a037c1738f390a02429c85a803b2522398a173c0df09a2058482790c71fd200f402c814510e6488417387c50f8e3e0486691c311a61a942a0808705c2339c1a7d2c9219d037e0b0904f156641948638fe9007a0d3c18b8321219e037c8668667238623342868f39028a0b9a286cfe9007a431c7cb908f077a19e4853850d260a401c869820126d519e634a8a248a1b423c8638fe91b9a1f2486042e7a18e05848278fe9007a199c40887c715664194439899f1c3e13e480390a71b9a430206fc161209e431c34a83450d4a48bc7c0814101720b9c06f8521095e0124164434f8a1a3e0491790cd0cce0ba44068833172e0d3a181c9d3219d05861818f3905720c0c79c90c720ca4b3440e887d27ba0582181d0c71fd20894140c20b211d089697784d1037642d20b0d0a7007642d20afc4df0449013e559907b02c23e04027815f05023ce418184d109e6430494590f90cf233ac847430380de2acc83d815f009e1ae434a86d9119a232c8e1915d062a429c28080b7211e47cc8768c5c850313dc1eb908e82c304345598e0d02c23ce402e84f7029a29f418141618d721a54559907b00de058414090a709ba33a428290c1016a423c4609013200e3fa40bc868299d3012405b908f19d2430494590f9257633ae86990070fc63fa2674c6b91182404c62e428180922acc83d816100de1ae434a855b0a02433c05b8281219a423c352920d218213cc80995fd18bb3fa410e90069753156c8674b97829242d2583d0b5060a431a19ec33d21692bf62ad8fba8e271c4c7314ab3868a4fba547c2bd05720c2483d9065250633a47dd4a2d8d6613a498e88cd23521a4c1cc8e1b000200d48278f39057a0ae483d88f720c9283e7f487df119927b667b8fe893971db41c483e48dc30d5c8c1469b84c2097c3018cee850314b434d828124c21b824e3c3672769083611c849b04190f861f08e42937f04340dc8d309377061457e890c937310b48f046aba8564ca435549b7821a5332101c42d10ba217c8a987f32282080c8b649b5920a52fa1e8c42907a121c622f88709357174462e45478c4a151a48dc4291235128621e8d3c807f00fc25049a18c5a3a9a4bdc36f12f5265e31c8d5e8043004c010403b89ba00ea210c41308410096207802493271c0c76e449386b6124a1e8c3eb07a121c6a1f8870906b117c41a40bb8c6e02ea4c5d6111751248e2228922929f1de44a7441b883658b243dc42910f50e461fb83908dd710e475b46af84f21baa210c4210d5d1d261c48748930b18dcaa2498188a2007a1eac2d307a925fe6cf864892f703dca5749778ade25124b7c4471b81037e01c80df23f90c7e6e28fc91f6e0c7c7d2496d88a2560c733496987d60decad04961885a11443168dd308ea050c9d3495d885a525a4abc95701aa264a4aac43319b5251e2618d02928310b423a885f0fe60912411c5d12c01194e21d9497073e53ca2f3c18f10450f863f988bb1aad06b62eb8d3681a706b42f380d3088626ac2f383e10c62194c4b14689885a11d434494f28bcf0f842f3926e909f) (q (ReplayFast.packedGroup 6 0x2dc4f489f503e6022ca81405b80b60176311804e80b74f4c49689591276005400e802724e202dc4f4808b035e551c4f84059888a069c24a93f8809f18d473040418f3a353a01ec209040a3cc201cc2a92b5d00d639a86e70e6d00c6099812d00562624291402f86ba00b616380470581001e03080b90f5d00068638007213a000427490b48003431c980908f000e0004016850b216a00bc83d909d1e7200d486386930e7215cc7dd900700720174832827500620adc867904f0d6628b429586d91f02233467b91c323e63fa201cc02d000e000428585111e72423c84e90c70ae6401c2dc8035216a1ce47dd8091011a07f41058f8106b227b2017c0011e72001c84e8035007a234c3e388731f7623348d4802f20ca09d486390b502a2405c04780931f02016c803908f19ee00e201dca13102500c602c8afc805f001c84e80011e7200d486386930679000685a8001219a013c83d802f20ca2acc827804704e6431c35c8007213a519c01883051f02429c7dd815d017a127c18480752506497c2a189228003431c01790650d72013c83d8007213a1a4c36c8fd1119a232c7dd91a9062a429c85a8a53000223dc5d4402f809e41ec003909d216a00bc86685290f6e019a017d0c7005a00bc35b90a70a06430435990cf000e427437386dd119a46a48e182b9209e010470d87d12416148417094ab21a500be02f802d000e427486386930db243d4465852123fe42d42949467219a3e040178503214e00ec7dd8fc525060c24827402f800e4274863805f0d261b6485a94671f0243d446691a92386148401690c1054238b48698fe9005e413c05a87d105c2010c43a80b30671017e003909d0082019a027c007213a431c349804f219a42d4294805f0732010415e904e80bf431c35c81fe809f013c39390ce809f001c84e82bd209e431c34986b3216a519c7c08fc51f760a8c0ff402d805a3ce48638007213a017c0278f95214d017e98090c6809f42d48478007213a00b479c8035218e1a4c39c85731f76401c2ad90cf0d661b6c3d488cd1f0246a402790c126ae39e47f4906504ea33da027c02d1e72431c003909d0b720f6c6e1867f20ca33dc40f803984163fa2016d0c70072429c35b802d20ca001c84e82b9209e423c027898d2026283a027d00700d2431c0038e5f213900e6027803920f600b48328dc3218e383c70882b9209e423c02f8f8100e2433c2a885b302e2001c84e8041218e1a4c8e191f305063fa41c78223049206c2038d0c7000e427435992cb1f8a232c7dd88df06421c5202fc007213a1b0c85a404fa182001c84e802d20ca0ae4827908f20963fa4863803920f652dc6e1804f0fbe05c2027c007213a430415c904f211e4da486990c700821a4c2e38581007a23348e18667050643341c795aa807b1b748634039805a07fa019c387281100b601690a7216a00c68638007213a1a4c389402d8062413c15e907b006600b47dd4033800e2c1c84e402d8062413c01690cd057a41ec86386b9000e4274349855b219e23dc9658001119643d48ae8521151e3e04a3390b4805b00c4827804704e6431c35c8007213a1a4c36c88cd119646a48ae802d1f020af483d908f259a1f3c7dd900702ba33dc87c8fe910d24302018d0c7006623340184033a18e001c84e80412386021c8d48d3900661bec8664033956641ec86386b9000e42743498727219e42d467282a31f023f147dd4031800e3f0484e402f800e427424e8e2d0a5214ac7f490cd10163e02003d0c70066413c0038f39007242d428290c109a200bc85386b7006200f446591ff1f1e00ec8038fbb009e419413a82bb19ee41ec4928f80807b00cc8278695007213440179265214d00ce01c80071e7200c401990d312be09ac1d7914b016a06c2019c03909a200bc85386b7000e3ce428290c10066401c45a8f8e8067001c79c803305724192019c0071e7200e40188179043a46ac869869100e213440178683214d00be0038f390a0200e48634007a18e00f48328007214e00e42688083216a00cc827802f00f201f48478fbb028e401c01d921719e900ce01e9065000e429c35b803302be3eec03c80df1a8241ea01ec6b900721344018908f007a0f5c83d904f04e6052c02f8f81060209ac869869121d257f4465900723fe33dc2688083028e48a404990a7042213fc860414b8d7200e426880310f861f1c8ae88d30f9e43a480390d302f2257c135914b0369017e02e84d105cd00f68478083068a00f47c082c70072134400390a700be4884827802f00fa401c1028224807b052c01e80078102001a0a5c34501060b1a01ed0a7211e00f4017807d02c100f61a28e5c805f037c83d8007214e1adc13a803909a2423c01e8f81005e052c90c403da14e00f40b0d007040a1adc01c84d1149a42d486689eb150d00f6018805302f200ac0b090c1043e00f49944161810600e42e7850e81bf001c85386b704ea00e426880311c1e037c86786cb06620adc8278033216a057c7dd8161027a05347c08cf704c60ad492241618066254206fc007214e017c85a8e6b0d7a1a3c7c08a4d2199001e13a803909a200c427f90c1216a037c86786b302c241ec15b904f00663f0c46987c70e723eec84782110d9a001c8038cf71f01058601c90b509fe430426881bb0422423a06fd08f007242d427f90c104ea) (ReplayFast.packedGroup 6 0x15ce27f84ac8a1b18bc119805d090e1234245850d27f235cc06488530cca15cc44289030ebe06e40e386990db61b2c4d386b5142d1b6e243848b13321ad44f746999c5e4df44ee947f1329143631782330a1a501c36d450d80ba288c28689d087ff0f9431283ff27d603d48b48d4b2b3e067c34c86a3030a1b744ba879d0dcd1a6612884070e2e097c67981d70d32089238bc1230e2d1c6ea2786cd0e2f047401546e7891a25f449b89708dbb18ac36dc2330d961b6a1ffc3ff07c91b2e3ce86ca87ff24bc351862b0dba1b9c4be8fed2296567c4e789a5086a0ffc36f89f287ff1234245879d069a3e241ff91e08dcf1a8c36e862b22963fb4acf86e70e27121c24487130a1a1d546f38df71bda381c354932e8e27272436f89708dcf1234245879d0d66182c7c488c513220ffc433801e8dbf11740d746dd8d4608cc31586250ae6071c7f6848b091a20dc45d86b30c921e6c36d84411e764d1c4ef81850cad1b6e4f9850d13911b66231816304bd01c61a680708a1b121c246848b0eaa143232bc487091a122c32b43e587ca2522366c12328911b2e246848b04663e22361c44127e91afe21786be87cb0f9451546bf891a122c4bf83ff1f111af6297897c8d73110444a46b58df614da359c79d0c911a8e02e8a3a8d33183c1f4469580ea247c2e5453b8f421282297c45d010e4d1a1f2c53b12ca017451d898707ca1e7472689fe87cb017451d862b091a122430583e51a6e27643af88b9114a16ac0dc81c11dd227921f2c48d091216a48d38d3680bb1a541f286b90d66017451589650c46467c9a380c9030a1a64243848d091614ba34aca2b24e21af435143e58d46017434a86bf0c5e1b0c0e389e508b206e411886b91e76102435a83e48d8708c42b946bf945649c435ec5d314151a564c386b90d660174515845d1d663554a008a1d125e276406b869526f24e0235cc7a300b91ace02e87a324e2282c35988f08d6b1d7c33246b38c422874351856d00ba28ac4978d55130e14ec51089488d471a44519405d80ba27fa34cceb31439199624684890cc914be299852f0b291a56243848b01ae14ca348c5e524dd1a0e243848b26ee479a33fc6230ca915ce24684890ae519e604587ec80b7016c88e46778f363aca333c79f1d65194e3d6934914bd182e243848d279e1d549084243a12e0cdc798405da4de173c2f28a3300ba261c121865280bb182c02e89648ccb124c9a54657a1ce1652284c04900ea02da121c62f0a12090c96346538bde2522308c19f0491182e51585cf0bde16844a445b5885a0fc496e8e428b470fbc34f45a1890e12340c888ad2a19161e1c08a148aef130c19493171a6216042c187450376129c0b845738926229c2d545579b6a25222a7d1e70df6242c44585368a87121c2468191115a36522a0c6350c46196229dc62f0466123424585d5106e14ea29ec233091a122c300880704b514ee45385088a570d2c0e545298162059a291c0b5045914369c488568a13123424481bf0b55141614482c8897f0e04a9e810121fd0e1e3a589051b4901361698409070e0c34370804d005512766678b7f2ade31c224dd1a512a912561b4828529bd124e245848d106d108e2ef93cf126e24342fa841791421a12207c44701e61b821f4c2e910f2031a1ebc19f05d10efe1a88d48877318d41318812873318b45e540238f3a008a0bec63b0a2e18940b8817d082e103c4098017049d05f611a817d0c3d0d666ca85df19e10d3e1a591e2867b036416683490f761baa198cdab18bd0c862238250862b17bc32b428385060c54563819b16110c560c7819516d10a0e5a58aef0322316a018d4c70505005600a8030841b00541064309802a33da04fc015013d0c1600a8ce28607005430542e9802a1422078c01501e10b9e00a8576802f005400b42a3802a296a150c01512450a0600a83b884ff00544a74279802a1d0a13bc015145d09d600a89ae84e700544cd4263802a2622124c0151295089600a88f484470054464421f802a22ba10ec015110507fe00a883483e7005440c40bb802a02ea0ddc0150ef106d600a8722835f005438d4179802a1b7a0b8c0150d7d058e00a86b482c30054351415f802a1a620a5c0150c21051e00a85b4820300542d140df802a1682069c015097d025600a849a812700542494091802a108a015c0150055023e2bd9210811b092c1268407010f180c4094015802a51da03ec4451a2101c6214896c802b0dd400a406781ba51cc712405f81ea189431d812919e5016607a946c804f1e746e740238c5a367200ac373002900769cd93ce802b27f41b4892d012a017c13980270f3a41441a28015004600744b181011f06255c22686530d12275a00ec35d125a025402f80270f3a09d48338e171c26280c217834500ce0164848801d1362271422782cd23ae0efc903401d802a09dc00e827904e6008c2228a010766112caf44059931e01642c3909080cf0d74496809500be09cc013879d20a20d1484883eb07364ef44d94027804e28e202fc027147227f4395872904ea09cc02f90ad215e42c482d90430d721a5491186d680bf24b421787290f360d142b7857106d202545048a1b13c6145c2268fa1145228c431585d123c1016e197886108ed009e01393d701a5009e9e9892d24de016c4b9893b002a007401392710bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec48688bb262a06dc515454f8a9e1a8a2abc66d0d45121e351862b146511ee51586bf00121a8c118848d091611ec44c88a310a61fec315862d1b2a28cc2ab898688f71a8c35f879b001208c4246848b08f6276421e94711382121c3008807280e34f449783e3130d121e3cd86a30c5a34f44c3447b94561a8c23d84870bba153c3a58ffb14151afe4ff879d0d4511ee004955303361fd444e847a8d7b1dbc3b580908b431a8c00485df0b411ad616c826283e706ec0f946ab8e964f0234dc42d038e18bc596452b889e14aa243c009090e12340cd85988d07130c28b8d5080bb067c10e400980ba002451d45478c4a08d428b86371b4e151c30f8121024a160c0154669815256a432bc09d0055190639088708c7f18e406f826684d309a4acd4009801225922b9c4cd060303a407d802a80130024180854f9292177c515453d8412588a299c62d085e1e74228864b08ea052412e4301945600242ee83010a6627fc5208a0a8a670024180866d0b9e14cc4ff8db5130e08a468a862d0372279422a853c8a671d2c3418521090e12342458185034e257c2cc8de71132227442989090c824f3c4ec430180121e7421786830a42173c1808795279e1d2c2c789d9034e1aaa180c683090e1234481890912162274445854f135a111c18093f9049619a44ec4301890e122c06480f3060214ca2a7c5d114661774505879d08ce1a0c2e7848d09161b9c2b992c3019218fc49793f910a6153c05886568d07173c243848d0d061e7450e8a2b1fda17744ec8a0b0eaa4f3c484889d0b32061489f46838cda173c50e89ff14561894acf91a10bba4d1c0748a0b033e027ca0b802a8cdb28cc2e88a2a8cd306143aa8598898b13140694227817a089ca478043005519960d381fb27f20ba40ef8097044d195e243848d046625c49e78755121222742cc8185045d153e2a7944d034a067c38b460bab2e141c2d5c4a3037515ce37d868282fb04bc0be454f83b6512ca26808d0822101c091824f2baa0ba2286c2af012111ee243848d0b290c062b7892e83933fc40b8400ba36214ba004c00912ca28cc0e48a1d00ba28ec005892f0ade121c246848b0a1a03242998889110e222c44e88bb121614bc4ff8441145616542c981850e961d544ec83b7076a104423f847b0f360c048f389ac8a5f1e74326450d801624bc02e8a3b0a1a06141258fbd088e27fc4d6879d2585143602e8a3b001624bc2b78487091a122c29785311112227428645378f3a566a297c05d1476121c24686f10df626b422386e1138228ac2ca88991146454c43383e3130e12244ff879d222d12263d0836d1ec5002e02e8a3b090e1234245800b13fe35544c382330c5a215442b888b113a12247de81850a1b16545154489890e122c06480f30a6e1bec4d6400b80ba28ec3ce800b130e3924a2983a713ca28ac30589d907ca25241f7805d1476002c4c38e7d0df626b4094841f86de36021f2c1db0bd6069c11442a3a3ce0d1cad241c9801228cc4b28a2b03921d544ec83e513fe1e8415143e597ae111402e8a3b0016261c7f6894907fe0f94688892e87ff160c0f281a326810f9602e8a3b0016261c31c848709120f94431888109f6282c261817120090f9602e8a3b0f3a445c68389c113ca058c6b342a380ba28ec246848b27d651c4497841f1382261c119862d26760f8a0e4ca2b00ba28ec243848d0b26226444e9153121236944ff844127d624bc0e4914b135a10e43cc86f10e6e0d844e083e3130e07766da86ff11560a8a0e4c79b084e452c4d6400b8c5a1b2a004c96507ca0ffc28681dd0d4607f44ff862b0cda002c004848d0cd21224365879d0d661afc45c88a50b5216ac1e481c90fca23e43b241dd80ba28ec0ee8fbd0a9e24bc50e862b1f7a0324243848d0912122c2b78533110a222444388a510a6227445d89ab0466164c32281b90e961d543cd852f2a6a25c22a7c62b0192121c2468489091624a4508856f0a66221445288530b5608cc0dc86bc83bb06140d281a703ba28ac351862b08ce195c119871283bb017451d81a703ba06940c28487091a1224245862b0a9e27cc3ce8f891bee379c2b98dec8a9f18ac243848d0b2a226c45d86dd0c1619142b7892083bb017450b89ef14221ce44e641d383a60774174450d87ca0ffc2868665033e06940c28487091a122c51585951132227c45188a51116210c34d80c901e6153c4bc86b512d5153e07980e10192017438b8225268a153c36d8723142d1a6e0d3819f034a061402e869b1306274438d860b0eaa27843cd8969083e27e234dc19f034a12244d581b9130e1a6638b869a8ccb017424684890d32288c4be8a110c5619947de824b011a27cc22381b90f3a26942d588a923cd199607680e10cca153a34cc05d0d32285c4c1874501da0384391866513f11d1602e8487091a4fe412589d1088e1d544d387438b26483c6f4472380ba121c24580c901da03840798225134e361437d89bd0a6e3a84a1346998d3218ac24684890a9e4fe412584470e46229c2d581b9011a25d44b887398f3a182a391c487091a226c48285930eaa27344e489910f3a479a2a7c0c901da0384079854f044a361a373c48709161bec29b888b1216479c36ec79d13fd153e243848b12ea25ac4bc879d0a9d1a667de80ed01c2261c332c2250a5d14361f283ff0a19) (q (ReplayFast.packedGroup 6 0x11d42b7885d22a62f3c66387a904ba3fb40a1893116f90efe13283be8f5331bc3aa8ccc877f33443e7842f00122afc3ce8833077e53cc23a87a9017e1edc439887b10f11ea6217879d077e11d442e9153017e478c1ca914b10e609743d48143126121ce5938e5b179120ce55f8833103e22143ce866710e521ee3ce8fed10e520ce419881f16fa220c43d8b7c90671e74419885f120a369466680870eaa31ba444c4472b691ede3ce87b6910b2df43ce8d47182d220e3ce8ccd2ade31ba43dc79d03960104378842f08ea217ca4b8185198e53cc3a584430fe6343c0649495290236641c1838525e606ec0b8930690f32e843aa8bc8845f1dfc11744a5835e1294055851090ef039c3028249044a060a43ac8e519491bae6b2864a8d471fcc8a8467786d255fa333c63b2b3e18940be93330d4633ca25fc443046e0e040ec8461289e4d3c13b84be85ff487ca1d42fb85f60bfc21243278f3e1cda0abc285064d002658c80310dd619dc01882f30012199c0ab8c17157e0d3432989fb10be241445987210f3e1cb2375c66705e62afc0188cc7182e0d3437d80d9157e49c466686eb198121ce66392c3182d21c62268c948fdb1e2c8ee4667806200241ab88548ca711445e7415784ca00260048667006100261798abf0062194c0ab87ed0fee209c6638c47106a305a003c009000d21a60048952801b002400647a780121e9a3d5c009118d1d8e00487aa8e6700243b1415780620bcc3298abf0f3e1ccc9388cc702ae2f5461a8c3f069a1bec06c86eb8ada126444787e482af0d2c60b8bcf19821bec06c856d02ad194e32986eb157d1be616a82628dd7331c62394990fe6217c3fb87d701ae1e7c217844f069616d43f2846f18de33041f785ed0dd61e1c9758c950eb61dc413f4653998e21a455f9271199a311c5e78b7d1982126408984470ca6022c2b686f890d31e7c399c54116f91c8e3a5949a877f11442278b9485e72c641df82f319651b6e38487328cbb1cdc378815f1f19155e1b6956a85e700c436d803116fa0bcc1b0885485e7331c3d28abf1a12035c3f887f70ff6454c413890f0cba155c17981cf182e37a43a588350dd630d41208c3e8dd717b43c442f3992a311c22a82f28aaf34243fb8827172a2f241208bbd0bda155c5c587230dd5155e1b685568cbb1e9422e84a10cba041c0d88f61031e064463448578eaa561a42ac72119b920d61a486eb859a1baa406c7590eb606ea120c0d70ada178412047e58116563a3e9c19114091ed624b859a8df33f34a7a8f4488371ed4082924126450f4624b859282af044c0ab87d30faa454c443938b0f250efe9eb80308773131c8024089888a0ee2018ccd1163220341df8abf0fca00c42b7808907a10f561ab83d487a32afc1e8879d0c761be4419885f10ca209444d89051142311c312879d2b361bc49f2849725e603246d2874b0a2e0d3421782cd05de09ec3128ccd0bbe4f3c342841b18dd20ce88b8c468df30e5455f43d1872a452c60b43958ade331a018c79d157e0f449618031011323946634031869a1e74961842f188e331c2279117059a1894a7991e30082217442f886310ca17e437886f9104a1f5c450885125e6193439d80c90bbe056c1778089072a00c21e8c3d1236e305a1e8c79d157e311c88b886511421f44326432387e221ec1e8820706463f6220dc5f5088a106ca6d8594903f113c62348178df60364485890d1116228447d85348fcb1f94659412d86ae0b4c2238463046e3aec7cd94d1028e0d046d48133025a205c8b7481d82c6550240cc51f29c5205e30482a0901b2c643f28abf101a0efa408c44f021d20365be826508761de46598809188e113ca4b880b83223332404c34b188d1f963f28265077d1fb6a1d8d0918111f961df918908ba1ae455f87a1188e2df460b834908760b346a986f106e61cda3efc7a10fbd1dde21e88948d9f1e847b1440188021b3c15387768fbf0db48e343bf877e33423e4c3ef24550efe58c8abf280a1f245e787790f9e02fc3ef83570e420efc2b78fbf198d0efe169864b2bca22e40869153077e35ac64a47df885e114460b834d23c21f462ef8ccc8f9f501465947c9957e02fc3bc87c5179d1f1e21780228f8b32cc3dbc42f0f6d1f0e49889610f7705040a795e48f6f311c6ce8cb28f5f0d34af847a996c2008c5a247798f3a32ca3a2d18b11751ce61c08d988e472e2c1a48b948773188c80d824f009611841dc80bd23c91c6e0a5804c810f3fc48b493f9034e18140738225010e10440c1824886331ffc400882110920c62389c4950f0d1b9e37d80668dbb110c142838112711b6e3d18eb28d97573c48643158f3e0c5235fc2852af51a8e07482248cdb051c1a045a1868e475a2abc7a112561cdc97587350d8e052a2a7c45b0f4246b2246c7f1120637cc66b448b86a6435a243c7a31e7511ee17495b28013121c515848d0c76002424589ff085a11ec2d0894926a2076c2f595c7138224bc227852b1a8e0d2c23a9497143a26b442f818503361c243f989d9048a539c064949504564bcc2a4827f0c0a172c6b045438fe222e44818d0f2976192a249c2852859123624989868917150c24989871b6a121e243847b00121a8c118848d0916155c7c445438a9e00244a485431455124e351862d08f60024118848d091610ec30088390926) (ReplayFast.packedGroup 6 0x42e45578a7b14aa29846d28aa511de1dcc00042678bd2002c4a78d67155e29544568aa529ce099c22683ef0ede246473e874b0de2237ca6692691129099e2f4826711f2111c49d95ad04a5099e4cb8639088e099c2e4943d1296104c26481b304a6031c139494f80160724211494b8c0a4372211ca55157a2a740ca8a55157a108c54e470b85264e7ca1147038e161c0c04848fb91f600aa456c8ad14a9252600194f0927b1704a19493b8356225247cc0e711f124e64928afb07d62bd244ac1eb03ca225249bd3cf162924c688b8c1e925f05c42c1928d0651226644c8af4925b132c3b785c89253178c2ef8cbe924b0fbc1f88c4c9247065421147db8c9a1f6c0ad49218bba193248fc003062523ee23e933691f303e406f48f78c2e308403245c78b0255cc2e348cb8ae2586a303c607018d223e94685cc8e67130c28746efa2ae0ca2363c1e121bd14ce481890d121e454c45088670a651b163b981e128310d3e214834e8bf310a468f453d83be232a0d9c0e70d8d008e2b890b68017002c2fc86c50366539c228862d229608d4011888f117223148a9886722820f8c8f4825d03720434399853d0bd21bbc418d4e711be1dbc38e883091bf052c549827e8e6730f40b08c8a8a7b15bc29e4023961e10bc2b780231b26579457683451d761c84086941304fd06ce8a581b308a218b42978637111e22e445f88c50e66454c44088670bd245048f48e7b037231346368c6718c21dcc32b84b50b99223e342864b0ade3312399c4510c5a22e4462915310ce45048f48e7b03724bfc626452f961e2bd42978b148d8b18b48a58235160a32a42b7864b117222ec8a9890507c647a46178c7b02c219a662b93cf195d14f629e90aa8367111c30285830642093c07c81b28caf126427d45f9801617e445a85eb2296195c2b8856f18ce331465c8755098624cc67e8c8a8caf10bc01188890c5a192c45c88bb118a454c48288672282588c0dc88c9045a19a460f8d3f0cad19a69e783eb1886324469f86688bf322d4005862d2296315c6548caf0a5f15bc47b43a399464f3c628400b8a5e0e8c005914b046a2b645e3856f1796177c32688bb118a241443393cf1a0e445c5d28bab02c22e62297c3a300162eda0b1c5e92155002e3629453229614bc0058ff118da319c57a8c4d0bbe24f2005d14b02c608746368c67183e2bd488b85df0ade002a297d4532296111c19182d302c603e41258051111d0c8e214859d074e226473d885d10ca228413e8c43198a289c648826912660d2c2b7837b0dee1bcc3a7864b0a5e17e42f18851197e0c8c2618733215a1adc850489995da2c5457d834b2b4d223e1a8830a8d8b514c5828caf18f6212c44c8c56843b18e41ff81c9043a223c209905308f9058e31c846322b2204c0f28162874722d443d88df05a617ac4448bb717962e9421793cf0eaa0d5c4848933107e2eac3b9845f2b721b141d18d1491ef336432548df974a2edc5cc8bcb089e0d2c46f48f58eaa2f0246fc75529e523663aa8918919b13342e445ad8ad616b21d1c3790745232e0ea802a8747111c0c2819f074600ac13d80e7061523260ea819f045122d67f888b4918f11f421248c1818a077c98b48b5834e07ec9fc88af81ce00ac0ef85eb045122b655e8aa510962a72454ca9f1532212e1f6884a91330ffc7f8821d02e207ac44ac0df08fa2062447c81901bd07261ff81c8910b1e7455748838bd62224a2681db29ba265c93b807b0c0a00ac05e832090f7222402ec1db00ba52e243cc4471ff921d60ed85eb045a02a41b485eb289a076c31c812f0492160c72785c5043e270a3dec62d0f7a0f8a007c01b001e06ca419c7d116311fa62cd87e9027d20262ee84990c8e36e429c47c593260242389c0d712611b1e07c802a880309945e743bf85b2529c51f4141850a0e0442d85c121aa53ac16a81a3005500261df834500122afc0a086c7252e0d1438985ef0f3e100497587890eb6051c39a47af88be4fc2200d2eb0f1210043c347138f5e21ea154c2a9013a0b1a363c3bf00120d140a085ef0f3e1e1c9758cdd0d8e052c19346ed8f0e1c4c3c492eb2ace537a0a0c3bf02820e561a2928682830efc55f8833072a0504659834d16722e2c4048c14829f10bc3768d0082830efc41983950f8a2afc6598cd10e42194c5e7879d122e0d140a0856f029e3efc6878b7082831e7448b95e50282343c5be47c5957e21d46588bb3017e1de43e2487586962d146228b9510131e743dd8930872b0efc55f8395110632ca1caccd1077e2afc6598809106600241a28d3f0e4202fc3ce844707aa00e4abb82870056067c9e68875072a192a43ac6530f3a10bc462886708e631bc1f58c9490130efc55f87af10f60efc55f880910662afc6588c2b17660f8c8a988b90ef232c45d9862d157e452caec864a90670efc55f883310f246dc43a8883869a305a43accb117f22d843bc8f9110e921ee5ea834b17f121e64048cb290670994419487388c60b4c223888900761b640b182252a02456201dc1d1033e00ea419c3bf157e202455f83bf0f5e00241a28cb117f2452c6528cab0ade51443bc9525010e314c00e85dd193a02d449393b88f9f10cc12243bf877e4f4c00447b78c4617bc8fa43bfa80a0efc66847a9821a55121dfc7cf085e002455f879d077e02fc32991e329e6))) (q (ReplayFast.packedGroup 6 0x125615586a10b8e1dcc24a45c78b8e0014a73800b05561b0431b84c32566251c283855f00221ca406046c19492162e46e858b17260abc46f4495892a00122e3c2ab0b8e1a8644a90c28b8f171c0028677898602b4305d2f512d1171e00282ab28a629242c5c38f050a23745c99045235e42e484b86a121450a4ea73858b11be0a4c3ad84a914ca06d207ec443052203f40d4893c8b571bc42218eaa8b1f12ac354898a8b1724b413f42ab8b1e16ac15580050886539c75d8357028e3efc3a287c3085a2f1c2b78cdb01ae192c32687f7179617dc2c588d48b5f11345d5458f8b560aac3e1842d0b1e0f145cc458f800a0aac2d5885f0fe6163c3848005055615442d7458f90ca228442f87f329321f0c2c78bc08b5746dc0028587074e0014155800b0b561c242a885af0ff6243c2ddc8f9297d16be1ee9143019206142a492ef21c516ae21685ab085a16ec2c7885f08ea0d2c2d7856f187916be32685df0bba2bb47638c388b1f110c3f9890507ba450c06481850b1e33b42f484c30a1e141c994804909661d6ca6194228b1f19342c78da48b5722ec462886708ea0d1435f4577850a1a22155c00b0aee0014a7385ab1d761c8413f876f09960aac36945ab918a219c88b8b488aef001400585770b5615445ba45ab8ade19345bd85df1d8e2b3a2bbc00b16da2dec297c57112410f161a58e32873f31b4a858af4850706c48558fdf12c20a0a191ccaf18ae554c5b2427da5de0c3a011c3f912bd0016002800b0046154485b8295020715c4580402380160a54005839f0016008c0028103078a0c5c390835721a241f438a88e1119e09f42f590c30bba477c864427d820622a431684510f7614bc48b83dd04fa2d42011c00b052a001419185510016008c58045518bd215da191c00b0aa20c8c1cf455180160a521cec1b10dae3faa191d1b700160e742dd83230bd6076c66a88bb0aa2130c6a194cd0a1e160c05581708aa32c0467689208647514c191452b8ade1ef21e2c3c50f862f1c2958b98878b2d243e38b28873b2d44633852b183d09661d386c119da24e4af5885f10ca1fcc450864d0bc62c3c57a8955159d00160058259000a154414a85eb0aee0e741e28571243642aa2bbc6370986182c341439d8e1217ac31b8b010ae242ac2ee8bcb073a1ea4af245518016001412c8567052a1544a1c88cb0c9622ec3f98ca91a122d922a8c5eb0aa2040a2b3c5eb0c6e130c2878507015603041ab8729118115465808ced0bba42aa081ccc517961c4c5bd400580160a5412c8103001600121e2cc9b16b655bc6274005800a0e7e6578c572ade2d92002c5eb03b615dc5808571073e1c248db839d0bba00121cfc7090c6e40149728329026a04bc39485832ac600aa002c5eb03b624b48db84cd000a18144a594610ed648fc33b827e873b2c042b88c6d18862dec1a5844f12ba53cc1ce839f057e410c06489a28207002c081829591f62af2081c00b0c7a189c12c85eb03b615dc032892d236e08dc31b8b0119da16ec2ee80052b2e34c498b814b04fe04bc49787291bf60a54081830e800b076c2f5902d0aee01948db8255046e17ac0fe859d222600141e29136800b0f243b387e700090f16266821f0ee616fc91f91310aa2154c88083c52266159c7e74259801616ac2f4877f0b5e1c0c12c84230362171c58042598a2e173c31b81b90b7240142af810d00ee1c843948259248a53d4952887c8e0716ac2f4877f00161c0a454cbcb174a248c56c470383622c042118571115216e42e3c5711fbe42cc8419003073a080457a45af8b561df42f4800b036218dc2d787090b8e40149728135025e1ca4ab180df2a1e00aa2e3c77d0c6e16e426584cd10260984208812f0b8e5024381802a8b5f002c31e945300ca189c2d78b01111e22a685090ad09ca135c2569094911f15c42b588a889cb428485684d709ca42540248f2e8b5f08dc31b85b90b5e223c13045ab8c6e002c4b184c32b2e143c283804912d20da406085ab0d05030699484b30e0e4c0c1879513018125a626186370aee037c0978c9292cb2eec2ef8ad292c7002c39e896312bd090e26b84e50485258e0058b0112c317742f18b1481d707ac075495f83623f848558571050523ee534956f1539136669988fb09ae136247dd0a509e23cb2075c17101d51c0e38180fd0ab615244c984a90121234e11c8bc4853f0fac14f46c1994230e465c852b16d916ee6628b7b195e14ac62144bb8b3a480c25d86c100d216ea39ec1b10e7921f652b8a6f2ade29e239eca490dae3f82075c8fb01d600aa060c0c10ac11b5e39e8a6314a2063c54d44c1898221f446986d68fc742dc7ef905b20061dfc85690b30fc6420a1e2d101078a444a4acc28526b122a655c88a9149d255e31695e292a74b042e648c1898623024a8c1ef03ce00aa2ddc0010b7640224a7c28506d2453249dc3eb1549099e1f5897e8017452c005826712762aec55b856b153a2af421185dd10f629dc00e493b84ce002c8a58aaf15762af455b842f0bba15ac32688bb120a1e5c39194be91f31d2c69548b583720434418426784ce17a40058aaf157a21ec53b8a7b08a222d454e93cf0eaa240c4999153154a09740f089b6916b22d413348ef87d62a82456c4c319f9099e0058267112b29542ef8abc84cf17a4268800b04ce29dc32488bb120a) (q (ReplayFast.packedGroup 6 0x16740818259026a02b40239283016e46ec15c804505f20edc3bf887f091e428c85c8243057901a696080688207008c8d784cd008d004601186a1020600442f4850f02fe141c6de80c303e201bc2e482c0818717a4a6f894680231e6c0328103004618dc3508283057651acad8801103e2119403486050c321d1c47e8449084a030c389813a85bf10d47ed42bda14642ec1c490b885770a0c09a80230576008c35087311662011a15dcf99008d0a0e0818259004618dc3cd92c100d254641d2842284b34ccc0f5863722b2040c01185630e3a0ad4023417f8bd20416305850e8207008c26684c3235e011a062c42f12fd011e16082c7008e02da011c0230e521cac31b810329ce02b415e82bb00de041489d855f0d1e031404886150a3e52c4034804501bd0416a7384c3099602dc02294b10b824db4048410380461ca439583450c6e1e6c2ce81030abe185428f806903e2037c0bf8105103241b20bfc5e90db5041685690af214213941c4410380460434394872b068a130c3cd86a1084646bc3cd881902060fe485585b902fd040e49c8fd90fb21dd444c808b01b23012011c103080e10443948563099a34b401180ad057a532405b402382061a8423284070c6e1ca42b2851f260e158c696879b26664b4c2dc873d04b2008a081c7290ac6132c26686370aca1474696810329ce02b404880b7008a52c2081c6a10c6e1ca42b2851d0a3e0b7c2b184cd235e18749838d2d0f3612ec3958345020611248ac810502fe223c40c8a85154e29d46bd8ab082ff42b482d90af2162420c801946313a5041693d91b9020a0932081c6a1099a46bc212935302fe4b4c21181b102061f8c14148198ade15c44658c3118b232dcad38c7c82370b4c08d46d3a35e1b4c19446a3920a1a8a3feca5514f6298455247ef94ee225452a8a7b157a2a7468d8aa480e70a1476194cb058201cc51f80e70d6d1f9e02484b28d474eac351438d871a231a369d1af2a6d1a3e3b786d287131a3c949411b85620e2408d84248e3747a4642438987120acc38d47bb840a40b23d4c419030611f20a2cfcb220605147a047498b021d223c4c503124d1dd63c48cc48067079c01947498eea1d223c4cc6712462c3a3b3c7890e2b141c287804924691c4e03c806f058d07e60fc8f171e52083c79846ed8ffe454c3f989051172377235bc285273e45ea2e4d1af247e1722353c6370bd2130c39a87372b2e1c740a546a1a742001233bc62d0ffa0f8a32bd2eb15b5171e57385dd15c917169dd91b480ef491403b88cc8af318144a593950b850c2e18886a7061513f615881ef256d12ee30d8fa100c9129e01581b3018d125616a881880d317343be85c4800b01a4442800480d3001403483238e121e6c77240f998ae2d941918caf24a61fcc3aa8d1d117617d43234069897603e40028ca90ade1e6c0348495094e08d4a1c8bb7160a32bc2ef86471172454c1f191e9185e058463d44c186ae4bf2034c0050976315c657875500d210d407c879b09820d5c39085eb0e5e087c3c344c189762edc002879b185e0f8c3ff89050f3203f63788ee480d312ec62b8637195215bc03440f981f203f4002879b092a12ec65484a7894e32ba24ac5eb0929129e5b2856f160a09042ef816382c6328207ec005097603f48db863918ae1e6c03485eb291a1e6c1b486ec80d332bc3aa8ca900d2129c58240f9897603e407e887b0c721304034c59d195e32a462b8b050eaa177c0348ca1098617a4acb875d226901a62ef81950eaa1264034859b0dee22744849586898332bc6548c570eaa129c43d8b04894f1a342ce85df00d2328426185e9226a1aa428340698bbe065424c808b0b36227c45188810fde195c27e82150d6e01a4260421d89f213b47a241c98bc62c5a07cc21d29ce110c07c81ab04a615a425384cb03923cf2253c8df094e09fa2b4c71d0376237c253c4a70b1d159e26185e90a1d12ee3ce800485270cbca8d40fd8ade32a2005cb650af2343a002c0fd000a12ec0058495000903066578b651b2a2c12005c569000a030400580ad03f6539c2f585c70092159c350870303b619c414945678bd6159c5c9458b8d0a46946ca40c1818203f6002870929ce1c0c3ad8d2a8183002c00280fd0bd218dc05684c30cee141c0248369018103f607e800507f2539c25d858a8e1731dc63a849918e51b6e28380490a1d1ac61ab86da81fb1ac407e800529ce3aec0a38ed08dab110c8b946b181fa15a6002800b1d76539c0a3835705a618f431b80ad0e0609fc31394e509761dbc26588f7256615a4349c8d302f10c1e302830681fb1a4c00280fd2ada1c243bf8d2a8d27001407e84bba9ce17ac2f4858f11be1ac438e876f09961b4c385909f219242a434984d70daa4a4425d470b8efe02b415c82bb00e64e7ca7280b68e0718dc13f86c18376132c97140fd800a03f424ac2ab29ce1c4c3c342ab8eb61e2207ec005092a0aac43a80fd0d431c2431b85510a2e171c97784b122be1c2ca9f8d268557125400282ab0d821c0c05686a08e07154438494f51a56203480746c18aa2514c52490c3015a23741b48f971f7d125624a800529ce1b043818ffb0f0e1d6c389c76f04fd1c0ea738b930f0e1dbc46f46c1800a125400586c10acf19dc2b346c1800a12545c985c7a9ce18dc46f892d0e3a132c0ed81df0189) (ReplayFast.packedGroup 6 0x178c31696010c9212ce10089128023130c2f4850f0e2a1e143b3877301660042187c30f19722f1c2f1862d12fd0c3e2ce84d1098617a428386db09661a34121830e8fab107c25c876f28a61f541f78c8a8fab12e45ba841f097213943b7869f097233123b7c4b9161d1da6676906c894f11f42534141888e050211cc2392b211a6e22a869a88f7004c23d4611834a18423a3c79d29e50fee1f883fa8973148425c43a987522522154c35d05510a1e1b482868e7b0d7442a45578f42155a027c621009d1cae2ea8d708b5f11442d7469d8d42002234ac5010d29142628085088607117c181403f8d3a00fa389c6a919bd1c461f58efa8d4b1144596468f8876396a30ac4371aa5181e3178db68a731aec38844b9883e1e74028841f0a72185430385c90ad630e409d8c05177e24a425c95d32c02163c45a44b9977e24a4630862d09710eae38e876f09960eaa30ac53900a2107c303856f0ad641b461c813b025230146b3836f190a341c42f886f1b022db2303c56b161914e6028856f083e130c2f4861d0b92141c36d84b30d5a1a9429c86070c16177c2b78895188604ec29a848f1afa52b2305d5d3137e5802303c5e90986143c0598a7a8a7317a4261850f0ade02cc29c45c9889e11445cc4569885649d22b3c42b12fd157e2278a968a731a84521813b148914d6217886f040634043ff8209228113962278c3c89730fc4214897e88930fbc272441f9952014445884c309a2167458285e90a1e141c3f3868d06fa0c3e8519613097242e205bc63712a5014605b879d185e02dc3ce80b700a22c14a1c8ca9176e0c3c1bec5df195d0c3e22b8b170cee191c0de88851176221c44d890503721e6c63d8caf0ee63abc650953b0e9637a4a548bfd0de20dbc39b42f79c4a2ff205bc051016e0bdc5768b9908a218b432588c510ce39ec45c915323d222ec4828c3d184e307c1c086eb297e524c5ec42f7985e02de1be844f05ee0144224862d2bca1ef4325810d117222ec46291530fe6241443391e904b6168473d81b9072611c405b8be5153a3134acd836901e64adc378816905720c3a05bd4e7000a2fcc546877306ea566ca5f90ff0de21d2c39880b714c9001620f800488e32cf45ac8b51297e0a141c0844329f911265e3813b171e0014224865f11511126594835917950e4e2169143040234021bec0512872192c45d89051172454c17b8bb71952115c4ab91e904b6043463d81b90dd62ff433487731d5e163c4184313837602ea17bc051160a167456c84510c5a192c45c915304b6231443388bb120a579408b8233004e10bc3ca96230636216439d839303990af621788bb118a2414433959b0f2a39ec68386f10e9634ac5cd413b889e172207ccb1f1c862e72028c0510f3a30bc0288ca901f2221409d8d67021a1a8419e8bfc81f301443ce8c2f195204a46b380f917fa2c1463d82cd08a60af45b2828318ae0fb41bd8471195d0af663d845317fa1bec21c82cd0462389406e87f10fee1fcc93e860710a2209c44588bb071e0df417b85350a7217dc3b48646820b07940f582e881f301440948d670f360dbc353856918ae2c1463d8ca10bc632bc07c80f30579014630a80510d42041454b81f1987a4b0c5ec4105a8a6014435086150276041442f89052b364aac54641058b4207c2028c6150252359c08283a7187a01445ec8f910df62d2473e82831271014630a81291ace041457683a700a22d2430a81291ace0414576836f184e04a46b383a707de36ec15f40518252359c31c844701e60a0c081824b0ace35646c380df00a2217c2098313084724144594105825218540828449084604a46b3855f167a2dd45ac83ef0545157e1ac8c131b463312224c1050c2a11242af41058c2a113c305842f0252359c2b4893908e62194450864d0b9e0414494460b8c2a04a46b38afb162a15a449c88d915e915a609494e70ad2158c69684cb0c1515a6a73871d0ad2237c256861d8bd2041230cc6eb23ce1bec2fb93748c2b185435080c28c2b04a46b38b050c2a186414182588c332ff45b28f9119511856094836f1b022c145b28359195d182e2c788de8187030c557455f8abe2c3a303c23118f62ff462b8453059a10dc9c245fd8856533a2e4c3471ae9159e73d8d07183515961a286a2873f390c1cf455f95c2368c56744e5885a5542238c4350bbe06543aa85fc889304a4211cd591b0e101c20981e503d60ba49fe824b01be01140b3438981be204a165c42b08e10a8e21782a284b3096463d42bd886a0dec1f684530eaa065415d83a105960b3441f8bfd1212111c1b793910f310a0e31c83ff050603b4070871701be098215dc75507da0dec0ca85fc850718e41ff81ab0d32037c38b810284b332bc4258c56835711140d5824a820b130c082413b82761a840bf813b04b230bc6548b0501b20a0c3ea882510690a0e0ad87e50106159c65042598d422ff209dc79d0d424c9c12c92c30d4204ec43288a1091e193212ccc8b161e341c43288a10c9a090e2ef8cc483e3290c6838a8082ff5104617413b95c244f45f94103a2b2104c3038cf2818730bc034cbfd281e32a2011d1af23761c742b140118046004403485e90986141c061892d26524d62061c4c302fe539c0f880c31a5a02de14681ba80d3004431b80b7020602b4a8c94f500d102de00880230d42)))) (q (q (ReplayFast.packedGroup 6 0x233e1f78b6691672cf45f98c13089a168a084c0b302d1010e084804315b1221e15c81648733026c0b6410980860424339839902110e4e1c980048ce71e74582451d869a10ac6c941098086042428e86a1160a29549618ae08a3b04240218005160a14742b58887161914761b1862d0c961bac45d88c515c22414433959b0de2103c567814f257a2bd2084c04302121a843168a5515c20af62b786ea82c71e84168404380860af428e828e8087010c28e8673057a22cc3ce80d90ade18b465786fb0bbe20240b148c78f3a2d92459c6a110f71e745fe471f86ba1c7ca09439987320012339c2bd0086221428ec005057a0e663cd839386c2120a15ec043057a0e4c1cc856f14ee1a1453c4393857a010c35088b2857b0e4c02186a10c5a147432486850c9615bc5448673149611448f386fb12060af473e46738ade18b400283610f4211047c591e71206454c967451d8c5a0e4c02186a1000a22e445d9153120a47a46f787e30ade0e743b991e70a3a2ff222dc45f244d0e763758bf28727010c350839d07260e642b78a571f2229aa1ccc64d0c96177c1cc4393873a010c3508392873b010c002862d08b61924342864b0ade0e74525820314c50e76a3887a10739116e00280430d42116c45d89050fe61f8c00592c30ce5116ea38845b10f5010e021800511331e6c168c36325f9010e00282d10086231c2b58898916722ec42cc9050fa91916169896e808722ec4828043000a0d8c45993028087010c08482d12872233c42c8644808704241688043000a0d8c45d890523ce2e1422380f323061bc43cb84350cbe2e72467c0050ad6221c5d648c78c9a178c44c48598bbe2ec2185c36308be08d422382d301e6460c18587ed0296051c9fd448f86b60a9c05982c685a3010c084800505a211443168859091e1a144678c90891f18b445c88bb22a624148f491e72b36123c5f948598c5a1dcc42c86490d0a178c4438cbe9183000c08d48599172454c28ed14103725062168c62d0a3a0b44324451d8c5a22e48a991e918f622ec48282350a3a058429ad1e717f9147645d890518ae479c21a8bfd0f2e123e378840e841f117c1b18235088e0b4c079840f0fda0c2c6d6404380860424107828f8f3a2eda107c79d041e18b4002828f05ed083e3ce80050c5a2d941078c571c860a3e3f8915323d222d463d420f86c61e6c2474043800a0a3c10783630c5204ac021420f800a0424147820f10b20e4e45d87f3083d083e316820f0c921a141688203116a114421787c916a90b4609587211a5a0fe2107c62d117222ec46291530fe6241443391e9041e45041c988b523ce2cba107c62d1172454c8f488bb0fe622d45a94203885a083c1018d010fe20af61048d24851f00141aa81090a6a230415e82d10b5e2ca408788590c522e94095872127c234b42b18ebb051e147478648598c921a142f1812b0e4234b45dd42d1a8722c7c2c58bb0857b22ec16885af05790b463f98b1f05a203e229ac62d116a216432486850c96178c463853502561c846968b68919f10bc3e448c796be18b42a1915323d231ea42cc62d117222ec46291530fe6219c8f48c7b22820e4c42c420fa28610b4101820f1a01147e3f98b651c86462c2218c5680874f840b5816d0a3e010a460c8b500090bde17b8b64916b04acaac4109800a37bc084471b8c5a1c6a22dc8bb224e116a458c887180922664438bbe911f390c7128b82910f04ac3908d2c8a8710ec2a1487f9c8638945f2487d9c863132084c7a10212001243dc62d10f652b4324487b91762414437d1e7167921668a991e916b1116e45d87f31c862f92084d38706be116c095872128ae05ac0b680438086042242ac0b302dd20fe2ee801c90632f2c5d2884b1755090e16686fb0c290016002955d048520666ca8cc4902f389406e91668f7b1e6c9be46db8bd21b6a3b3c43b140a343c0c280c9076a4f9c188471b8bbe346a0e4c56b0391163e2b5856f1509123e35394e70b1e1cd438e88de8487123c61e848f161e1c6c24780051576090c7938bc70a761dd236dc77312551ae615581ba891f1b6c247856f152e1b6c35c82e1091e15bc3f18769120624348a988a10ece187453d46db800a0ddc35c82e1091e15ac6aa87a10f7a2efc586862d1f22479c5b68903121a11048a988a127a21b6c32447678c5a115c12e825b0c9204340dc87668f7b130c2f48737006a57da35cc48f0ade1c6c3508a8c891f1c6c350848f152e1dbc40b8bd8891f1c6c35086b9112a503c24746b9800a1c6c350864d11761fcc3de845d10321ae4a0786728f7b193445d89050e361a8441887bd0fa920c638d88198d4219343f3c8bb120a1f8e8f38a8c8fb3036458e47d5a3ce2e3a3b7d1e717b1127e24f87308ecf173ca66471ba80e00121b8c37127a11c5621e86a28db718b42f1871a8d1b1c1c926460b96b2298456745c7813205b2283c5c70bc6177c61944e592522c342ee8b1489a32d647128bf289732c3424c8b14883f2e3c7128b2880a336cc53480dd151900466138a611731001620f879d0022107c25c805109a21dbc61e8cb9178e10bc2f192752ba60d1c086800518191346028841f0972139426185e90ede2f1c121860a80a3014425c80110c3a1da41418774861f178c8e44011883e1e7420f84b9085e1dbc27287d5061e00445ba8cb9178e) (q (ReplayFast.packedGroup 6 0x113c2d08e7b17c90dae5c785a117310c2e0128abf182e31bc18595c30ca50c2e4f38e7a821304ec6234025888e042431585d90c9222ec44d8025031a2af4107c381050a0ec42348e36826703cc2238ff10642092c3668609034611f442d4025821218ac2ec86491172454c96388bb120a04cc1858a7b153a10a401287968267042431585d90c9222e48a992c7118a219c0998a9d0abe39ea099c1331cf6113c0c3c3fb188504ceae18ba482132afc0998187021231bc0c6c0f306ce0a148bd85c105aa09cc04c82ad2789061e40f8653024e083a099d5c3017d042673d886511421a1466640cf80220014067813d0ade002424088bb118a1fcc4339499026604246838b58826704f40288107167a0d342d08f6f06ba2d22084c3bd027a00242b7848111761fcca4c8607165217643158265169211c427e40cf8022001408480cf02662df45ac8b3d0c5617641f7844d0acd04ce21681331aae22ec46287f310ce533c268413390e232544678c16819f00140088109026618ac2ec8649117624144378011000a04240998011085a18ac2ec864911761fcc12280cf228606340c38e251352542c72182311172454c963841f120a0ef43cb86f30dee149c7c4857d06d600545ec436b8c56176432488bb120a36944628867114222e422791d708e6082c10083f4826712345be410982120e44286862b0bb2192445c88c522a6211443392c707ee04cc5348b2916922d641698463024e0d541f7844d03820cecaa8829b27ed04ce21686491176110c099844d074e0dac5524133826619221fbc62b0bb2192445c8845089e14d41fb842d16b20fbc0e083cf0536237229ac649089e04ce45d91e1068a04ca286c39116fa32541f7842d2aa2217c48289190e461e5a1c8c925072218ac2ec864911761fcc286844d10fa2d62286c649118a219c73d897f085a2d421c8c8710721042628681090c561764238c381077a192445d8905071e0b84238864911761fcc2219143030a4f2a084cabf16fa080c5e784610a6a15ac660812904be0dbc0f181e9012a042229ac359199914361de84fd0a1a18ac2ec864911761fcc28f853506aa22e48a992c70a9e1c8440d454f9652390c5d24535953a390c534451f983e390c5a4450d8722311c8db865289fb113c1c8862b0bb2192445c88bb118a22843f9890510ce39ec5a889d5046210b48a182452a1611cc23a8187031a082c10080cf1b4a1e5c37986f70a4e3e242be83f58eae23a43d587bf0f4e101425b829d063601b21c8cc6f021e2df2187c6f91dd104ce482842f1b4a52443cb40f9920a524c6d240738e963692012c6f1004900460028011061e00242ec9451155e15bc32388bd065e22ec48287f30016507411a8bfd026601cc63d8161028203e2039c1c106d23b0c03980830e9608543c881850b5505062238235070211849a79321028223743c5850c8267315c3958cae802b0d74153802f002a352435a955a82370e44ac4404d913a0d0a012c35705a6118422382350dc20c3401280e70236109419d813300990eb62218738861f00441d68441118600141d680090bb218ac1fa856f0c8e22ec48293a10882176431587d5061e29841b093d107390fd69d080050012176431587e70c910eb600283f50ade4e8402883ad16fa2cf431586ea875b00241d68d5687eb00145348abf1aae22ec3f98e25151a29a46ab88bb0fe6390c54e85d906da0fd4259c45d0fbd0fd698f87fc861f0c3c3ea43998ec61f321b5c3552315096613084bd02c90936230915904be180c12640178e3a1cd2008c0050022005c12c945106d6176432488bb120a0e644a186031bc614d2126c6cd03c60ba447e8165008a09321ccc2590a6a096420786f10f2e0fd46c78bb686d732cc12cc3630a9d005e0088005280e514407c8cb30bb2192445d89050a6a111c0798de30496180c00b865f04b1005e1b7846122b2204c08e8017008a05ba187c0430edd0bde09283988023001400882f702c62d9217bd407061e0dac6ab88bb0fe60bda1b5cf9117f10c3e1b18cb31aae147c45d4011800a00441878d5516c90c3e1878b7c8023001400884b31aae22ec3f98e4306d60bdc46f8c5686d71e84250836b10fd12ce659848d0f420daa1bbc7d109f903e65db8c2f008632ca008c0f906ee355c2ec88bb00221fcc48280431c861f545db8ba506de1c521bbc0bf192a12cc5e740f986ee355c45d87f3120a03e47218d8f0086112c6178c1f0fbe1dba1bbccb3039e123207cc7f31c4a0ddc5c288df01f10dde1bb87a1039e391444745018a02158a46fc36f0d7d23660218bb689fb32545308bce896747a48a98542891b3e4460b430f96922ca4021c4571b1d00160218005161d016e42e848d13f5001646c804311f21a8425988df000a13f46bf933d03720c3c64583ef00b513f602184b3085e237c27e48f991be001402184b31c9210bc27ec4fd178e322c31687c891bf001402188df052e1dd227ec451178d0a5e3b9845f046a1114181838129ce437c27e886d0122079c0ff953d052e00ac1d982d90751016e55d8c0d19720d3402d48f788a21f2246fc04316ea12cc3ce8043096600141018265178d23663ce84b38726010c6544203885a18b422882030c9225fc259960091ab10ac2168b3487271e841c9472f86ba1cba367c3610d9d010e00282650085) (ReplayFast.packedGroup 6 0x4a431d8c2f10f631ec657857b03921bec21c819300fe100c2b08513252906ae22281ab0496068c34c8717097a059a0e7c1291b0e4c1c2b191c51dc201fc13941c9888a453c0108a3f05d21c5c1288603020505060268051025a393400880050281064e37d8453059a17fc1a285c6830f570c096c051009a0044002812d030e111443d8779051e17640df8193110a15bc6578b1708aa073c63d41938ef20a3c0df82330bb221ec05f879b027a091463d843908aa399c58b81c90ffe2004402889b065e1ee41688c2f059a1014657857b1a2626ac41b876107860d0c10c8193243109163bc828f037e08cc2ec8445017e1e6c657857b039e09143a58de912064efc4844245870211140108783229e1d7c2428457185e0d8c32041cf837e176405f8647162e22e445d844b08ae22944828c2f22ea37a43af874b21fe476c9e082b124ad061e0028011009a014409681418ef221ec62b86fb04b104b60028011025a176422080bf0f360ddca3881cf280e061c122856f14f62a940a081bf08aa1ffc55e89052a2a3c7c6f44377800a00440968441017e073c3de82450ade1fba122c1870bb21e6c32388b91176454c412883b041e050441a8b98830f17645c78a8d030e2fca0e7c4410f363cea0a0ca7b2b7e2a5a096c7bd001101460268011000a04b4028945110f62d943bc80dd086e176412287f10fea1fcc44e88bb0c8e32bc1188e5480a3117400880051aaa002431585d902821ddc0288107039e29a45ac8b510ade0fb47ce41418f3605041adc43d1e7505060a08a69167a15bc32388bb0fe6209400a88350a3d050643f87f31176191c2b78a8d153a4e0c55e412d809a0044002812d02810d06080878282831e6c43d8b650ef20a3c21d8e250fe2454c6b183fd08ae1bec40b8c2f068a4bf2096d55d00210426617817f283503062b78a8a809b0424008879b000a5574a288779009a030462b812d02820da446e8ec31f2e1cd2060c5d9018222142b786471176226c657830f8eaa5632060c79b061d013600280112aba1de4a288b650682315c1ad82310bb20ddc65780c10af606443f887f5009a214a1bbcb650c8e22ec3f98d91030a3d9a1adcb650bb21d2c65780c10af6165a1a0c5d90f36365c2b78885061f0dbc39b86f104b310546574133888e03cc1b781330356092c6f181a30c061c5c12c424d888608dc23083812782453c1d9934f26420ea4080830e839f17640e7856f154a2a740e0830a839f176431586471b2e22ec21d846b1539061e0df84550ade2c5a084c005002202fc3cd863d030e073c2ec824d051e0d6c2258457185e0b4c1ab94210e422abc084834086b706fc11985d9088e1e6c6b18b170ffe2004403856f11361ee444280f306de1cdc39a8caf0de21c1c2bd84151a9a06ec3008c570ebe0d0c3ac936f030a4a22126c0110f3648da0e7ccb326fa00c20c3c79b098202fc0c381cf16ca0a3c61781bf08ae28140c88cae839f176405f879b06da073c1268b291756070439a87370e3a1c1c13f830b174a20341c28e3686170fb42f3424d839e0db42ec81bf041e1ffc3f98905049a2d245ac84570e6a0c2c40687830ebe344c5bd430b96a2346c5bd424d86da10fc21d839f0fbe1044209844b0ecd083e8f496331ac5061e05f8cb316fa2f3c0e78c9508aa06f44058a04821304342b790d90c8d033e2278e7a804b298c7128a88802300140088025027a15bc00484810c56231443380cf0212061c1f7839c830f11dc1a68d0717e504260678011004a001409e80090ade120445d89050c0e042400a87d48213033c0088005004a04f4004856f0902231443388bb120a445c3b740cf80220094002813d001215bc24088c510ce181c0678109030e083c096835a841f15bc24088c510ce181c8db85af1cf62e920c3c13d001215bc24088c510ce061c1f79117184d061e1d3830a82135034067844700220094002813d001215bc24088c510ce22ec44d8109222e083c621410980220014012813d001215bc24088c510ce04241f88930821300440028025027a00242b78481118a219c23b834b030e307a012c0cf00220014012824d021218ac2ec8649117223148a98867258e0ddc13283e9971e17f45d543778c56176432488c510ce0e9c1bb839197e616846134109992a305c1f7842b021221c464a847310ba454c6b58400867717644bf4293885610a45f2424d849a0cec1498009154a0dde31585d907de0312149c44701e60a4c31585d91b1e1924462886706b63fc46f1824b0c06068c38b836704b10d6e6838baa852703cc2238c95199a0ddc1f785df1fe2092c6838185034621841498698849b0cec492824c8677112c22683a70b5e2a941698355024e03cc19d88870c890936126830b8c561764062424d98de04761fd8ccc804b033c0088005004a0c2c08e824d0c56176432488b91176454c48292c70fc60d6c3ea424d87022afc126835b824e250c3668d850c06183c0f183e9054109363298bcf1b16123c0dc81c919810476012835b0c56176432488b9117623148a9890510ce4b1c1b5811d151a168454b411d8d9a0e043b78da523ae28643a58345147e0474126435b8212305a185c0050022033c012830b0c56176432488b9117623148a9890510ce4b1c1c8835b152e005453d435b87ea1f54093835b04990fd6ae1836a8723))) (q (ReplayFast.packedGroup 6 0x22846ab945300610c762608afb074e130418e8c27085e1e74268862b1aae176445d91e1120a0d2c1a3959b1b4a1c8c54044d1807218f40188aa50f3a0d2c88b804110be219437887f31142355c34e8bf309a22a9219dc62b089a10bc3ce83ef0675130618e84c115da11343ce863d00720fbc6838e7d10be219437887f31142355c0188d570d3a2f6454b84d189a213ba260c44d063a13043ce8a550696445c3a3804110be1d2c37887f3104a34ac570943b159e29541a584fd15c21a748a588ff0ade2c3a27ec63b14aa0d2c217879d0c7a503c1668b0f0a2e2f5c31292f3019203a4177827b0502006c09a839f0ac200c426388ff0ae22c32260c79d0c7a00e468388651142355c018869d09822a342a88c051522366a260c63d0f3a341c43288a11aae00c442f87f307de00e422684c109de29a434f8abc89df50ec2a88b6d09cf178c6cd44d197ae0ffc1cf44c18c7a1e7468388651142355c01883ff00722f5c1f7844d1cfa1bc41cfc6250c72145c0b892f30ae6158218ecc4d12721134217879d1cfa554443288a1063a1e74217955115ea217c3f9839f16a10c763ce84c10d3a0c7460f44c19aae2bd218ec79d0c7a2bd401c8d570c4a00c45f286f10f3a0d1c54e855125e6318406485e3011615c43ed4319846606f418c8257063a0c6c42344bd8e1211f225cc4511c51123e07a816a881311f40af878281bb1bec06e926723cd0f0e171882085e310d448282f082cf4f1c1e18166833318940cc40a7843a029a03cc0790ac5060e2048182843b123c10e81c8891f139c27984f51e910e867a98dfb09c23d2a053c94d1ea1026e053809b00550e66077911882330e8424c85e1108222342cd406380c60e6408c448d86f61012244d5b7012109d60dd87308247089430286031026098420881230e2e09d40c144858f5a425a240c3630e4223aa23ec3750e6d11de1668850883f1184366825f083e05aa238c12904bd11ae057822c883f078c0784199883e356a0b9cc4900a2325a003c1730332001a234c82f24c5107e07a85170a8e22da20ac5d51d7d10161f8883d0259100e1b180af28d110061ba80af06650ff613d942c87ef0dd405782c687eb0614a5843c3824a00aa04acd591b0e104c0e881d7044a02549e343bf83a608b21d6c1e129d1059604a8164875302c42f88a46873b09945e84389834206a40154377837253ba1add55518e109c616a93c684df09bc1388850868710ec21c8ac2864f1ec4006430b8cb2361c0948daf260e4c6c8e842bb8df60aec8f342f786ea215215dd0fb12150a9642683f284b318e41c44067824a171a01acb1b00ce09643f58b0f27324e4c52a8acf087600d212cc06716361cf458782a527262b845768a55159e10dc37d82cd0692205a033cb1b0e7a019a128c2190f96253a033c067161d0916383873680cf019c582408f8eaa3472033cb1b00ce091452a842f27ae00d61b4879f1dca337401a8acf162a1bc412c80d724fa1d5457a403586d21e7c77280350de21c1c04742459636019c1b783270e021c1c3788cdd0f3e10bc122808f04b224e4128425991ba3e5c761425195f62bd41bd919b1629023e08087830f0e1d2c2e785e50bda1e6458c8b150972023a122d3ad159d0866142917b0d6e203c2e0406796361cf4033420f8de21cba0fbd6110e6d019e58d8b0f15da2c149eb8ae10df6019c5674133850604ca028c44f07d60dec5068050839f0fac34d41c9a23e44bc2778f52835705cc4344193868e113c6b64187851a0dd4a6f414182822d340ca8b6e8283063c0c88c62807300440a0879d1952001466385d90f3600e49be8187091214ec36186cf181a319c6458c3d08720b3422982bb1989061e55d84410bb22f1c0df818718ce51c461e845707c620043dc8cc52a2a26ac3af84b50f061d2c4068d0b24761cd42b1818504a60db4a354187830e3cec64541878e3633120a0c039046a00440028141198e355c21788b9117623148a9890510ce4b1c6d294cf178e1d2c6458461030e11141c0824d2782453c1d98c0d075216841df8c3c830f00443ba4141802232a40c38c670a7605020c3c0050022331c3958cc482831e8401c8441000a00446638bc7008620ec61e403980721e7401c8011000a2dd42178203198e355c45d88c50fe6219c72194cf178e319c64583ad181a168400a8c3c8073061c0a08011007232a43cd84a0807300e40088b7518ce390c3fa889d061e33120c3c1410022061c29d8ca8830f00e46ab88bb0fe600445ba8e4318cd05060088bc7030e00e40a0879b000a02fc0088ca928e20d6c10787ff0fe620645ba418780222f1c01c8141002232a45ba81bf0f3617646338e4312b60c2c3f88c3d1916454c1b08e4b107604342058d48828300e40088d5716ea22ec3f98e4318ce2f1c0218ca928e230f201cc005198e0046008879d007104b61f8842908dd04261a385b480a310ac227877a809b09cc1294039802200140268051025a3934a28814110f61de42ec8187110a15bc06c864711762094482819308721bec3cc81090e9635fc390835d004200e40fb4193910a21ec2b785d90c8e22ec4128015106a30ba0c3c12d04ca0014008804d00a204b472681410ef2061ca288d871ab2073c0d591c50822203406481930ad6328410c8daf03910866150837505ed064e6ac84111b0e) (q (ReplayFast.packedGroup 6 0x2f5c0f1803129ce0ffc11dc6390609078e557914b1aae22ec4828bfd02fe0b3421c84270f2e1d2c37881dd917e220445d88250c4a2f5c31d851727ca4bcc24b80c901d20bbc13d8281026a158425a84c709f632820ebc1dd07250256031809503ae08ec3cd84a1007210ec657950b0fe222943cd84a10c7604a480284b5195e11c43bc81e31356070463d4471825218ec956871d29ce0e1e069847c86b3186c28c41d7812a018c0eb80390475090e378894e83af025403181d70477355458241d7812a018c29d81d70e3a20346578d6f0b16177c0c88d95196617d43fa94e7113a06ec0698595092e4e3204ac063012a08ec01c8a550f3600e45878b0508ba12cc8e38ae1068a090a188c349039509563ac880d25ca1314396423b84aa1e6c11d93ed160908ee31e823b0d3a00c4188943b01aa0d243fb87d70aa25574650833b811615c40ad43118f364fb443d423b864608ec166943b069218543fa889d062214ec657431183221e3ca17423b8a7621ea04ac063012a00e40028a55161e2c1458c856f08ba18aca2287df15c1025603180950622002421d823b1a6e22ec3f989051a1e1e5c06486f1296a1434570423b8c7a17642e88add096608ea188c0090c560b5ca238abd1ade295216bc5d90ba22c5204ac0630d42154404a8ae1151a3014609857106b102562a884e50b0e025452a8b0d287615c46784095812a095629d8aae812b0b3421b8231069250ec06a947d0fe21fdc3f9874b104e22ec17784e704f63284642843d2915018e0318095183d075e094952881a304a431d8d591b0e101c0e881d705d211ec081824880c70344200809504aa018c04a80d100be2d42031c09500c6095601c8af480c71e7404a806315ea31b46b78c6e80c718e4216809501a204f412a81291b4e4ab4387806317ca0a4607b8709134625ea0f4c7f3120a12fa04ac09501a207a4200803915d907a6068832d03d1097e05893b883d3034404a81e900fa2d220f4c09501a2097c0f4426d84da17642ef8c3e83d30a440f1c1292a521c64406863b200a11841c084710cea078c0f480f105aa1e143c1850301590b560af945902010a465768c270676311a136cae70ba22ba212fc09528a61e741d38aed184e168c6214219814a05ba04ac79d012904ce07b87091221025613680d10266110c6ac8095082206a414883b0826709b422780d10432097c01c8133159d097e8a58acf04be2df46ab833b11760e1c5ac425fa296161c5ac83ef1cfa1bc4a7380f708860dbc71d868d05ae0b5435e809109821b24188421984da034411e836f050a094410c8ec308261704077815d23da097a1ccc42d1282353c29691e2862318e422183110732104c31f80df0b9a160c38b44c186de3efa196d5c7025218ec6c381d103ae0cb2136c79d04d9048e8b493f901da0384091426d81a21004136432da00a03c49568529263509b6068826d088a344401c8ae10072064c587426d81a209b419680391592064c561432d825254a459e871d0b4221944508acf1aae2df42c394e7017306ec1ba828d26b1018e2278347059a16844ae885d10be20ac26087f324c60f7405c803700c509b609e842f025209b4570832d182e14366b78c12865b161c459426d889e09541a382cd1b4616844ae885d10be20ac3f983dd006e033426080630e1e54a401c8b0e80c70cac196826d00c51306118817510a112fe6f9959a87cb26e48f0842b14b10f463a583d0863b391ca9086ae83970b3430a41ad8e963d9a068c0d1063a307c3ce81cb097e021c34e83a708862d241f283450d4622ec76381ad18710f96217862b07ca47820e5c79d152e072c004862b03e22f647f68b49288e0f962e88c428397161c1f283a717b2351c5a440d183961a740688a9d0f3a0d2c315844f085e47842e88c6c81a3034418e81cb010e110c34e862b089e119c442842f14d22af457f85d1033b22ec2b291e081a31e7418e81cb010e1a741a584430c560b8422781fd085e47842e88b7b222e217c3f9844f069618ac21791e10ba253cc020869711fe15bc432885d046225746cc83dd06f203440658851059e1bf446b88db0a2a1f7441c857f0339072e0e58a9d0396119c442831d09820f94004842f089e119cb1c862b23c213f62e88abc8983119cb1c8a8d02762aec22780410de210bc23a88651142217c3f98a6907ba1a240648549157a4bbc57f85510011072e0e5879d09820c743338c6703262f92260c4671fb60f1442f87f316a250ec5f241cb863a1e74217834b089e13040e583e5001218ac8f191e10ade13be2e88cc483970d2c227842f078a217c3f9882509de2cf40e58c0c89df50ec41a8b7489833fb421783c510ca2284260800915fe2dec8a48c12898310bc1e288651142217c3f9834b089e0e7c1ee80c900821a242a886f113450e7e5bd85510a5e2db21c3c38704990c160b8839f255a40143828304863b0c742608aed14aa1e7488b886511422bd43ce863d0b0e00c457f8b148983130454b84c1063a307c3ce80390c7a0e042c380311aae176445d87f311362414acd8da50de21d2c1268bd9287643545a4844517ae18940108a3f18864f04180851b0af60614a6a854c89a34c9c8f044c1863a130454e844f0f3a10bc31e8587006218ac6ab85d91176478448283471b4a1d2c1268a8c89831e7431e911710ca) (ReplayFast.packedGroup 6 0x115c316825d0ffe1fcca858b050bd608bc15581bb05e50736a9c873482171e74085419981a61cb2085cbd70c5a15446578187110a1e4c8a988b9021632820c3c62500b203d42e241178ae219da07cc1dd0266061c0cc8551076e10bc140831d0aa20edc07c8c050bba304a07cc55103fa173c22b862d04660b342d0834710ba478ca799153105621443a5825d22821cec0868117201e03e40e6870f0e52441c195878509e60f2c588431d85020c6e2a884e4850310bca7384570c5a58d4ae98649068e043445d8b3d201e1fcc8b683f5037506de34785a08333061c0ee813308ae18b411a86250c6e154428b831b00ca234c30f81b7033229242178d9c836f18dc31284450501066631b86250331061e0ee8133036e154418e92530bd6539c22b8d231e4e0434807880d03761e145578773030d0c7631683b707f2192445d87f3195e2ff45b28967160906de0ee8457046a111431286370aa2145c032861f11a606dc140c5eb034e0a0412985bd072506de31b862507f2066669186ff05420434a01413380160a3c0ee800b033200245d9842f089e04cc8eb8d4f29e6217c43286f10fe6228402c8b27179202fc0db42f38c6e07ec956943502420e24179951c8333002c0ee8bb70aa206641db831c877325942ee85e315a90c7618e836a876f0a4434e431d90be1fcc4828b2922860f7466b8da5030a0324378831c8333154403285170c6e08d42228625229606644698b8123ae219445083770b9e13940d3828104a616fc1c9c301291e40121bbc64d14f60d662b88bbe863b1d2c670854882670d1c0998b8a8637066402c878b09761c140dd43059d3a450217dc31b2a3d0bd60e6885085e7028c01542af8faa2f1a156c09d04550a060fd84450c4a2f5c0d3825301d20c0429e88cc84db02bc12d4199888a066212dc903121a454c8a3825b06ee36420d6c5eb035908f631b940283e3071c58b41dd8136307a0d6c0b10e65026ea02809a821717742b8864681f317aca7386b9201d026e04d81cb021630bc11e849301f206b45a187c3152906b622181a7035a4f0454a874b0a6636920d6c69d034e4ce461381c7152e25dc61e40f989261a740d68aff070203e445d41ad8d3a11442e88aff03ba580445d81c7120a2cfc6d281a7035906762178443033a1aca085c23d013630bc08581f104da310a0e9c1a727f2074c69d426d97b2026c0fe8c4704ab1144217862d0466174457f9275018a580445c88bb038e070c48283f31b4a566c426874d05c612420f8c5eb0cca08bc6218bd908a210bc31682331692309c347920500b611d48a983452282097405783c1021a05a442880c905c61632085c23d185e310c0f880090ba2042a0f8cc2f152e042c0f885dd0aa230e211ec00b1731001e228862d117222ec8a987f3228209740039142845f17ac3b981e1015e5364a164007800e0f720f9c56b1011078e2f58664805345a430481a7046a10f422c838100520bec7c241dd888610bc316864924ea159445d41ab80c206ac8b641a9869a49d2085cbd9152e4c9c2b4409b983e042caae809a82172bb4005809b173206a40ee826d021507760d48b9900721e8421e846727d60bcc6c7844b08fd06a65cc81a90bbe310a0d4c1a9021718b432481dd021506a62ce8039046a4fac312869d03c606a408541e38f4210f422c83810db61dcc1ac80651c5e16c43c341dd917610f439c8b488137026c0e5c79d185d026e576800b01362e6461782031691026e01c809b04da06a62a8850681372e6431680390c9222ec4828445185e1144b0081b92ba604346c7862517ae042c1c0842f2b36369493a86f10e960d1401083b3035203d467c854b02d21ab4258851b013506a631280090dfe4adc15682a08217298461340c18de20162054c1c71289018e8d2943a8017002c031853b183d018e0058063185d021e15791da805b0b1c01690f880d318ec22088ab02fa54ca005c0630016501462b4031858200b45e6400b80621004018808700c600c4034823d155e02a4350869d28a2042c3cd8caf0ba255b465480c10015042e34e8443047a32bc57f88bb0fe63664687800b082210641c2838301921c24a1186d503e502a60348aaf17fa05fc21b82cd287603540e587f70fe6209c45d82ef04f632bc085879b01520024a2885d10c8e1bec2b88ca903523282085ccaf155e50ec3f988bb15fe0024a3e874b076e299413b810a835309547fd40a98f3607ec0ed94e70bd624b421d887b05560244166943b01aa0d240dd87f70396209c37882ef26da09ec20985c1035206d2034c069010f1174a0086df0352241c054822e80d301a45b28fed010e2214654887b059a0d24a95874b063902565f388a680d32d947f6808700d22aba018c063012a00c46aa8b05007201f45b24031812a018c018879b0942018c582803900c60254018879b110a2d941408009229621ec16684390072452c0bf85170c761764a288bd70c4a08dc65781e30af61c7440681dd0c8e15c465082f5060a034c3c5861f0b0a05c41dc8300860b203438e87190a2e1894b1384a303761e2c13c878285eb18ec5eb8625088a094c97991b503461c9c0b890050a122f0a0eec625088a22ec0ee882511361bc417a80c904a64f7c8da40318a7600c45824281a9ce0ffc5eb823a83c72f5c0be9528806300e429d863d16ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc363401f84ca2ca4a388265071e028412880d52876511c3f9862b10be00242f594391ef2007c083844d05b22eaa128c265171d02ae055809f081a05e46d3810684471f64aff8b86833b071c352411f86ba19b2012c0251571028602180a10346047c2458672823f02841c7804302be0d548ce815f03460284221838f00860b4c0ce811f1c76001405f8223081e1bc4582842f0f2e243445080ad0c91088e0af80a1071e010c0ce82d3088638ec0028355027a068c56c8223070e0944565422383462bea0afc2230346057a111c0a1071e010c40a819d071e010c050848b0d3a068c1698b1515fe22e445d9153120a088c121959a834700e4050838f00860b4c072c709129d028607280a10072057e1c7804328e219ca072c0a1007200140ce838f008651c414040a1871e010c0af94710ce6068c05080ad85ae20ca050c1a30b9e02b427283cb0992028428740ad815a18b40d185cf071e010ca38815f05b2039458a84e5295a2c143e18117112a09741b1810d2c2d02b60d1819d0159068e1c7804328e2057c339838f00860674a3881a302be0a0656c8b15160a2c6412a8ae08347057c1c7804328e20674140829715b208cc31680e50c92580445d8905160a2b8457d842f0cfa068c062428186862b64316864911761fcc4828797159e2c1457084511be647820d1d59b07820f0a0afc38f0086068c0af85df28e207fe3ce8cae82bf068c140879d071e010c0ce94711fa606143cd828f05aa18b41198caf0ef215ec17d8455056231ec453883703fe226c28987830b2a057c24b962685ab539c14b879d28e21e6c63d81bd0f662004197821506ba020c39a8737058e47ac345428183461e741c7804303460b54181947106ee06fc316879b118e21ec657819112ce1fc43fa88a5113a0a048ba4377871e010ca388778860751c443d879d0f3651c44638caf12ce1fc48a987b318f607fca9d42d5833a0e3c0219471051e068e1c780430346173c2ec85df0bc60c0c1be83770c5a114421787c907ca111411a8c8d001232ec22f838103fe03d443682d50f090f9614b855118fd0df618181a30bbe17642e7838f008610bc1bb862d040611443e48b5505b22dda1bbc5df033a2f2a181c11f06fa068a16cc1ff2611068e1c78043034618b416c820308a21acc53095d32c02231408681b910ce0c0c7e9954104e617ec5f9898100fa2a92181cb590702362a16cc1a30c5a047c1c7804314c2192445c88a506ee3f4c158c445046a31ec657829703fe117c1818cb305b206fc1398d4d05621d7c8ed4377834618b408f8b650b1632ba0d1c38f0086067408f8bb706ee3f4c0d18bd70c4a2f2c1f28d57179e1c8480784bb07710f960ce8b8f088a08d41c78043117222ec46288a5120a219c21383e90e96117c1c0829706062f3c16c83e500550dde08f819d071e010c5db8b29179654342c587f30c5202fc45d85170aa24f841bb43e585624f6c8ed81b9143d047e1c7947100850396228845515ed031e16c811f0a36039406343dd8256369a1e5c6250dfe0a821dcc6370a2e1a4a1dbc79d1941018e031864686070e0422d8003076507fe181875b0eb207fc21080d3028e47521d4d3b311750e6626f912c872721b40ff43898c7640121b5c0a50b4d08be21e883a833b0e3c1328043a80a08bc3ce822f008600440ee819d06d50e1e2218e6714aa2b3c3ff836f0d45067616b87c7089e18ac33e9601068e071c52a8ae1033a2bec0c68ace86d7010c0058ad8845f2c14021c01103ba002c021879d045d0bee6b187ff11360bea117c22f00860dac22b8caf1ac61ffc3f98d95118d0dae117845700723f4c0c28043195e358c3ff889b0f360bee68982818ebe555ca17422f851e010e02188d90072355c45d88c5120a219c11787090b7508be1b588d884472b447338af683e7539c39a81bb036f1c1439b41338a2e18dc9718cd30996042e06992f281bb088c3964011a80a0042056c551077100460ee80ad01ba0024659810b0022124c09d8c168023004458c410b815a037466340f9801235cc9fc8bf901921bec0f983a91939037605681dd001603743ce80dd036e03e4099810b000a0a04117842f0c5a08cc2278193167a304c5f9854307321a3c08b962322820bec12e42818a56096a085c52b000a078c085825b951a58e46bd40f981f204ce14086a081f3001407c8b8f1f222ca207cc1e30d4257b48eb885910bd03760db80050bd6539ca1c80dd0f360a3c15580f903c60a045b2845710f638943f881bb22a6357405d40f98d4222144d0887a81bb06dc06e852b01f204cc12d82818926001212dcb651f222ff207cc52b000a078c55740dd800a03e40f18b1f01ba124c5c240dd88760b341fe80dc836f32a43ce8ca9000a2f1c12d8281092618b45ba8cc5036e3032140c28104b718b400281e3085e096a18ec0af1c7d0bce22b862d2c720f92140c62d0d42235412dcd9d157504ce3508a5d1f222a0a085cd730d3903e635095db14e502b60ee813301f232cc3ce8cb3001218b422b8281021620cc2e78b7d015e02b412d94c11b490a067f6914b00b21bc4020959b068e2434607841715bd045e21d86ec8217115c316867d068e2df40ce8c1681f304cc0ee800b01f21e740858b65195e1e6c2a88ca129ce177408b888505020434807871d070d0a063cd843b29ce) (q (ReplayFast.packedGroup 6 0x2a3200fc01f071e001c04d8011014207f40d081ab077a01842e88b7b071e001c00885d1013602840fe843b023e32ba030c62b0c92231443385a116ca18ac32488bb120a1fcc45c84572c02070c6918115059a10ec68780ab01b64c543a6806083570e3c003809b0022007c0d080a103fa06ac2e882b116f610bc152811f8b4245fc08f41ab88ae18acb008649038e231443385a118f5068600f838f000e004404d81a1035610f41c7809b002218ac793864911760dc439c8a688343007c1c780070022026c0d081ab8ba2501c5bd81ab157906861c780070136115c0088f272c02071ca038aa4803f0e3c00380110b3a007c0d082a9071e001c04d8457014200443158f271a46192408688bb0fe62ff421791e105e60d1459e831d1a1d0aa61c7800700221674154801f1a6d0aa621e88bb0e722cf20d0c38f000e004404d84570b3a0682152c2ad18ed094e2ce801e83c7301c2958a88815710ec05541ab85fe1f0208fc4510c5a016c69280aba2a608cc12e826f0355001e132838f0142001c0d3811f0156352c0f18b8f017e094c32485cf015e291a129c8bb120a479c5e340ab84ca047c1c780a1000e094c15280ab00120aa4157caff17950aa607888c510ce0b5453d40ab871e02841328007023e03c412982a50bd602ac53d82d510be241415742a584ca047c5c7425384ca047ca028bb683f7286401540f98c5a0ac41c780a1194a03e4655411f871e0284003811f285245a208fc007071e0284a0280f103f6002408f81a7088a09941ae82a9171a0ac417182f50c4a094c0748a3f0e960a942e88aa10a6652fa17ac62d05ea174464382bd15410bd62159275069a2a92171c4511cce071c8a9960110ba174416a8abc856331ec156c455038e208c657426d84da2aba152c62d133907ee0fd800685171c8431b85510986106c64c41fb871e02841ae8b8d03f605e4a73838f0142069ca588147017509b615e8ca8823f001c1c780a1023e0024078830308a206865f981c7003e580208fc00729ce0e3c05085eb034e50145fe84510c5a0d74a588147023e043412e87ff08461cc208fc38f0142001c0d394b1088a1c7c0bb84210456047c0dc84112282391c3ff874b136905de1ae94b10e3e10840a3811f067e104415c83b081e3069c22282350702117c1c993c0815707ec0d3844517ae189412980e9060214f4156401f9826174460b400784ca02ac5c780ab167a02ac6098177071e02840fe8317003e02ac07880070ba217744588c1682ef007c0558a8c81e303c49f48bfc81e351c454140c788761fcc48294d722d9001e228843b0c5a08cc32495d32c0222ec3f98591000e06aa055c265018e2ca406380ab04ca3e44078817704da2f1c0d086b284db0e3c050843704ca22ec46287f3120a219c1ec879705d6100c15841a18c52145c9f0417781e24fa40638265176d03c6063801f04ca29ea063c0ab071e02840fe82330c5a192445c88bb22a624140788439084e1e5c06393e916ca114493a80c522820b8c428873b02ee0f041bf82a4818f02ac31686491176241400f80f108721e5c21388b922a608cc1c780a103fa298ca38874d018e2972078c0ab0c5a192445d89050fe60e3c05084370f2e37cc93a80f127d20d8c0d0840318f501863168649117622e411996011a4616444288061064d068621b862d0c9222ec3f989050f2e37cc93a83d905ca22e48a9823308aa399cb00885119660f042f5910481e302ac21b862d0c9222ec3f989050f2e37cc93a801f28e22aba063c45124ea574c062914104aa0b8c03082f48157007c132838f014202ac0638b2514ae17442ee8b27035a2c82063c0ab003e09945e58f91071e02842e885dd14f606845de8bb903f6031c07841a1979e0e3c0d680a0815702ac5bd80ab003e17442ee8a6916da0e3c05085cf06ee2df2055c01f015503c6154942d051600aa055c62d0466173c0558abd04da114402d915322820974078805b086e0e3c05081fd144e32fc0d585d70fe61fec666885f121e0a044fd847319ae3244171951e81e318b4228805b22a60974086914103720d8c7c8838f014202c411581690342331415480f084db51c465740ab871e028421b862d0466173c0fe85d10bba045c347834306fa114402d914113f611cc12e806104da02aa1bed471194251c4659837781624ee4372836303f6132470180c728ba00aa1a1c62d0d1e045c7c89471071e028421b823303fa2afc1a1845100b645044fd847304ba06e403080ab137608a21a1caa90aa22a9a14bc6370ac2130c65040ab886e4c5466b874d05c60bd200fc01f01560a5ca388b3d0c5a192445d89050fe622e411987c30876343c5fb8cdb22da1e543cb80cb0ea2162442986e30dfa145446b4297803e18b40558649118a219ca23898128e22d92055c5cf003e04f41c780a1052e0d0c59b85d10bba2ce459981fb098602ac28743438f860c0ea388bfc852f0a5c00f9471027a0c0c00485d116f50c0e31682bd0606260443288a1073e2dd2181cb5f16ba17742a88b5a852f007ca38943b0fe618b4a2288bb0ade15c43e1813d05b20a5c00442d995fe32ba14bcca904a31544650401f84a251c409e801f04ca2ca409e838f014250ec5e587f30ba2177442f800905020b54a1c82bd052d0b561a685af13f50ac62d78474852f2eb42a88bae8503) (ReplayFast.packedGroup 6 0x78423541e9835a18b465c80f9a79e177407c890c83b3001c6334167a3ce059c48685cf01f3228435940bfa58629ba020c041027a00241a6801d0856009c00380bf1302364c43288a115fe331205fc13d174a03e45e54041803a02fc02081d903571144013800715762a7412d86fb0dd639f4129876882cf479c48191530609053e74e96008083009c020814f198e04ec6948c46829f053c0fe813b03d234a4621414f83fa07a46624041803a009c0038041055e2f3a020c8bb120a479c6d288f5173d009e0b38007003a053c0139439155e0104325857104a1059e0a78009004e001c16c8041917624143344027803a053c01381ab00822e3c228862d085e3674325857104461ffc8a9890510ba11d41a2959b0de2059c2fc93cf17da2f4c8088c00844718b4325842f1b3a114412e810d029211d442f890504464f3c6094223800e2f840ee8aff130a0022020c1ab004e007445c88bb118a24144338041085e1e54acd86f122a618b4228825d000e10bc23a8149068a34041f180250c4a4f946de90430736059e98181dc808322ec482800717064f3c5c4402782ce18b422881ab130221748a9825d021a10ac6ce834d029e010400480270ae2369c31b9545187101060b381ab130221944508aff10ba454c733862d08a209740869141037210ac6ce834d004a189447f80410ae21bc465f8c9118864f9416d845f0e42128c4e594fb012107a608f82548357053c55e814f000e2a740b38451023e1d540048747126658e43628aa482cf059c0d581e9029e007407c855106b22efc9e785dd0d9506ae00e81aa83d3053c0ec4167803a2f2a0a7c025013f34442058d4b033e567c07a93c702ce027c0c34025804a053c00381cf995e55bc62b41a188ae30ba0a7cb65004b07a40d081cf0c5a0094086845104ba1ffc3f987c3029e001c53f9553151107a60e781a10c5a0094086845104ba454c02d414f834200940e7862d021a114412e87ff2ba6454c42e81e9029e001c05785cf285a36f4372821d17b907a6228842d03d211d20e8c01d171d073e00e81a101b606ae0038ba48343009408681a103a218b4228825d22a6217459e898114d1068601281d10c5a0434228825d22a621740958b3d0b422d220c1c37503065092012c01d000e3a3c01281ab039e06845c28a8317ea2f6c31680d18ade03420d0c01d1d1e00940d581cf020e0684316822301aa51147ae88cb016a581a111cf911551073e0128bfd003a0094a1c851703563a3c0e79447288a15c414b80090ba232ba0e7ce8f004a2aba0d5cb65004b06ac01287c3003a2e3c6a385c92ab216ba012ce8f151a3a3c0e782230c5a06ac0038225004a192c003822508a2089c55d87692c722d9c129d0111275089e22895c5157508967c88a98839f088c0d58e8f000e2a7411296390e422614a1b8abf039e2a92112c45112ba066c55e42239d1e076600e8a7a83573a3c00e81d90356041c1118b3d08560d346c98b7484472c8c111856f1eed076659e81d11d1e06ac4c08865114218b42158d9d169226140048aff16f5074600e8b2883573a3c53440258f8622ec3f99553004906867c88bae833b02c43728dbd2859064e1f5819c8307127ca1640dbaade2f2a068c49b0c95026e472800a811b3924637401d811a00740d082650135030e5e982bd1875026e6098cc5281e310a046c1a104ca002c00e80d101362a2455c8a951c9a2aac151952511dd004e00981a5044e023201dd59f0076074440e82248077118c36c8813033e00ec3068182803b03440d080db003a36d49a880c2803b036c0d080d10136002431585d104ca064c005801d0ade393465441939c9a2aba06dc0d1000e0a4c0c9800928964d44a29844b001606ac99380da8357119c0d5419381a209942e8862b08ce002ca9283a7032606ae54b96392b4e2a920d0c6670135064e003829309a10346068809a81f3047c004409b81f2064c0d08db504ca026c0d58cae8343064c07c81a1013632bc22e8ccd182618aca2294470ae215bc2e78cbf094a33120d0c19301f2068404d81ab9826452462141a1832603e404d8c131a8e11349d88c90813703e404d8abc83272dec07cc0f904ca55bc00540f981f2064c6da8b64832709940058b7d023f336457f40f984ca002c055842908ce026c5348b2b01b7348423a40ab889e2d2204dd5c301b6099404d8d5500160cb40558cae81b7026c5bd40ab98263244662844d07d62d9a04dc2650016026caa987f310be22ec19680ab15fe002c07c80db22c2076431486490b9e11aa07cd453001617e41c840db8bf2308c2d08bee81373554132832d2b8e570c04d8b61168a2ce40c98b70815735540038ca917fa4e0c62b409b803e361c0dc862b16ea2cf45ac8b6516920fac165885d10ca229445089ab0b5a12d412f8b6c80c332cc2e883de803f09940054007871e001c005801f280a0184008809b055e231443385a1176d018600f838f000e002c5c7401f80c250141c780a1003e069c22280070022167404d80ab0b9e175c06d93f91a96074c52380c901f20aec0588cb881b7174455e87c10ffe454c482885d0b420ac4355842681570184a02838f0142007c0d3800701360044315859d1e4e192446288670b422abc6a581d301f101861c780070022094c1c780a1003e069c003809b08ae3c9cb0081b91a76))) (q (ReplayFast.packedGroup 6 0x31ec0ff94532a0e00220adc2232aba05fc1c7887b05be231c166943b01aa0c443f887f70de2454c3eb882707c60bbc147827b02b620d40f8c79d1951056eaae82230f361cb438c815b0ae20edc2f88ffb016a143c3c382e70a21056e31d81f102b60434041944f2c6e4012112d43b2aa6304a111c0952aba221210ec3e30226115c23441f1a28a1f3a0ecc357231d074e214952e812b1ef404a41098a7a502c015409591320252076c12b130902563ce809481c3113c339887b0212231a04ac1d903a603843cd8095002203b40028673013e231c21a8e430ff6243c1ba865c83b303843cd80950022074c0768005046a03d431284090a2e18dc38991b481c330bc04a8011013e03b407081ab0f36074c00284bd0ce631ec43d88c7086a0dec16682310ff2390a070c1ab0f36025400881d301da001425e8673013e31ec43d81d9051e08cc3d980e10ffd07660e980ed00be0012076c79b03a6523407641d3812a1de2076c79b01d9074622a81f0839b0d1c25c40958f7a025204fc79d18ad02563ce809f118e025433981ff01421e6c01c84bd05be542c3fa889d061e315a058c721090204ac83540958f3a07343cd81ff012a0a440e840958af6174405885f11ff64ee43c386e50e9612d43af8497012a16a20e8c79b05a21004147862b02ce07443f8915304ba043474741d1813e231c43d83d9019250920e6c09f118e32a40e681ff03a23894249887a83a31fcc45d87f5113a18ac3cd85d10af6191c2b583b701623fec1e886e4839b027c4638c57024f07fc091c5d1011f15ec04740ed815e0dd40e68e8e813f1e7404f40e1985e56ec63d409f9132027c02180e127d6315c339879b03fe065402f828f02ce0bea070c09f0072501c339409f8f3a027c07080b103a21b92070d407195222641db856b024e4fe48b4812303a635cc5c980e101da07fc147846510f6126430486fb18f644840e382fd204e36bc4ed4127824e02bc1b795d6824f501c65483b703fe12642bd8c570bae21ec3aa87428157049c1af841e81370764055809b017e078c11193eb043a315a111c1d9015618ac05f8b510b1631b210ec5d90c56192445c9153017e4b1c5d2409b83c6026c055c43503b217640f1862b0c9222ec48287970de2016421a81d90bb218ac32488bb120a1e5c37880ab043a1e8423e421d87c20872055cd5503b217643158649118a219c1f081e311ca2d940558e7a843b2d9448d8b2883b3060c05081d915e9083607b82f7052103068a58ae1068e03046a741d9830607620f4c363024e123a0f1c1830142001401c8b1915ea076608f8b1483af0774ab78c4283ab46ec1fb41d1a65250b20d5cc2f08a631ea0c1c01d06de4f5400e863d012e0dbc057849307ee0a1c2828067138e3a3c0c1820d005615740dd8f990aaa189c3b6873f0715068e1aa92fa82ff4c9c0bf41a18882075a0cec5cf0439059e22881a0829f049411e413b8c5a4cc207cc3550c89038e0ee8c1c81870b8400e40bf83fa068a021c38f008502861c780a080230e3c008409781c609c201cc1fd0071024e3018578808315bca218d08804f10cc0cd8024803b501400e40258c5a0ea4324401d80822ff4020801d004a009c049856f155d024e37586190c5a03645394027804a010400e802701262ec431686eb0ad606b464d4093804e009402091e70df6242c486888b114207a40d68ca0804f0094020801d000e009c04986eb0ad6067464d4093803a01040138025000e479c375890d0ad6228457f819d1939009e315862d176500960208027003a2ebc012862d04d900960038041004e314400e8baf004a024c652811f1945024e2f58093044631d2049c23308aa31441bd85eb08620e8c4818851059a30a423580932786077c1eb4041817e025c3168041004e10bc606813b035600242f580f90186192c2b7858f115a2a02061c041012e02fc2178027181a04ec0d580090bd603e4228862d117222ec4629153120a219c8a0825d08ea06e408683450c5a053c9e78a8903c6556c061414fa79e2fb207cc4510c5a0fac2fc86a510ba21940dc915311420974325810d299a163a05fc0bf035a053c07c80bf0bd6025c020816718021d54499822317d1059e316856b0c9622e48a99141037211aa0a7c0f9017e06b42f5809708a20104013800717ba053c5f040f9817e0104013800717be03e40588c070eaa24cc1d68bea81f3001c013804117be025c3168bff01f2301a05fc025012e1144020813b017e17c40588167181e1d54499874717de0d141df816e82cf10bc04b862d004a010409d8193017e02c42f88167077e0bda05fc041012e02fc09d862d0356300c2b5883f181d06ae020813b023e304a0b3c11f17d904ee0038be4817f001c020802717be302408f8c06812f0744020c041012e076428e862d0355010604b81d90082007405f89e70b4217e409d81e10ee650649618a6c82774b0c53840bf803a001c05f409783b20104012813b08a218b42f591e71af6059c481834522a6450412e81b9021a08b40b5809707ad053e2ee8499090a053a09dc0410bd611ac003801d008207640128ba50bd607540f081df05d2479c09d890f10ce17e40498b9083d315ac24c85ad0bee14c20ecc027198a001c0138c6703b200740138bc70c5a4f3c29981aa83b3009c020801d178e07640f48cc48447) (q (ReplayFast.packedGroup 6 0x15bc054406d86ae0b4c22f87ed03b20acc460814b0619017e00f87eb0039010e00f804303c6002c31280f5025646d407683630e4202c4280816880872954005801f003a1fac021801110e608d454e8a7b155e05842288aa5038e13f4b0040438022007c08f8abc805318dc807813700bd004600f801d03061a72005c00b005201ca005c06d00520044005801f008501b6008809500522bb2034c63b046e4b94266805fa5c6189428b84bb11a6132c30f83010b02042a014c06900be04f400f8011001600a4491838f00da1a740048b7b1826390c06a83490fee1f5c30e833b160101b6014801100d2002c00f892307c22dea034c011005200e4034805f0022002c00f8029124632bc06788651142139c6ab8cbf0c3a333202fc05f003e004400580291246355455e405f80be0044005801f0052248c00f8caf10222dea02fc01f0022002c01489230072017c55e40298022002c00f80c10052041c56740298022007c00e918901ba1484008800b0182032c08b844f06961d1c3a9874f003e10d41e2885f0fe6060c00e869d0c5647846a7886710ba00a408f80c3144e01b45bd4117803e060c1c7829481970044005801f0306007434e811f195d01b6118895d1a1e065c0c48397019605340a18851059e1bf446b87a70f56145414e84b70c02167c03640dd8022002c060801f03c60014004838f0083047c00f81e3000a00243158cc5052a01045bd40d1803e078c0028acf161e29540db80d081830044005801f0182018c58a811f279e2c6448781a110ce2c142d0914b15c10306008800b003e078c00280090c56047c6628abd0ade00a47268cae8053007c227834e802300a400f801103060372014c02903ba007c008818315da010e4918c428053007c00881830086030408b801f0c5a162c21d809b03c6060c00f802918da063c18d8024822f007c0c18af5020f55bc58a40c1803e004422b81830086030400f810716a2248c5bd4107803e078c02e914b00b21bc40838c57022e2f92060c457003e060c567801f0306017458280c103c5045e1a38d4e820f007c4918269195d00a600f8c6f199a02b4013401180222e64008801f0052037602188a8818f248c5e5402980222f2c00f801d0d3a00a40088aff118a219c88b93a1176d00a653d801180520044039c01f03ae2d22008c0730052007c1f1852b1e4e1ffc3f98011003e2dec66287c3287632bc2ab8c128023241400f85d10bbe004434e801d018e4f3c5624073805218b400f8295157a29a400384430022045c57f8e6711761ce4552402980e600a206cc5170c6e12ecacc813280e7007c03981dd1886047c491869d003a2bb2039c073003e0f8c8a988b900c6036458a84e7197e3c9c2a880ac81b318b400f8aff0c92027e18d800880e70014004801f00e6077408f8c4280e7007c29584ef1e4d00a6014801f157a018c0218a5512462a72014c0050012007c04f8abd152e007408f8aff0ba2115c2238a9d117658040d38905038e2a9401493c100e62aba04fc01f00722c3c576852b14a9025600f80190039018e00f914b0039001600f80050d42007202ec01f27d6078a00fc0632aba017400f828e80c7018c111856f013e02540af85710c8655743cd83b703e215442f88ffb0f0e00240ff92eb101a1d7c0cc87711b92049a04fd55d00ba027a031d55d00ba025404f815f03fe051c0ad80090d3a17ac03185dd076e036422281a705150366aae8095044603740ad81f10d3a21ec06c81071eed018eaae805d013e051c04a822302be056c0048281024e115434e887b0bd6539c31680630c8e2c5c46388b9037211140d3915304560974086817682b7051caae805d013e18b40ad81710c8e21ec45c835722a646740d54147aaba017404f822303ba00440ad867681bb5574111879b02ce0374358887a81bb088c0b3955d00ba027c04a815f0f3605c400494e70bd60aac0a380dd0f0d05c60b8815baaba056a0b8c0950446557402e809f02be18b403188c701e207440934167aaba017404f862d03ba00441f191531172059a081c3f110ce210c9f1812c803305c40cf8611020600640d94171911206bc2088447049621dc12741038c7606940cf861102e2040a0dbc62b163106ae733812682ff17c40db8656824f1e7463d405d9676049caae867300ba0c8c01c41278f3a049caae809500ba1a743158223229632a42b781ff0eaa17442bd86471176226c482859310ae126429283b7106e17c46fb41678c8e056e2e881fe824f0174aae88c7012a049c34e405daaba01740e540e187d6074a02ed55d10f60384aae805d0ce600e431282cd04460d240ad828f03fe177c0ca875502ce1bc442b95231212032444e87b52369059e31d80390a2e06542ef8625046a5574111879b0e5a4bccb1387190e3a032407d84970b36227c3eb833b076e128c0dd878b0e7e09e43c0838b09fe05c41c4415b859a0d240ad405d8f3a059a009d44d00ba076c0094167859a088c1a484312aba059c654856f01b2268419e86fb176e0434a2781ab28be31ea0b3d55d01c2059c3338bb682cf0b3411183492aba056e3cd823302ce0f8c10e87ff0e1e0bc4378872c81c35574111817f02b603845fe8b3d15c2113c2da40e1aaba231c0ad82232aba50ec18887f10fea454c44e83e304620b3421880950ce60384147878f2af2) (ReplayFast.packedGroup 6 0x724275912480c713dc6d04061800a567201dc1450292054478a402f800a327c55a834b186d00668d780792375002e9d0800b000e002444485eb1a7e001c004853d119208b40bc802b00ea1c84377400b8032002a016c6310cfd002e003800900161dcc232821f1112111c2f58235005a568cad891ef00c100b644480070012125429e800b0ee617ac114822d013a00b2005c007001217ac22382351106002cad88077005e0c848f7860912960784232803a8017001c00488890bd6111c24a853d29ba50f44a5824f099a002a030d245123e0e3201dc4250e821e12017c1df00f65372016c447046a06940cf800b0c360e32005c1a5033e129a003c00b04ca001c01693f91fda0ce4789802f001603c40d384452a3a4a0c0bb402f870a062a003c02d27f23fc40738006805b1edc0028c71001637bc002800b003a00bc013802d073a001464b8071183100b6002803b0f360074017800b10e60d5c9748bd1192e0d6c0e3837b07a6399c3af880110920f3c3c3829b0be200b47ff403b800a00bc00e800b004e018c01d8bd1000a0074017806080c7018c036826500e700145e8406d800a10d4317819319124b0c5f84063800a21cc5e8800500c318bc21a8193192d017e002805d2586332202ec005183100be005835d2b520a9c017864080171edc0054043800a0212005c0050016010404280268083001463840118c5e3672005c00b0022188c18a4011800a31240088025800a333a008c0250022009c00587550cce0d2c0028cc91052306201cc0051912503c5f84011800a002c7268aad00322fec1a482cd195a1d54a958010804b006400540118cce329a005d3d7000a2f449eb800518920014012803908a218bc21a8d9d069600443e0879b0ffe24146678857000a1bc4412823301fa306441a800b19920324a3640398f6e009e0028ac0804b4f5c00fd405003b001465a40118696113c90087c08017209408d4007850a21e41b4939d146900160058265000a007c005800705a6039400e801f000a001c050800b03060044315844306ae462c45d864b1d8e1da200ec0050142007c0c1800b000e0b4c245804314d22ca45b2853300c5001600e800502c6002a002c01d0016009400f809b000a0232012c00b003e00740f180050306010404d80ed003e2e84578820318a50076012801d000a010c005801f153a2d4457a8be5007250ec3f988bb0e42355c2738c6f0d063182012c041004a0074002802715e90076005801f003a1fac020800b003e00740028a9d18ae1f0c8db8ba48083010c0028b50804f1a742ec805c804b010c002800b003e2a745a88c570f8609945d24005804a002c00f81e3000a03b400f8183015900960138005004a0b5c04f4027803e007400587eb0082009c00280110ba2007c00e800b195e1f0c8db8bca8083010c00f8294804f001400885d100862dea012c04300720342002c025003e001400580a9004e390c3f988bb0c9218a44a18072804f0014012801f0306002c56c809b1c922c62012c041003e00140c1804300be10cc0138025031e2c5202fc01f0c1501060548433003e00140f181830016010402f818f004a01cc0558e51023a018202fc01f03062c5458c80271ca22b6202ec00b003e02fc34e4005818a0014021800b003e0a54054805d00820024036805f0c5a1fcc3fd88bb121e193406185711062550c580405d8152007c00880c100ba073a062c0430016007c14a80a9018a00440608123039e1f0c00a8bca818b02a40058041001201b402f862d0ff6243c06181ed00e5030e00f8936818302a4005801f003a004405fc353087e1d1469b40a98086007c5bd8923023e0044567406d8d3a0044021801f0c9222ec3f98e43126a554c36b944715b90176214801f0c56017422682668083007c1f0804080bf1a740088e43044a2952020c1231629001600280090086007c020405d80862d640918c90808701b402f8043017e00e4005805d0bb2177c2f18c6907ba316a02ec043007201b4005836303d2010c05f805f00ba002c00f8ba508a2574cb0080a9021a06e4aad40a980ba017c02180bf03fa007c5d289390c5a031202ec06d00ba017c02180bf18ad01b6036804300be02fc5d280c10152002c021803907aa017c05f801f18da2f9414985df03510306005804300be02fc0608def17390306005804300be02fc00f8c5718da11041b085df14c24f4462640a98086017c05f8a9c812b145c921405f8016010c01c88e500be010c039c01f018d017e00f80430c5a017c1f884291a02219445086850d4a06e447b891b001632447328ccc805308d4390802880bf002c6f78043003e248c657404380be010c56c806d84ca002a021c05f01422bd4021801f00da2c14299893680db37bc0054063848614da02fc0630016007c00e887300be452c5e3405f80c60044315800b003e007443982d3008615bc32588bb120a017c5db85370de201b44a78ba480db002c00f801d10e6004408f8bca80c7018c0364061803e32bc0308c5680db010c005801f003a0b4c008813d00e601b404a80a9038e25142b787691d8e319a054c01f189a10bc29982430f2d0256005801f003a01cc03680110c5610a40c9811f192101b6223823500d901ce00f801d088e08d4005807300db34fc390806c80e7004400f801d00161fac00f8ca918f6)))) (q (q (ReplayFast.packedGroup 6 0x118c2039585030a393409e81e501be24fc8ec88ab013e00d2018c61d015600c40388053008a018a018c0710096014c02280e7002617a40428609015600c403540858c7245642f4807100a601140c2801b1c9a039c07080130c7204e40428625006a514c40985b9013f1364017c13d0152049c0a5802f02be45942148755091902162f4807100a6011411b808509b202aa038c01301c2561412c40318996027c6bc80350f5a022c2d28cfe8037514c0688031017e006c0098031006a033c07383ed019601c422e80d70c3a052a06bc0d71c861fdc3eb856d011605548c38212819f051c065c013006200d407380cb02ce0584120861d02bd032e009801b006200d43aa837b07da553c06581190c3a033a071c177034e050a018c03100e2117431c836d0e12558c09a4031806201c41b99246806301c407088e50c72038c8d780eb201e1c9c01840eb80e2156c30940e3a5c61c9c3928482813b1c1436080d2803701c422e80e701c2004c04e8105023e239407183490246026c07581b50036160c08681b10f51041607080c701ce004c08e813d0c3a065c120811a813b038406380e70026047421d813d013a038c472811f020a4cf40cb409d81c2031c0738013023a10ec118816300e204f4229809d0f3618740cb808b023606446ca85e102221fc43fa832f042a48dc1e084770245041666d80d7035102760708071018e004c08e81b1023606443d083731fed01c607380e100260994a298071018e04740718163022e041422783ef013a046a038c01328a601c4083812b02160a7c0a4407181a2039c21a945304ca038472187f310be00740388165869602b209ac0eb1025043621f8335034a0a2438140eb83ca03aa082c0e30696045a078c1910235039e01380e106ea04a46aa801d01ce359c04a40e78252361c082816a81c303540b280e101ce239405640e781aa04a41ba816b01aa0dd40708283025202b423194210e42515c20c840b2a99038606a82831aaa00740948d670026060c0688109029a01741f78347013a009206ac043004d0316254830680e305fc038846e8183045c06c956f0289004e2f5926f289a076c2f5822d0452011409782490b060ca42ad8277026a004cae3892d28960ad4a2993511b6a035406c80c50182031c0b3834b07d610a40708de120aa422c42e83252af103560ed85eb289a08b4041810d28a6571c9a88db501ce05e40ad8169085a0d2c3f080d510ea03c2073d351015a571c013944d03b617ac1168229008a04bc12485830652156c727876b030a020c086892d03b210b41a581d70fc21e6c06a80d710ea066407341d9a89a076c2f5822904ee512c2258db5022e05141bd81d910ea03920ecc43304620b3406a88510fe24e020ebcd0d0789046621a8755032a04620b2c09702520d9c6ac8d87082607940f580df29ca05920e9d0231e82081c88941d1839e13747ad41cf8392072c27984db1e9d072e27b84f50731061e5eb818683930e846fd84f909c644a20e3c45112b906f6220848682030c640d740878702118411b8443049a4d3c99087590202021c51e41b7ac2209f20d5c5d5035506ce3d184a0835f06f438841ab87e2065412341a988f21f920d3c1691096038a0d2c43f06da5292051c375058d00b6051836727aa124c01640a3815e53a41ba80970a7a028c077816e83431aec0d087650cd6198c476853883431aec479889311c22344330853880bf061402f419f8c5e06fc3e94005800a2de201ac00500690676002849c832f00141984193800a2b5a0c5c0052b810626002958a83070014ab0417f800a4aa20bcc005154505de0028aea82e7001451b4171800a332a0b4c0051849059e0028b5682c700146254161800a32220afc0051905056e0028c78829b001464b414b800a32f20a4c0051625051e0028c8e828b00146564143800a310209bc00519a104ce0028ba2826300145da412b800a2c0a093c005193d048e0028be2823f0014632411d800a2bca08dc00518d5045e0028c548217001457c4109800a2c6a083c005159903f60028b0a81e300145f840e7800a302a072c00517f503760028c1081b300145b140d1800a2dfa067c00516d5032e0028b72818f00145a740c5800a299a061c0050ae903060028b46817f001466440ad800a3122055c005198502a60028c5e814f1c1cac040a186ce086204fc78b0f1a024204ec42d25ba543204dc3690e12558a04ac00516fe325c638829f199d023603a84ce801704f4005800710f2069c004838327f2222445740858aa616ca02fc6231dc100b600293d318e200149e9802d06ea2dfc6688cc9199e15ec3aa849d1a3a1e6c2e9817f198500b600293d306ea31c45bf8cd1199e1d549c1857b093a347460c879b0b9e091432b40298052001c00485eb005a0072014c029000e00242f5802c8053001c00485eb0026002c003800900be567c014879b00ba0214a468073000a08cc0b98c70810b18944c2813702620ee420e81088053017c3128517000e00242a886370bd608d401480d900ca02544698581037635e418084cd2b464b0202fc00b000e002402f800500ba0d34ae0806100f601c4237885f120a01e203dc79b2919017e005805e80f300146388cc9199e1d546f44077800a31c49e78cce80e300141ad406d800a2fec653940f1859018e053819d00c6) (q (ReplayFast.packedGroup 6 0x72048c091003a0d34a06805c8123024409e80d5018300a404a4091827a03540148145022e036439080c101221e6c107403d9b8600f207dd08720fe039484140f1a5ee03c2067c4b1019d03c66e183e681df1b2485e40eb806e0c9a06fc13700e602b4adf8108819f037c85290b9019e426206fc0ef01be03ac84940efa146034c84b401189e20042075c4ed002103a62b6801081cf13ac00840e589d20042071c5db002103862e9801081bf138400840d789ba0042069c4d70021033e26a80108197134c00840bd89ee0042055c4290205029e2288a04813b18dc04e40a389d22452050d349036d027e05980a2811703bc050408186d2029a014c13d005101562148404807300e404f403da5de022201dc5e1002100ae0458010801700ac00586ad0b960adc01d816d004d00ee356805525de18cc91c84ff0ca900ae01d8a4d056e4bbc42a82b725de002c994802b0ab213fc32a802680770adc4e1402b8c4214fc42a802680171ab42e582b7254a00ec09e80551a0a1b4404086ad000600f405e802b001614fc05592d5251a16142ad87c48157015401d803d001614fc04080bd01fe0a846de400b827a00d4920800b246500f615b86ad0b960e9201dd2ef09fe1ab42e582b7019600f406780ab007641a2067c03d25de13fc35685cb056e074c0678151220a081c81040ab861207e201ec0cb25de13fc35685cb056e034c05583a5007a0c24108820b1ff1034e35685cb056e0e9497784ff056e00f40a8821120e100f601e80cb8d5a172c15b92a4807b4bbc27f86ad0b9607e401e80ca819f1ab42e58f2881970c2478c40c7814a026401540ab815608443dd406380c6144400840c5a10e42047d4928f210502ae7a882091e41027e08583eb0239018628780610021022628584d90021021e24c801080bf0dec22883f108520402026c4450099013e41287f3047d0046055869100222db40628b0d198202ac65f80871942013c630872b03561e6c2a08bbe809f33040628b0d00222db465f8087194210bc2bd85d50156188c222805f070202245df82330c5e4b1c3ff889b120a20dc289804f030a3e141da92ef0e961e642c986f10a4a151465c404f81561e7c2ea8451037e013a02fc445085e17540558623190a07041f7805f177e093c0c28217065e2184aa8879b0a81017e64283ef038202ac317805f13ed021e66080c5161a00445b685d50156188c72687a3268e06f45df8185190a2e9c22a804faa2a3c7c6854011818a2c3466080111942027c63080ab03662efc3d180c726fa2ada008c0c5161a33040278ab70022021c630809f9c861fd444e830f197d021e21d8cbf2a161fc43fa9153113a4b1ca838bbf0e961e3c0438c85049a3014a3d80d2810f07041f7841480232adc5868011177e035c6308087013e351c60280cb019d021e5868ab701ae31840328087180a452406940d78876063c08781d7013e034e00a8c38819f033c35f885e819f019406740cb80ca2c341a292c518c2032c42f80cf8892021c64240cb961a0d149628c6108861ce404f8576802310ec22892c7123600446a387ff18c230e460283510d7d013e0628b0d1982032c6028367019e013c5df92c712361ffc35f8c60809f0d9c055879f048a013c85b8cb90956213a067ccc1018a2c34055879b019e2efc31a830a819702ac065879b019e2efc9bf8b4118721b9c65c40cf88a2067c65f40cb8196193c0c88cbe819702ac378879f08f9031e0df862f018e08bc61c87c10ffe1fcc1178c3908ae50ec5028c05030a0d940ab40c78f4a02aa062d3d3015501e6020802503360342002c005020e04740cd8148800b001407880c68037010c02080c5027a114421483f1019e12e400485b501a201e48a5835701961e6c00d86a7015501e609e83f10852033c25c800908a204b4430832f10be2414021805d00f200942a88195027e02aa067c345018a1c84065879b0e69032e1fd8024818b059405a80ad027a0fc421484b90012114409688630fae21748a98113035e095c0a681b90b6a1dcc0688eaf0156022c0a98159019215b405f933f0a2e189445b40b580860102054d2ef1201027e2268c848123554c8c68856810b10bc21c80e480e301c408b842d018d01c6214843301b1004e009800880db02d424b86e480d702cc199406980860302030c1c9039e072c0e88f4c809702949b040478c42145c44b404586ba4c0a01cc3ef07e2058a00dc025007202fa007c0e10082003c05f8013001e00d4073861d0156006c1f880250073065424c85e10eaa1fa200dc01b1c9a0072018c01d005f113c056400f803618e411b85170c4a00c43cd800f0c3e00bc2c0809d0e59003e00d86250a2e003c31c86170f1646fc07480fb01be08e411d402f8e3a1c6400d86250a2e18e411b88d3005e187a018c01b0c4a145c30e8639046e019403488d30c3e1c6438e802f8b02034c04880c50475003e018846308c201148d7801301ce04f4070800f0c3a4ae40c2801b1c9a0b14977803900c600bc07e40398062118c2308045235e004c073813d01c2003c30e92b9058a011c00d836904d6112c0c28e4d0b9e16dc3c1879b0e52038c034803500da00bc030867907de00e2022c01301ce038430e803108c2118c203801b0c7201147268261009622ac0be404b827a003c95c8185006a1eb404f404588c2) (ReplayFast.packedGroup 6 0x9c00783750f363b9412286f10e023b341a0400b815e002c2f580d8801702bc00583f6801f001c0138375001e0074079801501f2120415c891c802b001c0138017001e007400a8019229600d432f803901e6020422382350012119401d803d005a092c01481010d7900f6003802701e6020404b877f0efa00fc063838b1bc617cc0dd827f099648ea01dc375016602243c48062802b452c00a9329009d00b62238007004e03cc00480630166378c125809300530024003819303ea00ec2f9902d206a3da40519028803b006400e8035002e1e6c014814c803b003c003802700b2189407a8705236a01f46de804f005a007407a8625236a0dd490682c8805b03b4058401d9b7a001c0138375003a02949dd401d858646bc030400f8032005c01680ff003a0064068879b001e012c003802706ea1a7c83483cd057e0bac06e402d81a200640038017004e1e6c0078375005a03242c686f1008a1cc438e895900720afc00e402d8032001c0138017041a022c068879b001e0dd404081a302d60bdc2578033235e015c46e86f100720f3400e4017800e009c1ba8017005a03dc42a8290805b00740168017003200f4042800900e60174084804b015a073409b403d829a001c013801900120dd403981f3007a0422016c00705a2009a00bc14d003a00b40038009004e0dd4039805d05a211f411980ad00a21cd400b8db101720102014c0850052008a016c01d003200d4003802706ea0b4400b8959005a053401ec04100be02b2016c00900e5008e02e91e7017d006600c8007004e0dd401182c7001750b400585f10079008e00380af004d006600380270bd60eac00c80ed029e075200cc007004e17ac1d58637004600b400c91af1f324b04369402d800e0fdc0134023835a17ac1ba8721015e2b8c031401b8ee6238a007c01b0013001c013802300120dd419982211b0d00260048023001e17ca004c023000e009c004826506ea02cc17b809f0f1205b47cc83bb0111008e0118007004e0024132837506d600b48d78061013202cc8dd8671019d00b60038027004635a40048375058e02bc016804b803a05341f780fe805b003c09b8007004e008c6b4837505820a1416380af013e0994003802706ea007405680ff00ba038cae54023801e001c013837500d600b40038027001209941ba81290e3a019c011831f015900b6003802706ea0994004935900aa012c14c9405005a04a46c38039217a031202ac007004e002413283750ce24d6435681291b0e585c85e80328063062c00481828053243c43394cf0039006e0c4818b026100561ba80a0802703fc1f880408013026c003c13d280a0354020801d004a004c0038109032a1d540148027002a00c40b2801b01560de44518a15061e0022014c00700260074132814d0306009c1bd801b82ca009407f8755032a0152009c0d5000e009c01480d10082006c0a2805b0025006e00d80d50182009a00dc0d5004a010400d803101aa009c01480d100e20244aa987f310be01a423a879b291a002402dc57b2aa61fd444e819b0eaa016a034c0d5004e00a406895530fea22740cd80690eaa1e6ca4680090af6016e047859900da038200dd3b1000f035401380070012016c039801d0036067404a807b01fd016e00e8027005201e2003c05b000e007403cc073004e006c07f405b803a0104068802700e601e4012801b0c5e03fc053808f0372173c29180e0807700ec071817080af0dd44e1404f86ea02cc164404d9e56039479940439fbe3f8c05e8f16807f010c01f80e701ca3d0a021d10f1e82004488a403f9e7e02f4888402ba05e039c8154005805607f43cf8004805712ac35483372c2205040fe803f0dae00ac0748d771eb100fe1ba81f68067034c019909901964292019c0e501ae424a010c375088a0e04a73804d00660ecc8a78021007e0ae402184cd009e28fa019d4e70eb62034a1a80bb0242015c139803280af539c3ad880d017604841c08057099a07ea02bc77300ae07bc09280b680af0e040fd404d8ee618dc2618eaf0bd207bc0f389470b860ba409086050099013e174828d09120b749e34043888a0e0405483b3229e008401f82b9011100fe3b992b7262207bc4a882e9278d00de02c8187013a1e2c2a3402f86ea03cc346842f06ea52fc3cb874b0de21d2413a400d81a200bc05a800d01aa062c1c7842d077a08c40b9805d00e604dc02d813b22a619bc37a81c5038622d405683470b420b3408a94f3038e217c428874b009e1cec075400d81aa0dd402180b503160e3c068842d006e016c006885f0b4222d40564037805e0172006c23104de3e441de87f3120a364468793150f2e061401b80cd05da0b943a58df3006640ec428874902ea1cec3df87b110d62244006803f0186015c88491cf0d5a0484189402f805e036a05ad5c301a9026eae18026805f026cae180d1004e487409c802f2a4a00d408780b4813718ec90e812f08c2204c04d826281b703440c5810301b6009c01680ff021e010206dc10301b604141a2834b015a0b4c39087ae820b034403c81c681b7034406d813282071b7406840d987ee50b4005c0610016018a01cc03901b204aa080c68102f64d3a069d0a1212a034c85640ff81fe1e7c08440ff806a3acc08440fda36a35e4906816e81b300e40ad83ed022d02461ca809102ca))) (q (ReplayFast.packedGroup 4 0x408c07290248057003c01580e5203e40dc1e38c91010e322a015d02f203a40c481983c7034100860029000801300140078032800b0074004801d002a003c015804900a60084002402b803a003c01084ac80530dd41604005806a2e4c0028042802300a40158011017a409a016c46d20e500a67908f1d01ca3c8a013c2f90e1a1ba4473401b803a006a003c047000d009693f80068047337400340219d66001a00fc5e5000d00763cf80068037196c00340198ca2001a00bc621000d00562f780068027004c03a80148027001c6408013237a00540ae931b1c4500560038621236a057493f4013800e18841ba869524fe057407e400f8bda001a006c00700ca1e6c72b400b91e2001a004d3f3000f007c2338007004e002c0848009001e001c0138375002e02b4006879b08fa1bc439a801501be1dcc00d87870f06173c3a5880d004a004c020819510ae2424197889d0436166c0418497007d005600380270f360dd439a870f08fa1bc421780310ffe200c4128905105a005402e8347059a47ec9f7832a801b003c0848017015a0024039842f000e009c00c80df026e454c503885d00261684006818d00b90066007842f0062001c0138019121e219c23980130042003200cc077001e001c013800d006e00bc0114017800e22d40134015800e) (q (ReplayFast.packedGroup 3 0x14007801f0012004ca7c40098002005c00291b480030014a02800f003e005401a80091b860034010800b0032007497b8075011a03c43c1931b0cf619c43ae802301f608040008fdc80474aec1d780288003080400083c90e16008c07281a12161008e7f190c925760dd4016401d807e08140268f2e80170074005400d801e009c0068022804f009c004800f07b619c434392bf00321e0c3ae801f1b862372013c00f00120f6c17c800f003e002407780190e59008e00780090d0e06041ed8671002a007c0778e1500fe4a3400e80230e5a0da40134021800a003c008800f0012007c03a931b01e24bdc0108dc30056) (ReplayFast.packedGroup 1 0x6c0008005001e007c00a80090112370c0018011003a002a001ce150d0e06041628003000d002e00a80fe8013002403a800100de0092004c0150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41228 : (runProg 6 (evenMask 217) (s41228,get4 s41228 0) p41228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h80 h84 h92 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7297 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z568,(R (R Z4552 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1477 29),(R Z5466 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6332 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z130 65),Z3656,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z130 65)⟩,⟨(R Z906 u20 20),Z4801,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1656 u80 80),Z5666,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z294,Z3868,(R Z7605 u104 104),Z294⟩,⟨Z1133,Z5006,Z1133,Z1133⟩,⟨Z1848,Z6010,Z1848,Z1848⟩,⟨(R u120 Z2764 120),(R Z6664 u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6164,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R Z7332 u92 92),(R u65 Z28 65)⟩,⟨Z600,(R Z4652 u106 106),Z600,Z600⟩,⟨(R u93 Z1497 93),Z5522,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z6360 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3713,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u84 Z177 84)⟩,⟨(R Z958 u20 20),(R Z4842 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,(R (R Z5716 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z6521 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3999,(R Z7743 u104 104),(R u103 Z330 103)⟩,⟨Z1158,Z5063,Z1158,Z1158⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6771 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z488,Z4334,Z488,Z488⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨Z2197,Z6206,Z2197,Z2197⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7053 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R (R Z7402 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4734,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),(R Z5567 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2441,(R Z6408 u92 92),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R Z7472 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R Z4897 u63 63) u127 127),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1791 u39 39),(R (R Z5778 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6560,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z356,Z4086,Z356,Z356⟩,⟨Z1198,Z5104,Z1198,Z1198⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z6831 u92 92) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,(R (R Z4419 u63 63) u127 127),Z522,Z522⟩,⟨Z1363,(R Z5278 u106 106),Z1363,Z1363⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨Z3341,Z7085,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R Z7419 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z772 u80 80),Z4759,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z6440,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3821,Z7499,Z275⟩,⟨Z1095,(R (R Z4965 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1826,(R (R Z5970 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R (R Z6606 u104 104) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z385,(R Z4162 u106 106),Z385,Z385⟩,⟨(R u120 Z1236 120),Z5142,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6128 u92 92),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z3019,(R (R Z6902 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z548,Z4495,Z548,Z548⟩,⟨(R Z1407 u92 92),(R Z5436 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2257,(R (R (R Z6305 u16 16) u80 80) u92 92),Z2257,Z2257⟩,⟨Z3424,(R (R Z7195 u16 16) u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R (R Z7306 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z575,(R (R Z4586 u63 63) u127 127),Z575,Z575⟩,⟨(R u93 Z1485 93),Z5475,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z152,Z3674,(R (R (R Z7439 u16 16) u80 80) u92 92),Z152⟩,⟨(R u84 Z922 84),(R Z4806 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6496 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z298,Z3876,(R Z7644 u104 104),Z298⟩,⟨Z1140,(R Z5014 u106 106),Z1140,Z1140⟩,⟨(R Z1866 u104 104),Z6018,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2776 120),Z6696,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z465,(R (R Z4252 u63 63) u127 127),Z465,Z465⟩,⟨(R u93 Z1293 93),(R Z5215 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,Z6180,Z2146,Z2146⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),Z6949,(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7355,(R u65 Z32 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R (R Z4670 u63 63) u106 106) u127 127),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 Z1501 29),Z5533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6374,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z181 84),Z3719,(R (R Z7460 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z968 84),Z4850,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1757,(R (R Z5724 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4023 u106 106),(R (R Z7770 u104 104) u116 116),(R u103 Z335 103)⟩,⟨Z1169,(R (R Z5072 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1936,(R Z6060 u92 92),Z1936,Z1936⟩,⟨(R u120 Z2875 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z499,(R (R Z4365 u63 63) u127 127),Z499,Z499⟩,⟨Z1350,Z5253,Z1350,Z1350⟩,⟨Z2210,Z6220,Z2210,Z2210⟩,⟨Z3318,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R (R Z7406 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z715,Z4739,Z715,Z715⟩,⟨(R Z1552 u126 126),(R (R Z5580 u63 63) u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2458 u16 16) u46 46),Z6416,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨Z247,Z3767,(R (R (R Z7478 u16 16) u80 80) u116 116),Z247⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z4912,(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1800,(R (R Z5810 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2613 113),(R Z6572 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,(R (R Z4119 u63 63) u127 127),Z363,Z363⟩,⟨Z1204,(R (R Z5114 u63 63) u127 127),Z1204,Z1204⟩,⟨(R Z1973 u104 104),Z6094,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2942,(R Z6842 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z533,Z4427,Z533,Z533⟩,⟨Z1370,(R Z5292 u106 106),Z1370,Z1370⟩,⟨Z2239,(R Z6272 u116 116),Z2239,Z2239⟩,⟨Z3359,(R Z7110 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u1 Z103 1)⟩,⟨Z830,(R (R Z4767 u63 63) u127 127),Z830,Z830⟩,⟨Z1613,(R Z5632 u106 106),Z1613,Z1613⟩,⟨(R u49 Z2497 49),(R Z6452 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z282,Z3842,(R Z7515 u92 92),Z282⟩,⟨Z1108,Z4973,Z1108,Z1108⟩,⟨Z1830,Z5978,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z6614 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4194,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5150 u106 106),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u103 Z2029 103),Z6136,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z3024 u60 60) u63 63),Z6925,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z555,Z4514,Z555,Z555⟩,⟨(R Z1411 u92 92),Z5444,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 Z2276 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3433,(R (R Z7200 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7311,(R u65 Z20 65)⟩,⟨Z585,(R Z4595 u106 106),Z585,Z585⟩,⟨(R u93 Z1489 93),(R Z5489 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3689,(R (R (R Z7443 u16 16) u80 80) u92 92),(R Z165 u20 20)⟩,⟨Z926,Z4816,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z303,Z3881,(R (R Z7691 u92 92) u116 116),Z303⟩,⟨Z1145,(R Z5036 u106 106),Z1145,Z1145⟩,⟨(R (R Z1870 u104 104) u116 116),Z6034,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z6733 u16 16) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z472,Z4319,Z472,Z472⟩,⟨Z1309,Z5223,Z1309,Z1309⟩,⟨Z2156,(R Z6190 u92 92),Z2156,Z2156⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R Z6953 u116 116),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7373 u104 104),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4690 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5542,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z185,Z3738,(R (R (R Z7464 u16 16) u80 80) u104 104),Z185⟩,⟨Z979,Z4859,Z979,Z979⟩,⟨(R Z1762 u106 106),Z5738,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2575,Z6544,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4048 u63 63) u127 127),(R Z7798 u104 104),(R u103 Z342 103)⟩,⟨Z1181,Z5091,Z1181,Z1181⟩,⟨(R Z1945 u46 46),(R Z6070 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R (R Z2889 u104 104) u116 116) 120),(R (R Z6786 u16 16) u80 80),(R u120 (R (R Z2889 u104 104) u116 116) 120),(R u120 (R (R Z2889 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z508 u106 106),Z4370,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1354 u92 92),(R Z5261 u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨Z3323,(R (R Z7075 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R (R Z7410 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z721 u80 80),(R Z4744 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5599,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6424,Z2473,Z2473⟩⟩,⟨⟨Z258,Z3797,(R (R Z7485 u16 16) u80 80),Z258⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨Z1818,(R (R Z5856 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z4132,Z372,Z372⟩,⟨(R u84 Z1228 84),(R (R Z5126 u63 63) u127 127),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2015 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2963 62),(R Z6856 u104 104),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z539,Z4451,Z539,Z539⟩,⟨Z1382,(R (R Z5306 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2243,Z6284,Z2243,Z2243⟩,⟨Z3388,(R (R Z7173 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R Z7427 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4772,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1628,(R (R Z5646 u63 63) u127 127),Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6460,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z286,Z3852,Z7522,Z286⟩,⟨Z1117,Z4985,Z1117,Z1117⟩,⟨Z1834,Z5990,Z1834,Z1834⟩,⟨Z2734,Z6636,Z2734,Z2734⟩⟩,⟨⟨Z406,Z4203,Z406,Z406⟩,⟨(R u84 Z1244 84),Z5159,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2048,Z6144,Z2048,Z2048⟩,⟨(R u124 Z3034 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z559,(R Z4526 u106 106),Z559,Z559⟩,⟨Z1425,Z5449,Z1425,Z1425⟩,⟨(R u124 Z2288 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3451,Z7206,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7318,(R u65 Z24 65)⟩,⟨(R Z590 u16 16),Z4604,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3707,(R (R (R Z7447 u16 16) u80 80) u116 116),(R u84 Z173 84)⟩,⟨Z934,Z4829,Z934,Z934⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6513 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3990,(R Z7726 u92 92),(R Z322 u39 39)⟩,⟨Z1149,(R (R Z5046 u63 63) u127 127),Z1149,Z1149⟩,⟨(R u109 Z1905 109),(R (R Z6044 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6764 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z477,Z4327,Z477,Z477⟩,⟨Z1321,(R (R Z5234 u63 63) u127 127),Z1321,Z1321⟩,⟨(R Z2161 u46 46),Z6198,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6957,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R (R Z7398 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4706 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5550 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),Z6392,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R (R (R Z7468 u16 16) u80 80) u116 116),(R u1 Z195 1)⟩,⟨(R u84 Z1018 84),(R Z4869 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1786 u39 39),(R (R Z5760 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4062,(R (R Z7807 u104 104) u116 116),(R u103 Z346 103)⟩,⟨Z1193,Z5096,Z1193,Z1193⟩,⟨(R Z1950 u46 46),(R Z6078 u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R Z4394 u106 106),Z512,Z512⟩,⟨Z1358,Z5268,Z1358,Z1358⟩,⟨Z2224,Z6248,Z2224,Z2224⟩,⟨Z3333,(R (R Z7079 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R (R Z7414 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z746 u16 16),Z4753,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5608,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6432,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z263,Z3813,Z7492,Z263⟩,⟨(R u93 Z1082 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),Z6596,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4146,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1232 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2021 103),Z6118,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2976 124),(R Z6862 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z544,(R (R Z4467 u63 63) u127 127),Z544,Z544⟩,⟨Z1401,(R (R Z5430 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2249,(R (R Z6298 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3397,(R (R Z7190 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R Z7431 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4777 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1632 u16 16),Z5658,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2511 113),(R Z6470 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3856,(R Z7546 u116 116),Z290⟩,⟨Z1121,Z4997,Z1121,Z1121⟩,⟨Z1838,(R Z5998 u104 104),Z1838,Z1838⟩,⟨(R u62 Z2752 62),Z6648,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z5173 u106 106),Z1254,Z1254⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R u124 Z3079 124),(R (R Z6939 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z563,Z4535,Z563,Z563⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2305 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3456,(R Z7265 u104 104),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u1 Z5 1)⟩,⟨Z569,Z4556,Z569,Z569⟩,⟨(R u29 Z1478 29),Z5467,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2313 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3661,(R (R (R (R Z7436 u16 16) u80 80) u92 92) u104 104),Z141⟩,⟨(R Z907 u20 20),Z4802,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5667,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),Z6484,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z295,Z3873,(R (R Z7635 u92 92) u104 104),Z295⟩,⟨Z1134,Z5007,Z1134,Z1134⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,⟨Z2770,(R Z6668 u116 116),Z2770,Z2770⟩⟩,⟨⟨Z455,Z4235,Z455,Z455⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6170,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R (R Z7345 u92 92) u104 104),(R u65 Z29 65)⟩,⟨Z606,(R Z4655 u106 106),Z606,Z606⟩,⟨(R u93 Z1498 93),Z5526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6362,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z178,Z3715,(R (R Z7454 u16 16) u80 80),Z178⟩,⟨(R Z959 u20 20),Z4844,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1750,(R Z5718 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R Z6524 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z4010,(R Z7747 u104 104),Z331⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨(R u103 Z2829 103),(R Z6773 u116 116),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,Z4336,Z491,Z491⟩,⟨Z1332,Z5242,Z1332,Z1332⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R u124 Z3309 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4736,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2452,Z6410,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z7473 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4906,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z1796 103),(R (R Z5782 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6562,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z4088,Z357,Z357⟩,⟨Z1199,(R Z5108 u106 106),Z1199,Z1199⟩,⟨Z1970,Z6088,Z1970,Z1970⟩,⟨(R u113 Z2933 113),(R (R Z6833 u92 92) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,(R (R Z4420 u63 63) u127 127),Z525,Z525⟩,⟨Z1364,Z5279,Z1364,Z1364⟩,⟨Z2236,(R Z6262 u104 104),Z2236,Z2236⟩,⟨Z3351,Z7086,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R (R Z7420 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z773 u80 80),(R Z4761 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5618 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3823,Z7500,Z276⟩,⟨Z1099,Z4968,Z1099,Z1099⟩,⟨Z1827,(R (R Z5972 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2687 49),(R (R Z6608 u104 104) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z391,(R (R Z4186 u63 63) u127 127),Z391,Z391⟩,⟨(R u120 Z1237 120),Z5143,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6130,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z3020 u60 60) u63 63),Z6903,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z550,(R (R Z4510 u63 63) u127 127),Z550,Z550⟩,⟨(R Z1408 u92 92),Z5438,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2260,(R (R (R Z6306 u16 16) u80 80) u92 92),Z2260,Z2260⟩,⟨Z3427,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,Z7307,(R u1 Z16 1)⟩,⟨Z579,(R (R Z4587 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z159,Z3675,(R (R (R Z7440 u16 16) u80 80) u92 92),Z159⟩,⟨(R u84 Z923 84),Z4807,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5679 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6498 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z299,Z3877,(R Z7652 u104 104),Z299⟩,⟨Z1142,Z5016,Z1142,Z1142⟩,⟨(R (R Z1867 u104 104) u116 116),Z6020,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2779,Z6704,Z2779,Z2779⟩⟩,⟨⟨Z466,Z4314,Z466,Z466⟩,⟨(R u93 Z1299 93),Z5216,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6182,Z2150,Z2150⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6950,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7356 u116 116),(R u65 Z34 65)⟩,⟨(R Z615 u92 92),(R (R (R Z4671 u63 63) u106 106) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1502 29),Z5536,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6376,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,Z3733,(R (R (R Z7461 u16 16) u80 80) u104 104),Z182⟩,⟨(R u84 Z969 84),(R Z4852 u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1759 u106 106),(R Z5732 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),(R Z6538 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4032,(R Z7775 u104 104),(R u103 Z336 103)⟩,⟨Z1170,Z5088,Z1170,Z1170⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u120 Z2881 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z502,(R (R Z4366 u63 63) u127 127),Z502,Z502⟩,⟨Z1351,(R (R Z5257 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2211,Z6224,Z2211,Z2211⟩,⟨Z3319,(R (R Z7072 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R (R Z7407 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z718 u80 80),Z4740,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u46 46),(R Z6418 u104 104),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨Z249,Z3793,(R (R Z7480 u16 16) u80 80),Z249⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨(R u103 Z1808 103),(R Z5838 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z6576,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,(R (R Z4120 u63 63) u127 127),Z365,Z365⟩,⟨Z1209,Z5117,Z1209,Z1209⟩,⟨(R Z1974 u104 104),Z6096,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2946,(R Z6848 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z535,Z4434,Z535,Z535⟩,⟨Z1374,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1374,Z1374⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,⟨Z3375,(R (R Z7120 u92 92) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R (R Z7424 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1615,(R Z5633 u106 106),Z1615,Z1615⟩,⟨(R u49 Z2499 49),Z6454,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3847,(R (R Z7516 u92 92) u116 116),Z283⟩,⟨Z1111,Z4974,Z1111,Z1111⟩,⟨Z1831,Z5980,Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z6616 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4195,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1241,Z5152,Z1241,Z1241⟩,⟨Z2041,(R Z6138 u104 104),Z2041,Z2041⟩,⟨(R u124 Z3028 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z556,Z4516,Z556,Z556⟩,⟨Z1414,Z5445,Z1414,Z1414⟩,⟨(R u124 Z2278 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3434,(R (R Z7201 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7313,(R u65 Z21 65)⟩,⟨(R Z586 u16 16),(R Z4596 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z6345 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3691,(R (R Z7444 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z927,Z4817,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6508 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z3973,(R (R Z7705 u92 92) u104 104),Z308⟩,⟨Z1146,(R Z5037 u106 106),Z1146,Z1146⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R (R Z2810 u39 39) u56 56),Z6736,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z474,Z4322,Z474,Z474⟩,⟨Z1311,Z5224,Z1311,Z1311⟩,⟨(R Z2157 u46 46),(R Z6192 u92 92),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6954,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z7375 u104 104),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4691 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5544 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6386,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3739,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u84 Z186 84)⟩,⟨Z980,(R Z4861 u106 106),Z980,Z980⟩,⟨(R Z1763 u106 106),(R (R Z5742 u63 63) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6546 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4050,(R Z7799 u104 104),Z343⟩,⟨Z1186,Z5092,Z1186,Z1186⟩,⟨(R Z1946 u46 46),(R Z6072 u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2890 u104 104) 120),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u120 (R Z2890 u104 104) 120),(R u120 (R Z2890 u104 104) 120)⟩⟩,⟨⟨(R Z509 u106 106),Z4374,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1355 u92 92),Z5262,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2220,Z6240,Z2220,Z2220⟩,⟨Z3325,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R (R Z7411 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z722,Z4745,Z722,Z722⟩,⟨(R u29 Z1564 29),Z5602,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u104 104),(R Z6426 u116 116),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z259,Z3799,(R (R Z7486 u16 16) u80 80),Z259⟩,⟨(R u93 Z1070 93),Z4927,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R Z2626 u116 116),Z6584,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z374 u16 16),Z4134,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨(R u103 Z2016 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2964 62),(R (R Z6857 u104 104) u116 116),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z541,Z4452,Z541,Z541⟩,⟨Z1383,(R Z5424 u106 106),Z1383,Z1383⟩,⟨Z2244,Z6288,Z2244,Z2244⟩,⟨Z3392,Z7174,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R (R Z7428 u16 16) u80 80) u116 116),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4773,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u16 16),Z5653,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6462 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3853,Z7524,Z287⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨Z1835,Z5992,Z1835,Z1835⟩,⟨(R u62 Z2742 62),Z6638,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5160,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6146 u116 116),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z3035 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z560,(R Z4527 u106 106),Z560,Z560⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5453 u63 63) u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2290 u106 106),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3452,Z7208,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7323,(R u65 Z25 65)⟩,⟨(R Z591 u16 16),(R (R Z4618 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1494 93),Z5509,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6354,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3708,(R (R Z7450 u16 16) u80 80),Z174⟩,⟨Z936,(R Z4831 u106 106),Z936,Z936⟩,⟨Z1733,(R Z5710 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R Z6516 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3991,(R Z7731 u92 92),(R Z323 u39 39)⟩,⟨Z1151,(R (R Z5050 u63 63) u127 127),Z1151,Z1151⟩,⟨(R u109 Z1906 109),Z6046,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2817 120),Z6766,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z478,Z4328,Z478,Z478⟩,⟨Z1322,Z5235,Z1322,Z1322⟩,⟨(R Z2162 u46 46),Z6200,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3264,(R Z6974 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R (R Z7399 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4707 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5552 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6394,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R Z7469 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u84 Z1021 84),(R (R Z4875 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1787 u39 39),(R Z5768 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),Z6554,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,Z4078,Z347,Z347⟩,⟨Z1195,Z5097,Z1195,Z1195⟩,⟨Z1956,(R Z6080 u116 116),Z1956,Z1956⟩,⟨(R u49 Z2902 49),Z6809,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z513,Z4398,Z513,Z513⟩,⟨(R Z1359 u92 92),(R Z5270 u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2225,(R Z6252 u92 92),Z2225,Z2225⟩,⟨Z3337,(R (R Z7080 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),Z4755,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5610 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6434,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z264,Z3814,Z7494,Z264⟩,⟨(R u93 Z1083 93),Z4956,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,Z5962,Z1823,Z1823⟩,⟨(R (R Z2652 u20 20) u60 60),Z6600,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4148,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1233 84),Z5138,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2022 103),Z6120,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2987 124),(R Z6863 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z545,(R (R Z4468 u63 63) u127 127),Z545,Z545⟩,⟨Z1403,Z5432,Z1403,Z1403⟩,⟨Z2251,(R (R Z6300 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3399,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7432 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z883,(R (R Z4783 u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5662 u63 63) u127 127),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R Z6472 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3857,Z7547,Z291⟩,⟨Z1122,(R (R Z5001 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1840,(R Z6000 u104 104),Z1840,Z1840⟩,⟨(R u62 Z2754 62),(R Z6654 u116 116),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4226 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6156,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3081 124),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z564,Z4536,Z564,Z564⟩,⟨(R u29 Z1473 29),Z5459,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R (R Z7293 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z7300 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z573,(R Z4564 u106 106),Z573,Z573⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5472 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2314 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z146,Z3671,(R (R (R Z7437 u16 16) u80 80) u92 92),Z146⟩,⟨(R u84 Z920 84),Z4803,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5671 u63 63) u127 127),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2517 113),Z6488,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z296,Z3874,(R Z7636 u92 92),Z296⟩,⟨Z1135,(R (R Z5011 u63 63) u127 127),Z1135,Z1135⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨(R u120 Z2772 120),Z6680,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z459,(R (R Z4250 u63 63) u127 127),Z459,Z459⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),Z6946,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R (R Z7347 u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z4656 u106 106),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3716,(R (R (R Z7455 u16 16) u80 80) u116 116),(R u84 Z179 84)⟩,⟨(R Z960 u20 20),(R (R Z4848 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1751,Z5719,Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z6528 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4016,(R Z7748 u116 116),(R u103 Z333 103)⟩,⟨Z1161,(R Z5066 u106 106),Z1161,Z1161⟩,⟨Z1930,Z6056,Z1930,Z1930⟩,⟨(R u120 Z2868 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z496,(R Z4343 u106 106),Z496,Z496⟩,⟨Z1341,(R (R Z5246 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2199,(R Z6212 u116 116),Z2199,Z2199⟩,⟨(R u120 Z3310 120),(R (R Z7069 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7404 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4737,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),Z5572,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u46 46),Z6412,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u65 Z233 65)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z4908,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u103 Z1797 103),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6564,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z359,Z4104,Z359,Z359⟩,⟨Z1201,Z5109,Z1201,Z1201⟩,⟨(R Z1971 u104 104),Z6090,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2934 113),(R Z6840 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,Z4422,Z530,Z530⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨Z2237,(R Z6264 u104 104),Z2237,Z2237⟩,⟨Z3352,Z7088,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R (R Z7421 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z774 u80 80),Z4762,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1604 u127 127),Z5620,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2495 49),Z6444,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z277,Z3825,(R Z7512 u92 92),Z277⟩,⟨Z1105,Z4969,Z1105,Z1105⟩,⟨Z1828,Z5974,Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R Z6610 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4187 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1238 84),(R (R Z5147 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6132,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z6917 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z551,(R (R Z4511 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1409 u92 92),(R (R Z5442 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2274 124),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3428,(R (R Z7197 u16 16) u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7309 u92 92),(R u1 Z18 1)⟩,⟨Z580,(R (R Z4588 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1487 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3677,(R (R (R Z7441 u16 16) u80 80) u92 92),(R Z162 u20 20)⟩,⟨(R u84 Z924 84),(R (R Z4812 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5687 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6500 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3878,(R (R Z7661 u104 104) u116 116),Z300⟩,⟨Z1143,(R (R Z5020 u63 63) u127 127),Z1143,Z1143⟩,⟨(R Z1868 u116 116),Z6024,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2785 u126 126),(R (R Z6716 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z470,Z4316,Z470,Z470⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6951 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z7370 u104 104),Z35⟩,⟨(R (R Z616 u80 80) u92 92),(R (R (R Z4672 u63 63) u106 106) u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u29 Z1503 29),Z5537,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z6378 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z970 84),Z4854,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1760 u106 106),(R Z5733 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),(R Z6540 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,(R (R Z4046 u63 63) u127 127),(R Z7776 u116 116),Z340⟩,⟨Z1172,Z5089,Z1172,Z1172⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨(R u120 (R (R Z2887 u104 104) u116 116) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R (R Z2887 u104 104) u116 116) 120),(R u120 (R (R Z2887 u104 104) u116 116) 120)⟩⟩,⟨⟨Z506,(R (R Z4367 u63 63) u127 127),Z506,Z506⟩,⟨Z1352,Z5258,Z1352,Z1352⟩,⟨Z2212,Z6228,Z2212,Z2212⟩,⟨Z3320,(R (R Z7073 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3582,(R (R Z7408 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4741,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u46 46),(R Z6420 u104 104),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨Z255,Z3794,(R (R Z7481 u16 16) u80 80),Z255⟩,⟨(R u29 Z1044 29),Z4916,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),(R Z6578 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z4124,Z366,Z366⟩,⟨Z1215,Z5118,Z1215,Z1215⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨(R u62 Z2952 62),Z6849,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z536,Z4435,Z536,Z536⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨Z3384,(R Z7129 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z113,Z3633,(R (R Z7425 u16 16) u80 80),Z113⟩,⟨(R u49 (R u1 Z846 1) 49),Z4770,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1624,Z1624⟩,⟨(R u49 Z2502 49),Z6456,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z284,Z3848,(R Z7518 u92 92),Z284⟩,⟨Z1114,(R (R Z4978 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1832,Z5982,Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R Z6620 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4198,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u120 Z1242 120),(R (R Z5156 u63 63) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2043,(R Z6140 u104 104),Z2043,Z2043⟩,⟨(R u124 Z3029 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z557,Z4518,Z557,Z557⟩,⟨Z1416,(R Z5447 u106 106),Z1416,Z1416⟩,⟨(R u124 Z2285 124),(R (R Z6313 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3437,Z7202,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7314 u116 116),(R u65 Z22 65)⟩,⟨(R Z587 u16 16),Z4602,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1491 93),Z5494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R Z6346 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3694,(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z167 u20 20)⟩,⟨Z928,(R Z4819 u106 106),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5697 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6509 u92 92) u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z314,Z3975,(R (R (R Z7706 u92 92) u104 104) u116 116),Z314⟩,⟨Z1147,(R (R (R Z5041 u63 63) u106 106) u127 127),Z1147,Z1147⟩,⟨(R Z1894 u39 39),Z6038,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z6737 u92 92),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z475,Z4323,Z475,Z475⟩,⟨Z1316,Z5229,Z1316,Z1316⟩,⟨(R Z2158 u46 46),Z6194,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),Z6955,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R Z7377 u116 116),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4692 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5545,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2412 109),Z6388,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3741,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u84 Z187 84)⟩,⟨Z988,Z4863,Z988,Z988⟩,⟨Z1765,(R (R Z5746 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z6548 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4054,(R Z7800 u104 104),(R u103 Z344 103)⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨(R Z1948 u46 46),Z6074,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R (R Z2891 u104 104) u116 116) 120),(R (R Z6788 u16 16) u80 80),(R u120 (R (R Z2891 u104 104) u116 116) 120),(R u120 (R (R Z2891 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z510 u106 106),Z4378,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1356 u92 92),Z5263,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨Z3326,(R (R Z7077 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z71 65)⟩,⟨Z724,(R (R Z4750 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1565 29),Z5603,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6428 u116 116),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z261,Z3800,(R Z7490 u92 92),Z261⟩,⟨(R u93 Z1076 93),(R Z4930 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R (R Z2649 u56 56) u60 60),Z6588,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4138,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1230,(R Z5131 u106 106),Z1230,Z1230⟩,⟨(R u103 Z2019 103),Z6114,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2965 62),(R Z6858 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,(R (R Z4465 u63 63) u127 127),Z542,Z542⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨Z2246,(R (R Z6294 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3393,(R (R Z7188 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R (R Z7429 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4774,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1630 u16 16),Z5654,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2509 113),(R Z6464 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z288,Z3854,Z7532,Z288⟩,⟨Z1119,(R (R Z4990 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1836,Z5994,Z1836,Z1836⟩,⟨(R u62 Z2743 62),Z6640,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4211,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5164 u63 63) u127 127),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z6148 u116 116),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3041,(R (R Z6937 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z561,Z4530,Z561,Z561⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3454,(R Z7209 u116 116),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7324 u104 104),(R u65 Z26 65)⟩,⟨Z593,(R (R Z4619 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6356,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3710,(R (R Z7451 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z955,(R (R Z4837 u63 63) u127 127),Z955,Z955⟩,⟨Z1735,Z5711,Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z6517 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3992,(R Z7741 u104 104),Z328⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6048,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6769,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z483,Z4330,Z483,Z483⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨Z2189,(R Z6202 u104 104),Z2189,Z2189⟩,⟨(R u62 Z3280 62),(R (R Z6984 u92 92) u104 104),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u1 Z43 1)⟩,⟨Z671,(R (R Z4708 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1527 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6396,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R Z7470 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u84 Z1027 84),(R (R (R Z4888 u63 63) u106 106) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1788 u39 39),(R Z5769 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z4080,Z353,Z353⟩,⟨Z1196,(R (R Z5101 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z6821 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,Z4403,Z518,Z518⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2229,Z6254,Z2229,Z2229⟩,⟨Z3339,Z7082,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R (R Z7416 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z748 u16 16),Z4757,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),Z5611,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6436,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z267,Z3817,(R Z7495 u116 116),Z267⟩,⟨(R u93 Z1088 93),(R Z4959 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6602 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z380,Z4154,Z380,Z380⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5139,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u103 Z2023 103),Z6122,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z546,Z4479,Z546,Z546⟩,⟨Z1404,Z5433,Z1404,Z1404⟩,⟨Z2253,(R (R Z6302 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3417,(R (R Z7192 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7433 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z900,Z4799,Z900,Z900⟩,⟨(R Z1654 u92 92),Z5663,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2513 113),Z6474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3861,Z7548,Z292⟩,⟨Z1131,Z5002,Z1131,Z1131⟩,⟨Z1844,Z6004,Z1844,Z1844⟩,⟨(R Z2757 u56 56),(R Z6656 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4227 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1267 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2095 45),Z6160,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3084 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z565,(R (R Z4550 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1474 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2308 45),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3460,(R (R Z7295 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R (R Z7305 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z574,Z4568,Z574,Z574⟩,⟨(R u93 Z1484 93),(R Z5474 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z148,Z3672,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z148⟩,⟨(R u84 Z921 84),Z4804,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5673 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6494 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z297,Z3875,(R (R Z7637 u92 92) u116 116),Z297⟩,⟨Z1137,Z5012,Z1137,Z1137⟩,⟨(R (R Z1865 u104 104) u116 116),Z6016,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2773 120),Z6692,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z460,(R (R Z4251 u63 63) u127 127),Z460,Z460⟩,⟨(R u93 Z1292 93),Z5213,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u106 106),Z6178,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R Z6948 u92 92),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7354 u104 104),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),(R (R (R Z4669 u63 63) u106 106) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R (R Z5531 u63 63) u127 127),Z1500,Z1500⟩,⟨(R (R Z2381 u106 106) u126 126),Z6368,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z180,Z3718,(R (R Z7459 u16 16) u80 80),Z180⟩,⟨(R u84 Z967 84),Z4849,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1754,Z5720,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,(R Z4022 u106 106),(R Z7769 u104 104),Z334⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1934,(R Z6058 u92 92),Z1934,Z1934⟩,⟨(R u120 Z2870 120),(R (R Z6781 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z497,Z4351,Z497,Z497⟩,⟨Z1342,Z5248,Z1342,Z1342⟩,⟨Z2209,Z6216,Z2209,Z2209⟩,⟨Z3317,(R (R Z7070 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R (R (R Z7405 u16 16) u80 80) u116 116),(R u65 Z64 65)⟩,⟨Z714,Z4738,Z714,Z714⟩,⟨(R u93 Z1534 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6414,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z244,Z3765,(R (R (R Z7477 u16 16) u80 80) u116 116),Z244⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z4911,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R u103 Z1798 103),(R (R Z5806 u63 63) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R Z6570 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,(R (R Z4118 u63 63) u127 127),Z360,Z360⟩,⟨Z1203,Z5110,Z1203,Z1203⟩,⟨(R Z1972 u104 104),Z6092,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2939 113),Z6841,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4426,Z531,Z531⟩,⟨Z1369,(R (R Z5284 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2238,Z6268,Z2238,Z2238⟩,⟨Z3357,Z7092,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R (R Z7422 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z776,Z4763,Z776,Z776⟩,⟨Z1606,(R (R Z5624 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R Z6449 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z281,Z3830,(R Z7513 u92 92),Z281⟩,⟨Z1107,(R Z4972 u106 106),Z1107,Z1107⟩,⟨Z1829,Z5976,Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R Z6612 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4188 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u84 Z1239 84),Z5148,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6134,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z3022 u60 60) u63 63),Z6918,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z554,(R (R Z4512 u63 63) u127 127),Z554,Z554⟩,⟨(R Z1410 u92 92),Z5443,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2275,(R (R Z6309 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3430,(R (R Z7199 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7310,(R u65 Z19 65)⟩,⟨Z581,(R Z4594 u106 106),Z581,Z581⟩,⟨(R u93 Z1488 93),(R Z5488 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3679,(R (R (R Z7442 u16 16) u80 80) u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z925 84),Z4814,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6502 u92 92) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3879,(R (R Z7689 u92 92) u104 104),Z302⟩,⟨Z1144,(R (R Z5028 u63 63) u127 127),Z1144,Z1144⟩,⟨(R (R Z1869 u104 104) u116 116),Z6030,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨Z1307,(R (R Z5221 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2152,Z6188,Z2152,Z2152⟩,⟨(R u62 Z3169 62),Z6952,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R (R Z7371 u104 104) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z617 u80 80) u92 92),Z4676,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5541 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2395 45),Z6382,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3737,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z971 84),(R (R Z4858 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1761,Z1761⟩,⟨(R Z2574 u116 116),Z6542,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4047 u63 63) u127 127),(R (R Z7797 u104 104) u116 116),(R u103 Z341 103)⟩,⟨Z1180,Z5090,Z1180,Z1180⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4368 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨Z2217,(R (R Z6236 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3321,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R (R Z7409 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z720 u80 80),Z4742,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z6422,Z2467,Z2467⟩⟩,⟨⟨Z256,Z3795,(R (R Z7484 u16 16) u80 80),Z256⟩,⟨(R u29 Z1057 29),(R (R Z4920 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z6580 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z4130,Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),Z5122,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z1976 u104 104),Z6108,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2953 62),(R Z6850 u116 116),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z537,(R Z4443 u106 106),Z537,Z537⟩,⟨Z1381,(R (R Z5302 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3385,(R Z7145 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R (R Z7426 u16 16) u80 80) u104 104),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5642 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6458,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z285,Z3850,(R Z7520 u92 92),Z285⟩,⟨Z1116,Z4981,Z1116,Z1116⟩,⟨Z1833,(R Z5988 u92 92),Z1833,Z1833⟩,⟨Z2731,(R Z6632 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4202,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u120 Z1243 120),(R Z5158 u106 106),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2045,Z6142,Z2045,Z2045⟩,⟨(R u124 Z3033 124),(R (R Z6934 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,Z4519,Z558,Z558⟩,⟨Z1419,Z5448,Z1419,Z1419⟩,⟨(R u124 Z2287 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3439,(R Z7204 u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7316,(R u65 Z23 65)⟩,⟨(R Z588 u16 16),Z4603,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3696,(R (R Z7446 u16 16) u80 80),Z172⟩,⟨Z929,(R (R Z4825 u63 63) u127 127),Z929,Z929⟩,⟨Z1712,(R (R Z5701 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R (R Z6512 u92 92) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z317,Z3976,(R (R Z7722 u92 92) u116 116),Z317⟩,⟨Z1148,Z5042,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R Z6749 u16 16) u80 80),(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z476,Z4326,Z476,Z476⟩,⟨Z1317,Z5230,Z1317,Z1317⟩,⟨(R Z2159 u46 46),Z6196,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),Z6956,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R Z7386 u116 116),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4705 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5546,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6390,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z189,Z3756,(R (R (R Z7467 u16 16) u80 80) u104 104),Z189⟩,⟨(R u84 Z1016 84),(R (R Z4867 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1785,(R Z5754 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2578 49),Z6550,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4056,(R Z7801 u104 104),(R u103 Z345 103)⟩,⟨Z1191,(R Z5095 u106 106),Z1191,Z1191⟩,⟨(R Z1949 u46 46),Z6076,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R (R Z2892 u104 104) u116 116) 120),(R (R Z6790 u16 16) u80 80),(R u120 (R (R Z2892 u104 104) u116 116) 120),(R u120 (R (R Z2892 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z511 u106 106),Z4382,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1357 u92 92),(R (R Z5267 u63 63) u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2223,Z6244,Z2223,Z2223⟩,⟨Z3328,(R (R Z7078 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3595,(R (R Z7413 u16 16) u80 80),Z88⟩,⟨(R Z745 u16 16),Z4751,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),Z6430,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z262,Z3810,Z7491,Z262⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6592,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4142,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 Z1231 120),Z5133,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u103 Z2020 103),Z6116,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2970 u60 60),(R Z6860 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z543,(R (R Z4466 u63 63) u127 127),Z543,Z543⟩,⟨Z1385,Z5426,Z1385,Z1385⟩,⟨Z2247,(R (R Z6296 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3395,(R (R Z7189 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R (R Z7430 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4775,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1631 u16 16),(R Z5656 u106 106),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2510 113),Z6468,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3855,(R Z7533 u116 116),Z289⟩,⟨Z1120,Z4991,Z1120,Z1120⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨(R u62 Z2751 62),Z6644,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4214,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u120 Z1247 120),(R Z5172 u106 106),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6152,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z3051 u127 127),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z562,Z4534,Z562,Z562⟩,⟨(R u29 Z1469 29),(R Z5457 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R Z6321 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3455,Z7237,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7326 u116 116),(R u65 Z27 65)⟩,⟨Z595,(R (R Z4620 u63 63) u127 127),Z595,Z595⟩,⟨(R u93 Z1496 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z6358 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,Z3712,(R (R Z7452 u16 16) u80 80),Z176⟩,⟨(R Z957 u20 20),Z4840,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z5712,Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z6520 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3994,(R (R Z7742 u104 104) u116 116),Z329⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6050,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2820 120),Z6770,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z486,Z4332,Z486,Z486⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,⟨Z2193,(R Z6204 u104 104),Z2193,Z2193⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7011 u104 104),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R (R Z7401 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),Z4733,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5566 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,Z6404,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R Z7471 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z4893 u63 63) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1789,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6558,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z4084,Z354,Z354⟩,⟨Z1197,Z5103,Z1197,Z1197⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R Z6829 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R (R Z4418 u63 63) u127 127),Z519,Z519⟩,⟨Z1362,(R (R Z5276 u63 63) u127 127),Z1362,Z1362⟩,⟨Z2232,Z6256,Z2232,Z2232⟩,⟨Z3340,(R Z7084 u92 92),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R (R (R Z7417 u16 16) u80 80) u116 116),(R u1 Z92 1)⟩,⟨(R Z771 u80 80),Z4758,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6438,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z270,Z3818,Z7498,Z270⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6604 u104 104),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,⟨Z1235,(R Z5141 u106 106),Z1235,Z1235⟩,⟨(R (R u103 Z2024 103) u104 104),Z6124,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨Z547,(R Z4487 u106 106),Z547,Z547⟩,⟨Z1406,Z5434,Z1406,Z1406⟩,⟨Z2255,(R (R Z6304 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3422,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z129 65)⟩,⟨(R Z905 u20 20),Z4800,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5665 u106 106),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2514 113),Z6476,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3866,Z7550,Z293⟩,⟨Z1132,(R Z5005 u106 106),Z1132,Z1132⟩,⟨Z1846,(R Z6008 u116 116),Z1846,Z1846⟩,⟨(R u120 Z2763 120),(R Z6660 u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1278,(R (R Z5186 u63 63) u127 127),Z1278,Z1278⟩,⟨(R u45 Z2096 45),Z6162,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3090 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z567,(R (R Z4551 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1475 29),Z5464,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2310 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3462,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41228 ok41228)
