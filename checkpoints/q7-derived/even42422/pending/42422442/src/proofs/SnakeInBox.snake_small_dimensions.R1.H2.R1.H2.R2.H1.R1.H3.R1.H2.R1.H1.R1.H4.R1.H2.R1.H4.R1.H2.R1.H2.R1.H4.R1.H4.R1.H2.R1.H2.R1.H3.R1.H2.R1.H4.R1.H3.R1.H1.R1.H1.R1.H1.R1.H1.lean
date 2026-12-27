import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651667968076) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 747682760361295894) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 7674737337554715590692) (lf 14430150867) (lf 14430150867)) (lf 7852597305)) (node (node (lf 1006739467) (lf 100067101294636) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508531) (lf 936849887965347896) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728667) (lf 1071975472529522768) (lf 1728667) (lf 1728667)) (lf 3178773)) (node (node (lf 99516339626117) (lf 7527172400960118521908) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 138004280311912) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3539285)) (node (node (lf 1288063580369010710) (lf 1130512367516958732) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 119311039013063) (lf 972859992279531532) (lf 119311039013063) (lf 119311039013063)) (lf 16040960209) (lf 95668115193886))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 1107970730551590934) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098997070630109332) (lf 1153035864956862502) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 139104664527037)) (node (node (lf 95118293049483) (lf 105565330604086) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925158) (lf 114359611818052) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 140753864687732) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 14429642899) (lf 138005084799003) (lf 14429642899) (lf 14429642899)) (node (lf 8523341855) (lf 1130537662458789992) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3195235)) (node (node (lf 1315106070263537668) (lf 738675560569667598) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1663051) (lf 972859992413749262) (lf 1663051) (lf 1663051)) (lf 16577896691) (lf 1671244))) (node (node (node (lf 1006706695) (lf 94568603549726) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 1130533259848810532) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 9076861034940148318264) (lf 135804653068487) (lf 135804653068487)) (lf 9408965512754617893054)) (node (node (lf 2080497671) (lf 117661435084876) (lf 2080497671) (lf 2080497671)) (node (lf 516147) (lf 936857584546742342) (lf 516147) (lf 516147)) (lf 9445746397716005191888) (lf 3244337)) (node (node (lf 10134659209) (lf 137997836648456) (lf 10134659209) (lf 10134659209)) (node (lf 42336097181701) (lf 1130537662861443182) (lf 42336097181701) (lf 42336097181701)) (lf 15906726093) (lf 3252619)) (node (node (lf 10847144912193109417990) (lf 1098963530759962638) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472298815690) (lf 972859992816402452) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104664330421) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 7084333437505344225310) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 118758397141030) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564368585) (lf 1108013059601662020) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 1220629) (lf 9297969755648862617644) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 118761215713360) (lf 2056347) (lf 2056347)) (lf 7315693605) (lf 3227973)) (node (node (lf 14564139145) (lf 1130538755527983112) (lf 14564139145) (lf 14564139145)) (node (lf 126458200129735) (lf 972886380290555912) (lf 126458200129735) (lf 126458200129735)) (lf 1957999) (lf 3506559)) (node (node (lf 15771984011) (lf 118757658886164) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 1153055654958497812) (lf 1712209) (lf 1712209)) (lf 140204310421719) (lf 112162400469046)))) (node (node (node (node (lf 155659) (lf 139654889193596) (lf 155659) (lf 155659)) (node (lf 1062952877763625100) (lf 891797948437413910) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 8781587017975575740452) (lf 14430134419) (lf 14430134419)) (lf 1024123)) (node (node (lf 11476787339) (lf 116559775957036) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 1044936279022436408) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 9076843033735778336848) (lf 15101305045) (lf 15101305045)) (lf 3211543)) (node (node (lf 7822230220957683957892) (lf 9298023804341949300790) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091053) (lf 138004682965102) (lf 16980091053) (lf 16980091053)) (lf 7986798631) (lf 3391835)) (node (node (lf 105014031999119) (lf 1044920335097200652) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502125705) (lf 118756651597836) (lf 119310502125705) (lf 119310502125705)) (lf 17248919785) (lf 109961766567966))) (node (node (node (lf 4630618117) (lf 9297933718055750565916) (lf 4630618117) (lf 4630618117)) (node (lf 4362461229) (lf 1130504672546062372) (lf 4362461229) (lf 4362461229)) (node (lf 65426781003847) (lf 9076861025044543668262) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513899808129212)) (node (node (lf 112710479093893) (lf 117659958689846) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 127553751547972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 9076897092324469669996) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 12282159239) (lf 1130481580922486792) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 140754334580840) (lf 12819292335) (lf 12819292335)) (lf 128108541542600) (lf 3178857)) (node (node (lf 125905692565637) (lf 85221681168398) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980235) (lf 972878684111699982) (lf 13758980235) (lf 13758980235)) (lf 2007157) (lf 2064508))) (node (node (node (lf 1543626759) (lf 109961766567966) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864371) (lf 1130537657895387172) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 1044943972181000260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067233)) (node (node (lf 96217938911367) (lf 139652204838996) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 1044943975603830854) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3424567)) (node (node (lf 1777815) (lf 1130517864806744072) (lf 1777815) (lf 1777815)) (node (lf 11953868503918762827780) (lf 1130538762775740532) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 130307900154029) (lf 3187075)) (node (node (lf 127005875298439) (lf 140754333843470) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062970472097464460) (lf 7674674278363839266836) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1135041812513849524) (lf 117659421818926))) (node (node (node (lf 7305658333200028598407) (lf 9297969747952281223198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 1062940781927301158) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312546783019034) (lf 972891882009526342) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 8265060173910305767468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362575917) (lf 1130531063778312272) (lf 4362575917) (lf 4362575917)) (lf 107598678076773038304034852) (lf 3211591)) (node (node (lf 253979) (lf 698139315498287116) (lf 253979) (lf 253979)) (node (lf 126458200121478) (lf 8560226073697495678984) (lf 126458200121478) (lf 126458200121478)) (lf 8523735087) (lf 94568469331996)) (node (node (lf 3020251149) (lf 1062934734143586324) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395977) (lf 972886381230080022) (lf 53331750395977) (lf 53331750395977)) (lf 140204310323383) (lf 139650191573046)))) (node (node (node (node (lf 1204357) (lf 6715326497336932417564) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 118757658902550) (lf 7449468943) (lf 7449468943)) (node (lf 1531287650685304900) (lf 1062968270321975332) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2072827)) (node (node (lf 1155085) (lf 100067235512366) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1071957876786708536) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 1071984269159415912) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 47832446984211) (lf 9298113886230101524552) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592311) (lf 138005219836022) (lf 4362592311) (lf 4362592311)) (lf 15638257863) (lf 3318163)) (node (node (lf 1843359) (lf 1071941932861472780) (lf 1843359) (lf 1843359)) (node (lf 128107132035209) (lf 1044953870201847820) (lf 128107132035209) (lf 128107132035209)) (lf 1153052362330144976) (lf 138549069316126))) (node (node (node (lf 9463472261) (lf 7895990175650529263644) (lf 9463472261) (lf 9463472261)) (node (lf 20401618988) (lf 1130512369127571492) (lf 20401618988) (lf 20401618988)) (node (lf 1540295949585891350) (lf 972891881070002232) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1720444884832141374)) (node (node (lf 918820095354028164) (lf 138551351017536) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362543159) (lf 130852286480452) (lf 4362543159) (lf 4362543159)) (lf 23623114832) (lf 3162407)) (node (node (lf 118208171532435) (lf 1130485978969063432) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 1130537662727225452) (lf 17114325167) (lf 17114325167)) (lf 16040943819) (lf 3342697)) (node (node (lf 125355869642884) (lf 936833944174329870) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162629) (lf 972891878251429902) (lf 59928820162629) (lf 59928820162629)) (lf 8389566517) (lf 100067101294636))) (node (node (node (lf 4764917767) (lf 139648580960286) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 140754334023716) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509781) (lf 1107999865461932100) (lf 123709622509781) (lf 123709622509781)) (lf 1157564759124213952)) (node (node (lf 95668115988618) (lf 139654889193596) (lf 95668115988618) (lf 95668115988618)) (node (lf 1564843) (lf 1071965573368102982) (lf 1564843) (lf 1564843)) (lf 1990891) (lf 3350935)) (node (node (lf 1515669) (lf 1130531058946473992) (lf 1515669) (lf 1515669)) (node (lf 1630279) (lf 7674584199774221926408) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 3416479)) (node (node (lf 126456052375686) (lf 1130494775867523092) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449747471) (lf 972891878654083092) (lf 7449747471) (lf 7449747471)) (lf 2023543) (lf 105565196386356))) (node (node (node (lf 1188989884648439812) (lf 9298023791147809767454) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 1098969578946330662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 1062968272603676742) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 14295408787) (lf 7822239238048180518958) (lf 14295408787) (lf 14295408787)) (node (lf 4094074909) (lf 1130534362313244752) (lf 4094074909) (lf 4094074909)) (lf 16443613413) (lf 3457357)) (node (node (lf 1269899) (lf 1130493675819008012) (lf 1269899) (lf 1269899)) (node (lf 40136939708425) (lf 1098997065461956616) (lf 40136939708425) (lf 40136939708425)) (lf 17114718439) (lf 105563585773596)) (node (node (lf 7315234853) (lf 1098963531162615828) (lf 7315234853) (lf 7315234853)) (node (lf 15101206733) (lf 1071975468637208598) (lf 15101206733) (lf 15101206733)) (lf 1144050111280365750) (lf 138551351017536)))) (node (node (node (node (lf 80273610948740) (lf 94568469331996) (lf 80273610948740) (lf 80273610948740)) (node (lf 131404458746023) (lf 1062934734277804054) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771093) (lf 1153055656032239652) (lf 134704738771093) (lf 134704738771093)) (lf 2072701)) (node (node (lf 42333143932933) (lf 109963242962996) (lf 42333143932933) (lf 42333143932933)) (node (lf 135801968418967) (lf 1107986673805738040) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 1071986468182671468) (lf 16980353181) (lf 16980353181)) (lf 3522845)) (node (node (lf 10256777044238822162438) (lf 85221547401228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 1130533264412213352) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 3490145)) (node (node (lf 123158188507292) (lf 1107970729880502284) (lf 123158188507292) (lf 123158188507292)) (node (lf 1044949476249747592) (lf 1153049057351761932) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 140753462165712) (lf 1474612))) (node (node (node (lf 11074117765) (lf 9298023790048298139676) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 138003206144036) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 1071975470918910008) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106334)) (node (node (lf 918828892453707908) (lf 123158724870216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953526455) (lf 135250333057092) (lf 12953526455) (lf 12953526455)) (lf 141302345441489) (lf 3309863)) (node (node (lf 118209782210711) (lf 1130494775062216712) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 1130538762238869612) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 68726792429645) (lf 3285391)) (node (node (lf 1324087980348203014) (lf 1062934733740933134) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12248998395249496195084) (lf 1071975468100337678) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 139104664576181) (lf 138550008840236))) (node (node (node (lf 11208302727) (lf 7822194193255813709854) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025331) (lf 891803996086911014) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272279) (lf 130856380121156) (lf 15101272279) (lf 15101272279)) (lf 3219847)) (node (node (lf 3422740499) (lf 7084360466799689891884) (lf 3422740499) (lf 3422740499)) (node (lf 1466523) (lf 1107994370387132486) (lf 1466523) (lf 1466523)) (lf 7852597349) (lf 3522881)) (node (node (lf 14564139157) (lf 1130534357481406472) (lf 14564139157) (lf 14564139157)) (node (lf 12027736550504451858438) (lf 1044909887320522760) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104127590573) (lf 3539325)) (node (node (lf 11611234443) (lf 891797948303196180) (lf 11611234443) (lf 11611234443)) (node (lf 7449665551) (lf 1071975468502990868) (lf 7449665551) (lf 7449665551)) (lf 7986667575) (lf 138550545711156))) (node (node (node (lf 13490004103) (lf 9298122870339612098590) (lf 13490004103) (lf 13490004103)) (node (lf 9002857884217955877012) (lf 140754334040102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 1153049061244076102) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 14295474325) (lf 9371810776238875213870) (lf 14295474325) (lf 14295474325)) (node (lf 8389107741) (lf 1130538760359821392) (lf 8389107741) (lf 8389107741)) (lf 1892455) (lf 3244369)) (node (node (lf 10537312397) (lf 1130504670935449612) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874309) (lf 9003074032256896827400) (lf 57729796874309) (lf 57729796874309)) (lf 140203773452463) (lf 138548935098396)) (node (node (lf 103915460010125) (lf 140747891441684) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 9076861016248450646038) (lf 5839167571) (lf 5839167571)) (lf 9372058511608756486326) (lf 138551887888456))))) (node (node (node (node (node (lf 155653) (lf 138552693194836) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 1130504671606538262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 972891879727824932) (lf 16309199059) (lf 16309199059)) (lf 206716105818168)) (node (node (lf 9597722763) (lf 105564659515436) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 1130517868027969592) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056395) (lf 1098997070293794896) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 117108525670533) (lf 7822338320538517733428) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 129756868862060) (lf 12685058205) (lf 12685058205)) (lf 7449927751) (lf 3359063)) (node (node (lf 1288063580369010702) (lf 936833944040112140) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 128107132035271) (lf 972867688861040652) (lf 128107132035271) (lf 128107132035271)) (lf 17248936169) (lf 98966650126366))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 140754333909014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 1062968270456193062) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513900345131228)) (node (node (lf 112710479093899) (lf 109963377180726) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651925142) (lf 138002668585028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038111) (lf 140753998905462) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 10671546503) (lf 698134917183275016) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 1108013062084804712) (lf 12953575607) (lf 12953575607)) (lf 1621353597059760200) (lf 3309923)) (node (node (lf 10773348927599370608644) (lf 747682759824424974) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 630859) (lf 7674584203072756809742) (lf 630859) (lf 630859)) (lf 16577880275) (lf 1736788))) (node (node (node (lf 1543577607) (lf 95668115193886) (lf 1543577607) (lf 1543577607)) (node (lf 1089971177462849682) (lf 1071946881670430756) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116066455) (lf 1153055657374416952) (lf 135804116066455) (lf 135804116066455)) (lf 17249067261)) (node (node (lf 3154370575) (lf 138552156323916) (lf 3154370575) (lf 3154370575)) (node (lf 94905178124558540946620442) (lf 1130517868967493702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 843877) (lf 3309873)) (node (node (lf 14563860629) (lf 891797947497889800) (lf 14563860629) (lf 14563860629)) (node (lf 46734412128261) (lf 1108016360619688046) (lf 46734412128261) (lf 46734412128261)) (lf 15906726061) (lf 3424633)) (node (node (lf 100617059360903) (lf 1107970730014720014) (lf 100617059360903) (lf 100617059360903)) (node (lf 990906280989769868) (lf 7674584206371291693076) (lf 990906280989769868) (lf 990906280989769868)) (lf 134705544077493) (lf 109962840309806))) (node (node (node (lf 11208417415) (lf 7822203200455068467230) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 138003206160422) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 140753058463812) (lf 15101272265) (lf 15101272265)) (lf 3449251)) (node (node (lf 29139004465171) (lf 9298023798844391161900) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 118761215451216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 3293509)) (node (node (lf 972878684649324680) (lf 140747891343368) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117661167575174) (lf 8560181037701221892104) (lf 117661167575174) (lf 117661167575174)) (lf 8523735147) (lf 3539327)) (node (node (lf 1053937981860438154) (lf 138003206012948) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436448841) (lf 7674584207470803320854) (lf 5436448841) (lf 5436448841)) (lf 140204310421687) (lf 116560447045686)))) (node (node (node (node (lf 1161938600137375748) (lf 86871887822876) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1433647) (lf 1130512368188047382) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 9002947946860493013028) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1040507)) (node (node (lf 13624270987) (lf 117659287601196) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1130531062167699512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 1153049061915164752) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 1237015) (lf 9372080996614564446262) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 134154915373172) (lf 16980091037) (lf 16980091037)) (lf 6912794663) (lf 3440987)) (node (node (lf 8191210140077751713934) (lf 1130531059214909452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 972886380558991372) (lf 128106595147913) (lf 128106595147913)) (lf 15906709713) (lf 112160789856286))) (node (node (node (lf 2483200005) (lf 9371720694350722990108) (lf 2483200005) (lf 2483200005)) (node (lf 167130062766124) (lf 90170355908644) (lf 167130062766124) (lf 167130062766124)) (node (lf 47834326425623) (lf 1153052357631524902) (lf 47834326425623) (lf 47834326425623)) (lf 9335178535360133824700)) (node (node (lf 112711552835717) (lf 139650191573046) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515577) (lf 138004279394372) (lf 1515577) (lf 1515577)) (node (lf 23623114832) (lf 1153056760375722092) (lf 23623114832) (lf 23623114832)) (lf 3227941)) (node (node (lf 14429642887) (lf 698139315229851656) (lf 14429642887) (lf 14429642887)) (node (lf 12819292319) (lf 1071986464089030764) (lf 12819292319) (lf 12819292319)) (lf 7449976939) (lf 3211625)) (node (node (lf 125906229436549) (lf 137998239301646) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772246155) (lf 118756785815566) (lf 15772246155) (lf 15772246155)) (lf 8389566579) (lf 2080894))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 1107975678689460260) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076770979996205891734) (lf 140750776483908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067201)) (node (node (lf 783713206178758790) (lf 123159664394326) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 1130531063107223622) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3359035)) (node (node (lf 14563860617) (lf 118757658787848) (lf 14563860617) (lf 14563860617)) (node (lf 11953940561512800755716) (lf 140753864188020) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16980484325) (lf 3219847)) (node (node (lf 100067236438150) (lf 738675560972320788) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472298815628) (lf 972878684514353172) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1103514964915290292) (lf 138550143057966))) (node (node (node (lf 1122313) (lf 9297978755151535980574) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 1130533259983028262) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 8560226107782356140102) (lf 1827037) (lf 1827037)) (lf 3383707)) (node (node (lf 10182981059645083369476) (lf 9298077842039919706156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 1062963871671484496) (lf 4362575901) (lf 4362575901)) (lf 15906709733) (lf 3260743)) (node (node (lf 1286299) (lf 1130484879725854732) (lf 1286299) (lf 1286299)) (node (lf 1646665) (lf 9076734907762302648328) (lf 1646665) (lf 1646665)) (lf 13503584176538450182190) (lf 95667980976156)) (node (node (lf 7315234859) (lf 1130533258775068692) (lf 7315234859) (lf 7315234859)) (node (lf 1513262256791060552) (lf 972891878788300822) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140204310192311) (lf 109964048269376)))) (node (node (node (node (lf 1138823) (lf 7822131141761518780444) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 138003206029334) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531287650685304852) (lf 140751985213476) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2089211)) (node (node (lf 24740957888523) (lf 109962840309806) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669479) (lf 1130534360702631992) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 1099005866923688040) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 47832447049751) (lf 9372081013107238862932) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 17181638811) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 3375457)) (node (node (lf 1581213) (lf 1130534357749841932) (lf 1581213) (lf 1581213)) (node (lf 128107668906121) (lf 1062968268711362572) (lf 128107668906121) (lf 128107668906121)) (lf 140753462198504) (lf 139648580960286))) (node (node (node (lf 10000343173) (lf 7822239228152575868956) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 936838892849070116) (lf 1466419) (lf 1466419)) (node (lf 1540295949585793046) (lf 9002947957855609290808) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 1720444884832075838)) (node (node (lf 918828891447050372) (lf 112163608428616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543157) (lf 138004682096708) (lf 4362543157) (lf 4362543157)) (lf 23623114832) (lf 3211559)) (node (node (lf 118209782145171) (lf 738675560167014408) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 1108015258624950299) (lf 17114325151) (lf 17114325151)) (lf 9224444023324234301610) (lf 3195245)) (node (node (lf 125356406513796) (lf 118757658837006) (lf 125356406513796) (lf 125356406513796)) (node (lf 44535388872717) (lf 1153035863346249742) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461) (lf 105564659515436))) (node (node (node (lf 4765048839) (lf 6420241643651337650206) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 1130504672680280102) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764553) (lf 140751447654468) (lf 119311441764553) (lf 119311441764553)) (lf 3162371)) (node (node (lf 95668115988614) (lf 6715398563727063498796) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564827) (lf 1130534361642156102) (lf 1564827) (lf 1564827)) (lf 133056612319460) (lf 3375425)) (node (node (lf 1777813) (lf 1062934733338279944) (lf 1777813) (lf 1777813)) (node (lf 5839069255) (lf 891787497708224520) (lf 5839069255) (lf 5839069255)) (lf 16980484269) (lf 3441021)) (node (node (lf 1035927981531652230) (lf 1130504671472320532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449698375) (lf 9002947938064399990804) (lf 7449698375) (lf 7449698375)) (lf 8523800691) (lf 109963242962996))) (node (node (node (lf 1188989884648439812) (lf 9371810767442782191646) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759972) (lf 1130537658029604902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 1071975471858434118) (lf 1810587) (lf 1810587)) (lf 3260681)) (node (node (lf 117110136283283) (lf 7896026214343152943150) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107765) (lf 1098992668690514000) (lf 8389107765) (lf 8389107765)) (lf 15906676901) (lf 3359055)) (node (node (lf 1286173) (lf 747682759690207244) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 140751984984072) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 109961632350236)) (node (node (lf 7315234829) (lf 1130537656821645332) (lf 7315234829) (lf 7315234829)) (node (lf 15101206729) (lf 1098997066401480726) (lf 15101206729) (lf 15101206729)) (lf 1144050111280234678) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 95667980976156) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 1130533258909286422) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854716114) (lf 972878685722312742) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1711436586065756220)) (node (node (lf 42334217805837) (lf 112162266251316) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 140754334187576) (lf 135802505322663) (lf 135802505322663)) (node (lf 9298167940976408625308) (lf 1108015265201700972) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3359007)) (node (node (lf 10256777044239291965446) (lf 138001057775643) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341879) (lf 1071984265065775208) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 3514795)) (node (node (lf 55528357404677) (lf 140747891376140) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044953874296258696) (lf 9003074034455920082956) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 140753327947984) (lf 1490998))) (node (node (node (lf 11074183301) (lf 9371810766343270563868) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 1044925283906158628) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1098997068683182136) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099734106302)) (node (node (lf 1171471) (lf 138551887888456) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 138005219033156) (lf 12953526453) (lf 12953526453)) (lf 15101272273) (lf 3326247)) (node (node (lf 118209782145159) (lf 828747552714588168) (lf 118209782145159) (lf 118209782145159)) (node (lf 17248559289) (lf 140753327317100) (lf 17248559289) (lf 17248559289)) (lf 68726792233005) (lf 3342703)) (node (node (lf 1324114369164197927) (lf 1130533258372415502) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12249124497688531386380) (lf 140751985033230) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 134706483601589) (lf 139649520484396))) (node (node (node (lf 13355786375) (lf 9297933719155262193694) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 1130512369261789222) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 134154915053636) (lf 14564384969) (lf 14564384969)) (lf 3260675)) (node (node (lf 5570224147) (lf 7379508371979579588652) (lf 5570224147) (lf 5570224147)) (node (lf 2056371) (lf 1130538759688732742) (lf 2056371) (lf 2056371)) (lf 7047258181) (lf 3547567)) (node (node (lf 1515657) (lf 1098963530357309448) (lf 1515657) (lf 1515657)) (node (lf 127008023060679) (lf 1107960283043233800) (lf 127008023060679) (lf 127008023060679)) (lf 130307497500845) (lf 3359103)) (node (node (lf 15772000427) (lf 1130512368053829652) (lf 15772000427) (lf 15772000427)) (node (lf 1504262754050588742) (lf 1098997066267262996) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 69826975260759) (lf 139650057355316))) (node (node (node (lf 13490004101) (lf 9372080983420424912926) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424645268) (lf 101165472186424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 9076861042636729712710) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 12147925125) (lf 7896125293534955274286) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 140751448268880) (lf 12953559221) (lf 12953559221)) (lf 7449944167) (lf 3375445)) (node (node (lf 8117414155484147122316) (lf 85221546950668) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120437257) (lf 9076861008551869251592) (lf 44535120437257) (lf 44535120437257)) (lf 1144045712696983726) (lf 139648446742556)) (node (node (lf 130304812884133) (lf 140754333892628) (lf 130304812884133) (lf 130304812884133)) (node (lf 7718215763) (lf 7674593222366639472676) (lf 7718215763) (lf 7718215763)) (lf 7986913385) (lf 139651399532616))))) (node (node (node (node (node (lf 90119) (lf 139652204838996) (lf 90119) (lf 90119)) (node (lf 1062952877763674252) (lf 85222218039318) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 8560226089090658467876) (lf 14295916691) (lf 14295916691)) (lf 206716105719864)) (node (node (lf 11476770955) (lf 109962706092076) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508519) (lf 118759605100600) (lf 65424767508519) (lf 65424767508519)) (node (lf 1663131) (lf 1108004269548552272) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 117110136348821) (lf 9298077846437966217268) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091061) (lf 138004548747372) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 3424599)) (node (node (lf 10671546511) (lf 1130517865075179532) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614601) (lf 9002749775282748817420) (lf 114912455614601) (lf 114912455614601)) (lf 16040927441) (lf 100066161770526))) (node (node (node (lf 1409392645) (lf 6715389547731715719196) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 747687708499165220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269854716052) (lf 1071975469710950438) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9445872513900345131196)) (node (node (lf 112711552835723) (lf 112162400469046) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076626847213796245654) (lf 14496784452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 9076861061328427384936) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 12282224791) (lf 1130480481410842632) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 1130538761970434152) (lf 12953575599) (lf 12953575599)) (lf 15638257865) (lf 3342691)) (node (node (lf 99517413499013) (lf 1130494775464869902) (lf 99517413499013) (lf 99517413499013)) (node (lf 614411) (lf 972868788506902542) (lf 614411) (lf 614411)) (lf 16577880243) (lf 1753174))) (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1130534359360454692) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 936857579513495620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304359002337)) (node (node (lf 9961448981879698046982) (lf 139651667968076) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564861) (lf 118760544624710) (lf 1564861) (lf 1564861)) (lf 1594336947366314084) (lf 3195187)) (node (node (lf 1237129) (lf 1130512367248523272) (lf 1237129) (lf 1237129)) (node (lf 55531042021381) (lf 1130538762373087342) (lf 55531042021381) (lf 55531042021381)) (lf 139104127639757) (lf 3449251)) (node (node (lf 127005875364007) (lf 1130538755930636302) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963875027697804) (lf 972867689397911572) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1135041812513980628) (lf 112161863598126))) (node (node (node (lf 13355901063) (lf 9371729702649489375262) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 1044926383417786406) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638600) (lf 1099008059235991620) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3482023)) (node (node (lf 46731190509587) (lf 7527172396562072010796) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548349) (lf 138003206504528) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 3342661)) (node (node (lf 1269787) (lf 140754333794312) (lf 1269787) (lf 1269787)) (node (lf 126457260597382) (lf 1153030365385375752) (lf 126457260597382) (lf 126457260597382)) (lf 7449960495) (lf 86871887822876)) (node (node (lf 1417261) (lf 1044920335634071572) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 972878684648570902) (lf 6510223437) (lf 6510223437)) (lf 135805995245751) (lf 123157516910646)))) (node (node (node (node (lf 1106053) (lf 6346391615862070296604) (lf 1106053) (lf 1106053)) (node (lf 3154436111) (lf 936833944711200790) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 9076734923155465437220) (lf 1744981) (lf 1744981)) (lf 1007731)) (node (node (lf 13624500363) (lf 138550008840236) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 1062950677531951160) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 9076861048134287851600) (lf 16980386013) (lf 16980386013)) (lf 3293463)) (node (node (lf 30238650327059) (lf 9372081002112122585152) (lf 30238650327059) (lf 30238650327059)) (node (lf 9298023808193998979228) (lf 138005085618292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040927463) (lf 3473755)) (node (node (lf 1302685) (lf 1062934733606715404) (lf 1302685) (lf 1302685)) (node (lf 128107668971721) (lf 972891878117212172) (lf 128107668971721) (lf 128107668971721)) (lf 17248919761) (lf 116558836432926))) (node (node (node (lf 4630683653) (lf 6715398554930970476572) (lf 4630683653) (lf 4630683653)) (node (lf 20401471532) (lf 137999715696676) (lf 20401471532) (lf 20401471532)) (node (lf 65426780905495) (lf 118759604387896) (lf 65426780905495) (lf 65426780905495)) (lf 2089087)) (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558581) (lf 129752774836292) (lf 35737953558581) (lf 35737953558581)) (lf 23623114832) (lf 3309861)) (node (node (lf 14429905047) (lf 1130484879457419272) (lf 14429905047) (lf 14429905047)) (node (lf 17114325175) (lf 1130534364192292972) (lf 17114325175) (lf 17114325175)) (lf 16040960235) (lf 3228009)) (node (node (lf 98967590576260) (lf 891797947900542990) (lf 98967590576260) (lf 98967590576260)) (node (lf 128656552321162) (lf 972886380693209102) (lf 128656552321162) (lf 128656552321162)) (lf 68727329415253) (lf 95669054717996))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 1130538757407031332) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 118761215098948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249050849)) (node (node (lf 86871016292486) (lf 139652339056726) (lf 86871016292486) (lf 86871016292486)) (node (lf 2056381) (lf 1062958374113345606) (lf 2056381) (lf 2056381)) (lf 1925351) (lf 3391803)) (node (node (lf 14564139159) (lf 138003205914632) (lf 14564139159) (lf 14564139159)) (node (lf 11953940565910847266820) (lf 140754334679156) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906676941) (lf 3375485)) (node (node (lf 126456052433063) (lf 1130493676355878932) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449747527) (lf 118757188468756) (lf 7449747527) (lf 7449747527)) (lf 9298262528114529304756) (lf 139649654702126))) (node (node (node (lf 145136138895364) (lf 9371765731446508404766) (lf 145136138895364) (lf 145136138895364)) (node (lf 134702859460757) (lf 1071947981182058534) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 1153035867104346182) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 10537312403) (lf 9371864818334892130348) (lf 10537312403) (lf 10537312403)) (node (lf 8389140541) (lf 1130533262801600592) (lf 8389140541) (lf 8389140541)) (lf 16443580645) (lf 3293511)) (node (node (lf 1302683) (lf 698140415009931276) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 1153035862943596552) (lf 44535120453701) (lf 44535120453701)) (lf 17114718443) (lf 98966515908636)) (node (node (lf 59926403964941) (lf 1071941933398343700) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556937) (lf 1153035863883120662) (lf 123709085556937) (lf 123709085556937)) (lf 135805189939383) (lf 112163071557696)))) (node (node (node (node (lf 1204359) (lf 9297870667660967264284) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 1044920335768289302) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 9003074047650059616292) (lf 134704738771155) (lf 134704738771155)) (lf 2056435)) (node (node (lf 42333143932939) (lf 117659421818926) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669463) (lf 1098979474550980664) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 1108013066178445416) (lf 16980353229) (lf 16980353229)) (lf 3473693)) (node (node (lf 10256632915856606773254) (lf 9371954913417183887446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592287) (lf 17181925592) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 3408225)) (node (node (lf 1843357) (lf 1098963530625744908) (lf 1843357) (lf 1843357)) (node (lf 1044953874766045382) (lf 1098997065730392076) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 130857723298000) (lf 1409068))) (node (node (node (lf 11074084997) (lf 9297978754052024352796) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 1130517866685792292) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1153035866164822072) (lf 119311441748167) (lf 119311441748167)) (lf 141304358953199)) (node (node (lf 918828892453707914) (lf 116561655005256) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106115288719541) (lf 134150821412932) (lf 106115288719541) (lf 106115288719541)) (lf 15101305041) (lf 3227943)) (node (node (lf 100615985488007) (lf 1130493675550572552) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 1108015261108060268) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3244397)) (node (node (lf 1026919682631049348) (lf 1044920335231418382) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 59928820162573) (lf 1044953870336065550) (lf 59928820162573) (lf 59928820162573)) (lf 68727329169461) (lf 112161729380396))) (node (node (node (lf 9597689991) (lf 6715389548831227346974) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 91269867536422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384981) (lf 127557845188676) (lf 14564384981) (lf 14564384981)) (lf 3187075)) (node (node (lf 783713206178758790) (lf 7527055302971760164908) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 1098987171132375110) (lf 2056383) (lf 2056383)) (lf 1876069) (lf 3408193)) (node (node (lf 12416360585) (lf 1130533257969762312) (lf 12416360585) (lf 12416360585)) (node (lf 6912925767) (lf 936823494653018120) (lf 6912925767) (lf 6912925767)) (lf 15906480301) (lf 3473789)) (node (node (lf 1400875) (lf 85222083821588) (lf 1400875) (lf 1400875)) (node (lf 5033746447) (lf 1044953870738718740) (lf 5033746447) (lf 5033746447)) (lf 8523800663) (lf 112162266251316))) (node (node (node (lf 145140366778374) (lf 7822338308443889827870) (lf 145140366778374) (lf 145140366778374)) (node (lf 9002857885867424759956) (lf 1107976778201088038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1098997069622706246) (lf 1827027) (lf 1827027)) (lf 3293449)) (node (node (lf 10537312389) (lf 9371765740242601426990) (lf 10537312389) (lf 10537312389)) (node (lf 4094009373) (lf 1130537660848177232) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3408207)) (node (node (lf 1279055281468424212) (lf 1130494775330652172) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 44535120453641) (lf 9076842994153359736840) (lf 44535120453641) (lf 44535120453641)) (lf 17114718383) (lf 112160655638556)) (node (node (lf 59926403915789) (lf 1107970730417373204) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329734856) (lf 1108004265656238102) (lf 123159329734856) (lf 123159329734856)) (lf 1112522164304265398) (lf 112163608428616)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 1071941933532561430) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990910679573217428) (lf 118758396428326) (lf 990910679573217428) (lf 990910679573217428)) (lf 1711436586065690684)) (node (node (lf 9887652997285959254020) (lf 116560312827956) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968320663) (lf 108862053597252) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321431) (lf 140753327816812) (lf 15101321431) (lf 15101321431)) (lf 3408159)) (node (node (lf 10671546515) (lf 129752774959212) (lf 10671546515) (lf 10671546515)) (node (lf 4228243487) (lf 1130534363923857512) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 3539297)) (node (node (lf 1315106070263595045) (lf 698140415144149006) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 8560262142083443769480) (lf 9076861010750892507148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7986913395) (lf 1572928))) (node (node (node (lf 738671712145571973) (lf 7527172387765978988572) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1108004267937939512) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099733975230)) (node (node (lf 25840603750411) (lf 139651399532616) (lf 25840603750411) (lf 25840603750411)) (node (lf 105565532897460) (lf 17181139012) (lf 105565532897460) (lf 105565532897460)) (lf 17248821465) (lf 3178801)) (node (node (lf 7896026205551422750854) (lf 1130504670667014152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231151800) (lf 140754334613612) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13429720636300764741676) (lf 3482023)) (node (node (lf 1324114368627269638) (lf 1071941932995690510) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724082829) (lf 9076861011850404134926) (lf 114912724082829) (lf 114912724082829)) (lf 139104664461525) (lf 98967723868206))) (node (node (node (lf 10134610055) (lf 9371720695450234617886) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 936839992360697894) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622493385) (lf 135254426697796) (lf 123709622493385) (lf 123709622493385)) (lf 3293443)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 1400987) (lf 140750777180230) (lf 1400987) (lf 1400987)) (lf 7047258149) (lf 3178821)) (node (node (lf 1777801) (lf 1130537656016338952) (lf 1777801) (lf 1777801)) (node (lf 118210990497927) (lf 140746615717896) (lf 118210990497927) (lf 118210990497927)) (lf 139104127393965) (lf 3383707)) (node (node (lf 11745452171) (lf 936833944576983060) (lf 11745452171) (lf 11745452171)) (node (lf 1504246260973486094) (lf 140751985082388) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 65428660084791) (lf 105565330604086))) (node (node (node (lf 109960357789828) (lf 95669054717996) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 138001057873976) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1044953874765250640) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 14295408773) (lf 9297978767246163886132) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 140754334384208) (lf 12953559213) (lf 12953559213)) (lf 7986815079) (lf 3391829)) (node (node (lf 1302559) (lf 137998105083916) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 1153055654153191432) (lf 57729259970569) (lf 57729259970569)) (lf 16040960233) (lf 1294366)) (node (node (lf 130303739076749) (lf 738675561106538518) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 7674674287159932289060) (lf 5704933395) (lf 5704933395)) (lf 7986913337) (lf 116561923440716))))) (node (node (node (node (node (lf 155655) (lf 139653010145376) (lf 155655) (lf 155655)) (node (lf 8707709974640019669132) (lf 137998776172566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 8707800041680603316260) (lf 16309215443) (lf 16309215443)) (lf 2056315)) (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 138003206307896) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956932425629850) (lf 140751985573968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162391)) (node (node (lf 117110136283269) (lf 9372080995515052818484) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992669) (lf 130856380489838) (lf 12684992669) (lf 12684992669)) (lf 7986798663) (lf 3359067)) (node (node (lf 12819095695) (lf 118757658820620) (lf 12819095695) (lf 12819095695)) (node (lf 128107668906183) (lf 9002839847275296391180) (lf 128107668906183) (lf 128107668906183)) (lf 17248936145) (lf 105563719991326))) (node (node (node (lf 2483134469) (lf 7527046286976412385308) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1130494776941264932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 140751985229862) (lf 1761367) (lf 1761367)) (lf 9445872513900345000124)) (node (node (lf 95118293049477) (lf 116560447045686) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 16846094404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621446814) (lf 9076870070726705397868) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178789)) (node (node (lf 14429708439) (lf 698136016694919176) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 140753058881640) (lf 17114341567) (lf 17114341567)) (lf 15638241481) (lf 3424613)) (node (node (lf 125906229502117) (lf 1130504671069667342) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 1153012773601722382) (lf 15772262603) (lf 15772262603)) (lf 9224480056519836713138) (lf 1835104))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579221) (lf 1098968479434702884) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 118760543928388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141304359002305)) (node (node (lf 96217938911371) (lf 138552693194836) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 138003206422598) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3424565)) (node (node (lf 1515671) (lf 936833943771676680) (lf 1515671) (lf 1515671)) (node (lf 11953940565911115726917) (lf 140754334629998) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 139104127639725) (lf 3539321)) (node (node (lf 127005338427527) (lf 140747891392526) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854109071898132620) (lf 972868788909555732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041812513980596) (lf 116559910174766))) (node (node (node (lf 13356032135) (lf 7527082316872943042590) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 1130531060959739942) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 1108015258624950340) (lf 680011) (lf 680011)) (lf 3514795)) (node (node (lf 46732801187861) (lf 7822338316140471222316) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 1044949473161969744) (lf 4362575925) (lf 4362575925)) (lf 6778560549) (lf 3162439)) (node (node (lf 237595) (lf 698136016963354636) (lf 237595) (lf 237595)) (node (lf 1035945575462789254) (lf 972891877848776712) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8523735143) (lf 1277980)) (node (node (lf 3020251173) (lf 1130531059751780372) (lf 3020251173) (lf 3020251173)) (node (lf 6510223433) (lf 118757322686486) (lf 6510223433) (lf 6510223433)) (lf 140204310323415) (lf 138550679928886)))) (node (node (node (node (lf 1138821) (lf 6420178592157042720796) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 1130517865746268182) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 1153035864822644772) (lf 64327135043605) (lf 64327135043605)) (lf 1007723)) (node (node (lf 7453250302387237781643) (lf 139649520484396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091751) (lf 1130533261190987832) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 1062977069904658536) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 47830836371475) (lf 7822338331533634011208) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 135254427000950) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 3539291)) (node (node (lf 1581215) (lf 1130533258238197772) (lf 1581215) (lf 1581215)) (node (lf 119311039013001) (lf 8707800028486463782924) (lf 119311039013001) (lf 119311039013001)) (lf 17248886993) (lf 123155906297886))) (node (node (node (lf 4630814725) (lf 7527055294175667142684) (lf 4630814725) (lf 4630814725)) (node (lf 20401618990) (lf 891802896575283236) (lf 20401618990) (lf 20401618990)) (node (lf 1540295949585891398) (lf 972886383511781432) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1720444884832141422)) (node (node (lf 774704907278172292) (lf 116561118134336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825655861) (lf 138004547862596) (lf 3825655861) (lf 3825655861)) (lf 2883681) (lf 3326245)) (node (node (lf 100615985488019) (lf 698140414741495816) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 1099008061853302892) (lf 12819226783) (lf 12819226783)) (lf 15906726091) (lf 3309929)) (node (node (lf 125356406571173) (lf 1130512367651176462) (lf 125356406571173) (lf 125356406571173)) (node (lf 1679437) (lf 1153030365788028942) (lf 1679437) (lf 1679437)) (lf 8389566549) (lf 98967589650476))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 140748495478820) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1044949469739221060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050817)) (node (node (lf 95667109314694) (lf 139653010145376) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564851) (lf 1130533262130511942) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3522875)) (node (node (lf 1220745) (lf 1044920334828765192) (lf 1220745) (lf 1220745)) (node (lf 11953940565911115702276) (lf 140754334695542) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15906676909) (lf 3391869)) (node (node (lf 126455515504774) (lf 747682760227078164) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436399631) (lf 972886381095862292) (lf 5436399631) (lf 5436399631)) (lf 1135041811574325428) (lf 100067638165556))) (node (node (node (lf 1188989884648439812) (lf 7822284265248361283614) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322458773) (lf 1130534359494672422) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 1044953874094161990) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 12147925139) (lf 7084369475098456277038) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1071971070926241872) (lf 4094074925) (lf 4094074925)) (lf 15638241445) (lf 3342663)) (node (node (lf 1269907) (lf 738675560435449868) (lf 1269907) (lf 1269907)) (node (lf 57729259987013) (lf 1044953869933412360) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791) (lf 100066027552796)) (node (node (lf 3020201997) (lf 1130534358286712852) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 1062968269382451222) (lf 14027432137) (lf 14027432137)) (lf 1144050111280365782) (lf 116561118134336)))) (node (node (node (node (lf 1204363) (lf 9371657643955939688476) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 1130531059885998102) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 9076861023945032040484) (lf 134705007239381) (lf 134705007239381)) (lf 2056427)) (node (node (lf 24740957888517) (lf 139649654702126) (lf 24740957888517) (lf 24740957888517)) (node (lf 135801968418983) (lf 1130537659237564472) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832738461) (lf 140753059381352) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 10256777044239291965458) (lf 85221278965768) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523358271) (lf 1062977065811017832) (lf 8523358271) (lf 8523358271)) (lf 16040911047) (lf 3440993)) (node (node (lf 1843393) (lf 1130537656284774412) (lf 1843393) (lf 1843393)) (node (lf 972891882211819656) (lf 140751985016844) (lf 972891882211819656) (lf 972891882211819656)) (lf 140753462198480) (lf 1425454))) (node (node (node (lf 10000375941) (lf 9371765730346996776988) (lf 10000375941) (lf 10000375941)) (node (lf 11289920813158069854226) (lf 118758262923300) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 122610110881991) (lf 1044953873154637880) (lf 122610110881991) (lf 122610110881991)) (lf 141304358953183)) (node (node (lf 7527046286980775231620) (lf 117661166649416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639157) (lf 138005084799044) (lf 12416639157) (lf 12416639157)) (lf 17248821469) (lf 3260711)) (node (node (lf 118208171532423) (lf 747682759421771784) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592313) (lf 1108015258960576620) (lf 4362592313) (lf 4362592313)) (lf 68726792478797) (lf 3162479)) (node (node (lf 1368103) (lf 1130531059349127182) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1062968268845580302) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576213) (lf 116559775957036))) (node (node (node (lf 10134560903) (lf 7084324430306089467934) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 137999849914406) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 129756868476996) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 1543675923) (lf 7895990184446622285868) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 1130537660177088582) (lf 1466539) (lf 1466539)) (lf 7315726437) (lf 3506497)) (node (node (lf 14563844233) (lf 1071941932593037320) (lf 14563844233) (lf 14563844233)) (node (lf 5839052807) (lf 118756383162376) (lf 5839052807) (lf 5839052807)) (lf 139104127590605) (lf 3506557)) (node (node (lf 11745468587) (lf 137998641954836) (lf 11745468587) (lf 11745468587)) (node (lf 7449698319) (lf 1062968269248233492) (lf 7449698319) (lf 7449698319)) (lf 8523800631) (lf 116560312827956))) (node (node (node (lf 145140366778372) (lf 9298077834343338311710) (lf 145140366778372) (lf 145140366778372)) (node (lf 9002839869819446395028) (lf 1130538757541249062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 140751985492038) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 12147990677) (lf 7896071250339426730030) (lf 12147990677) (lf 12147990677)) (node (lf 8389107757) (lf 1107999867945271376) (lf 8389107757) (lf 8389107757)) (lf 1099008067021611172) (lf 3457359)) (node (node (lf 1279055281468424204) (lf 828747552983023628) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 57729259986953) (lf 1153049057083326472) (lf 57729259986953) (lf 57729259986953)) (lf 140203773485231) (lf 116558702215196)) (node (node (lf 95119232770189) (lf 1130538756333289492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 140751985098774) (lf 1728595) (lf 1728595)) (lf 1144050110474928310) (lf 116561655005256)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 1130534358420930582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002018649834406036) (lf 972891879862042662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719085)) (node (node (lf 9887797121270128132100) (lf 138550545711156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010591510958326464662) (lf 138001997414468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603743) (lf 1108019663248212084) (lf 17114603743) (lf 17114603743)) (lf 3440927)) (node (node (lf 12282159251) (lf 130852286586990) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 1099005862830047336) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 3162467)) (node (node (lf 1315106069726666756) (lf 1130485979371716622) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1044953874766045320) (lf 972858892902105102) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 111830139851395719213236274) (lf 1638472))) (node (node (node (lf 1105927) (lf 9372080982320913285148) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1062939682415673380) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 140751985377336) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099197104318)) (node (node (lf 2080497675) (lf 116561923440716) (lf 2080497675) (lf 2080497675)) (node (lf 516157) (lf 17181925444) (lf 516157) (lf 516157)) (lf 17248821457) (lf 3211569)) (node (node (lf 1237141) (lf 85221278515208) (lf 1237141) (lf 1237141)) (node (lf 46734412161093) (lf 1099009161364930670) (lf 46734412161093) (lf 46734412161093)) (lf 16980484331) (lf 3359091)) (node (node (lf 1324114369164140550) (lf 1130534357884059662) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130306155323533) (lf 1153052356020912142) (lf 130306155323533) (lf 130306155323533)) (lf 139104664461493) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 6715398556030482104350) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1130517866820010022) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 17181638724) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 7822230229749414133804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 140754334302278) (lf 2056363) (lf 2056363)) (lf 7315693637) (lf 3195205)) (node (node (lf 1777849) (lf 1107970729612066824) (lf 1777849) (lf 1777849)) (node (lf 127008023044231) (lf 7674737322161552801800) (lf 127008023044231) (lf 127008023044231)) (lf 9298226494919463764140) (lf 3408255)) (node (node (lf 15772016811) (lf 1130517865612050452) (lf 15772016811) (lf 15772016811)) (node (lf 1504262754050588686) (lf 9076861015148939018260) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 69826975031351) (lf 109963377180726))) (node (node (node (lf 1138699) (lf 98967589650476) (lf 1138699) (lf 1138699)) (node (lf 31339772796951) (lf 1130512370469748792) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056403) (lf 1062968273274765392) (lf 2056403) (lf 2056403)) (lf 3162383)) (node (node (lf 14295670933) (lf 9298023803242437673012) (lf 14295670933) (lf 14295670933)) (node (lf 16980123837) (lf 127557845606504) (lf 16980123837) (lf 16980123837)) (lf 7047274567) (lf 3424597)) (node (node (lf 34636696838159) (lf 891797947766325260) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874249) (lf 972858892767887372) (lf 57729796874249) (lf 57729796874249)) (lf 17248936173) (lf 94568603549726)) (node (node (lf 846771849111306380) (lf 1130493676490096662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151123) (lf 936838887815807012) (lf 5839151123) (lf 5839151123)) (lf 7986815033) (lf 138552156323916))))))
set_option maxRecDepth 524288 in
private def p27803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38162d0861f0b89380e2c48c0e8caf301432b8df118053806348869c9bff077c1714d879b0e1b7a6fcc509051206fa6f8c5110d070e1c1b24657980e30146008047180637dc03886770cea1b4438886ef0d72195c13e873b17f61a0c5fe8293052230346e98be28d0730146fc8047180a37dc03886770da21bbc0a48be31ba619d438886b90cae09f439d8bfb0d8619bc3a5868306b2109c6068c050a26073c1058df11bfe303a6f8cc0b045e0acc0a98bc301ae37c40754dff89da16846e685ef08c2190c2e24df1881e2ffa39dc50b037d195e0238df700e219d438886b90cee1b4439d86ef0cde1d2c32b814917c6374c6068df117f6142c0df8359037a0444105820d00162e8c03f80ce9bfb144c6a44dfb82922f8a6fcc5031be937c628981d30416303c6f88359084e17cc3168635181215ae295856a9bef008c5ff4ded850606fc6f686b09beb30242c18c0e9be708340de4df18a06160c6044def841603526f6c7490cda01d26f5c15d180537a60af8bfc9bcf19b40394de58e221ae26f1c4770781378610781bc889b30342f98635181d112e22584750899377e0338d1a9bbb11546edc401089137566ea81189bb300dc0bc8da29baf0a246e24dd59b7a1baa6e9c507085a0d626e8c72f00e6373e3888674854f146c02d8366854b0a9416782a69b9b13b42944dcb88760d9a6e4c1bd1b8f36340394dc58a02013c0df4dc381ae0a0c0df8dc1823236fe35b8dbd8e721a2a13dc06106c909de13d82c704ed34060338d009b77049c251844891ff10e41b048e191c223fc17b88d891c30bb417382e911c1173e238846b065a18f22e4c5cf099617226dcc083015d36de2d085c69b6b0ca414f4db39b6631f25cac6d10e612e465ca8601172107d601381f5033d36ce6418601186136c62d08da89b5f184c30886508bef16842e545f38be6133c2fb4dad8a3a074a68ac3251a2936ae06781d90106081a367c2c30db61b3a364c7450d9136a628a86350be1369e100820903b202c26d2c5f10bde0a742234da3810602c26d0c17102d602c26cfc4030b4d367604180cc9b37076400c4d99850a06fa64fcc9f0c0230f26cbc05306b1365611c82e29b2717f461b4d9185960b740ff4d8f8a32134a6c6c0d30cd91d3e1ba874e9b17362c3a987d89b1716c42d988029b1301c4354c6a91b0f1d2c3374d858e5a1b063a086c09b07148c0de8d8181a61ca235ec7490d791d3e3a78d8100e11b9e3738d818e9219b23adc75b0eba1bea69fc0151a7d35fe1bf8373128935f60eb821c9af72a5c12689f29af316bc4f947538b5e227237fc4110ea61d1437f4d7789a618542d184868e9f1ac437381bf0bb20d62330c74f0cc235d638a84ae9ae70bac19c47438ea6180c331c6630e8535c63a486e69adf0a144514d6d89b60de41a5402b849a137401581a09ad717043134d69824e128c0c540b9894a0ccc31f40b5816a003c05c4d67891e0f0a6b2c613094217ac31e4d6382d20c7406181829ac316f42db84d29abf182c2ea862e9abb0bdc29d861c9ab71c6438d86d69ab30c9c31f4cf9886233e434f4629892a18a26abc6110c4e18a42d084f109a5355601a84f504ca06ca32cc00b0cb2195a6a9c53107590ef604383bd016535360328d4c9aa312c43198d4f99721c4a6a6c4430a360da26a5c3310c81352614881d09a8f13740cf4d45865a18ea6a1c43906cd350625481989a7f005c0664d3d84820b8a694c16b1a51190630986409a77097413582e28e6f1d2439b4d3985f6066269bc9bf137a121a371c7110dc534d63a586a89a6716842fa4d3188760e041b14d2f870634b628883648d5f10ec1c083668cbf197c357408f82e2023a695c08b019934a624382cd02f5349e28b8d258a3e087a68bc2c904451a6e68b869a9a4715841114d218cca1a8268fc58d0679347630981d30a3214743204d1b8a3e0d9268cc51d03a1345e3ae871281fb03c407e80189a2b075c11146f3891e1072335c3dd0cd61bca689ccfb0961344628f83689a1f147c0e943ed89160fb41e14d0d8dc219f63a0867c9a171d7437946858e721a1239ac7410e6934262d085c49a0f12341828d058c2218a2681c74b0dbd340628f81d099ff000426f853d19fb0d2c39a87410dc11c0e3ae87028def1a4438a46658cca1bda335c66b0e2612c267dccc10e2933e63318704907720ec4398193102d20ee0c7883a99ef1b8c38886ac99eb12541e44cf385fa3372678c6c70e8a1a4a41dc18d107518ee309863a99df1b7c3a5872a99db05b40b880cc8c3716c4179861a99d71b1c3a2875299d3075c10f4ce7898e17c2672c6670ead338e048853519b9338665c874c99a70bc46694cdf85520b5c1134cdd83ae081266dc6b10e921b7266cc611061215743154cd78c12186a66ac05500fa003c0664cd38c1216c430d4cd18e3e0ce2667c6d50d231d443484ccd815606941034ccb81c216a420f4cc980ca0d92663c239198b075c18082e282eb059c0ba471f99821b5236cc0c30f11034e3a486b081a3034400980d28cd319a436c46558caa1c7c2624cc38802107a660c7510e9d32fe02a80cc997b1b4c65dc75d0d351a8e3b0871b0d4532e63ae875a996f02441024cb586020802659c4c50e521d2438f46978eb61d7436946678cce1a5a658c16705d605d2657c169062a0602656c3a70781) (ReplayFast.packedGroup 6 0x14a2702c05900f937f628786ee9bf714640e88019047e037a487c40f121d37de261834a9bd310746f2c47d0785370602d83628e83016c3a04dad87ce1e9a6d2c5f50bde0cac6cfc4a503151c8e06b87229b2705ec0cc408f8752023a6c0ca2f1462121a66fc32919bd35ae1d9834a9ad333bc3ae4d659b021d726aec75d09b600b43958c019a060d32025c04b18012fee28081bc8ebb136c29147518a2e0d9a3a7c6ed0e75091e0f4824705851d2e1d98d6c8e9314640e746858d0a002a3a2c51f06cd1d0628883668a1314243a7473f8a3a369239ec0451b911c9e2808bfa8e4b135c291472380a6370238dc04118011c660228df28e23014c6f2470f80a638ba386c5fb1b251c263048d5c8db718446b5418382d2060a0bbc16702ed06060b481808c63182c318462f8c1618ba30dc6090c351876304861c8c67182c31946a58db61a9234cc6db0d311b4638d87188cef1b4433b465d8e221972346c7110d191bc639e86f089d31d1427446c78e8a1b1a32dc7510cb50b0e3a882c28b3f1d742cf46c58eba1b1237cc7410df108de3a582368cf71d2c33d46538e92194a2cfc73f0b3d13a639384e8898b1c9426247078e461312234c70f08d11b3638684688d8b1c1c234465b8e1211a2161c6cd058508de36282368017196c00546538ca6002a32ec65d0015356628b83608e77014c39d4d318c2a367a0fac4e103e934660b68d688c5318443144d0f8c26356266cc0651a611abe03286ae81bf05bc06f45a78c2a169a31cc6130c7118f6309863c8c7f184c31f417b82d605ea299c6170a65189e30886268c4b184431246238c22188a0c5c16d031518ae308862a998f0be466b4be380c62f8a607c51b1c9130360318dfc98170cb46b240b98c2602e2604c0671a1d301e24a8cd884131e6c2eb87aa8407080c16482089807145c1b242a7871210e41534bff8652331a5fec0590c6d1aee36886ba97f7083c6c1444d889a300a345c4690d1610c25f1c29d1a3111360ae844c97870a4c28e81cc8823104437ec7150ea21bf25d1c02300e52e560be819896a314741498d32946b1404711470b860a0b8a382c063053a36b233ac4f11c09195e00f8072889b2d4432b844d06fa2ffa226cb51089a2f8c5e186751c422ff233acc030cae2e8c6018dfb0cae2e5400f804300e6146c33a8bfb00ce0da2345c7050e8a1c2a33ac6570a0219d438886b9146a1a2a602c2911a0130062808df297c7054c6014ba388722e5251ac06106d128ce26d873189f6148a345cdf317451136601844d180118de28e8e0a889b2d44023865706ee13fc3458359084e28d433b86750da21c4439886b90c6e2fec39d827d1bd206f41078c0900ee113231bc65709fe0d64213863717fa05345f1842d181a14741498d330a46136460546378cae13fc1ac84270c6e11845198b958bfe303251ac0470cae0ddc039801f1c0d28ce32b85230c02135426b8c0b180e303a31bc6570a4228d451986010bfe302c6068c0f0b4214742f786370c6a165432484f108ca134c20a84170a5e121a373c0671a211b7e33b8b950a451ac65ca86768d17195c1bb86e68caf301436f85110cae0dac3458e4316a11a2e60286df0a22195c1b5868b0d6123fe6c6806c8d171a2c71e8289181a23fc60144418882385a6e5c06d03e6332633a822d0e221b0a39cc0651b951ade2888e408d6333245f1468b9c7a01143458c0d0a1206fc35887490cda37dc036468b8cae0dac60286df0a2238f40228e4917c638fc0308ba3041a06e435886b70e921ce4336868b1c8d3926032844306cd391e32b8e3d008a301436f851106d601b40018119084e0d8247fcc050dbe144447f86569c7b301436f85110cae0dac71e8bfa9b87013c6e14e45891e107a721c05b06c939061b5836491ff0dac47f4e3f8dbe195c1b58d2d180938f603383648e671d2c399467f8e9219fa71dc1f309be0edc29e4e358d7a08b2718c20b04593706144842d1b821cea36fcc030dbe3002704c1f3076e027a6fac00902291b7e36f815d16a11b2e3ae86cb05851b7e36f86568ce71a2c39c86728dbf0dc45ff4657980a195c36f80611746016c5a8806717f600fc03a86750e221ae46f985051be937ae6c681b88dbf301436f86568ddf16842f746df9c4237ac36f814918051b7e6008e09180600fc5fe8b5117c638c45fd85131bee116c230806f17fe19bc33b874b0da21b7c3778dd3181a054c5e18e35181638e62718e37881e0d3271ac4ed0b42172c2e285f504720c141384e0996a22ff47048c009c6701cc6c68e2e9c13300c01f8be31c622fec2898df71b9a01bc605866f0e961b7c29484d517fe38241a64e318a1637b2717c2830e7538b602785091b851096288838b06c91086210846d0849195e32b8deb16a1301e7028c069c570b5c10e46bd8d7a1ac2714c2c90439389e26585ee9c4b046436e86878e921a1a711c283037d14f6295853c9c43057c6014e1f81ae04626e5c511070e372a70ec185019937961448dd30e761bb66f286ec9c37011c0394e19830a367270bc43f090d385610580ce9a87143c1c38d429c2705e401b80b08dcf1b9c03a4e11852e0a6c17147218e961c842624e0f8cde01ba706cd8700dd366602280778a12366203ac075000201da705c29303a1380e011834c8caf301470186569c13103c703c1531785)) (q (ReplayFast.packedGroup 6 0x109c3008ca9191a005c5fc8189027932360bf8c01830a03525fcc00f011234ec0d9428d99560a32366c17f00ba018463d8e8316f63b5c65283771db20f4c7318c290d9a32345fc86cd1d062dec0bf806118f63b5c6528377001a0f4c7318c29008a06cc26a84f518ce0e646548023113201cc33785b318012fe67418b7b06ee142c022826304ca2f7c654801f09b201cc6e7872f1d151b367418b7b02fe018463d8ed7194a0ddc1e98e631852142c02e8bf9008a02ec2b08b33166e0f8474e86b90e7601d4337866d1ae20d64215811118ce0e9602280230cb20e941ef86650d993a767418b7b1b9e3a7276cc3d302fe398c614850b17f23a0c5bd80451bda310276bc3d302fe398c614806118f6142c02e8bf91d062dec022850d09de3a34620852906d637b2731c05f1cc505fe64d815302fd3b1e33680d30e353b0e33b8074839b00e40d8417f97be07340bf8ca4977b10ec1b4417f82fe30a47418b7b003e2ef402088ff009538de2c28c8c839b07341e94df580763aca6a9c1cf17fe074204ecd031d062dec00e8d490cf606bc0f2809d18ce136c1a680e50cb1352626a84f51c6e319a664c0631a9132ae01d84f504de06ca147c45b073d0a363008ca88433137401341f9810e354a0bfcbbd07a605fc0f3cca5039b160c655417f9d062dec1e98519008205fc0fc81cf0416073460b802109ba3b4c63d836506d601c433786711a6a1b040d082b3045d07361e98e8316f6073401c8b9d18ce0df403a866f1956340c2c3874b191907361e98519039e086410581d10556079c16382a31d062dec0e68c7b06d210ec64d41f987a6019c63d83cf191a161c65541e787a62ce459a820b0432085c1718e8316f60f4c28c81cd18f6019c680836504720dac0d68cc900e907361bb84ff00ea19c46e786c10e5e08b429181e509aa06c20bfce8316f60f4c28c804116722cd4620817f039a34040e88219042e31ec00a800d1da6305c76382e304ae090c26581b282ff31047418b7b07a614640208b39166a09f4148828f051a2fe4761820b042e070c171817f0036079c60b803900762e746338bdf01020df406b80710cb219ba0f3c01b1d062dec26e8ed318f60da41b2842706d601c4337866d1a6a1a1c0138b9d006e387c5ef417f85ca31047418b7b00822ccc59b8ec718f60da41b2842706d607e460b802109ba01c4337866d0ce234d434386c1033e08bc0f38df5023205fc06c82c30daa0ce20fcce8316f607e41308b9d035a329c664c1e519913b56360822c9d8f3a0c5bd80411da6305c0fc8ec717393b4e27f83771da53b0e146828f07a614647418b7b0082073c009800d00ce31ec1bb84ff1d86305c769c02109ba3742761cb39166a3b4c7638b9d03f23b0a763c4ff1d062dec1bb8ec7194d3b4e0d681b104c213240f182e29da3134426485ca9d97137427d8e71004d329e00e804100e10f4e6538dcf0e5e0f4a762c0451bc1329e7658e8300ea2dea1e9cecb194e0f4c65284fb1d893b3e00e84fb1ba13b36039866f1a6a009a765ce8316f60f4c652837d18cd3b261d7834a9d8f373c3978ec58eba319a761c1f705c53b062918ebf8e5e3af66e780749d73136c6e8cdd10a453a7674e80729d5f136c75d4e9d9d063abc5bd4e9580ba38721e9ce8316f63a5463d8e8f18ce329c74a8c7b0a063a0c5bd80471d3a2ccc59b802300e20f4c1e6866f0cda340c69a80d31ae21a1c6f0835918523ae460b84e7004e3aee1a6834b07f20eec37886cc9d73017c2898e8316f6011c59c8b351cde003c01d81d117be09f475c8bf901ae04540be80cc9d73017c59c8b351cde003c70e4e95994e3a7474d8c8d00c23a526f0c5051bc13ade0bc8db89d3b3a745de4eb58232109c1b44eb389de3ac613181b29d3b3a0c5bd8e9d1d5f008c6334e9d9d3a329a272c24f09c93a761e883d91d5e3a746464eaf9d062dec0208ca707b231ec696806700da30a4336850501a61c62756cdcf00d93aae0328d2c9d530ebc753c4e706953a6e2888e9a89cb13940d04ea589ce35aa751c0ff04e93a861d385329d3f08e41514e9d870631ea74ac3cd1d2a31ea74dc38304f53a662888e97870e14a274acd2d1d270e1c64d4e379c6e32a2748c51f039d3a3e1b88c669d1b057c64d41f984c207e2745c3730a453a261a58cef0a45385602a80831c29009e01381ef033d3a1e016824d0341388e0278e229d0b13d40d94e8382ba326a740c23906520a8a73fc41b1cfb11ac2244e7b898e0d9273cc4c7036139de1808cdc9ceb048406f4e73806a01647374e719a6a1cac2914df5809219fc3438df50189197e372865f034107e60fc81ac9cdf144c2778e6d83a2073c0d98bff036139ae1688204884b016c2124e6980b634b2733c05b071601f26b2c2ab054a0a0c45443cb8a0235921e2c3c508de0f2a70ac50b00a6034c70a81bc9ccb15542ca41d3843614640e94e6384361d226b4cd690e95398619582a29cbf1c4c2574e5d86460cf272dc4af0cb61c5272cc23904e1395e28e81ce9cab09046984e5383be134a728c08503c5343626f8081005207cc04f8d0d0695393e1d88d6c9c9b0cb41714e4b82ba0e52724c48d0c45391e28b8368946b013c51a4e3f891210726b2cd65009538f624583c09c5f0ebc1a34e2181e6037a3a5c0290e95385e67783469c170b141544e078a1e) (ReplayFast.packedGroup 6 0x1b0c0fa8923006a25ec7a0896f09be1aaa0fac1f3045a1afc3998d351c7607d449f803514551b0e2428473132207cc7aa400585ba0b4c46a821f0446082c7a1801b000a3d0436184e10d57067c76a86aa800b0b7416988d5043e088c7a182cb040a121423983c90076082c00d80051d9e38246e5897b06e23d72704c0710cde19c468186c1045a07cc4bd896909be38e41a58987132a3d3479f89890a2633fe1c68dcc800b00147ac80750cde19c4681867b0d8233fc4c88e09156133fe021804719fe08b40f9897b12fe137c28f834b130e1abc7a64cff8a5625b450281f3076e33fa7acc04706d63d747ad8f5915a13d761b58f5912fd3d6e0f9822d0d7e1ccc71d8a9d1eb3147c13d46c38036121423d847309023d047ac822d0d86373c03a806d06d6011c13d8d809eb313e428f8513145e28ec02384d706ee374246ac2cb05ba081446a8f591e823d6c7a88967042221f27adc473090a0f2416582dd040a23547ac8f4102e205b47ad81f50d561cd43608e3b1eba032c4d44f5d842208b27adcf3d14553d667a0848508e626447aac3c915623cf61db888691ab0b2c16e8205090a11cc1e488d51d9f2ac44c883b711db07cc44348d588e612141e48f43006a006c16582dd040a23544bd892309be3d544b981cf09f2144c79e898891ab05c40b681f31d9e0edc46a88ed01aa3d4a476c8d508f60b4c0e7851d0c8215a44764ecf83e624fc7ac8a55039e147c2898a9d1552011c1bb84d71d9d3d66107887c8d7b083c2828045045a1af40de4f5788720a8a7aac17102da083c2828045037a1ae46e780d50e16259a7a0cf551e8226327aac1ef03e628fa7a9cf53042208345364f53890a11ec23984811346083c69b4f5182e205b406a4dc982e205b406a820b1b913d3e18a83389e9b3d341da83b112f53d364c183b7154137be0de8def13713ae602384ff1d713d2e2c28b169e9339c46a34f478b0a260a7a2c4ff1ba13d0e0b7817100313d060f8896e9e7f05c40b784fb00323cf64bd803512460df476046db89220c1436d41af84ca06ba79dc09b02ed3ce62a0854d09a53cde278841a9e6b185c799c531090d04de1f7839e826304c409b80189e630fbc2a884950802114c78f841b195a3582797c40108a61072112c26f04493cb60ee82229e57152c29f84d29e5316e42df84d29e4f30a46a784ae9e4b133c26385ca9e470e7c1cb851106d11bde37b84ae9e431bdc2584f1f8a4a3c761ad8394815302a40bd4f1b88fa11dc2244f19830631ae34d84ae989f11547854b69989e2da41b88c6a9e2f0dec1bc8b769e2b314c5ae837f18c53c4e18586269deb126477a4f1180c2113a112c4f50369088611282d104413c3e3248f0d8aea3c2277ec5eb1df93c2e07c841c9d7b0acc75e4f09866218fa783ccc118cd24462d885b312213c1620480de9e070bfc6824f0188da112277fcc0f0e8a0a8277ec12d05453bee19086329df313cc0d84eb381c23aca77bc743198d348e05d8d229deb0c2c6824ef3838636d2778c54f0a86134a777c3171dbd3bb618b86309dd71d646334ee985e616d466b475b87f21754209875b0c613b861848ee0995308e413a46c985e632a466b469f8d921a7a770c48d1dc13b9e02f82229dcb32e43194ee3880a037a380c6990e011d1e33487469dc319347494edf8baa18c276ec1ff09e606ca76dc2f90a6a187276cc0f704e93b5e20084469d7b16cc3014eb38b5209d274ec05f00313a4e2a98d049d1f1b4425543df9a420f7a746c3210c621a8c0c14e838a360d8271bcd051a9314d41dd4d3b812214d41024ceb8ad218ca654cceb04a932963af8cc10c35326e16b8200991b175c2d7831b0c6233846634c7b8b5e335a633c5af198d105620a848688670d4c2194c418bbe18c2614c31b0bae18c260bc51b1c851d5629d870901361d5437883ba980310642e44bf9807606b25efc10b0ba20a8a5cec4ef035d2dee2738026967313bc59bc03503611d061c587408e17010403646cd82fe3a1a1e9c50b03790a362e585c504721c2a0e9c05f03a5079e0108d89043105fe75e86ac80130a347418b7b07a605fc7318c29008a002460b802100e219bc69a81e7173a009c2738c6683cf1b340bf81e700c2020c0674b338a02137429146cd851a3a0c5bd83d302fe398c61480450012305c01080710cda034c0f3818904162fec7498ca483cf31ec1e981e702fe002460b83d31cc630a47418b7b008a3b4a146c17f07a63a0c5bd836b03123a3c63d418980c2300a004c3d31d062dec366800906d6300c63d837706ea38dc65240098d9a002463d83d30a2e0da4601845b193500267468e8316f600245ef801f07a605fc7318c290a161b3476c873d0416062400b8c0083130f4c0bf8e631852142c7418b7b008a00245ef801f00e619b46b88359084e034c39d827d1db21b340c2813c80130024652803b1d663b640a18c9a801306240048bdf02b2326a004c18907a605fc7318c290a163a0c5bd8045003e01cc337866d1b9e35c4397835900120994654809d89b2148a004ce8316f6007c6818d4907a605fc7318c29008a02ec2b08b33166e06cc01c8c67173a136c1a6874b013a0fe400483a483130f4c0bf8e631852142c3668e8316f6011459c8b3518823b641468bdf003e01cc39e866f0cda082c68180d31ae2352439d835904fa))) (q (q (ReplayFast.packedGroup 6 0x28526e5c38115fd032e0bf8ecb1a4a0b741698ac91b9605fc7658d25163605c40b683d9019626d2765c58b00093b165368a591d870f644d14eb9843e3d4274bc01d004625ea6e5cced044534962c080049a1b008400e896e96a30dac1b88c0315912af6069871913690cde1b58c03157a0df41bb8336957b250c1b7893e82ff05fc55e8b3b9676251c1bc893e96770df41bf8aa0957b05fc0028abd16752bce04d87ac957b00141be858d157927a616e82d302e205b406a8d2504f5278651983d9135123a65838a3315490cde5528337153923561058f5082ff27a400288d511d205fc4f04a4f953a37bc51549e1803a14840b8816d13c22a7455083cd079e2ac44d486c31b95278600e89e11d722b020bfc9e9000a2354474817f15c22a944f0ccff0e9505fe29088d5000a27a4474817f0b3200744f08ab109f63afc29184d9156a293c5028043009a19b40698de115e6295257bc4d10abd2bce0028af3157217fc0af8a7a95e710e433a84610e89293e0b782d305b205b40a6843b027a29ec77f85ff08c219d455c49e19d7e28cc3ae84f909fa27845a1417f82fe0074296857f0a2e01d43378dcf1a061cbc52784f316a2134c55e874b0eba38e427e8af30b422bda5a8c16f02e2006401d89dd0e962752474cb5112de137401080750cde373c6818d350e5e06844bd824512de008426e82cb08e60d34519875d081a16cc4c884f909fa2654296857f11d2355c2e44b5182de05c4279801912f6006c01d896900ea19bc6e78d030e5e38e4519875d132a264427e85010a5a26644b985a11b1d23564f480050b022d4468688d49c3b25bc4bf8def808e3b4a686c005166b163459a48d5930e2c1c562801d09f6011c0388dcf11aa2a925a8c0050b0227a40b88b51130e2c1c00e84fb154a1d743978dcf194e01344d98e1d14212d460028581070205b416e82d302e20d9428f821f01aa3d4c44949e9800a27a459dc58d12c527a64f4895709f624fc4918d69128d2cd6165816b05a605b425d819902be0cf2597c0530e4d27a6476800493c310e41b4491788722d42476c57f12c523a64cc8a4b03ce3b2c0228041168629d439989c291ab1cbc3ae4739808e0d621a7c52d1b1d08be2898528835f0e3c5814005800a06bc10cc95303eb057458141af800a0b2c16e82051e862ab423984850792263400d81f5147e00ec0d78b1706fa08bc1a78acd04322cac51987390e52147c0698ec514d108667a8821b043229a239cc4fb1ad22bac13d86bf87022c0a1a7c37d02e205b402384ff00e2373c06a8dc90e5e29a4519821b165508be00282cb05ba08147a18aad003626342398485079207d451f803b035e2c5c1be84db1372329c337866d1b9e2c0c68180d30e5e1d2c0258aeb14d208bc29143378702300a117c4fd09fe2cd4566843907021d120d7caad035e0dac1b88d2d159906be55681f5147e13bc4f4806b069e19bc33686711a06034c36086f91c722cbc35f8739159a23545348513039e06bc1058a8d045e14a459d858f072d08be0b68dcd071a2bac11783b3079e0fac19b8f19109523560b8816d0a161c646f7473989de144474b8b028d7f011c0218acd14321aae39c8b02869f01340388b031432011c39c8acc83eb2dec3568dcf069e2c5c0fa8acd008e0dc4038434f96f61ab46e7837d194e01c476589b9008a2cac7a8821b14d107d65bd86ad0dc6373c35b8ca71d4a26e474d8aea809b010c03640059e860b2c16e8205000a1afc026834f090211cc019841d090a0f2401a81f503e62a941db88e713c205ac41382cb05b2039c46e867982b609c21a7c04d0d7e252a04fc081013d013616582dd040a3d0c00286bf03ea07cc242847302ba01341e38947076a1ed2026c6bf05960b741028f43000a057448b81f503e6006c242816508e60f8446a84df076e0f2425d8ced11d2249c25680810d561c4c04f836b0cf219f460186e112860d3c026865307fa0f5436248d58d7e057449f404d82e2013402889271c3a24ba0fac01b124600d4019897b1e8225bc46a89890a1a07d44c383931b9907d64b4896f12f60b2c23982d90902265413c842303e9235626f8d470d5a34d4371872b1c9e260c4c3838f180625fc1b784ff0a451afe0028f430d7e23544bf88ed1312006c686851706ca0e044c34d0d92f60df44c18e4f19ff3b0c37248ed800a1afc2c1899a91ab1afc0028f43003634344c4850d11aa0dd47a348d5803634344c4804700e219bc6818d3511da25bc27088d491db006c01d897b12d2137c1a58e391e9a261c67f899491ab3d040cf896e910f011c0b8816d01aa086c4b9850b1b911afe0028f4300360b2c16e8205110e235435f804711da34344da8f51043629942858dc91d5b0dc45544d0d808e135c1bb8f4491db23b46868aa89c133ab43564d0d86e21aaa476c4d706ee13fc36f8ca68d7f006c47681f31592343433786bf045a082c7a8870b1359343626b8d03153a0edc1be834a91db1214239851706ca0dac1c083c911da33b46864dcb9552086452a4d0d83e63cf44d448ed8d562a9246acf4d090a11cc1e382cb05ba08144764219808a14046e4417f82fe0862443c1f3000a0b2c16e8205090a11cc1e488870b060edc55e473382e205b4361c21b01a91aae1db8d0c83eb103c12988de800b0b7446a820b1e860b2c10280050036) (ReplayFast.packedGroup 6 0x2ab206ac0d30379009e06a81b900be26e40338acd08862bac1ec8b2b004e13fc7a5402781aa06e40338acd00be26e4013805912a6008c01f807103eb0f645958dcf0e5e110c57585850eba2c5a0dcc02701aa00fc53481f512a6008c38c8acd0a1606e45348953159a2c0c01f815f1c662a3238cca69004e035416e82d300c226e410e820d0f8506e650c805d1372371c38c402783ea254c1be837100462c5c5668b031d3228fc27380d5001a3b545348a3f00ca286403089b9007e0b741658201041a300c4c68081004e06e43534c0381aa00340b58171015d1c2e10682831bd61c2a10cc7af01361f5206ac0051e7a2c5c55684db01aa2b346018b2b1e86006c018895306fa08641a583af1e7d08665568d030e5628ca06acf3d162e2ab41b78f3f155a0ebc79e8b170432136c01180d506953cfe16e82cb02d605c405880b50072080206ac02301a93cf62218aeb1a5e2b3467689b907b216145954eff806201f276ac16f02e2019c00c4ed389ce00bc405cd89033d110e4058443131a0f8416e82cb040212140b58473078202d274cc4ef1d3135ae01c8f42909700e400c480b8886263401c83e108e612141e08da08887024422189b91ad63b547698953088626e41f08091000a007402280710cda35c4069866f090a11cc04883c702d605b4030805d159a2864285873b06b2044c088884b1016025432c4ed594d2017c0194d6b9da635ac4a948d5803a2352769c4431372024402a8004888702442218953079e2b3402d800488870244221803300ce0f3c5664443888635ae1bd8aac888702040208a690886286400e8ca70d5719b410681b8888729a400e80410d56329c337866d1a0635ac06981bf04fa110a6b5c4c31ad62ab2355c37506fe2b343558b16888701040b7816d079e2b34032813d0886002403b8147151906e633f80d30372031408686529d9f01847a84eb995de378452e4eb585f21872748c1130bbe2882720cd63197b32f419c4e3586fa2a9270ec9f907a233de1e78ad0964f019c74849f9890a11ec2398481136234dc1e689ac92d305ac0b68198846325a42bf8033007e0b2c0b582d302da066419a833d057605440ad87990d6a266c0b58767003a01b433786710d8208c43d085550f2a024c32c80e313f108c604d823092d315fc23d8473098205744b44ac582da1df424282dd08f60b4c239848104461e5c06189b11a6e3d4c1e68067135925a6239847b0afe13042be84630f3e2cec59349639c3a2622491c20f1c6a378235ac03312c6249c49186b5041633da35ac92700be24dc01f80611286142c0de86b50d822b144a9800d12d133de0b680d092c7248c019800d12c6250c0338937041a33dc4a7804b0d6a1b04562895312d325a41164cf792c6250c7208cf69c1f0a7c14188908d0b1a140754cf78066258c4a18067126e083416980bb05ba087449182cb040a254c0f9887c958b07cc1164987818621024b4c1e512d1258e4b183cf128d258e1ec89570b0e258a4b4c1ef1df224ca36cc01f02a225a233cc6d90f8501be5528aff06de2b12019c2cb05ba01bc7a1803503fe33dc019815d0cf225a40f787948cf312042398033083a00d433c81ef130d19e6165816b05b2222440c80e70cf221fa67bc03502ba28da5dec4ff0eb92c4e1b9837915392bee242847b08e612044bf81ef1b01221e512820d134120f61b68aa88d5b1d9c3d0809b0f2919ee16e82d31d7105fe27f83731ad1032e127887e80df032c0bf86ad00de19ec002858915f519ee5898e970cf605fc06586ad00de00141f18bbd076625fc41e8886977b2a741e6857d1561221e443897e96271ab40bf80cb19ee01ba480c57d15a1221e1e68990907b0f3c44389668cf71214065847307861e8206ac0471c1901be242816f02d611cc0b88989129e2b9c564801d06ea011c589806f03de28ec1e18399155220f40498019007627947078d030cb203941a4406f9312253c5738ac91626011c1ba801d090a05bc0b5847302e2035451d83c307322aa441e88e5003200ec0d289e51202039c0378d8706910356589804706ea00740b8816d079a01c47668b1b0cde130c33d809f136a372406a821b14c92c4e1d98aa88d5b05fc0658b1315ce253c4c4817102de1ab400c801b0a3e2aa41bd88d5147600ec4f28bbd142a3ad413e8d00977b147c5de8afe9d6b010c06b806f0cda1a1c75a4b7b82be2a2246ac37b11aa2dea765c57f164d2b86552837b15c12c4e0028d2d070e16245894cf799ee0012752c12d02c533de2c489628d5b33dc35680051c8313ac74c894a99ef1ab40028cf712e601147208e9700e219b40698de10afa26426c6c0711b1a3782720ccf70196260c1bd897a99ef1ab435b8cf69b9729741bd8a549a4b011447f8de09a372bbc1bd8ab099ef1ab4002857d003a1a0c02280710cda034c6f08df1160d1a0e288868314c1235667b8ea48d5b032c0bf8989129e2b9c5328aa9008a00741d9837b00e219bc3368d0301a60d2c2618719037a23544da40cb82fe349476589891636253c0658d1b0d5a29940228de10d6634d47a1803b15522dec51d46ad82de05c428f801900762aa451d8b7b0d5a373c6e58ced1369372e7208ca69a3705fc765894f019634946e589e9131226d458d89e51d9e346c5324ecf8102010400e8de10d662bfc32c8cd901ae)) (q (ReplayFast.packedGroup 6 0x27d40d082450b6627c427885f68e331d7427e8a331a6a136c1a6840d0a3e001471c883d0342091438d8005059611cc58588e90e322c3a41eca431496291c40fc52d0b4213c46c7471b9a6a103426d851f000a0b2c23981a10d9a09140af8a91152a2a6438cc52d0b9219d46ab46d982da3672361c075013a183c01c80370a1205946e7872f0d861b646e7872f0cde340c0028a550d56273c29685171c721d7453884fd09e229d42d084d28db3373c3978b328d8728ac512867189b61404291460f8a1205940b781711daa183c1d7867100e219bc3368d0301a635b452a871b003201844d4467182de05c401f80188c1f368404e4509813a089600281b5804600840dc8a2a82cb0274002850902ca006c011801f149e275427981fd036a08941318ab50c0229ea0b2c1650c1e0014361804700e219bc68186d9075e130c33846d9808e01c43378d35000a05ac0b880b703ca07f46a3858108991b0e00281111581059630781650cde01c401f86c282cb0244002848502d611ec239848102e2340c69a86d91ada0ebc05b81e503fa351c0b28d808db300140b58171149e07f405746c382e205b402380450082296436189ac8c1f00e401b80910c1e1afe33780748c1f293c69a8d03000a136c1a6840d02ca27645178e3903422b5412284f100ea172c6e785a10e5e2b6427e875c82cb136c0b2804709fe01c43368dcf1ae21cbc1ac86d90c1a183c32a4509813a142435f8ad1153a1c4675f8a328d7f02440b2804709fe01c4337866d1b9e340c6b8872f06b21afc48f8ab10db313fc26d8e8b06960e8c75d46bf800a0f3451986bf0072293a35fcda10ce30efc5504509800a05ac0b8801b00462ac454e8a4f03fa02dc1df83cd1541110e0fe80b683cf0114006801b1b9103167638070813b00cc01f8443018a017c04e883d03ce25cc00e80711b9e1cbc35541e78066031402f809d088620f40f38e97006600fc038866d01a62fec1078033007e140402e8a1d160e37b4118c15f1521079e019803f1312299458d801d1b190276002852d0066031402e805f088600fc2c0857f0a121b6456e81e7041608c4019803f0886031402f805d15ba19c44c489730d7e13fc5fd85a101a62654394809c8ce300cc221803f00d612140b58473003a01c433886c107860e643fa8773013608b236cc44300d600140b58f3909a613cc2a78399107a258c40f8885013622ca284c0050b0214542848ac912fe29645048ac115b200741bf8dc71bad142635f801d0a1208c45328a150e222c8a284c4f906ee01c43368dcf1ae21cbc3ae86d9140228342848a208db3374c55c46bf931225b44b9899906ee1c420f3c0050afe00cc062805d00be110c01f8add03ce00744c4896d12e60ddc27f8ded0db225da0f3c033007e110c062805f00ba00142bf8add03ce08c45328a150a1637b41eacb7b15fd079e26780050afe14b4019803f08f60b4c1bb84ff00e2373c397857b0a4618f426c85a11695031622180c51592079c002857f15b9079e4bf89ad15a21c646538dcf0e5e28cc54e40c5818a110c019803f03ce0ddc42083d5003a01c43368dcf1ae21cbc48e86bf13c226f235fc03f00c626746e989c309fe001427985610a5a24646c786bf1d1524761e783d912332ef455080050b022ac21eac4ff06ee059448c896700ea19bc3368d031ae20d641ea83cf1d2e3abc4bd4841800a210400e896707b20f3c4c88581130521060198377007e0014242847b08e61204038866d01a621044d18de11a6e15fc4e3484186ee00cc01f80710cda034c1e7800500963b142c08a5c8cff0ebc261c4db0695079e00289b507b23b2c58d40c5888600cc01f82dd05a605b46c88d0d107a01c4337866d1a6a35c448e81e70416087403180c5147626244da8a151d9a07bc0408659098621040878358818b00cc01f8d0d00e219b433f8d7109fe0d646f789a112de27f404080c5021e194a48ecac915f6351c517483d84622b2438cc37d1539079e6c8844302da079c1188afb135a261c43e423186ee3ab20f3c4430462121423d847309021e5c0f387191b01079e6c88033007e05b44b181e703de261c4da471993420f6452146df8b020012355ca6514da28cc52a4637936228344c18a5d0c6e007404086aa8d7f13642d089c08c6f01c465386d8888700cc169806105ba019c10e823108573d4c3cb43a59a261872118c0050b0208c20dcc039037107d616e82d317863b9c31b40d581aa2b9a0dcc4f303fa06c2013c16b02e200cc0138da0835f0034018803282230efc6d040d5907a2b22013c555015d0016013844315d6044406a8acd008e2ab40028a3f005e009c1b58073000a28fc013844315d62c0c1c68b1701aa2b3427f8aad09ce0dac36f40d588862bac35f8026800b0354006803900090356013844315d6035458b838d160503562218aeb004e0354088c1af12a50356013844315d6035435f8acc81ab13fc55684db004e0dac06a811103ea329a088c091004e011c27f8aad00460dac221891d02ca26e403880330cde19b46e7805d00be034c6b8872f143229a439c8a331b8a10ac08883a481ab011c5568023004e0dac0b5817102da26340dc89b9016233b41d7805f0696034453486dd041603520dccaad004e0dac221891d02ca011c01180710cde19b41ea8d031ae23aec39c4027804e) (ReplayFast.packedGroup 6 0x14041e5875d124e1ca403080d300da145c7678369041610ec0de804f125d01b6030867a805700ac00e8005013a01b44a78b35167501b635a81e700d900ae00e86b5013a0014015894f016e249c59a89470afa0f444ab402b803a1ad449f809d036a136c006802b0e5628cc291895709fa1d4421c895e813b0014165816b05a605b404e84bb02be347c0cc409d82ba007404e86b5127e136c4a184ff128e3a2c39581b5005734d401b8039125624cc015815f127506d600e86b500da00120cfcb1315820dbc550409d813a00740ae894e82cb38e4129865e82230014018806c818b00bc273819e813b00142be858b003a05744a18947079a255a036c16b02e202bc2aa80b0803b0014036801d018a01b4002809d006601842be83371589027600e836b00da027401f8d2c813b027405bc0610db10276002806d0afa027400e836b00da044475580b68223001401181f5154226a41e88ab0816f027476a801d016e372c5708d1b02220dec1e889a8822326c4506870b02be2a0205bc005013a044200ec00500da162c0da809d000a05b400e80b7037228bc54e8165007e01046ce89ac816f02740b8816f003200740368005013a3b5401f80610afa06e405b822515423ae40118dc6816f05ac0b88a4315620084769807103ca19bc05b8d031d5108960b58171044a079405b83af0462378435c8dcf00e20f4401189a88463289452a80211c1a3a9a112c923144a3b4c52a401d846202740da8033044a00fc002806d12fe0074038866d01a60efc02f8a591bc224021dfc57d1c3908c6019806d00c200cc002857d1589089601f8ac113063b540328061003a2974506863713621c2c54041b580da08940da801d000a16244cd4225844a06d20fac021004605ac0b88e9714560efc22141b5813a0014118811103ea08c41a881b50c1e27e470e83d915dd183e0b683d580be36720dac2dd05a605b410f80d106a227e470e81b514b908c6002806d0afa1e7c0368231090a11ec239848107aa34dc1e78aef071a2c1a1eac3cd07b226c41c689b28463011c038866d01a600cc02f8231079a378452e838d14c108c602380710cda00cc02f83d500ba034c5368b07046228721eac5030a1629b2118ce2304610cde002858b00d90276006806d05ba0b4c04e851303ea0f5419b45099b1214221eac00d19d907d6036857d000902760fa809d000a01b42be800d14b229b433d8ec283eb0274002806d018a162c2be81b70036003433d89f9036b01140db80710cda034c6f08cf71d7103162c580c506e20dec56040c5953a0dd4550409d801a00cc0368005013a162c6f88045006e006c0028ae1018a01c433680d31bc215f44f640c595c2011400286570cda034c6f0857d160d0276036800d006600e404e80c5036a0f540fa8aa5146e2a1427386cc8a13139c74341f589020034002847b03e90f5604e83d483eb30342be81f5089234421eac00d006600e401b89cb13aa139c00d816b00ea19bc6818d351d4e067c1d781e501690cde11181ce83cf003469641b5801a37c2062c06d001a1a0a04ec00d0d6e01b603582dd02d60b4c04e80c506d606d41bb837d167638d454e81e7001a006c01b8039066e27545158ab113d2088c26e89a90082084440d806d1a4a19bc3368a551a6a1a1c28f874518120684357842704fa038c08c8a0483cf044400241b5818a02740028aa906f62b9c0888aff06f62b9c1b88ac900460dac16e82d3001a00dc5a889e5163627a44da8223008201b4692866d14ca1a1c28f874518121abc213827d1c3e2852062c0c51552008c2848a6507aa2b240da850b008a01c40f38abd0cd906d6062850914ca011404e8005036a06e451d43d5818a14245328045013a2aa4011800502d605c41ea800d00c206d44da8071147619bc33681fd1a06034c05b8df3075e37da1eac0c5013a05bc0b883d5109628ea1eac09d0a12031453280451552139c1ea81b48a13031404e8aa90a123b5401c8a3b09ce0f5601b89e50d9a0f52284c00502d605c45648509147607f401c80ae8a13011c55481b5006e279427380470046001403886cd0cde19b45448d031a6a35c41a68e390342103458f8aff048a13c42e585a11646374c0a68a14836b2aa40b2c4e7004605ac0b880711da619bc0f28d031d9202da062c09d000a06d428480c502ca00142c08aa082cb02740b280c50c1e3b5401c871a8c1f0594062860f14aa33b402280711ea61aaa307c03f00ce01840388a551d8e26a2062c50902ca0274002816b02e21afc307800d007e018406283bf0b0202dc0f281fd00e23b4c44386aa818b031452e460f8d7e1424002860f0b02297402285010dbe3724062c0c51361183e35f84db19da3d4c307804100e21aae3368dcf01a61cbc5fd86aa8c1f268c30786c3808a1c9a35fc09d02ca3b5401b8509000a3afc35f89dd146616044f646bf82ca3b5404e80391d7e01d43378d030e31183e242847b08e612046768d368a13059404e85090c1e003401b80390d861afc399871b09b63afc519875d148627b427e86cd16862a4467f8a331c722cfc48b88e88e3728ac26e8ab109f63b0235fc039006e001435f8a2b13aa26a426e804100e219bc6e78d350e5e0684291825309fa13ec55a8ab9103e2ac235fc039006e33fc35f8ebf1a6a136c1a6840d000a1d7427e87191396)))) (q (q (q (ReplayFast.packedGroup 6 0x23b2686c4c70b8d33fe35f8ce30c3932966528c2899f31a440ba469f8d2233040ba8251198d0a2e089828b0d3e060267bc4ed0b8d33c6192833c99db33c412a4ca7840a080464fc0391d09313e01c803704e1310632189e4922b175c2ec891497f7170407f8bfb16bd2b4656886d2926f15dc49b4c0d89ba0682601c275007609ca5fdc1b904ed2f7e0bc81cc8167004c00680b2877f0c6c1df868e97870c840c04b7b9b3a2b9a5afc3050b8212443154b51829e2cea5a5c32103052d0e08386f2967f123c1e4847d08452cee585803504e11ade1b586b6966b0d6c1ce4b3389de13b413b4b2b8ac202ec11044cd89a213342fa4b1f88a610043794b1b835609da58bc51d0be915062c985990a820fd23b1c7630c652c4e2508640961f0c0c49d810503990f5611183d5043d2c2e1388ad503612c1e02a8d9c9607185c6ff4afb8802114c09ac48f083504be09a812f00312bbe57380630439255e30a895695d700dc01c827695cf088c10e851903a12b862d586548153125c18180a895bb168467385c4839b2b540e6827093eb0c8465d8cb913e92b5613884f504e9245e11c891695a332e42344acd827229d2564c4a303152b1638f8cc69583128c09c818a957b146c2f84ab98a3a17c2075c68101d528ee1938a3a956b02241714a0d8ada2832558c46b08392ab623f847108391d462a9875094e314345384aa9999e0ce219bc5d907f20cda550c05500b2087254ec1291de52a660fd80b90a2a355a137c30104de07f40bd4a95864a193c19e4a918c8e0cf22acc3010b7e15643124a8d85f205d2544c19913ab0c044ea49f9864227e477d4a81890211ec2234a7b86de2d7a51bc321146d29d611c829e928f015c4a34a2585f2289252cc09114b1277617c89dc94e3143c3204a6d8bae3a320e7c51d00be073a534c50f0be11a6617c81750d323baa532c40b090d298618f8ede94bb096c1714a598cce1afa4ecc2f913b128de0eb821d19d202ec2b08a37030529561928a3a949f144c10f4a4b834e06d2523c0591cad290e111821d0a3228fe02c81d09477192c19e4a378d463bea517c32f1989207e2a7881e94570cbc2ba870512e524ee249893a944b05d466380e112ed074e252833303a528861768cd6943b17ac3204a1983ae0c142a9862b04ca080250ac5d108d128362a08ea0910f0c0444382709413155410141e7865205b409281e705c6085405b4705866215e410f851d127d074e38281d3127d18a62a88628940b04f40b14763924e1d8a500cd01089527f6095835d089527e6351818093eb11a45ef818093e311b423e83c893db03fc11d811c93d3051405b819893cb15d405c49e19df6348c0c149dd8c3a339435f49d999821a4418084430d7e187416b8d3a93ab03dc4c149cf8c2e076c17149cb80aa01f24c1c0ad1305047608e8ee2938f0fd42cb49c3998218724e0c16f047633124dec2f9137a05d24cdc0c9133504060d280fb04ed02a608080a8937b339466349b98b561c824dac3ef1cc926ce0d28da29363018c0e749ad8b8a09d24d4c48f078107d61fc81f49347103c6ae49a186020b5c12d81fe8e0b1c1468e805f016d074e0e98d1d00c6062a4cec2d7059209ca4cdc0c70031266611e85a6932b09cc13a803b0361264611d8018931b392c1cc4989998a08f42694987891e23a420d4983892e05ea4bfc08b01060f0a4bdc1b904f125de2d48278926717a44994973843e258c111496f9ca60b8a4b6ccc1035d259e030839a92c7017c0e8495b828e02da4abc23d05c5254e26584c70be9253e17181db09a5250e18089428b47168c269494780aa02da0f1c39f072a016c1b440898112078a4a1c20104ae0b8a49fc4a50666190249dc10502f524de2bc84d2840f095c10349338bc6134a497c1db1d4124ae1888cd0924f19a419c492388c23c2a48fc3150305247618380ad040924662bb8ea0922f0cac171490183b614ca476c113030123a623e83c0910f0b5c103484184b6081a41ec2391cc1207e18081a70ea3075c10047458ade15cc26947338c16354238dc5010e491c6627f8e8a833f0de46b440d5833e0352385c32d1df91b7e2008c4e8c1b0c0c76c459f8c1a167a36cc2f51e751b3618d8c408d7f0be40bb402b80b600aa35bc02f1d4d0f4e02983d28d6b00b471c46ab89de06ca342c0511ba51a0e64f85fb0bfe30ea33dc4991e25197e03387448c6f0c8465d8cb908d206042e8810b0891183e19c8ccf1e75040e081817a8abb084477d4469864218c2221c2f90d2233040ba8eb3198d10ae24f832d0c790f2e24583f109810efe65d8cb903020a1c31843878c96343a19bccf90301020604080250d0908c625782259a9e18c20fdc4a5066618f20fac3a308d1079e092832b053d06f610f822301063a720dac301193609ca0d7c2ed18f505962ae862882230cc42ba863a816f0ccc6cf409d89e20d3a037c04517f500ae1c28efe804f13cc0fd81b0803b10e42f94005803a00ac4a58005035e009c03c802b022200cc04e805b00de1e7a04ec111000a15f4019805505a6016416e821d085501b60a2844880570574002801d00560dac04e893f070e253c26d806d1daa006c35a8037125600e4499816512b60e0405b895709f628cc6ae872b081a34d40d082450b92187c2cc40b7803a23b4002406d927e0e1c4a7836b126e) (ReplayFast.packedGroup 6 0x184c26984f51f9a3f442fc84391f9d3f463008b489f9f185423c861308fe17c42244fcd8c2a184c59285f908722c027e5c4390bf13f261bb837d153d3f1e55f837112c929a630a861314d13f16553837915c93f0e22385f29f8310642e24fbf953617fc5a74fbd9f7a0dcc1bc8a9e9f7b2b0c1b78aa2937f26fc5434fbb958e0dbc5534fb989ea17127dbc15d16013ed630b86130a2e15ea7d9c5ff150d3ec628a857a9f57082c2bd46719f56294c3388a7c9f57185c241861505c211e42388fab1c66134c28b8fb10bfe2aea7d8ca331f5f17fc5a24fad965a28cc5574fab89e613d47d585010c0229ca7d5c7251f5318045984fa789fe140452d4b2f8afe2afa4dfc5ff1621012e02589af134a2cbc4df404b81a6012c53783d914b53e965658aab06e225427d1c4db09b22ada7d0c3f1016a161c25d8b96970707c45c14efd80b23bf26f2c48f1bca108a6c1c5011b053e1618b8f849f3f1b442574f9d856234427cdc02309be0d327ccc38f1dfd202e0f8880a993f099464f4e2f88ca0fd42068e2e9f1f3e3c63b46a98d5213927cbc2d905a60a7a7cac27d0e753e4e5b98c7706ea321a7c8c24d049e2f827c7cb7306e2317a71dc04500e5365e2858d9699fb0edc0148cfd1c75336e66d81c0986711346198bc984a62f227c6c7611dd93e2e23e846f08353e2624e8ed688eb11d42604cc389121144661420786020b5c1034f87895633ec6634f8585da12bc11887150e3a33043348a210bfa0ce2751c239056e3a8a3a1c74314413a861738ea09f070bfc32786289f030cc431d4f7f8a220d82750c4b31ab6372a2a2c5451d413df61908ede9b930b9c6e443df81860f7a772c2f102e90c7e18f82309247124c49148e385d6238a08ec0f1023924660ef891899d70c7c67542dd85ba001429a82cb040935960858d6495530bac5544a4b89da292a21dcee5095d0d9e21d83669eab0c5c189831111e93cee7aa8f3b16df2d5c1bc8b6e984b30945d2820f17713dee41a8f27107d3de617b8cd69eef0bd40bb48e385ea238a554caa902ed34c60778d3099cb33943844f758d221afc0488301040a0b5c2214cb788861afc16b8cb69ae70c546b947c98f921e027b9c203034e14a21b3c06506cd3dc6009800d015d1a6e34d84b09edf147c26941e183c214ca7b6c2110f2d3d667aa8b571eb22dba7b5c47d08de107a7b4c2f502e93a3e182862a8ec33a3c3b04225844a12c2772cee50e253d9e16782c504e526ce1808201136608127b2c4990c551cce18b87329ea30b5c11c897291c70be4471493b860624ea64dc0b1034a326c6274e21880a38827a3cf631e8e3d427b1c7fb1e4e1f7a7b0c37d18993d7e4ab85f0922f05b448b460f85ea183a7aec55316bd3d6e17581769eab3d5462a837118dd3d661b78b609eab0ddc1be8c469ea713cc2af4f5190020fa43fd4d31881234c27a6c1f108993d2e0968a74971f07c40f78b8e9dab3b543cf4f4787d23c9c3f04ec789da13bc1394c3d9d8e1fb260dcbe5187a0a2460d4f458f761f3411487f29e870c14794862a9e831eac793879a94cb08ec5324af789962bda532c2db047a299279ec77f0eca1b643c54e218476388273ac4f3166d34c611d8e748f931efc47687c8882f0b3c6984415882e10524a7c301129d3a6620385e10891220e4418e989e7731a463e837716cd3c4e16782c504f134960118d249e1703ec01e482985d60ba417688289e13016c77ec03500f91a6e34d81809dd731ac0c04ee7806a272a726c6130472393276cc18502c53b561f487a09da73ae43c34ecf85ae0b2413c41b58602069c2768201036a0b5c0a882789d9b13cc13b4ecb824e116c2234ec980ba017c53a4ec78f8a08a43da4ec582be1072761ce9d0f393096108820d18493b0626784c70b893afe02e805502c53aee0d782ed19a13ae63bf82290f013ace258869b03053abe18e8f189d5b0ac442a4ea9862a3c62753c2750b4226b656a89ac9d3b3a743cb48b185d20bb43dc488391620bdc4414e9d84521e5274cc8af18f622c2084c015001a042274bc063088d37fe17c869119821afc30e80911bfd33b62d98cec8dbf13d42e3450989261b7a14cc0230a11037614c80dc9b13003c6c44e8b801e00340664e878366005426582428b47168c24345f78bee18f2732c4a11e11398615c833c81bb0374725c5a504850a2e18c828a93070c1c4c14dbf9b7e0702081c493060e029c0814e398946376a4fac32913e938d6176861c9c67146c6bb491d8aaa24720b2c30902c9387e18482e299db0bc46768d1a9c3b022c1d645478a8e341200bc017002a033a2a3c547153137fe29a8202825304a41514df78bd637726f9c0ab03fd37c62a98ca70c49278612082a08ec70c5c3b1411b997632e44f0411785ce372a003c11b000e045a6f6cd1b19ca3ba26f5c69f124d33b60738cec9ba700c4058424b8e9a1a3c17881750496331a6e5c3171b930acc19c4dc78da632e476f4dc583da1b2a6d0c125016d367e2d085f0943b0cb450e425581ce16cc12a4d918a22134a6c4c00d019d2b061958ac09ad3168479285f08d3f0be434f4d51880a100c1214d4f8386087269dc14f073d34de1ea8cdc93eb32ec65c89f505ae2782691c4ef0405347e1f783c49a370bc407381749a230c4419c4cff85f21a446608cfe93c30c844f048ed8632)) (q (ReplayFast.packedGroup 6 0x195c0ae895c8caf13fc0118e031ffe1ce41a583f907461a2a22fcd71029a1aec27a8cab08be2aec4eb8929071e250402386569253034c30b86150c2622f4269851d0a2a295c559856907a5117e65584f509fe1aec30a86110b8a10341a68fe3000200b41ac892d084e0e3c22f8e2e8bb72c342b2c4f51389141e27f85da895b011c5d14155829a015c35d8fdf02aa2c845a484ff1f4612b43948522895b280c539805309fe184c0698d7106b2109c7ca85f282ab05540a684ad12522d3a256c1551fbe015c35d8507095a05644f344ad9556138c5018a6700a6142c23886110c2611fc070840f0d6a108c36e80d31ae212b46cb8515084e2c742f9827d038215a42b28ae11225141e50186bb09fe141c52b815913462742501c6150c26147414985f08a0f141c494c4b91fb9141e7ef86bb0c2605642838d97084e17cc13e89290e75141e28386e892531acc283cd031afd12b630a86130bde17c421382931b2e299a0aac05706a22c0427f8fdf161a2a9c58086bb02aa268c4f186bb08e2184423f8cab04c6106c5868291917622d42da889882ab2a9c58086bb0736355458681551346278a0a6c05706a212b4148814d1602383c1cd414d852212b402b8fdf071e05344948950829b12b40ac84ad1dce3f7c02b86bb0a0e2c844f386b50dba35c4342814d142d141e023850709b6176c3978dcf17450a46256815f0521176e35d8522852317441a886bb08f211fc2228291142610b445b4291954e015c58084ad0d7611e41a885d108fe111428386130eba22f445b87290bbe034c39d88a30522298a256c057095a3ecc58044ad80ae12b47f984ad00ae3b9c48d814b12a21aec59485db12372a2c2e8835108f20b5416d847f142e113c15188a9885a0a1c45445db8b1a2c6458e84df19fa262c2ed80231b1a018c70c45db963a0b7c16a89b704463db2256cee709b6141c1f086bb0c0e184c3ae872b0e52340c6b886850bfe246c501814b127a008c39c84c308520e8c3628713095a3eec2ed8a9b0b1a161c5478a931f9314ac3904fbb917a0fcc4674ee780ae3ac68018aaa9adf0a846b74e0f9aaa17ec5864d7f969a2afc7f389fa933f00ec75841438286285a02bc99f071a015c27786bb08e211fc6bf89c508362a9c5868e0f13c637d42fe8a869c1f141c0238613081e1ad436e8d7106b217544644d7f89de185c30a8d7f0a1e134a6bfc58f169d271630a861119562ab42e2499f933e13bc2c286bb0c2e0b7c30a82d50b1e134c289821f11e629e24cfc5850b1e2d1a479c20f1125015e7e884ef06a2185c16f861508f20b5423f803507221614773807d00ae3bf411384d30a1e23ca35dc99f138a1aec6bf858f1f8d35fe6bf837506e22a8a6bfc94906da250235dc99f0d7627144a28fd5153d35960a4844e94ef120c23883c303720f02529c03b01fe1aaa503cac7129a0dd457249c5938a267c35d8fa4938b267c35d89a79f9225141b78940934b35fc4a483771585267e16a900500aa015c02c86bb0c2e0b7c30a82db133e26bc52d8a0b134a2b2c27784d3043a143c10682a915b60a243df49a5a00a015c35d8a0b00b2296c16a82db134e29fc0b089a4934f0aac141829f0f35267e80282d500ae016416d899f06de269c155829f14ae281c141879a934f26940b08a7c934b1aec7dd499fa00a0b5402a847900ae016435d82df08fe08748058e0f0a1e1434479c44f02b60b5416d82a911e6287c1ec899e91e723cc4d289a71aca2712479d00d14a629dc537842d050e0844479500d87b22a4c5a28d65885a3592707c2d505be08744db8a67041a056c50b8a6705aa0b6c7078a8aa017185c30a84d309de3eda802c03506d601f27f2caa7158e0db457246bb8d76402455586bb0c2a184c55390031fca2aea801c5ff0bf629f47ef8ab69cf717ec5a04931955e163455f49298bf6257235dd00306fa1aec7b7836b06f23c2449c86150c2e134c28b847908e2120c1708e3312c225244a682d505b6336449882a90512256449c82df05aa401235dd00306fa0dac262c4f509e6131c26d827b1cf600fc032806700b624c449c894d12aa257449485011fae25642958213098a3fa44b044c58b3a0a2426286bb0381400e80490031f6e2542804c4ef1b21400e1bd836b05be0b545748b011fd22c9466c8a172006340453382891fae401e58e9005843e083c44850039fd20b5416d8ddf05513f2e30a86130a363f2a7abcd011eae197a800c58715bd276e09f89da9fff010c5d14ffd951629f454b89a313a53fee0118e4e9edf185c30a8f6e9ff33ea45474ff78b0e25927f7c43d1fdd3fd630b86130a3215ec10d89b7079e2ba47f9c58716513fc66778fe29fdf1854309851d053a17e27f6c6150c2614742f74feb94c63f7c5398fe90bf629da7f4c6150c263f9255ec6150c262af27f3c36f0d693f9628d84390bdd3f8e26d837d1c053f7e30a86111fbd3f8603080ce8d63148c3588e3a9fbf099436f4e9581063a527eec33b1b5d3f6e30b82df05aa184c10e89b70af60f3c7ecc51715953f5e30b82df05aa184c28b8189043a15ea6c6ca67008a363458e474f8c2a184c2f785f1084e09f43a74fd586f62b0c7e9c58f15bd1d3e3a78d969fa3163c4b24d918c2e18546c84fcf8c2e120c170847908e22aec7198a9e9c1b38347014ba386fa2e8a7e6c6170c2a) (ReplayFast.packedGroup 6 0x812131c3511319073e02b8143039e2abc597814d829a2a8a0e7c0e100ae050c53b86bb0c2e185430886130a6a055455584ff09ae148c39481cf117622cc29d88850b2a0c6c4948d8f1576098c52b431b8d7611c4308847f09ea069c2118291156d073e0a18155155613fc35d805706a20e640e784c709ea0c6c55d83490e9e295a1a4cab7155603845fe86011ff90c6e0a181551d61073e0aa81431556073c8018aba84c735c4069873b1b2e17742ef865511a214dc46241cf8286015c55186170c2a134c28a814c82ab050c02b84ef1546185c30a84d30a1a05361e68ab28287015c53b86bb0c2e18540a6815509de117c0aa84ef029a137c0a1802d01c2015c35d81cf04c61034556834d0dba1b946b886771c3625241c9814b1c0e283c3428af884c7185430885c4839f038430b861508e211fc2118af50a0e13620aac14d028600b4070805714ee1aec238847f02aa13d421181cf09fe098c4d18af484c7393c6778bbc839f2ba459083b1081e22fa0aac14d09be050c01680570d761854308815509fe148c6ae872b081a103c6818e4f039d05560a684df0a6a050c016805714ee0d4435d861705be18541668ae9076222cc1a583990dba1b8401a87350362079429e8b1d1b1e08147ed8e1514cd05360a180570d761854308814d15da13cc0aa8ae909fe3574206840f039f171457a414d829a15940a180e1029a2ab402b83510d76073c2908395116a103c58641cf828603840a68aad00ae29dc1a886bb039e16b420788b5072a0c6c1c7414d8286015c53b86bb029a05fc13181cf0b5a103c45a831b071e2c6218dc6170c2a06e427985071315073e1d988bf081e2cc40e7857d1641098e27f819f028605340bf84ff0d76268c2d6417f8c2a18447dc414d8286038402b8a770d7611c423f8423029a05fc229845111660f9445c417f8d76184c0bf8263063622dc22e83e511950c6e30985d5117a11741f288ce84c723142ea88c082ff05fc1318b250afa0f345a242638c2a184c6fe85ef0a2a0f3458e417f8c262c646fe8008829b103427f8d5c8287015c53b86bb08e2184c23f814319560534206841b0972098c01483b3116623141a484530dba230406985d509c605fc18d44e38c2e185427785068637184c5928fed0be63e5453342638972050c655847f08e2053420d805714ee1aec13183b108c222ca131ccab14a6138c30b86130636267c13184c709e62fe458c81e50e321cb436083cd165a38c42bd431b995616b4529840d02ae0c6c547860116310c6e35d81b9124a0c6c4c545ad966206e44cb44e389b6138c590445f8762117a25cc143195611fc238814d0836103402b86bb15ea138c0ab8949008e008c706445f8a0e22ca18dcff1177905360a18cab00ae29dc1a886bb0c22053457a831b08be26142d68399097116b66558af50c22055457683b7118616bc45f445f9956015c57a84e314ee1aec0dc8aed08be13bc26c86170c2a141e29284d289b3184425cc8b5095b16bc45d445f86a21844574839909fe22d445d88b30a4616b429b8cb2863705340a1805702ae2b920aac58915f905360a1814d07620ecc18d8154871f13bc30b8615071d0c6e27786170c2a0c6c0dc838f879a2cb428684d28637263c2be83cd132505561d983b11956055418d8979132e18044c5431b995606e45478fa916310556655805706a21aec308899f04c613cc598829102b20e520a6c14300ae29dc45f814d02b2015c53b8611118616bc0a1814d00ae29dc35d88b319560d440aa81570731073e1e68b4082ab2a5c30b861505aa0b6c27784d30a26143c1508a7316920a14452414d80ae29dc30888c30c26231435d88b306a2185c30a847905aa0b6c23f839509de37d426985130a1e0a8422288a50b5e230418d875a8287015c53b89df039e05340a188bf0c22230c7ef8d78829b015c4ef81cf14ee1aec238847f081a108c5568155029a279a0e7c3b1076627ac0dc896a82ab184c45988c508a623046fe85d513ed053627f814d033e25aa0a6c4db0d7606e44f583b11c2e1c920a1c05714ee277c0a186150c22171402b89df06a21aec30b8615059a184416d89f304ea0a440d9803509a60e641e6850d13dd050e16684710c220b6c23f84f309ea2b544f589f308460ec445f88c30b6a226a02bc155039e015c0a18601150d050e0a1838f039e015c0aa86bb09b213fc291872f1b9e180453e84ad1279050e30986110d760f840a681cf00ae13fc0a184b909b222ec45e88b909561c4c38a8cb9198218c431782bf0c3a14ac29189b90e55050e02b81cf02aa180454d4057829a015c5928b011556055430a82d50c260b6c0a184c70bde17c4213843d142e0a7c22f815d12a1117e02886bb004601cc3368d7106b2140c7fa8b1c8287053402b8b2502aa2c0455581cf0c2e185422f81430a3a134a0a1ca8b0d76299c0a1815712a1050e02980231bce034c387814288bf2a2c55585a9059a11c416d847f04ea108c4f38251081e22720e7c45f00ae05545808b210c2213d430a814d164a17142838b190dbe32ac55586bb081a279c01684df069a1b8436082cd05b62ca425c8daf0b0e0cd458e8cfd07b2262c4db81cd03ca08ac105820f039e299a283c58d1651117e22f84db09ae24c222fc14d0d76181c283872b0e521cbc6818d711b9e176c22f8921156e))) (q (q (ReplayFast.packedGroup 6 0x185c04f802b165a145c26984f516620004557802320122c6435d8e6313760104038866f1a061ad458289eb02b23fe2015c057013e4024015405780de027c804800100360f8453b86bb0c2a06e427981cf1de23dbc28b80570766262c4c9897509b61b0a02bc09f09e6402402b8263155501be04f801b07c229dc16f82d500ea2abc14984f30ac23dbc10f806f14ad01d604f90090002006c1f08a770d761854011814b163213cc0e78ef11ede13e428b8a6700ea2c720a5c001004601ac04f900900360f840a5839f14ee1aec30984db1ada1b743728d0301a619dc39588c502aa1cc41c44155813e00040aa8a6b0a0201140df827d0bae3f2c0044155813e00047b784f5166217ec0048fef0635052e00d83e114ee1aec459409f800201ac00d83e114ee015c35d8a9f013e0e640a58acf037226041d988b28297015c54f809f00360f84000806b073229dc35d8143876222ca04fc00100ae2a7c011801b0d76027c56784df07620d2c37087350286079429e815515a5050e02b8a9f0036027c56783b10002008c35d84df06961b7406984ef0c2e18545ce84d30a1e144c1c08adb14b62b5c6cc826514fd000600d83e114ee015c16f82cd000240244a28b39013e08140aa8ad30286052a0aac58315bd027e02b90090b122b7a000c001013d052e1e889ae813f015c00d8a9f1596027c56783b107c229dc3d0409f80ae2a7c00d83e114ee1aec0dc81cf1302079401483b30e961b84681867d0e56027c4d7814b1cc628cc569414b9f4e067a000c01b0002052c0aa8955128206e41c4892509f6067a1c4c01b0c2e18540dc84f309a613e428b819f13250a4e30b8615155e2acc27982918a2e134a0aac15d0aca185c24182e108f211c45828b0d09e617ec7198b108297000400d83e114ee185c16f861505aa2c6455581b909e6262c7b784d30766299c28b8b1d043e01be10787c4800301bc7db800102ba2a9a000c2d505b600046808155054e052c0b082a282ab00047b784f5161a00047b784f508fe11c420d801b07620f8453b88bf081e053c4f1400180360ec429a83e114ee1aec30b86150b2a145c26984f50002298c539847108fe0e240ab89d10846243a000c5010a2e135c30b86130a461cac6818e4f00023eac6c1406f80de185c30a895112b2145c26984f512ba17ec4b08fe9129901be29a802b8ac2006c1f085948037015c0aa801b005601bc1488aca80df40244a283910b0a01bc569402b8036055402b802b05262b2a1c0c4f90a1a143c5698adb0a56167432a429380ae3f4a025ca7f05aa0b6c287851315b635bc52d402ba012006c0158aab0046055435d8d8d0a3e019c025836480eb083c39e404b87022c02015c01b20123fcc0aa401b82aa012c00d8ab30b0e2afa00dc04b02aa006c02b807500563fdc4ac401b8096055400d805700eb4004569401b8096055400d84d70d7601d47ef838f168218441498a6f0e361cac5848d03070212b47cd42939a020a4c2fd8b44871f185c30985170af6082c1c786bb1fd605fe0228d8280eb012c0aa817f070201d41c085210d760b5416d8a9307261abc7ab829f143e228c1438fcc8727146c7d7417f950e18042ed406f806a158435d82df05aa3bf44e58a5b135e089c10987c280970554025802b02aa012c27d801b09ae1aec0bf89410a461ca4069806f14ae147c033836507022a9a037c20f00dd0e3e23c847f0a3e34040338c0505260d941b48381089105fe35d8a330e521cdc0aa804b09f6006c16f82d502fe0e3c2b5822d070225321c7c20b041e2c9c49c417f8d7628cc39686c10e56340c0aa801b0c22184c011817f098508b62b085691bbe087c449417f8f521eac29d85690459012e00d856109ae015c35d8a9f19fa2604519872b0e521cbc6818dcf009625147cd840d0d763ffc505817f15ae1ad44ed404b80ae006c26b86bb00963e64563404b80aa0164025401b80ae006c567858d15bd0d266c38e3a80371aec30b86152012006c5558b19037213cc4c58f6f09a600a453384f90a2e2c74107873d052300ac4a8401b8c2e185400d851709a613cc2c38b3c80eb377c7eb402b870a3c2200dc29100561aec00d8b2d039e0fbc3cf401b8d7628cc395872f1a06373c00d80750362131c58283810d5e131418dcfff143501d635d803500ea255200dc6bb1df2073c00d867e8523015c55784f304c7400c7e7402b8d76185c24182e108f211c40158fad146613cc7b78e330ce22d147ef8e7a80571ca4069861709060b8423c847100562cb42798f6f1c6629bc5a28dd7143e3364584402b8e56340c26d86bb0c2e0b7c241861505c20b3423c84710c22098c28d8e331de213d40d38205166200ac4aa8e03160a10341c0829084c71ca4069826305be1854166847905aa11fc593851f1a02019c7b78ef10352377c1b48205037a0e04099844884c70b7c16682d5043e098c2c6820514d600ac107806f12a9098e35d8a79041e01bc449838512c9055602b8ac320122ba40aa805715864024574861709060b8423c847109ea38cc7ef8af90bfe2a0a0e7c6170c223d4a0aacaf5029b17ec57c8fe915c9050e02a80351b4606346ce405780ae29dc0a18aa3039e275c0a6897d079e37644d5414d812205540a181cf13ae00ec02b86bb029a07940f98ef9155d053616f82cd157e098c0a688850afe) (ReplayFast.packedGroup 6 0x140421e84f9076223940f88a4d1406289a27ccaf91406297a21ec3791f7a3f147f48af8883300fc094834780362c02133c26706f205867e2837d02c22522133c4df00020a7422683b1000218442918e890e5600b468189cd068e099c20685c8853b137c01781f11e910026000861115da290458c802f09ce0de414e80090eba1cac6818d3500ae068420682450b91002627e85010012280c535429d9632000430b861509ee2cc414e83d389f2134a14ec0011482139c017875d0e56340c69a80570b66068214acddf153d04ee0f98970825304a401f85830b1e377c00d8b0915ca0f345634129807e04a42c1858f0036162473482df05aa087c00082cd040204ec584829515ca0dec4a64295910a1b940f888f314d504ee0008a57155e25045168ab303e21af2094c03f003600fc094813b02af11fc23c844500020b7c16682d50b06162410f820114c6055c14a820f11260d4c44a4295800229140f88b2c82af22141a9888a8277000416f82cd05aa28c452d85830b12087c5698201159e083c0f8887c825311e423f8a6902520a5400d844682531854309850f0bdd017610f88f2807f2c540af803f153601745348b4f0bfa2d3435d8b1480bb2a6c0008615059a184430982db165218047df8b15169a17c456e84c7083100fe0ab8965007e2ca402e812915be3dbc0008a51153600843008b4d157e0df42788b3d0cbe04b45118043013d00fe02e812915be147c01f82d505b62c546a18367054504a602e815715360004528861705be185416682db02522ca428984d309da13ac7638b4d1f8e2cf4100824f03e2236a094c35100ba2a6c0008a5102ae2594010861508f20b5430982db08fe0ddc26e812914460a8c039866f1a6a1cfc3ad81a08253017414e8fbe80bb09f454d800114a2055c4b2802105aa184c16d8a7905420a7c6078adf0e761acc69a84e5169a2c543ad843d034237f426e8b28807f2a6c0008a5102ae259401082d50c260b6c01f827d00ba04a453c829f0276019456f873b0d6634d42728b4d162a37f43ad8c0d165104a601f815712ca185c30a847905aa184c02f806700c607240e1818b15be134c0948b2906ee0a9e45e88930d462122094ca9b000229440ab82cd05b613b47638b4d1f8e093c44c405d85aa0b6c094403f953611e423f803f00ce018c56f8a2300ba2d3c22788a880bb18543098ab8807f00fc5a7805d157a2b7a02ec03f169e29e454d86170c26142c15386b907a6388c1058a2300ba27241098fb1168d0a9e53c850b007e2d3c54d800114a2055c4b280210c2a184c3718b15054e2d3427286a701a60f4c7118a2300ba10f44e485f9042614545a342a78c22184c56e8a69081a2afc7f18b28807f2a6c0008a5102ae25940108a79007e23fc03b415795362c54153880b00020b34238861105b611fc35d8b4d04e6055c44f84230ea51aee0008615059a184416d86ba9017000452886150c2209141278cf716991aee27686bb19ed0a9e54d8b150eb60a9a20ccdb7083209c23adc00114a21844122824f049a2d3460089fa854f2ca458a875b054e2b7c27f800114a2137455f802f06de39c40d0475b9f7e2ca23acc4c70bdd1d2e16a82db0ba235ba39ec40108a2106a39cc32903ae08e45ff89c102e20b7462780191d92353a39bc32716250ed616b82c904e100ce6b5803287670ecc1da8b8d07622e221dac3b5076e31321d9cc7f17260ecc62b46a399d61a8c6b14735856e3a02398c2eb1f391cb61958125056e3a7a394c4af1ab61c7a256ccbb197232bc2568eec8e4f127c31c471f85d6067a38dc32d0c7d0ad619182b48cdb0c9c3364719864a33a2380c6471a1d0ad615a8e9e8dcb000451c46c980023d32345c2df0d151b0e1b9837f16a51b0600081fe8d773f0413844d785f6135a35ac4a907e91a6e5ae869b16c91ac626d802f1d111abe699863c8d370dbc5bb468b80020802342cf171e2919fe4d38fa48cfb3c8436c467785ea07cc0bb467180020b7c16682008cdb0bfc54846579aca111232ac37716a9141e19885068c8b0414211461f8dee1b62303c3e5096117ce2d882f31a26335a2efc149016d17760008e6c8bb70c242a986248b5b0c24749459d9a361c04209456b856616c4176861b0d921d6416089268acb03e44c1453d892214ae32785531e05141e2ba822289c7193c36d44e18e3e3d3a262c31709891366185817a89af0ad472e44c585ce371c6e5428b846a0abc2ec828a8987333c0ba44b9862e08c2256c10b0ba2112a22fc48d093e1914260440f99c206ba1c9c49d088d0e3e1928d7c8713123424e84c0870307bc5c943498942121a18dc2fb14750a4e18c869a851f0df453d42639f3e1b5a0e7cce50db106fe15b8f4a837316bc7c3419f862e0ce20bfc4a31d9505662d480e11379055604889dc829711f44d4409f89c2202a039c043004201ca03ac40115623b5a037c5c11d4501ae278861f1b6d015e017834c80570be46688eb4803712f47ee4001813e00ac033851f20120004035801b07c2377c1478368805700ac04f90090002006c35d805709ae01bc52b804502fe1c9c1058fb5156501be00d802b0d76000404f900900ae3fec681872b0e363fac33840579556299c01184df07620d241a5402b813e402400086bb00ae2abc58c802309b600ac53580418a021ac2015c0570c2a)) (q (ReplayFast.packedGroup 6 0x3a320bcc071064a0bec0eb81ff034a27045ff80f315ce266c73b84f312ae00dc19e8179069e258c680851d053a16341ce825a853b1cdc502425b8b1a02ec79d88bd114629b44244179864a0bec73b833d0afe1c62079c2fb064a39dc19e857f013b345402f8718806f075c03882fb064a00dc4d082dd05c500de19281d705f601c401b89c1037a0cf42c3809c80cf0184033821c813b075c04e8cb505f60c94038825b05c611cc0798485078103ce19281d7013a32d417d807104b60b8c0b8817919350276192807103ae0bec01b89c1037a15fc19e407185f60b6c3088615000209cc038868b09e2171417d82db000209c419282df00e207fc627833d01e60a62038c2fb05b60004138827305be120c30a8471064a0cf414e817900e202d4111821d013a161c1e042a19336088a14ec2fb05b6000413880e104e61854308819301fe1714278801b111a222434c88188533000416f868b03fe15fc0de40b1802600340584181997a060214ac2391de50a4611c82b704e9055e0ab868e84ff077c2a240ed893203b40bd426789da3422129c0cb0c7909462f385e109a508b63308ee883df1bf420941cb85d6130c38f41b7894218e20d0c69119822a346658cd682c30c1431341579976358a0a6c3df1ac5050e2d882b30e8504ee073859c825301ec03c801881971454682852d1aad03160308362813f14b4148408181b209fc11b8689023101de54680810d7d011e61f8ca3050a309a01fc2db0c220b3400082710b9900be2fa8e4d0bdd007600e8bb9079e31ca00ec3cd07a22eb2004c2db0c260b540048047007e01dc00e879f005e05744d3401d981e0a7c00e4077808e0024017879f013e17fc03b409f805e011c0ae879f12c20df455d407794fa0df40ae893c80e300dc75b403f805e0004038803f013e26c428c80770c2622f44498ddf0ad22b4c5228def12b1027e0048077007e11e416a861305b6017402f818b054d01de038802f1bbe269a01fc02f1bbe1484038867f007e011c16f82d50c2622f425e8daf117212bc389811b031e2122038c15d008d017672b82a30395015e65c8cea808f011c017800900ae185423c861308fe1cfc4df40579bbe011e017804700ae25341be8aa680af00bc0238001129a28e453184dd0299012e1568d10808f0024017814505aa0b6c14f89bf008b11e4309847f157a3f0a020c41d0b9100be0228009007e000416f84830c2a0b342388611008e012c67b858f0b120804020802f0782015c2268a83049e2bd202bc05700ba0dec53e824f156d017630888bb110a16c40f88b3080af00045168a4106f6050a017c00105be0b34100889910fe00bc1bd8aaf03e228b2020c001127a24d402080cb12b9012e00086170c2a0b3416d82731d8e1aec6c884d30a26143c2c78a0702ae012a023c045001211e416a82db08fe05140ae814f008e00c4702829f14d211243a089e3158e284c53187231621011e00082db00120b34138803f05be11c423f81ff0b12006c023841d00ba13b402b88db11be0cfc55340578002015a02ec47f08e21074308800105b60b3413886150b9a163c02e805780ae28a452482511399017646d8d911fc9015e6bd824f04a6274a023c47108fe11e42418d2905be0b3400081ff05b60024138803f0c22006c02388eb11ba209c20e8ded11cd011e2c783c6808b002401f8fb7000228f454582cd05b62544010804704e62c8412784e511321a9c06980451bbe19fa022c9511516299c02280771bc22c9458e80710b0e015a023c9511516011c0948ae9018a377c53380710e962c92023c001147a25445458acb0cfe011c02e8aab0532279c04f8b25027e246a04fc001147a008430b86150a3a134c278809f1631017654582df05aa299c3a58b250e9e145402e8b1c82530b5416d81291bbe01c41504129951634040388a67164a0a1416f82d5036e161c80340c586f62aaa038c61505aa184c16d8c0f0a360a7c2f84009801200fc19d84bf1b5d015e4d28ae912a20dd45654041800224d40f88954805f1b24576401b8002006c09d8a40803707c40f7898e801304a40048347007d0026004803f0002185c308801b089a2a8c01784e70afe2bc427d804100e228cc358872b075e340c69a855f00ae0684278840d12222bd2038c16115450106000844d154600bc0f28d471a6a1cac0b08a328037056c01f800900360de402080710afe2562038c001126a00bc26d86170c2213ec51986b10e560ebc6818d3500ae03140d081e50abe13c42d9895c808300fc004801b00820de4000848308f211c423f8023045a15fc5228a33079a1cbc6c08dcf0a3e01c4372804306ce27fa116c03f008237bc1bc857f0e22377c569404186f2000416f82d50c2601045138939117a37bc2bf8a5b045a29ba020c37909b6000416f82d50afe087c449820f148a25640178040829b0084020401b800228b426e815b12820dfc01080411bde0a5452b4009825200fc00082df059a08040048a2d155e07c44428aab00363f12004c47109060f0409480010012099c27b83d3083210f42268af5053a05347de443d8832000430b861506f20a742ca8a4909a614542fd8a4c8833000416f82cd0402185c30a8a3d15d207c41d888e506da16547ec84d287a7185c30a83d284cf04a4004847109060f0400082df059a080420c826709fa) (ReplayFast.packedGroup 6 0x640b5861117fe246c65c8efb0ac232ec2548553057e071c68084ad11cf116c6e688e6924f04b439a404b85ce012a492c71d0cd23722090c12b024123fe0bd80a111fd172e183816b03ae0ca4465855309061aec27a85ca9247154c66e492185ce1a2a48ec23f09b9246e2a986ba90eb075c0ff45b58b6a21d246dc1d709420cc42ba80670bc2179c46d41218242006248ac3e50ec233aa191c3231cc124463a281c504411cfe49981108e03070c66f46578cae0882115cd1f04561c047b8873e921f301c24183090aa2337401c82a11d0923fe053801891e7035c475c119001736f400548e787ea1652472ce110b4a2c5a46fc2f102ed23760588d9c91b73bc469b47078c963c3232ec65d0e0d23462ba833103ae0f5473b48cf99f61c22466c691196d232e30a8d3c918b069c26942a1865e05b42aa830103ae207c73b89570ce202ac3a289c10541078e1ca851b03c5230e25d8b72918312fc25d8c5e917f075c197816d0c26129403385750e0a0b8c67485a51c2217d2056c0ad141100be4ab802e917333fc38a48b79ca20b8a45accb914291c9677887249167126429548ab8022102a3b1c5690ec519863308c7a91530f942b48732914b31ac6b1489d85620a9a44cc5a91c89224e1768c290d2e3e723a6c68f0e9a19dc75a488b8c9e0aec6784037857600da1dfc32115520efc7ad44d78c9e135a442c6430b591a9e28d88848ce7356c7ce45bd8942100424886110c4634142de82c505961434799863e809b1a9c339804c911312446b08622910b0da46a68061016d21f617f86470c4d0abe2038998846b14bc682418b846a0abc676409f8ada027a07ac4a30262062a076c30b053a03b407a8018909713c42e540cb8c6a032a322c0b70e7a0184045899b019d028e1f780a28b83100424985c10c89209e2b880709017190c60548078bd6019a3f2c0c31d511e3e1998d188ebb198430d475b9a420f6a3a9c64d0db51d467b8836288a31274228474f81fa1072393c64906c23a0c393474b8a3609ea393c5710e4d1c8e26483ac8b6704e42f58e38827716cc09d470b84720adc38541558e4616a44c38f8b0a6a05546b3474785623aea3a1c65b0ebe3b7a3a0c2ed1e9d1cfe1d480fc8dff16bc37f81ae8e7b128c76b473b9582369239cc5bb09a51cde2d48f7883ef266c0c54105927604141818b0f03ee09c2397c3e50ffd1cae5af85c112f51c960eb82c7047e08044258cdc8987130c631837118f1130e1be83771895101665d8cb90985028e230848f01f2248c3808de9080a100c79c80a3025214941cf4723891e26f466380e10eae29646f4471f8aaa33ca01dc03b0d551c661988ce88e23013c6fc4701845611f437946fd87ce17ca372c3050b9511ee169847b0c7d1a1678a868519160df45b6445d89120fcc22e84c08dc7362c51044518802114422446c980761082296c5990a5a166a35ec1a51321177602c803509ea1772329c0d70092194a354c23f1e0901ce35480728d770c2c7b246b189da13ac31146a781ae0a1c08c468b85660a9a337c4a10cdd08ae247822a807f185401f433786320cda33fc16d145d0a3e1bc828e8cdf04b46fb4657800239ba151c4890545027e321809e8c030bf467840678662019a2fcc4890e7901be182806e8b9b13b46db459d800239ca2aec549125d151e1818bde83cf184c0f342d985b229922a2c2cf1ea106d627581b48a7f13ac52545238612151a28fc4a11a9609fc128450d8942094431e425389420bfc193825289ff09042d342538c8e094c38044f986161396321862889c3075c48e420f841e2efc1068c2a89bb184470f44d986620b8a261c55d1695120e184875088f3190c2a98ef488e3054476241cb81ce0acc0e5443d86562b3220ccf0109810f7e0708cf8869f127c1a743d3893e3c3a156c2ad079b0bb44958cd6877b16bc3a1436785da0acc270861a869f19241e543478cc2288219dcac506710cde0898336857f2d2c5958efa854f098c19c42a3893a1144260429d8932136212dc3390e8e1812108cad10e3d083e108820f174d08ae1f783c083e307cc0f88b8483fb0de47444179877a121a079c2c5053d027e29f809f0c7e11ac23b8d05059214ca04fc2c505a234142378532813b24cc6a240718bce06da033c5750c8100de105833503ca027416e8071064a27040eb82fb05b2313c0de833d006e09d413885831ad62a8403387391b6203cc0bc8a3b013e22ac2ec88cc82f311ec2408656813f36c40b6809f0bae2112079c00512be2c8c56c837709fe1c946c2822a813f158423d848113f2042c22787a51d221e6a04ec071064a27040eb82fb12ae027c04e8cb5034e00e43a281bc813b0c9417d833d006e027c0fe827703ae255c27880f30afe02740c78d9c81e7088c1a7821c813f01c45ff832503ae0bec4ab89c1067a39dc0ff853509e606940798ae70176266c04f825b02f212f451d864f053a1e3c4038a6d0fc90a7614e8f19095e0afc19083190e2a270c485429d8f260976793878484b7069427983251cde1c64296850d1311027e04f8d010e3105e619282fb03ae07fc0d28071198a03cc5ff8ae702f2065c0a2807d1382266c05d825d1cee13cc4ab833d14761d144da858d1de21c6428e844b1b66096c14e82a307ca1e2a151c3191e310a761f287e084b71e3c40387e5122a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c6cf84208c7b11542008dbb024e1cf428d8d3106021e3c08185e11b1201846d58d9b0c8a069c05084d28b67100407f84550de5169e18b831110d915ae35e81fe8a47024425983e10789114e25183330c8618f405c85590ada09421a8c4951e8505662ae8250809b007c3e1804d0fa21dc40bf87ef02b21c543488cc11dca038466987f1055b124479741598c0e1fb40ac8f310fe105fe37b8d1a809b007c25481990f860134229801f02fe148c248830902da169a0bfc56b0ec6013420087c30b661c4c38a871d1a161a443348cb10096251407080bb163e05fc1a8880b055a1ffa405c3a307ca0f722d9c4530802181c15687ff0aaa123c68f80a502fe0d743a742ad85ce114c0ac82b30b620ab419d87e1062e16cc400456b8ec61f0c0268453003e15ac3bc880b0e3a19a402581170ede16cc3bd480b8c0e3cc43ba456b8c3615ac3ab80e10da22c7c30387748ec7007c2548199003e1db402687c30ec61f6429187db1e621f54454883f0f79148e291804c8ec7114c0ac87d50c0e1c7433487311f0a1f3c2d987da809b007c4058767009a12bc38a871d0d2219a468d88e6809b007c4058767009a12bc38a871d0d2219a468d895f022e201460582e7056620fc32187c70ec62012026c04d1ae923fe3b588a90ee9202e00f876d05d61f5c33084af0fb21c4c38a871d061232e434886691eb61cc4048896b0f9d147e49b851e900f0ac455445a7824e154c41f85a70c5508d611a8d568a471244321852282b32bec0ac8b1e8f87007c25487c30fd61f443b883e709621c543488cc11a361fbc30d87f1120e06623e1c8070fa61f0c405831512411f0e40387d30946098c02583e7125a1f7c50e8dc90aea0c4c3e1480b87ce1e223b9c3e70ee51f4e1f387d2900f007c2548b95003e201c1758913101612c41598ea10e2a1c7415387930d2219a41888d1b11fe19bc3c6480b9226007c4038971120e007c25987150e3a1a443348d1b12be202c08b880492e312c438a871d009a19a4200804b128a115421c49458f1e2b044a287e89227007c40384b30e261c5438e8cb90d2219a47ad873101221f3c489830912d7202c3ed8ceb12461ef2489c7d9009a3e1433787da900f1db43b282e70566128c1538ea106220c4c3bd876f100e1daa487c4a1100d241e0b6855309220c242d6862b0c86115409385a7107f0c24197890f0906248c4b28d188e97241c4898d1b107d10e609384a31b761d2c22341898872062248dcbeb084e3214225891b1bbe001c60f87118d1a1ae438849658072368a4b1c7d10fde1dc46f687f092b3256440246e386263722026c6911982013437187791006346c3ec48e78fde1f5c473878c92c31dc468d87d092bf1fbc3bb87310fc52576254801f033125663bd87db1bda202248ac7730fee1f4c6f687f88fcb0b1473545cb9c26058a284c7650f061e346f68790811f023c0528018803f142400f818d0b961c2c23c84af0e2a1f9466089148b97007c0c6830708f2236c2e584af0e261c5438e8cbb198219a448a895505621d046b187ca92ab358c3e048879de2134c0d3888692a3307c1418c30927b1f7c19f87e089b3184c0eb84d89273054c14e491b97d6112c64282891bbe307a47fc7dd0f9e1e14473c3151b911f9638a871d198219a402683150dc637243ec45d79d761e422e5c7dd0f7e1f943c245c18896062649f8189016d0aa62988e1c84df310c0af8ca08263398c15440f5840a080c0ec81a7034a134c0988d9b01ea101c78841038666150c2a782510a1a15fc49f40a18ada14ca00fc7ab003e02842e081031272246c18b84af08761c743348569127a3a1424140ad8d461f1a050c939003e12bc38e8669014202b44a285cb127a0726257805780ae1c4a056c5d7097102860c68939062e10ec25c84af0e26007c24c88ff025612a407b85610ba2246c05683070bae028411c82b704e20a9413780590392239c0b140a19272007c056878501421a8c3df4945822e1f3a49cc509127202b400f8f270fba172c4204939815a007c308816b1e4e1f745ff8840926b200c3ff87f907d30cfc1f48c4c8cf31e3477487828bbb0f943fe404d8fde1fc477487d0803f142449a84a90ca2109c0c68939095e1c4c38a8cbb1972330448a894908d22f0c2e8810b009225142ee8d8b0b9232840a9815d02be2f845be8c43003e01322eec0f7031a0c1c0b582b705221cd411c82a504e23b042ee8b271b9a130c33c49358a12063422d84a90ca212bc3898715197632e46608915129211a45e185d1021627f44a6893511ff0c1c07b8d3111fd25362368e7c92931fcc40481af1009251679387dd1f0a1f9a4a0c53309a524e625787130e2a32ec66089151d522d2c3f949158f1a1e1c0d7879090831fb448a87c08acb0c8425c87868ab70b5c42042a984720aa2056c565180e260c65580ac8a93156c2a484d28acb260c25481530aca275449c408f811e006249ec1170f7924e632889358b9224c66c58ca0925f15ec2c9492d8fd61f4c08b87fa8e671eac3cb879d0f3e15a41f38732925726b47538407089d24a611c85ed129d1a6e0008a5c8cab2da41478655188907de19781f68b4f184425184011c721cf42db84870a3617c46b08ac107563f82261c4c30d35023e6cd808e838f377c0c48ce8814f101c2d340a181ee0a740508d31014e) (ReplayFast.packedGroup 6 0x17b4152432b880e17c2179c51b1b3d096e203825a80d30d74034428984ce112a143cddf182e0a92140c46d08d6253460b8446826704cc354425b8bca13fa12cc4a11a3a302474b420799e6259410041ff8c2a152433841b79d5611120acc1d705fa3b746794103840a13cc0ff404d8fb21f2c40187910ef2055c68d4043813e09442698571036d007e17982f11071001e02681590b66257400387ed020601340ac86db0fe2007c3b882f90602010c30387f30e261c5465c8691198233ac35f861d19c61f02021c4a302b2040c786804282b3040c003801f0ee21fbc0ac81650aaa1fc463387570cce1b4429186be82b3007c2548199000e1fb43f7801f0ee2040c026816d07ca06e43f885530ab2176c22985b90fe621043a2815883ab030c759410383aa001c02683010952040c150878711b61fcc32884af1e4e125438987dd143227d2081c007095236bc0ea801f009a0c0408187f30ca23c9c49185530fba3cfc5ff410383ae0c0446d81030a0d07de2c68f1f1de1076e251812703ed040e08189b283ab01340ea8f5d0952194402681d5003e12a431e819883ab001c0ea87c103921fca0eac007003e190c3b887ef0fe2067617c8660830f1284786415983ae0c0473b82011366164c05881a50cad03d61f287f4808f1dac6b1876480470c4418987be800f007c2548199000e01340eb8301024e34c425181f7034a37cc0114007800e116c07a8732800f008c2aa80f50952007c02685b30332049c2518969000e011c0b2815907de061c223818988da23a20c3cd310602146c593835d033a061c6c481bf1b363d7a0acc5d10602002425c81590ef620144048d0915ba1a640d382b7122e03841da4047800e174407a84a9003e01340118969033236bc3288c070b7216fc0238f5509721dec3f482eb1139011e1958928800f008c07a84a9003e01340cc812702fa109c6dd894d1e36112c20380471bbe06246138ca317ee0a243888006831306243284047824e253478d855507de27f41e380470339062660385bf0aaa06241af819d019e029467a419d9a620c0468c808f05a233320c4c55509a615742c38cac82b312e465088050b5e202207ac4a9003e013401185b30332049c25183010f1e1c2c0e9810308a6075407a845b02be054c0c4892b05ae08f40ac85d104a2069c13b85a90ece1ea43cd82b11ded0566180893f0ae2231410040f583aa040c07a8159033a09420eac1db141906761f78301034e149c6d58947073d056607a8103024e0c0412281e502b202e46138bf70ada013c12884d5034e36ac609894716e606740108e0882b310e423e846d01ea114c0818159034e0f04080c3e109661c543b38dff0f5103d608181270b82253478d89fd07de0f1c023c0a5019d008e254801f0332049c0268d310946008c20080ff08aa3774223851b008e0cbc0fb8d19001e09ec094816308422ab412c867e808f12a400f8199024e128c01184550802111c6ee804d01fe010c5938645056e10f2021c01f0952066431e804c804712a400f8199024e013469884a312d20c0401181d7103e0cbc0fb883f1a32255c07d89b30e8a17140818ce902020a446808ab902be112a011c4a90046116c1fa80470ba212e43d58023008e007c254845b009a00240218198808f007c254802308b601340af8199024e011c41e8f551e8e12cc38e866912be081c11880f517da30d46298287127903d618084a90ca2154c7aa84b30e261c5438e86910cd2081c305823111fe059c17587291eb6024410281d50d960a043cd4047809a007c2548d3103321e3c49f8d891b4615c407a4023803e12a40cc804d008e0f8412d83e9004617447c687ab0332184c021c1030935008e1b581271b76112c203838507060d6c7788ca316e62fdc62f8c97193a010c26f802309fa37421f4c01f0952013412d804707c206640938daf0b1a161c1f485d109363e343d5449b92d20664180878f066617842f38d891366369c16b81a7129d0fa649f894d1e36112c3288e8f06b62404794425b8d6a011a103c77b0e621fa2023c4a9003e0664093804d040e0fa412d80470ba212e43d54047929a112c2d68b2709360a94643872f008e3e143f4449b85560adc7aa8c870e5e097e17682a684b712a44b4801f03320134309878f08a602e40fd849b0ada0aa412884410a4e0e52103c4a9003e06640938969009a36bc1f482070ca2154c2ad85d104b6097c26884b90ec70f94400425f824e16e412f80791cae3c7c21e85f084bf16e418081630d7a097c2f88f290656273a268c12709460c04747846d088e2c9c1ad843d0be2134411e857b04ea053c3b1425b8ba20aac0ad82b71eaa12e41cf877b0a420bac12d46bd8a36143c1ce455b8aa60c044a68f1b08963a3c1ad8f2903b6245c2998f550ac20814048843b0ef6201c3f44207833234c44b4878f0666040c6c48da31e3e03d42f082070ab613242938d3b110d156e2f08635060209444a781db0ab607fc2998ebf01161af2103c15b040e0e7c0da894e81eb040c19984a3060224fc2b680f487d312a400f81990f8621b42e884b90ff620141f4880090db12a400f8199024e05f476a891a8f87013400f878f0206114c6c48da3076624d43fa87750ffa0f9c0dc476396ce32046268d25183d1cf612881b682b318d40ac4065880211140328dda8c8b)) (q (ReplayFast.packedGroup 6 0x147a065c30b093217842f380cb0a3e09fc2ab8350887b19ec7928417813e0444786846b1aad0206305816919721b2c23485d30101010e04f8643087a010c28682510b6e105a0acc09f0c8622246b0854b0c6e3caa056c643104e056204cc09f0c8602642e785e901590e3e45a838e84ab0bc412a40ef81de03ec00c443d88aa100421e460f8562183a31bc9331ca904ee1fc813a881f0c5c2078ede83430be40d04601926610aa062c0c506c115767958d048677182c1fc8742834f0cec0d3447383ae0c9417e864f0a56154c2ed84730aba329a0abc1570db1031606286008c57075c194891c8c03145c2e0cddf044101de06b80768b670c4409a40998c86027c04c809d898e02720d2c5b310cd02b62f189331e5602b204ec571013904be11c812f060206922deccc10e6d16ce3ae887689b3077400c447b85fa28ea1abc09f0c861cfc2a58d0486ab11ac033409586ae0d5404a432d8eee1b643db41d98c86176c04f81fb01721454794412187ca04820d3c1d705fa0c9c30985750c961c6423d863b11ca13620d2ccc10d222892097c6130602245c0ec832d047205b44e781a7034a24cc097893f026202da2d3c1dd070d15a618081d70d8219fa2adc5a9144114e616b82c904e914de66082ed0c3a0a9c29a82ab1eea2072291c7b30db21dc2284c8e5043d13fe384877889fb235c36c883089c31b34530885e89a3175418f443d89223cdc2de443b85d20b9c3d743ab8afe3d0a13ccf2904f10e3e65c8cbb17860afc0858a00870f0ca46ca435f8eca026c3bf41878c86061a19dc4a10e0d0cae3b0862e85bb0bdc330429990fe1c2444f42698b86041c58d425995e61daa121c77b01361eea106c3050e55075623e81d48087190c021410584d21a6a039c2d7020900860108072840f0c542d342018612248a0ffc0070f4907f626d81fc83c30bac19d4181862a06020eac46f0839071e18485530c5506ce1898317062a21920c5c313062e1f320acc643013e0c1404c8f2908da18942a58f2b04a2266209ac2eb054d02661828f290c4d025635f8eb50132025429b85390cb9048618e81d481ab2ecc1068c20815b0c142df8624815733ec30340a587ca1fb2023c3ab03c1007e414801f11c100564718176800f001c17e8047014a063c01b8193064602ac0ff801481570c940eb85b315ce00340588158814b001c023832503ae0bf4325818f015a1c7c2aa80a50ce2080405580d50f5628dc3be40d583ae1342055c18f0e3e075c19283d50b0e02ac052812105fa15541008671006e035469f81b3099610f40e340d58b06161c2b9871f0156029409082fd03ae1554100867109c200dc3278325071e28fc0d981351a02132c21e82e3073236a46ee80d5122902b60038047006e063c327864b064a075c17e810103160ae4096819311960d7c7788671040e0804171838f0dbe0a5c056840108aa39fa056c0ad12b1062e00380470202063c01b832503ae0bf40c58d3f1d160a6417182430996133c0eb852312e5062e0038047020200dc19281d705fa34542bf84ff19e6080401c8134815b02b425741359d0e2b9a081c5c10f19040600284fd05b902b638987150236330433c4069867a1daa026c6a30ed5011e003818f05fa011c15d8a3b0ab1011e003843b031e01342ac800705fa0c8c0c780d1008e064c22a853d08021284193838714760cac12c855b02a2051c034854f0a4e040c2cd8421193e0402026c43b000e011c0c98455031e14f420082fd031612841c38a3b0ae2156c0a3854f1dae0d9402683e10b36114c27681350161013625887130e2a32ec660804d1ac602b221dc007008e14f40c7864b0317062c3e687931d5e1f340618792867b3304300418b895e1c54660804d0d4602b63e5861b0f7901363c1861b0f21011e023804d0a12001c17e832305760cf42a981650a5611ac236830f0316063c25484af0e2632ec056825d087618dc2b0845b138d011e00382fd0a12013415d833d059e064c0c5818f064615a425787130e2a32ec0238f2708861f9a026c18b000e0bf42848323009a14ac2ed8d690c7a0b446f8463d867a057c0a3894c809b062c003818f032601322b4c77b101206744024509800e064c3278644815b18f43e6404d92b21424190804d015a08b421d85690f7919e633c87908caf1a0c649418b800e128432583871816156c0c9818a8ab31e5c3d586a30ef9062e3d187670c8a1e6c0c585590f3119163d487a3033a1d9a31ecd630f25180676d88cc8b831e0c68d876483ff07fc0308e8b1b3a05620ffc601028e057c17e8323006e0c940eb844b008a34fc2e040158c020c940eb82fd1a2a0e3c28c8cc903fe00dc191815f15ce340422580150b83392c54082e28b673a2c46e803702b1156e2b6855a8b5b15b4269432b85fa056c51d408f828a053c782808e83530cac22541038206080c0d483e88abb19c417e89430679156e193850c8903341431284911e49113e1278bc8838f075c6d48243038e120417141c7889e112422d81c689a3070c268803305c5148e0d9857f04010d7e0e2835e840f075c17e820689ff0c940eb82fd05c615fc33844fd8a6a3cfa268c241038a1c9224dcea705690d263098348892b232479388a688a713ac691435b86b6143c225443d88d6378a1f4c2d701be366a1e3c4a114390e0e2658ce686bf) (ReplayFast.packedGroup 6 0x4946da81c50e5a09d40c784a90ca20cac05681630dce17bc37780fb099606c461f8b7317ee32846098f8f00410cae13a818f095219447a08239056e04946da81c50e5a17440a9864105220b942a085ef09960cac7038461071a12bc38987151972330432284a90ca2165c2b0862f1291191629a861d10123bb43f8432b9e820adc13a818f09521944320823902a609dc0928db5038a1cb42a085ef099606c4195810708c20fd457b859a86571b9c25485ef0ba2119425783990e2a0f841f78cc115ee12a432885930ac20cac4a44541856e09dc11c81251b6a0714396832f0952346422d81db0bca086c0d585290a82134a320c239056e04946da81c50e5a1684377873b08b6115410d8dcd058e3422056c127015a076a31ec0b50079076e69881da8ba7174c257456393da11542b181da8c6f116c03d816284eb18441828f410472049415b8a9d122e36d40ee81c501de09d2196c32d0ff9174e3898cb90ba5104625783f90821148e29187ec85b30c1430882d9090e22ac585460f9a0228fc2abc51d0895108e2ab879084e708e41c3800104e5041e24781070c1e108c2018f388c4b33e438a40f581ea266a307c10715d62cfa2fbcec71329136626c8ae6885b2fac2168c6886a315d42b9857f06a219422eccc0304d21ce22e9c79b0d9a1eaa13ac32f02da2c0c79482748acf12a42b345ab99823dec7bc88251e4e20aa2c0c6bf1eee1ee22b3cdad0f3d06a60d484468ac710045a142f78c8e1b6a11bc7a5046e0bdc01181e90242158a27fc6d909fd0c7e30f8536856b0c742b385810c3e3bac18f8f270216174415a87b08b030c74775831f1e4e042c2e882b50edd159e3dd861f0ef5158e1d78193000e12bc38a86911e790bde0f488a505ed14de3bc877705ba1da217bc23700461e2c29b80070efe12bc17b87150cc233043c68f790802115407f88988aaf1dfc16e878c8a6f3e0c3c844fd895e1c4c2028f4489731ffc33087fc8943001c3b887f1039e1eca072c2f91e320394775441d8f660b743f743ff8dae1b4430342c3895e1c4c65c8ceb10a108de11b88a503d108de011884d0f0e001c75c41e980d21ef2056c0fb02c501a605681e9046e064c257871505760bec0344237804602b40f487ad0f020aec17d823705ee05a430484af0e2a1a44660844302ee1874119823903da1efc18c82c2846f064c3b541e9804602b40f482370f810f1e6678f9c846f02b417683151cbe32ec65781830cc212bc12f871505560ac43488cc100ee28842d4881b060603dc654889083d321840f484af078e203c1768715046e1a44660830102ee38d40f98852878f0c0c11b84ae867b100420e423785da1c5438e8cc10cd228847ce85a91d46217a0f4c2ed0cc2218a072c6f700ef012403b8174815b008c0f487810f96064c271864f1f0602b425787150d221c4c65c8cbb05f6039411b832303fe23b47be88f4846f1f347be833c815b12bc3898cbb013202b43e440e5895e1c5434887131976109c00387cd06423c9c1188b4b17861744024810b056a20b447880e511a507a601181e90f021f2c11b8315078e225427a8896878f08dc18a8eeb013222540898890867b13f447d423791ee397c65d8cb911da3df4477809911f107a601188430f9602b43e0833d000e1f34793860b062a05a42578ea91dd61c4c38a871d009232e434882370ed60bac7ad87ad03d21b3a19ec0ad060a03dc14e80070f9a3c9c3df8239056e0732072c2f51eee024c0ba802501c90816182862883b3133c68641d3831e1f420c5c6a71c8e24fa011c18f00461e7209cc6430db504c62ec87e8825f25445f540f5830a388206accc10d220be435f8a8d0c3a024407080958a6a2cfa017c33315820f1c2f581390261008e01787bd005e025406a81d9031a1dac06a87ad060a139404c87c50046183c3df40d58f9a035404487a481ab06343b587cd0316049c25c81351e4e1744155883d0f7d025601787cb1f0a1f3404a818d0ed612bc38a871d025e19a439887be812b00bc3e587ad031a1dac25787150d22330433b8e3480af17547c6402f80ae00bc18981c90fb612940c6876d04521ebc18484af026a1c5415886910f9e3d6c04e86430aa6024410286248113175425c4057805e1f6425082ed0cc21f5c1898e5f1a163e143ed860902ce08a43d781ff095e1c54153869119820ac46588f5b1c6a28843e780e1012214d42d485ab024a02dc05d8b3f0faa0e8c4058e5b07fe0252017c33d005e001c3d281d9095e1c4c65c8eef0f5500be19a8057031a0c140b684a90666139404c809f015a190c0e980b903f615c43538f29005e1894044857d0b02177c4f480d51f260e7407a4057866a12bc02b8f448a3f0ac43cd44f58baa08c219ec18d0f520bb41898e9d06021984257871504be330415582b114420cf429b85a91d461dda250c18d0ed911a62f485e31e720f12015c6090e9a00ac6e28aa8887b123c3a744178ac6159c39042c789e2164a008c2c71c150036008800d02790a7e5b78b6680bb017414f42058406081427a82d10bed0abe20b851d044108de06c83211efa18c408c85d3046e1a2211fc75f1ef903ce16380f281e308fc0788ee284ff190c04f81fb0172145444441598c8610f204ec643013e02740ac40e581ca23aa065c3310942032c32085790aee0d447948557055e))) (q (q (ReplayFast.packedGroup 6 0xa7415b82ab0f4a02a400d877c81531b6c10682cf05ae0442031c31902263baa00dc01b11420cdc457401b862a3bac1538113003500d6010877c8067003415d82b70066008415d84a9033225a40a8815f056e0aac01a8063092610040ea834880c71df425787150e3a330433488831e9e1d04174888c806b1e9425787130e3a32ec3348035007f22844768846806b1df47a788ed00370ba4440400d803612a401080df001a03dc54a8198801b006c254802101be00d40b1810b007e0034095806319e208140cc829d0cf63bd42a385bf0b723cac16782d70e8a02a46ce8226815334042898f8f0736228c4248ed50525018e2548163007e193c0cc829d0a8e3a5416782d715dd0036006803f8c22037c11c8a9d018a135c0e680ed033100be680855703a1006e00d802f1e8100ce3cd879d0f56224c3d4400d81be003458582cf0476018a00dc03f032608e4254802101be00d4678803301c203fc09f80fb0e6a36d4170861505be185c00481c504e6134c2d484f104ce0e7c1f787a9016a26f400d8818806708e454e8329006a00841488e5902c62b545858033025a3a2c58180a90b7624442ec40a99d820da40d8858f072e14a201fc239065212a401080df005e25a40cc80f70c1a2c3c56a8b0b007e171475380a9070e278457b8217095219442cb83e109661c4c38a8423198227d44a440fb84722a7406280ee805f0084254802f0cda0cc40cc80f7053a12642a382d7047a03ea031c00d027a2c2c75f80631c5500be254802101be29542548021033203dc01740fb87aa15e42bb89371e523b347a140f583721f8a062c1710b4d00d601a8021095205240a980df01ea031467881930c9e03ec22a84610f4a04dc29c85a90f52159c2578f870b561c5209bc021064a12bc3898cb90f561b3408d884481f70314254802101be33c432781930292054c07a8035095e1c5466087a9092a16bc63385aa818b12a40108199018a24e42a3823b047a0b5c1678bfb093225a40a4815301be03d401a80fb08b6044477a854b1e561d14693821f0a26130c7b1411187aa15cc2b783aa81f7126420580fb040a02cc5bd40fb8952129c1ea82d91e6a0d440fc40c5895200840cc814902a6037c07a803501f62c3c039845508c20b3c11e80c5166614a43a28a4e818b12a43288137018a130a07dc4a9004205240a980df01ea00d40888b3301f6116c29484cf1d8215cc28989ad0a720b3c10f411182a612a401080df033200d40a480f501f6116c3288969022204de45188bb115a224c45e41118012130c3428437086a0fd424b80a902f205ea07dc5d30f4903d619482390e6a2a746da81c50522396456a85a1000200cc4b740df860634e201ac035060a02643218cf11e1a044423585d101f6189a01ac0210952054c01a40ad883a1fc201ac02f06360662017c57506620c0c01780350a8e2b54587817b1a120d5201ac2d70a8a0f5449d8ec0805f15d4198829104ee14e428389731d1639e2010c18d004202b40c784a913d2310401080ad128e056c06380ef01be00bc0ed80350a3d037e01080ad128e031c07782c702b6037c4a98b3704ee0ed42d0838c81bf00840568947018e03bc25482c7065e056c309816d047204946da82750bc617a410a821b05ca037c4f680f5025209a44998529141a0fd42ca81078a6a159c1d287a881bf037c77e82770b5204dc25740df847201ec0948db901be041c13b85a9051a099c278859507c212c409bc7151982335c3d441079cea27c42a040ad831a00846208021015a256c0568021058e041c0c5832f018e0324077813713da266c0d582610ac618f2130c4a50d4e06c45388d33084106c61cd82568357099436441378192031c07780ad00420b1c083818b0c2606c40ed85e10bce06ac09b826704d504de0108613015a06c40ed82c70bc2179c0d580c9018e03bc083813706ca095e7ac879e826f04dc31e41ab865e05b41308257035625ba0d8c02113ca032416381070316254c0d88e070b1e3c8a135cecf145506c60c78021058e041c05686a7055617447ac839b0fd61fe41de87f6815b008408381b1016e04fc05682c70316254c1978be315de14e42d08937044106c606380c901de3b620c5c239024a0adc54e80b71db2031c0774107831a00842ef80c9018e03bc252815f0c2605b40d882c7065617ac11c81251b6a09d410d82e50172041c13b818b0b86105407a8933074e02d4785418b8952119433a82670bde1652083c1b10042177c195823902be04946da821b01720b1c13a82e50bd2032406380ef020e2ccc2c489330a5224642308540820f00840af832b04ea09ac11c81b10952177c0928db504360b9406482c70bd6062c2f4862f08c203d408383f5095e165438a8535198218742b38655117518be19580210bbe06c4254815f058e17ac13a82e50192062c23283990bdf0fbc2a0c795063e12e228fc3b514550e3638285f4865700842ef818f058e174406480c701de057c515853901f716a425787170cc603ea163c4a500cd09d611c81e68363310401040fb8c0601d628f879c80433d0413a818f004208e415b8b51059a0b240a781251b6a071439684a90ca201d413b8035166e076c7134075829e057411c82b7024a36d40e2872d065e05b42d086ef0e76076c31b827b043601d41468267058d00867a08239056e) (ReplayFast.packedGroup 6 0x10a432d83a1135102a6005893f03f6177c1638d890afe161c6dc83c48057002c037855104fd00962478487075210f2005c18f019e01bc00587a5031a02a4006801f0946049c6ee85d1004a038c39780a5062e3bb43af8cb907ca1ed43ea877502ce1a7c125802a81c7033c037800b0f4a063405484a3024e37742e880251f1a12843f640a980de124400587a508aa10042518127088e377428d85d1031a033c012800d01f62b2456080e3061e0cbc6cf80a50c62107c21d80a907be1d7a07dc4a3024e37740b684550802111c2488611088210e4030808b01fa0ab2067c06f00161e9425181271bba1744012809315920c3c11840938126115420084a3024e111c247843900c2033c1f7897e81c7049c564830f0449024e22a84010946049c223832f1a320184063843c804b1eec0c6877b004a1d8c07d402580de002c3d284550802128c09384471bba146c0c6818f0fe600343ed82b3004a2b042f284391e7203b2012c18f031a1dec3f985b30fd1002e0c6800b004a024c1f287b48127024c00580578c3e1e82012c18f004a00343dd80e300ae2362012c18f004904562f987fe804b009404940fb8cfa2002012c1670016003401284b10e2a1c7434886690a461b647b48f77026e2002012c7d50fa2026c7908f5a8017002c01287ba81c713143d94025804a063c3d94025801a13143d7400b831e1eac00580250eba009403784c50fe215441f380ed0fd5024e0c78134804b01bc006876d0fa61184076855101f5002e3d5818f00de05f400684b10e261c5438e8cb90e061a4433486cd0f3204d40b38f691eee00940718093026e17542f987f10aa203b43f58353086610bc233866b0092002c08a413785de182c18b8247033d04d600680ac82231db42f98778821b0f9c3ef40fb87c205543ec40ed88c208aa075c243100102b63bd876d098a1dc2037c18d015a03b403780ad0f6e08a43e3406f815a01bc00687d70eba310440140ad81f603ac07d80ad02fe008a056c0fb00de0bac0568d1b0d261a4436386d505660ce41608254815b003405640fb831e1dc4054806f188214da056c66118821f62037c18f015a01bc00688050fae1fbc18b80f5856604d2076c18f0fdd02b63bb806f80de02b4075c17f001a074a072c18f0fe502b603780ad039600343cc40ad801a1bdc68d87da81531da4114876a80df063c3b8800d0eda1dec034c263022d00d63668697009500ce1f2882e805f2cdc13b401b9ca614ca006c245001a008c0758035048a003401180eb0eca09140068023006603ac25787150d22006c3c8802f1e7900ce12280eb001a008c019803583263b4a019c0350036091403780eb001a08dc0118069095e1c4c65c84e1006608a409c8872806b091400d806f01d60034011880d01520392019c4e3003709140068023015a03ac00d8eb90069006e122800d0046006c05680eb0326204c019880c815b02b40758245001a008c76940ad848a003411b802301d6006c0348193057612bc3898cb914c219b440b4035806a21c200dc173048a003401180ed015a006c17a878d0cc21e4200dc245001a008c00d40ad81da0914006823700d20c7407a8239056e03ec2578eeb0e2a042c3488f690452038405682fb093503ee25787150f6e3c1c3dc40f5863a12bc7758715022633043f38c670fc503b6122800d046e008c03480ed013203d4268879281eb03b404c8245001a01a427e8245001a01a411b80ed01320c740b98f83056a13d440040ed860a05cc122800d046e008c07584af0e261c5465c869109c21e4c2728f3c81d7091400688a500d10396037885710aa0bdc793885c80ef1a4465d80770305037e03187e681ab16a475187e8819732e461487b0816721ac43d86cd10f101ce14e807301663672062c1af0fc502a642a8ead0b65025e19084f480e715d432182af1f0100ce16e881480430be433080e480372164406819d10b50036006801b0c220c140398021012e03dc14e815b039a0b3c16b8032812f006c182802111163502039c239056e01ca00dc01b001a025c07b81930fe21ecc05684af02ba1c542de8420812f006c0068021048a02a420680ff019612bc38a869101aa0bec15d8b3b047203143dc87790fce16047b483190126025c7758f19021a194c07540c5848a03fc17d82bb167608e425787151982103406287690f620c6407240d5895e1c5466086910ee21fc42918cc70b520352065c7910eca1dfc0e7878b1aea00be66080d50b5200ba054c01b001a02b417d82bb064a032c29b84af0e2a1c7434880df0f723da40708b3b05ae08e405487e681bf14dc3488581012233040b4860905f2110c75a8233047214d406f831f03da12e436783c506320f8407a40df98ce1eda065c021084503167bc85a902ba1082054c3191e3202ec521407381f62cea01ac86f05ba215a017ccc71ef2203200dc01b001a0084017893b02b6151c0398239059e00ce5218aa11b3900be45887a90cc21e8a00dc33500423502006c021001a0aec15b815f028e054425480df033200cc00d8d31005e00d43ee8f270fe500d6010800d05760adc0af814702a212a406f81990066006c698802f006a0aac10384af054e1c4c174838f111d00be14e80cb016600bc6ce833115ce136411082d703be00e42bc82788037003415d84a900420664019849902a2)) (q (ReplayFast.packedGroup 6 0x191c682887d0b6e0c9c02b84a907ea3cac2b8863b0a1e1662037c00b002a0bfc02080570f76193c3da86a30c0e1eb438980cb057233c202bc4af0e2a330402080570f72186c03740579f060052020c0b70102003402b81cf05ea010425780e10e2a1a446608f7719a63de430e80910faa16a404a40578f5202dc00a8f8300ad02de00a81930ecd02a65c7844c814715840de400b80161df2040c0810f6e00540c9808100de12bc38a86911a361da2040c0150326003400a80810fae028c7c1875d1005028e19686910e2a17742584081802a064c040800d0152028c77487570cce346c29b40a98fb205fc3bc40a385ba1f62040c0150326020417780a30ecd020600a8f83001a0202051c0e700810206040876c81273df43ed40818c3e1f52039c07303e62e0a039c381182101a660e8c55146a2f9a020c625095d005e08d8e5e802b1e740208069002e00543034017802e01ba020c01700821ed2037c00d0f5d01a600b800b0efd005e00b800d01461e6200bc0170016003403787830f2201a415982290b621e041e6890f0f0901be0378017001600343c183ff0452045c3c081870f2501be0408041001a028c3ea4017802e024c174800d00de0c5434587d9119e12ba037c017001600343c1801f8eba1e4200bc01700de00343d2801f0146018c04e87ce803f005c00f80f900de01040058eb9061601ca049c0930082002c00681a50faa0d9c3ff4093808230f400b801f008203e4185806f001601ca040c04100161e2a00bc041002e0204006809301460034257871519820a62049c31505d212bc153871519820acc48281af1205005e0408093002e028e18a82e90d15024e00f830b00de00340ac4081801a002c00f804100de12bc38a871d198219a4040884f0016003424c830b0f06012c75c83570f0901be00687a500de002c044879281031c2451085b510cd01ae3ae87f080831e74020800b0efe0c54257800d124a1eba020c06b0082007c257831502d20ba400687130e2a1c740408cc10cd2182471a8a211e9e07ac36582490f31020618a800d0e3a19a46e484f90fb101ae020801f001a020407c809308aa2c7c257831505d21c4c38e8673197632e43348caf1e9e08a4035810b055612b40b18ddf050e0afc3df409380821e94006806e810301040068093084e0034257831505d21c4c38b871d0ce619a40358081022e1f5a040c3151976060c65c863307ae3bb40b482e90c1602fc0608f4f195e1b141fe83fb02321a2432c8417068a066c08b80810bfa17fc0f584e881271e94037ce5f095e1c743348cb9062a3df4035cdc90fb501a63c88f850f25010600f8041001600343c1879108461bf4051878880830034005801f061613943c180690f2500f6190831d11f100ae08f80f0804b20d47748832803f002c6a04019862a1a2a00bc22903d1005618a89248017063c0c680190046005c005803d002e002c00c802309621c7433487150d22003408881150a461b8c12c80148017007c00b800b094a184c037816d0922027c321827f017207ec54c86210a9615c42d182a91ed604fc05b4019831a007c005806f00d6031c06480fd004a049c33784010872010431b801900560472020c00d057900f63ae872e80570b5c5154025801615d4252806700d6032403780c701fa0094006830d003e0ccc01e815b0056254c0f382d7052e087a01ec01700161294033806b019201bc06380fd004a003405a801f030a010407885e31336108436f803c80830034020406b804a003400f800b094a01bc3c780b7024a04fc033804192a600ae6db8420804b3104005401f9d86007c005806f058e17442308017001a009405287d302861cba012c017003e0034255871519821ea43ae82991135007e00585df002e1294309806f02da124404f864304fe02e40fd854b0a2a0aa42d14017831e01bc005818d002e024c3c7401780160ccc309816d001a00ac00f830d01520f840768041004a005c05b4025801a01bc005806b06661294309816d024a048c0128403028a13342fa80cf0d7a041a035c3330c2605b42ef8017802e36240718db908d10106006806f001600ac05480ed07c20c3424783330c26279407d80dd016e031c06480fd084201ac0a5804081f7002c006806f005602a407683e108c21f4c3b984af0e2a1c743488669002a0244234810d00960f9c3f540ed80160b1c76140cf82da04940918025078a354445b40a9801a00ac186801f00161e94199861300de05b405480cf01da03ec05b80171b1236e425887150d22044407181750bd2178c0708f3913e21bca07dc5d100161294309806f02da042c091802507ee12c43898703086103b6067800b01520034015830d0666184c037816d0bbe005c6c481111b72054c07185e90bc63ce459f84ab0e2a33042d48cc70f51038e2668e4b1569033e00580a9001a00ac186806f091e0ccc30989e50222033c06e80b7018e032407e84b10e2a1a4400a80910842010403589f081bb05b4092812301ba254c1718db703ba03f421040cf801a002c01580a90aea0c34199861302da057c06781e705ae1422067c00b09561c54348800d005602a4088806f0bbe031c06480fd002a02444f289531b6e37942c68b3e815300ac00587a500de00340fd893f015215c42bf8587022203b40b3836115c612ac6348c850e2a) (ReplayFast.packedGroup 6 0x3401080370045002e010800b016e007c01984730056063c0128017012e21a2019c02b016e005c04487d08057005c01587da803f005c00c876c802f007c00b80210056002c00381d7006612bc3898cb9006a00e41928025023600f201cc75d016e12bc3898cb9006a1b3438e8669022e242201ac033016e12bc3898cb91976002c003802b006a009448588ed007900d6257871d0cd21d74015890d0096242a019c0b70042002c0eb8019006600d419284af0e2632e408d86cd031e204201ac033016e00643ae8839006a20d2019c0b7003200ac41b84af0e261c7465d866911da012c41d402580420bf445c84ae802f00940108329003e002c0eb82fd031e00cc257871519fe00e400b8790807300ac40440338eba00643bc4025804a007c05b84c500d5009600f802b0eba202200fc02100160094005801f0a7a02dc00c802b0159009625787150d22237c0488200804700646a0401f803e12bc38a86910046009418b803302fe02744634033803220841168822804b008400f8019019e1e9425787150d22008c00581d70e2632e43668cc1005600e4192803305fa009408d8cff007b063c05940398032032a019c6910046006401082b913ea063c0814023803200ac01e874a803f007c05b84c5003e006425787150d22008c00f84af016e1c4c65c800b00420ca40eb80410402120c01c80a31abd008e06580210016075c2578713064a046c0c7825c803f019c00cc0230032064c05b818d003e17542b284f4803f0084005818d03ae0c1c05b816b00561f6c40487f3007e03dc1a382db000225da00cc1930046063405b801f012e0062011c03303260c2c308816b0042002c05b81d7031a00fc72f8021005632ec65c802317fe024c3c1403f804200ac3ed8793070e018c3f44033848a0c2c24c80210016154c0e381d7194d006601587f3031a0b9c00c879280473bbc01f4021816e00840c7806f0042008c26280330f8101be019802b0f9900ce0e48032807b00ac30c8958806700cc0108023048a00f418983350131019e015880502fe1dea01ec02b01ca0082019c18d004300843c0802b0586008601e802103d21d743e54021806600f404a802b101200ac18e877b0eba0082019c081016e002c0c98033007a0c1c18e84f5005620243f98067068e018c06a403d806600f405b806f0a7a002a037c02b00de07a201ec00b007a00cc29e8f5d012a0c7404cc02b0ef61fcc07a87da807b00f4040c1e90056002c0c981ff00df1f3426287c0807b0254019802b0016064c7ae87f30fb60b9c0404033807a00cc03781e90f8e1f2c6f6876a80df00cc01e8095005625643e6877b10120914037403d806600f406780970f4900f606787a5005620143e68809001608b4257831d060e1f6c38a8eeb01ee330408987e903260a442ad87f2806712a401e8f83033200f42a88f8301921aec2d4800b005607fc4c180e100661f5c40284c50fdd00f601e88a503d21f1c0bf876a80af00ac3d5403d819e1e9424c800b1166071c2d48057005600f427a40578056033c257871d0cd21e9401e8eeb021e3c640b9880510021fcc3e684110066015c05e83430ca61a040744095895e1014389406780561d7427a87da805700ac071800d0602001c03388bf0045019e071800d012a0c0430984a901320cc42ba88d1103e075c67485550a860f54080898910ea1474082806708d6364a04cc0e3001a02542548a89005607a405c831301c60034180809905da12bc12f86610e2a0ac46608a210b521e6c75187a28133038c00681ff005607a404c80dd01be1e4206ec0e301ba003204cc0e301321e4409087fe8173038c006809509522a2404a80a509621c4c65d80b881c700ac3cc40c993aa0032019c4af07f207ba015c02b006612440714033819203c407680e700563104005864305ce05942ee808102fe00ca064c0b701e203b4073802b09661c743348dc90626310406440f1805603c404a800b0612139405240f181da091404a84b30e2a1a4406540ed831a039e005802b01bb11e406e40e3910a002a06ec0951a81033e003800a819725843f740b992aa1e1a015c75d0016032c0678007058e1a9c2e887a501720acc17384af0d161c5c18886631d7a181429080dd0e5e1f9c08a88031b4200ac1d180bb018e19ac1a987f9025211841cd40dd8196033c0eb80b9056612bc38282c70ba21c5c33186030b523af438a869105ce1a2c188818d0ef21f9c4018ee502ee178c07080910a922cfa067c0b905ce02043e540cb81720b9c3458315003d02e604a87f0816f07fc0054095832602e404a864b016e002a05cc00d057611ea04ac18f012a069c0054095819607a4325800b017207fc3c1831d012a1db2065c64b001602e400387a5003e229406540b78172001c05b40cb85161efa064c7c702761daa05cc2fd064502de193864f05fe14ac2a985db08d6120435740ab9cca15dc286409d85e21c546f5871c812b018c01088fc81030c4c345407780ee1b52037c31d0041015e0d98dc8807b0c5401e404182de18aa00ac46f0469002e0068041001600543dc80b70f5e02ac66940158082015c3da400b8102124400a806f04a61e9400a82ff0102124403786471a0a21f42db800b0082025404e8f2b0ae2149405c83e10b3102e62588713197623b44404095802a0bfc040849100de)))) (q (q (q (ReplayFast.packedGroup 6 0x26422c849d025a058c0ca809d04ae00846ef84b5054a17b41b28013021209b453a82d305aa110400a8d090992031e1e583ac813b0274059858b022d02ce6ef8d2d0a220a9408485e501e2099a04ec49d013a377c69682a50212341c133409d89da112c22385e504ce11b4063409988b21274096810d0982056c143844b1f12179404c809d0d62162c063409d88b212741e58099025a11640ad8287089617b42f28f89032a127408684c10322302c0788f2b1dc23b4405a892f19aa02cc040809d177502660968459093a056c143844b0bda17947c48195021a13040a781911816342413385c9099213c411c89ad02ce0fc4180892f19aa0262059c11d173102663d087950a762eec3c88099016503c6182807081b70adc0a7829104ee0b1477e81be81970adc11c80c508b204b402b8e59097e3bf4152806f1d4d031622c849d056e04b407f8ed7050e015a038c64d00e1030e2ea87aa81830c443a3409d8f420274059c7a1024e3e840bc802507c20e8c059877b0fe61eec7ad87550d2a2024378848d0c9a0eec29a8d05058a345a059c0bf018205e40938fa1074604941f0822101861dc43d985230eaa1a543f886f11a9202ca061c3a30ece182c0b4812507c23d6c3478695197632e436286f11786036c1dc80f10cb21a241df8f7d023102ce3268e490b2613b4117409f81861efa04ec79501361d9a04cc7ff0ef2026c3dc40918f361e643d58ca50f510096012807787a60032012c00d032a0092038c48d0ab900960bc800d093e0fc4324812507c200942b0863f0c721c6c16287a100ee3b8404e80b312aa1dc43f8869d0d420be4348866502ee027c04887a500e2178404c40b3801a127c32480250ac21c6c31f82c507e21e8403b8ee10f520274006849f0c9200942b0871b07e21e840b4812507c21824059876f0746358c34e86a10d22330432d866519620fdc04f80e10f4a116471f80c481670bb409a409f81860e8c09c409d801a127c32480250ac21c6c31f82c507e205e418787a100ee3b843b587c10f7e1f2c175809d196203840bd87bf02fa1f2422c80cb0e8e1f1a04ec3c70f7d01de0bc800d07e219241f0809d00ee1dac12c87ad07463d6c3aa86950f961bc42468e36813b2554700852280ef052c03b82290ed101de0ab81350f6100960bc817d001a034424f83f10c92049404f80330e3610ac39387a50ba200940b78114804b0f841f88173024a05ac7708077074602cc3e087cb07b6050c04e86f5004a044c3de416b87c205d47d0409f87c200341f8817302f205fc0b581751f4212d403b800d0c92127c31f82c50c720f8409283f102fe05f43d683a30eaa060c3e58071013e355a0b5c00d1dc206043e087cb0f7e0c541b3874702d5060e3d287c901661d6a0c0c00d07c20fc403b817f8fda1f143f08d6305d605ee65d86d31f3905e60cb800c82eb01dc12c41738eea01dc3b5416f81861f12072cc5f01ca2dca0b6c5c918e905ae158802482cf315c64780e318e104de09b8c5282cb0a0c5fb416191862304072c0e518ed05666ce8d2b0791054e6268b6701ca31a20a6c14d01be03a45ae414d96ca03dc625409d813a0fe437f414b85d60ba43b4413d98be321c07b8b72827710e4560413981660f7209ac31505623902076c0a3097e2dcc09a80ed192d04de5b680e518d904d663684bb18ed04c61628e28824f0fd4092c3f30019048e2168c84824309345e9408f80f601e4047411f8b92008a08ecb8901c62e2a08dc6010ada1c6a08bc095072504560598bae82270aac4ec41118b52330c6c5410f82e205bc094410d88da253460b839282171e7410887aa820f31d464180df18b504163df87cd0f8e32343e5400786d6001a081c36b069904061b5834a81fb0dac1ac40fb86fa1e7a07cc3e30f3d03de1bd879e81eb0de43cf40f186821e7a076c3770f3d03a61ba879e81cf0dcc3cf40e586e21e7a071c36f0f3d037e1b6879e81bb0dfc3cf40a5814a003206ac75300190106166804080ab015400640cf9b823dfc01040cb89120cf2064cddb080206da063cd050dca188a05ec441004502e610c876c816f0d6c78e402180420e7c3cf40b386a61e7a053c7ab0f461ea4207879c814b0c14326862881470e7479d879e80bf0e6402f879e813b0cfc3cf40999de21f9204bcca1192e17ec651409588da11d2049c49d083102264b98ec281030d7c3c5407787460532037c64d071100e609685e50482377401c406d82ba01b2035c4cb0eb1019e75d877880c7374c2e5405f80be195414786c280bf195402f837b06da2d8a02fcb5906ea312202bc2b71d490156246816080970edc5cb404185b600041384007800e0faa01fc05512cd00f623184bf073d00e62e480a6806f020c6e9403581623bfa019c649181500ae30a861709a5009618a82eb1ae6060403b86d28047195c2d4870d0d063252010c29f004231f41bd8c5480430dfc7b0401f84f6170200cc329038638ac54e4017832a003600387a680171754098400780420064005800d0602075c00b816d065e255c40f82a10e8a33a4111805f1366031c29a8553000e007c011809113ba3d6c3978f208047075c180856b0ad1007e00c8766800f015c00580170042003415081d7065e001c00f80b7006e0294258871319721b343ee401f8602245c09282b70e5a3fb453a40178016) (ReplayFast.packedGroup 6 0x1544c640bd80c202bc09a8c4c815f01841f0800500e9028605780b5010e04da036c44b0a1e041c0364093801e004c03e402788fa009a044c0e3192d01ce0028594807300e428880730a5101d61e2807080e701cc0ad814f166501ce27784ed00721444004806100e60e0c03a8151028e3b3c78980930b0606d404440758012340427684ef1ece26745998061027e024c2c1853f043e3b0a039c06101c204f201cc061020e00e40398075098e2ccc0a3806d022d01d6039802f000a0184083806f00ea03840638095022e11bc222814704ce094429c80a080eb00e403a8e0700c20014083844b088a05140c48153012303e43d0407580c2041c29281a9028a0e5a039c03900c2041c09f81170896143c036c0e1035100e60178061025a0adc01d8116805f0184037802f00c2041c09c8113027e03fc2e68dda805f018409c814f004100ae0308107028a10942234027820e305c036400580c201d40a280050b12109408b400581ce018403a814f027201bc039801702d60e5408680050a9e153427884f3016a09dc6c586ad0295001607080b30a6a0014030814f027200ac01385c9005e134c29780bc805f041c01c8090804f038403d8061029e04e4083802f080e01b42f28026805f04e40fb85c5005d009e33a85f104ee16940138ea6821b01d4030814f027201cc073814500de041c08680930a5a05cc26982510abe05bc2d2809106023a9a0b9c06100de01d40a7813900e60514049817309e609dc6c5879918763e4460c417389e2342209cc401027105ae03a814500c2041c0b58281018d05ae0738075028a0184083800901c2390c0d440e780ea0514030806f00e6041c0b58ddb0126112c2c480e682d7018478f851b0a1e018a03ac10700c200842c4810d0afa13ac06d8179002e04f4292816b1de2150c39e816f00ea05320b7c061025a1794049416b816a1ab45cb407381b605e400b80610556056c0a3816b02ae05bc2c484eb012617440b98ef1002a01cc7614173812617441558161002905be030815b004105ae0ad8061004201840ad85890279059e6418b7101ee316a0b0c1071d31055e1ad8b34829b082400a4085816a021465a40e78a36039a0a5cb91170d039e760802280c7018c6268c4701ce3152031c06318d2038c63e406381be03d4637400d80c6003202ec05d001900f601e800c80830104006403b807600320a1cd07001900ce019800c822f045c006411b8236003209dc393001904e671f800c826f38f40064095812a0032037c06f0019024e049800c826b230400641278e4e003208ec45d001904561a7800c822717e4006411188be0032086c3cb0019042e770800c820f127400640f388ae0032078c489001903be231800c81db193400640e18c92003206ec49f0019036e0c8800c81970fc400640c789820032062c4bf001902ce25b800c815712d400640a98916003204ec00d097e027200fc511003d028e05180a916d603d45ba40a981f603dc64440a398c22d6c06e8c50807f00fc6ce4097897a0032045c4bb001901ce19880aa80c7022c04183ec80bb10241c940578f2a13fc3d0403d824a263421f84b7093a121c000803c80831934004845b025a112c1528b27124e047a01dc49d0012116c096852706b616242c1803b08963c6c1528449164e101c72989408077160c2c48009025a116c1ad8527032a19342f2826709a6011c01d839308fa1024299890102520b5c16882c903be058c2fb810900b900ee2c48583008e049422d81950c9a0d742128163096e03bc656803b00c6080c3ca8d8b015207c460a8c65173623545bc403d896e0494326898d007a13dc220814f0082172202ac5270b12160c0238d76803301cc1d987b48013003400484bf0031002602a800d001217e202ac00904b604b4006845900aa056c06d8287089617b4051893080ab015422c801907c2002402b80ed06ca17b404b40579a5e058202ac01908b2064400b8009025a015c070815102120a5404e80d100aa302c0b08ddf0b0a083c3e687c70f961e0434c804c80af116400c8009025a015c0b182ab0166162c724811104dd02ce22c809c81473cac724409d96e6230407d8c96803304b400c800d08b2024c08b8c170279006600c806188b2003200cc061025a006404ccf890019018600c806101460024083812d089616242f68529002e00341c9864d0312362c0da809880c30034096801900123e2406d81070c9a362a00cc12d0032056c14340198042005c0968ddf00320a9415c8f1b129a160c69685110a5216240308701078202c42298ec2803317b421f827b06ca17ac09d800d032e005c2e880190556005200cc0190ab100563be810b0ecd00260968009001a127422c84bf002a11440628ed70bca305c010864d19ed0056004800d0c9a002400684bf032a116409685c91d8200540a78e4301960e4c22583010cea062404cc0b500e30ecc3d040158b920adc004800d097e065422c812d02c600840598288801300240064011829a04da004c12d093a116404c801109120a8c6ee8ed70bca17b46ef8365002600540b180ff01e601c42e384c91f2e002422083f107590056200848908e1004604c8459025a005415b8f251b9a095c2e4848d1e4a3b4424e8ddf013a112400884071096341204ec36500261234308849d1aae0b2c0638440802b)) (q (ReplayFast.packedGroup 6 0x25c008805f1d06049c07780610cbe1e94152800b0145000e0018c32804f252c57f80fb1549007608380f3018d006e06187a480233dfc00840199ab21662007c00d022a008c0138583001e1e9400c801b01b62c1c00e8c68804f045405480c7020e1e9400c801b18ed008e05483c50786162423b80c68037037c00681450246143c0358528803300346238c5f0b120f1406d8b07189a0f3c5d5400f800200360a9800d16ae037c5b0400d82a603a407b8c46800f134c3a2801a8007113c0904001828a056c06d806100aa00040628007001e006400180e317ee0a0c61b858519aa30e41ec8ba880070064030815b028a000c003800f004600040138283142628440068be8804f0064030815b028a000c003800f004600045438a85001a30ba00cc00f000e00040628055028a056c0a78061084e0e1402e812900fe00645f48283185d0066029850b01fa1ba40b28bcb17ca00b406b8658801f0004062800300c2309a006c0ab0019001e00080c5000601846138061000203140a2800717ed00360138440800f0004062800300aa01840a7815b01b6109c027800700122f7406b805b02321a3435c800d19aa003c05f8784801f2ea451a8bb4801b161466a8221184a1efa003c04f000201540a2815b029e0184213838507220174094807f00b62f2c5e78bd50a1603f43768a348003000c02a814502b6053c06d8061084e00140008019000e31fc60f8bd117d604bc00784df009e2c1c1d9803e800f00640008005000601540a2814f00c2109c01e8007001a2f645f88c99009e137c1d8803e801b018406d814f028a01540018005003200f40038505001a2f045f7802d09be0ec41e8810117421b7406880d3041606ea006c061002e053c02a8003000a006401e8007001a013c28283af07660ec401b8dd317ae2edc03f802d01ae084c32c86b303810036213806101b6005c0a780550006001400c807b007a001c282807907a200a4054818902b200ac0064029809e00a401b8b9f176e137c01f40298052135427384df09b62edc6088c8f01a21aac73b8b368053013c01f8b7f173e00a406881010416336a01fc02d01ae3894080403d803200140018055029e018401e8007978e308c01684df0762040437086f9000d00f6000814502b6018401e8c3905062fc201ec06102b60514001802304fa006408780790002001402a814f0272036c1e8803f1a560334023803d084a01b408b403d80c202dc00281070b2202cc01e8d76807f0074212800c8047306c141828517e90066000800300aa01840a7814502b6036c2138cd5001e03d406f801907a232442128c7280332ed42128bac801f307c6408bd117d604bc5d8804f0a0a035c1098dbf023100060008061000a000c02a814f028a036c00c8cbf001e003200cc4250b06045a007c005028a005c0308107017601d40188dd3014202a409b81890ce2121478d808f088d00365d28b9f17622edc5da802d076214040fe400180c2051404980b702e2003c03780050006053c09c815b002e036c02080b30b060e54000800d026e006401f80a1010a19c4047811e801b021c1d48018800305c403781390002021c0064001800201bc08384870882101c7dc80228083045c1c5859a801b004c007810708de34ac78d8531011a031c31a857b043a04c416787e51d4e06b2001c061029e04e40a2815b00b2183c0048133021e04a400187490a3200340028049071615bc2cd80410bca134c01e8087075201c200cc203003101260048061022e160c4c6400d80c2051430781250011000e0a78061028a183c0998009025201fc13e8055084e000c5ec8bf1005a035c006838518e6014402d400d80c2109c0028c811932137c1d881010dba1a1c08c8051001a31ca001c061028a183c0018009070a0014006c38b0b29000e03081450c1e053c09980090252043c13e805900aa04e40ad8017084e112c09d85d1148e147414d82970bca0fdc23f8f2d001a000c6178bcb00a2140c06b8dd501f900360ee8083001a2e043568d5309ba362c2e48bf28007077403f8059000601240288bad010600345c586ad1aa613746c5816c800709f402d8bcf0a0603f437486eb1a0634d46de8119000603640348bc509ce1adc08183af00e62f6c209828d0df613c42cf8fc917ad01ce5e285a9049e09dc0d181e5016a02e45bf40698b3a0e540628bdc80b700b44794055828a056c0a78061084e30b45f38bcd01ae02bc034860f0012016c623805500a2316408c85031b7a1bac07e405580d2398c02a405b80c20514034860f0012016c1c583851cc601ca034c061028a056c61680af029e2f345f380d7084e307402781190d1a1ae4034842517ce1c3c62340af97ce09f4141860f1839016e0308aa7029e2f340a28be702b630b4552842700b602ac1c28009004e34042208c1d1c5a317202dc055028a01840ad8c2d029e005c0028c4d015e316402d8bcd17ce109c01880a11cce315427d85ff18ba10fc1f480bd1b86307205ecb271a020a6c09981bc80ab0184553815b185a2a9400b80bd006204d400280a100aa399c62a80e7011e17fc62e40e78166317a047c1450062016c0a7843f07d201f428b8061020e031c2208f350c6a021c0fc857b1bf6023c167821c80ab00140188145002e0184083844b0276045c28a846d08fa06240588dd300fa) (ReplayFast.packedGroup 4 0x1c00780090062005c058807c80130034003c001002e1d440008017000e02c41b140078aaa00046ac8f7f0b29001600d80148003001403080070002027400840078002004403080050b1e039400280110b1e005c0658d2f016214442c58007001205e406d801302863dcc2c2801f1d36377c2c78ed3004a3d1410781050099004e008817900c2001400b8d2f1d56001c0048109057a058a008c007000a01840378011000205e401c85c91b16059a008c06100020082003c061027203fc0788401083600140048107000e03242e685a10a1e010c2f8400781e20184200841b0272001400481070022001c00086110086009c243813f05e63c6a008c139013205040d8400780c204e407f80f10802106c0ec80050012041c7218365004e0084009812b00ca032c0228db70e461102002c125000e051c00080ef02ae0014008816101c204942cd85970a4e16b2008c179024a001c01782ab01b603bc0378017003a0adc4ac8963062e00442eb878c80230c846c5802903c20042014c8030fb2072c3bc401d82f2005c06d800705560532008c0670eed001e0928179005e03bc003812500de1e8c3cd879d01821ea2003c011024a1494002802f007605bc293801d08de001c06d80330ab10046000812501de0082005c06101de0574045814902be))) (q (q (ReplayFast.packedGroup 3 0x5e408880db0f3a001405280c30f320acc00a4005800603b40bc812501de042c3ca8111002e1e8405a800501aa02b404d80ef172d001600180ed024a03bc085879501b6044400b80b50f420e8c5cb80eb01360204190877702d20cea001c0030116000400180051efe162c2c7801701961e840728c5f193a00d402540058002000c0028dc10139001600180c518ee022462f40038002001c7bf8019000600040bc80db0556005c0708004800f002c001815b0019000e0058001019e000c005800700c6008c04840038002002c3d280cf00c600340a2814f0246143c29484ef09da2ccc22680030f31001e005800700c6) (ReplayFast.packedGroup 2 0x36c3be400b81b61df4005800d81c21eaa005c1690d4a182400387a1002e000c005877b03ea0032005c003024a03bc04a80090d3a002c006880501e20682006c0dd023a1e8a005c96d0d3900260bc879c800f001c00b8766800f001c00180ef022a0014092817902aa029a003c7a9000b005c001812501de)) (q (ReplayFast.packedGroup 1 0x8fc3488cc100ae030c3b3801506ce0aac4ec8798800700340058009001e1eac00180ef123e23b409280dd018e01dc000809f0236173c29381e2801f) (ReplayFast.packedGroup 0 0x180010f49000e00287a9001e05f400480030c5a001c002801702f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27803 : (runProg 6 (evenMask 217) (s27803,get4 s27803 0) p27803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h47 h60 h64 h72 h76 h80 h84 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have good : Claims4 f s27803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4875 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),Z6242,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),Z7531,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5315 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1364,Z6502,Z1364,Z1364⟩,⟨(R u109 Z2324 109),(R Z7799 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩,⟨⟨Z502,Z5608,Z502,Z502⟩,⟨(R u93 Z1531 93),(R Z6632 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3715⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6068,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1849,(R Z6925 u44 44),Z1849,Z1849⟩,(R u120 Z2869 120),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5081 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),Z6286,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2186 u98 98),(R Z7611 u64 64),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3202⟩,⟨⟨Z281,(R (R Z5352 u20 20) u84 84),Z281,Z281⟩,⟨Z1408,(R Z6538 u98 98),Z1408,Z1408⟩,⟨(R u109 Z2420 109),(R (R Z7831 u44 44) u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3464⟩,⟨⟨(R u76 Z542 76),Z5942,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1569 29),Z6664,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2628,Z3767⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6114,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1871,(R Z7061 u44 44),Z1871,Z1871⟩,(R u113 Z2921 113),(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5193 u20 20) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z6384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,Z7725,Z2232,Z2232⟩,Z3263⟩,⟨⟨(R u39 Z318 39),(R (R Z5384 u20 20) u84 84),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1473 29),Z6570,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2482,Z3547⟩,⟨⟨(R u76 Z593 76),(R Z5992 u98 98),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1725,Z6692,Z1725,Z1725⟩,(R u120 Z2763 120),Z3854⟩,⟨⟨(R Z962 u17 17),Z6158,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1971 u98 98),(R Z7181 u44 44),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2991,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,(R Z6422 u44 44),Z1344,Z1344⟩,⟨(R u76 Z2283 76),(R Z7757 u98 98),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3331⟩,⟨⟨Z459,Z5441,Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z6602 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2529 49),Z3635⟩,⟨⟨(R u76 Z611 76),Z6024,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6849 u44 44),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2787,Z3885⟩,⟨⟨(R u93 Z1088 93),(R Z6206 u44 44),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2030,(R Z7291 u64 64),Z2030,Z2030⟩,Z3037,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4903 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1147 u88 88),Z6258,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),Z7542,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z232 65),(R (R Z5320 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z6510,Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z7806,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3424⟩,⟨⟨Z510,Z5661,Z510,Z510⟩,⟨(R u93 Z1535 93),(R Z6640 u44 44),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2590 49),Z3735⟩,⟨⟨Z767,Z6078,Z767,Z767⟩,⟨Z1853,(R (R Z6994 u44 44) u98 98),Z1853,Z1853⟩,(R u120 Z2877 120),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1203 24),Z6360,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2203,Z7625,Z2203,Z2203⟩,Z3208⟩,⟨⟨Z291,(R (R Z5357 u20 20) u84 84),Z291,Z291⟩,⟨Z1412,(R Z6546 u98 98),Z1412,Z1412⟩,⟨Z2435,Z7846,Z2435,Z2435⟩,Z3489⟩,⟨⟨(R u76 Z546 76),Z5960,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),(R Z6672 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2678 u84 84) u124 124),Z3793⟩,⟨⟨Z928,(R Z6130 u98 98),Z928,Z928⟩,⟨(R u109 Z1906 109),(R Z7121 u44 44),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946,(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5198 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1311,Z6392,Z1311,Z1311⟩,⟨Z2238,(R Z7735 u98 98),Z2238,Z2238⟩,(R u120 Z3298 120)⟩,⟨⟨Z343,(R (R Z5402 u20 20) u84 84),Z343,Z343⟩,⟨(R u93 Z1486 93),Z6578,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3575⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z6000,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R Z1734 u33 33),Z6704,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2770,Z3866⟩,⟨⟨Z982,(R Z6168 u64 64),Z982,Z982⟩,⟨(R Z1975 u98 98),Z7240,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z2995 u124 124),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5245,Z139,Z139⟩,⟨Z1350,Z6430,Z1350,Z1350⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z7769 u44 44),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3339⟩,⟨⟨(R Z480 u12 12),Z5476,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1502 29),Z6608,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2548,Z3644⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6034,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6857,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u39 Z2807 39),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u24 Z1098 24),Z6214,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2041,(R Z7363 u44 44),Z2041,Z2041⟩,Z3043,(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5061,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),(R Z6266 u44 44),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7547 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z247,(R (R Z5328 u20 20) u84 84),Z247,Z247⟩,⟨Z1394,Z6518,Z1394,Z1394⟩,⟨(R u109 Z2361 109),(R Z7819 u44 44),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3452⟩,⟨⟨Z528,Z5772,Z528,Z528⟩,⟨(R u29 Z1554 29),(R Z6648 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2604 113),Z3756⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z6086,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1863,(R Z7016 u44 44),Z1863,Z1863⟩,(R u120 Z2887 120),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5109,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z6368,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7705 u44 44),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z295 u72 72),(R (R Z5371 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1420 60),(R Z6554 u98 98),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3498⟩,⟨⟨Z551,Z5968,Z551,Z551⟩,⟨(R u93 Z1594 93),Z6680,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6138,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1936,(R Z7145 u44 44),Z1936,Z1936⟩,(R u60 Z2959 60),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5207 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,(R Z6400 u64 64),Z1323,Z1323⟩,⟨Z2269,(R Z7746 u98 98),Z2269,Z2269⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5417 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z6586,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z6008,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1765,Z6798,Z1765,Z1765⟩,(R u120 Z2774 120),Z3875⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6184,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u39 Z1987 39),(R Z7265 u44 44),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2999,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5266,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1354,Z6438,Z1354,Z1354⟩,⟨(R u109 Z2316 109),(R Z7777 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨(R u76 Z489 76),Z5525,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1506 29),Z6616,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2553 113),Z3675⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6048,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1822,(R Z6866 u44 44),Z1822,Z1822⟩,(R u120 Z2818 120),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u24 Z1108 24),Z6222,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u120 Z2070 120),(R Z7379 u44 44),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3047 u124 124),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5073 u20 20) u84 84),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1192,Z6274,Z1192,Z1192⟩,⟨Z2178,(R Z7565 u64 64),Z2178,Z2178⟩,Z3158⟩,⟨⟨Z265,(R (R Z5342 u20 20) u84 84),Z265,Z265⟩,⟨Z1402,Z6526,Z1402,Z1402⟩,⟨(R u109 Z2365 109),(R Z7823 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3458⟩,⟨⟨(R Z536 u12 12),Z5879,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),Z6656,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2614 113),Z3762⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6094,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1867 u98 98),(R Z7026 u64 64),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u120 (R Z2891 u88 88) 120),(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R Z6376 u44 44),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R Z7714 u44 44),Z2223,Z2223⟩,Z3258⟩,⟨⟨(R Z299 u72 72),(R (R Z5377 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u76 Z1445 76),(R Z6562 u98 98),(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2478,Z3505⟩,⟨⟨Z557,Z5980,Z557,Z557⟩,⟨(R (R Z1629 u16 16) u64 64),Z6684,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2751,Z3823⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6150,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1946 u46 46),(R Z7154 u44 44),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2979,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5215,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1337,Z6414,Z1337,Z1337⟩,⟨(R u76 Z2275 76),(R (R Z7750 u44 44) u98 98),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3320⟩,⟨⟨(R u1 Z420 1),Z5432,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),Z6594,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2524 49),Z3619⟩,⟨⟨(R u76 Z607 76),Z6016,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1789 u33 33),(R Z6842 u98 98),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2778,Z3879⟩,⟨⟨(R u93 Z1076 93),Z6198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1996 39),(R Z7274 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u60 Z3009 60),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5301,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1358,(R Z6448 u64 64),Z1358,Z1358⟩,⟨(R u109 Z2320 109),(R Z7786 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨(R u76 Z498 76),Z5541,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1510 29),Z6624,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2575,Z3691⟩,⟨⟨(R u80 Z708 80),Z6060,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1830,Z6875,Z1830,Z1830⟩,Z2831,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1138,(R Z6230 u64 64),Z1138,Z1138⟩,⟨(R u45 Z2084 45),Z7390,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3051,(R (R Z4866 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4887 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),Z6252,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R Z7539 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5316 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,Z6504,Z1368,Z1368⟩,⟨(R u109 Z2325 109),(R Z7800 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨Z503,Z5618,Z503,Z503⟩,⟨(R u93 Z1532 93),(R Z6634 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2587 49),Z3716⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6070,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1850,(R Z6952 u44 44),Z1850,Z1850⟩,(R u120 Z2871 120),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5086 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),(R Z6292 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2187 u98 98),(R Z7613 u44 44),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3205⟩,⟨⟨Z282,(R (R Z5353 u20 20) u84 84),Z282,Z282⟩,⟨Z1409,(R Z6540 u98 98),Z1409,Z1409⟩,⟨(R u109 Z2421 109),(R (R Z7832 u44 44) u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩,⟨⟨(R u76 Z543 76),Z5954,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1580 93),Z6666,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2651 u20 20) u56 56),Z3773⟩,⟨⟨(R Z908 u17 17),Z6118,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7087,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2933 113),(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5194 u20 20) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1304 u81 81),Z6386,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2235,(R Z7731 u64 64),Z2235,Z2235⟩,(R u120 Z3292 120)⟩,⟨⟨(R u39 Z320 39),(R (R Z5388 u20 20) u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1483 29),Z6572,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2490 49),Z3550⟩,⟨⟨(R u76 Z595 76),Z5994,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1730,Z6694,Z1730,Z1730⟩,(R u120 Z2764 120),Z3860⟩,⟨⟨Z979,Z6162,Z979,Z979⟩,⟨(R Z1972 u98 98),Z7207,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2992,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5228,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R Z6424 u44 44),Z1347,Z1347⟩,⟨(R u76 Z2286 76),(R (R Z7758 u64 64) u98 98),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3333⟩,⟨⟨Z465,Z5462,Z465,Z465⟩,⟨(R u93 Z1499 93),(R Z6603 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨(R u76 Z615 76),(R Z6026 u64 64),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6850,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u39 Z2801 39),Z3886⟩,⟨⟨(R Z1091 u81 81),(R Z6208 u44 44),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u39 Z2031 39),Z7312,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3038,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5057 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1148,Z6260,Z1148,Z1148⟩,⟨(R Z2133 u97 97),Z7543,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z233 65),(R (R Z5321 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z6512,Z1383,Z1383⟩,⟨(R u109 Z2357 109),(R Z7807 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3427⟩,⟨⟨Z512,Z5707,Z512,Z512⟩,⟨(R u93 Z1536 93),(R Z6642 u44 44),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2591 49),Z3737⟩,⟨⟨Z776,Z6080,Z776,Z776⟩,⟨Z1854,(R Z7002 u44 44),Z1854,Z1854⟩,(R u120 Z2878 120),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5101,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z6362 u98 98),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2204,(R Z7629 u64 64),Z2204,Z2204⟩,Z3209⟩,⟨⟨Z292,(R (R Z5362 u20 20) u84 84),Z292,Z292⟩,⟨Z1413,(R Z6548 u98 98),Z1413,Z1413⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R Z7848 u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,Z3491⟩,⟨⟨(R u76 Z547 76),Z5962,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1591 93),Z6674,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2682 49),Z3794⟩,⟨⟨Z929,(R Z6132 u98 98),Z929,Z929⟩,⟨(R u109 Z1917 109),(R (R Z7130 u44 44) u98 98),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2947 60),(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5199 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1317,Z6394,Z1317,Z1317⟩,⟨Z2239,(R (R Z7740 u64 64) u98 98),Z2239,Z2239⟩,(R u120 Z3299 120)⟩,⟨⟨(R Z347 u72 72),(R (R Z5403 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1487 93),Z6580,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3589⟩,⟨⟨(R u76 Z600 76),(R Z6002 u44 44),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1735 u33 33),(R Z6706 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u120 Z2771 120),Z3868⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6178,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1976 u98 98),(R Z7241 u44 44),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R Z2996 u124 124),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5256,Z141,Z141⟩,⟨Z1351,Z6432,Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z7770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341⟩,⟨⟨(R Z483 u12 12),Z5479,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z6610,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2549 113),Z3647⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6036,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1818,Z6861,Z1818,Z1818⟩,(R Z2809 u56 56),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u24 Z1099 24),Z6216,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7370 u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3044,(R (R Z4849 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5066,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z6268 u44 44),Z1167,Z1167⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7551 u44 44) u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z255,(R (R Z5330 u20 20) u84 84),Z255,Z255⟩,⟨Z1395,Z6520,Z1395,Z1395⟩,⟨(R u109 Z2362 109),(R Z7820 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3454⟩,⟨⟨Z531,Z5852,Z531,Z531⟩,⟨(R u29 Z1555 29),(R (R Z6650 u44 44) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),Z3758⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z6088,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1864,(R Z7017 u44 44),Z1864,Z1864⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5131,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z6370,Z1254,Z1254⟩,⟨(R (R Z2214 u44 44) u47 47),Z7709,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z296 u72 72),(R (R Z5373 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u60 Z1426 60),(R Z6556 u98 98),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3500⟩,⟨⟨Z554,Z5974,Z554,Z554⟩,⟨(R u93 Z1595 93),Z6681,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2731,Z3811⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z6142 u44 44),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1937,(R Z7151 u64 64),Z1937,Z1937⟩,(R u60 Z2962 60),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,Z6408,Z1327,Z1327⟩,⟨Z2270,(R (R Z7747 u64 64) u98 98),Z2270,Z2270⟩,Z3317⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5419,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z6588,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3614⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z6010,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u39 Z1770 39),(R Z6839 u98 98),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u120 Z2775 120),Z3876⟩,⟨⟨(R Z988 u81 81),Z6192,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u39 Z1989 39),Z7269,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u60 Z3000 60),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5267,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1355,Z6440,Z1355,Z1355⟩,⟨(R u109 Z2317 109),(R Z7778 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3355⟩,⟨⟨Z495,Z5526,Z495,Z495⟩,⟨(R u29 Z1507 29),Z6618,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2555 113),Z3680⟩,⟨⟨Z671,Z6050,Z671,Z671⟩,⟨Z1824,(R (R Z6868 u44 44) u64 64),Z1824,Z1824⟩,(R u120 Z2820 120),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u24 Z1111 24),Z6224,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u120 Z2073 120),(R Z7380 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z3048 u124 124),(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5074 u20 20) u84 84),Z35,Z35⟩,⟨Z1193,Z6276,Z1193,Z1193⟩,⟨(R Z2183 u98 98),(R Z7581 u44 44),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z267,(R (R Z5343 u20 20) u84 84),Z267,Z267⟩,⟨Z1404,(R Z6532 u64 64),Z1404,Z1404⟩,⟨Z2381,(R Z7825 u44 44),Z2381,Z2381⟩,Z3460⟩,⟨⟨(R Z537 u12 12),Z5910,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1566 29),Z6658,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2615 113),Z3763⟩,⟨⟨Z902,(R Z6098 u64 64),Z902,Z902⟩,⟨(R Z1868 u98 98),Z7028,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u120 (R Z2892 u88 88) 120),(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5147,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),Z6378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z7715 u44 44),Z2224,Z2224⟩,Z3259⟩,⟨⟨Z300,(R (R Z5380 u20 20) u84 84),Z300,Z300⟩,⟨(R u76 Z1451 76),(R Z6564 u98 98),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u80 Z2479 80),Z3506⟩,⟨⟨Z558,Z5986,Z558,Z558⟩,⟨(R u80 Z1651 80),(R Z6686 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2754,Z3825⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6152,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1948 u46 46),(R (R Z7157 u44 44) u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2982,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6416,Z1341,Z1341⟩,⟨(R u76 Z2277 76),(R (R Z7751 u44 44) u98 98),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3323⟩,⟨⟨(R u1 Z421 1),Z5433,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1495 93),Z6596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2525 49),Z3620⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6018,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1799,(R Z6846 u98 98),Z1799,Z1799⟩,Z2779,Z3880⟩,⟨⟨(R u93 Z1077 93),Z6200,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7275 u44 44),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z3011,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5312,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1359,(R Z6494 u98 98),Z1359,Z1359⟩,⟨(R u109 Z2321 109),Z7789,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u76 Z499 76),Z5553,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1527 93),(R Z6626 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2576 49),Z3707⟩,⟨⟨Z722,(R Z6062 u98 98),Z722,Z722⟩,⟨Z1831,Z6876,Z1831,Z1831⟩,(R Z2839 u103 103),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1139,(R Z6232 u64 64),Z1139,Z1139⟩,⟨(R u45 Z2089 45),Z7493,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z3054 60),(R (R Z4867 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4888 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1145 u88 88),(R Z6254 u98 98),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),Z7540,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5317 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R Z6506 u44 44),Z1369,Z1369⟩,⟨(R u109 Z2326 109),(R Z7801 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨Z504,Z5623,Z504,Z504⟩,⟨(R u93 Z1533 93),(R Z6636 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),Z3719⟩,⟨⟨(R u80 Z755 80),Z6072,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1851,Z6956,Z1851,Z1851⟩,(R u120 Z2872 120),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5090,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),Z6350,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2188 u98 98),(R Z7614 u44 44),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3206⟩,⟨⟨Z283,(R (R Z5354 u20 20) u84 84),Z283,Z283⟩,⟨Z1410,(R (R Z6542 u44 44) u98 98),Z1410,Z1410⟩,⟨(R u109 Z2424 109),Z7835,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3467⟩,⟨⟨(R u76 Z544 76),Z5956,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1581 93),Z6668,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2660 120),Z3774⟩,⟨⟨Z926,Z6120,Z926,Z926⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7100 u44 44),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u113 Z2934 113),(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5196 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z6388,Z1307,Z1307⟩,⟨Z2236,(R Z7733 u98 98),Z2236,Z2236⟩,Z3293⟩,⟨⟨(R Z321 u8 8),(R (R Z5389 u20 20) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1484 93),(R Z6574 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3555⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5996,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1732,Z6696,Z1732,Z1732⟩,Z2768,Z3861⟩,⟨⟨Z980,Z6164,Z980,Z980⟩,⟨(R Z1973 u98 98),(R Z7208 u44 44),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z2993 u124 124),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5234,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,Z6426,Z1348,Z1348⟩,⟨(R Z2289 u124 124),(R Z7760 u98 98),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3335⟩,⟨⟨Z466,Z5464,Z466,Z466⟩,⟨Z1500,(R Z6604 u44 44),Z1500,Z1500⟩,(R u49 Z2531 49),Z3641⟩,⟨⟨Z618,(R Z6028 u64 64),Z618,Z618⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6855 u64 64),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u39 Z2803 39),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z1095,Z6210,Z1095,Z1095⟩,⟨(R u39 Z2032 39),(R Z7346 u44 44),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3041,(R (R Z4844 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1154 24),Z6262,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z7544,Z2136,Z2136⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u65 Z239 65),(R (R Z5325 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,Z6514,Z1388,Z1388⟩,⟨(R u109 Z2358 109),Z7810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3428⟩,⟨⟨Z524,Z5752,Z524,Z524⟩,⟨Z1552,(R Z6644 u44 44),Z1552,Z1552⟩,(R u113 Z2602 113),Z3738⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z6082,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1861,(R Z7009 u44 44),Z1861,Z1861⟩,(R u120 Z2880 120),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z6364 u98 98),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2209,(R (R Z7690 u44 44) u98 98),Z2209,Z2209⟩,Z3211⟩,⟨⟨Z293,(R (R Z5363 u20 20) u84 84),Z293,Z293⟩,⟨Z1414,(R Z6550 u98 98),Z1414,Z1414⟩,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z3495⟩,⟨⟨(R u76 Z548 76),Z5964,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1592 93),Z6676,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2708 113),Z3795⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6134,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7138 u44 44),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2952,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5202 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z6396,Z1321,Z1321⟩,⟨Z2240,(R (R Z7741 u44 44) u98 98),Z2240,Z2240⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5407 u20 20) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1488 93),Z6582,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2511 113),Z3591⟩,⟨⟨(R u76 Z601 76),(R Z6004 u44 44),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1736 u33 33),(R Z6708 u64 64),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u120 Z2772 120),Z3873⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6180,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u39 Z1983 39),(R (R Z7250 u44 44) u98 98),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2997,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5257,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1352,Z6434,Z1352,Z1352⟩,⟨(R u109 Z2314 109),(R Z7775 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨(R u76 Z486 76),Z5480,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1504 29),Z6612,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2550 113),Z3649⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6038,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1819,(R Z6862 u64 64),Z1819,Z1819⟩,(R u120 Z2815 120),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1105,Z6218,Z1105,Z1105⟩,⟨Z2067,(R Z7376 u64 64),Z2067,Z2067⟩,Z3045,(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5071,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,Z6270,Z1186,Z1186⟩,⟨Z2165,Z7558,Z2165,Z2165⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z256,(R (R Z5334 u20 20) u84 84),Z256,Z256⟩,⟨Z1396,Z6522,Z1396,Z1396⟩,⟨(R u109 Z2363 109),(R Z7821 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3455⟩,⟨⟨(R Z533 u12 12),Z5856,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z6652 u44 44) u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113),Z3759⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z6090,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1865 u98 98),(R Z7019 u44 44),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u120 (R Z2889 u88 88) 120),(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5136,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),Z6372,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R Z7711 u64 64),Z2217,Z2217⟩,Z3242⟩,⟨⟨(R Z297 u72 72),(R (R Z5375 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1440,(R Z6558 u98 98),Z1440,Z1440⟩,(R u80 Z2476 80),Z3501⟩,⟨⟨Z555,Z5976,Z555,Z555⟩,⟨Z1606,Z6682,Z1606,Z1606⟩,Z2734,Z3813⟩,⟨⟨(R Z934 u81 81),Z6146,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1940,(R Z7152 u44 44),Z1940,Z1940⟩,Z2965,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z6410 u98 98),Z1330,Z1330⟩,⟨(R u76 Z2272 76),(R (R Z7748 u44 44) u98 98),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3318⟩,⟨⟨(R Z352 u103 103),Z5422,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),Z6590,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2522,Z3615⟩,⟨⟨(R u76 Z605 76),Z6012,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u39 Z1782 39),(R Z6840 u98 98),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u120 Z2776 120),Z3877⟩,⟨⟨Z1042,(R Z6194 u98 98),Z1042,Z1042⟩,⟨(R u39 Z1990 39),(R Z7272 u44 44),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u60 Z3005 60),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5278,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1356,Z6442,Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R Z7779 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3357⟩,⟨⟨(R u76 Z496 76),Z5531,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1508 29),Z6620,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),Z3682⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6052,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1825,Z6872,Z1825,Z1825⟩,(R u120 Z2822 120),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1114,Z6226,Z1114,Z1114⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7381 u44 44),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z3049 u124 124),(R (R Z4859 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5076 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),Z6278,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2184 u98 98),(R (R Z7590 u44 44) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z268 u8 8),(R (R Z5345 u20 20) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1406,(R Z6534 u98 98),Z1406,Z1406⟩,⟨(R u109 Z2409 109),(R (R Z7826 u44 44) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3462⟩,⟨⟨(R u76 Z539 76),Z5935,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1567 29),Z6660,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z3764⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6106,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1869,Z7029,Z1869,Z1869⟩,(R u49 Z2895 49),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5148,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R Z7716 u44 44),Z2225,Z2225⟩,Z3260⟩,⟨⟨Z314,(R (R Z5381 u20 20) u84 84),Z314,Z314⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z6566 u64 64) u98 98),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u80 Z2480 80),Z3545⟩,⟨⟨Z564,Z5988,Z564,Z564⟩,⟨(R Z1654 u88 88),(R Z6688 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2757 u56 56),Z3830⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6154,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1954,Z7165,Z1954,Z1954⟩,Z2989,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5221,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,Z6418,Z1342,Z1342⟩,⟨Z2279,(R (R Z7752 u44 44) u98 98),Z2279,Z2279⟩,Z3325⟩,⟨⟨(R u65 Z446 65),Z5434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1496 93),(R Z6598 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2526 49),Z3632⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z6020,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1800,(R (R Z6847 u64 64) u98 98),Z1800,Z1800⟩,Z2780,Z3881⟩,⟨⟨(R u93 Z1082 93),Z6202,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z7277 u44 44) u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,Z3015,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1360,(R Z6496 u98 98),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z7797 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨(R u76 Z500 76),Z5596,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1528 93),(R Z6628 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2577 49),Z3708⟩,⟨⟨Z724,(R Z6064 u98 98),Z724,Z724⟩,⟨Z1834,(R Z6882 u64 64),Z1834,Z1834⟩,(R u120 Z2867 120),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨Z1140,Z6238,Z1140,Z1140⟩,⟨(R u45 Z2090 45),Z7514,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 Z3056 60),(R (R Z4869 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4897 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1146,(R Z6256 u98 98),Z1146,Z1146⟩,⟨(R u109 Z2121 109),Z7541,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3105⟩,⟨⟨(R u65 Z227 65),(R (R Z5318 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,(R Z6508 u44 44),Z1370,Z1370⟩,⟨(R u109 Z2328 109),(R (R Z7802 u44 44) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3422⟩,⟨⟨Z505,Z5652,Z505,Z505⟩,⟨(R u93 Z1534 93),(R Z6638 u44 44),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2589 49),Z3733⟩,⟨⟨(R u80 Z758 80),(R Z6074 u44 44),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1852,Z6989,Z1852,Z1852⟩,(R u120 Z2874 120),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5093,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z6352,Z1200,Z1200⟩,⟨Z2189,(R (R Z7617 u44 44) u64 64),Z2189,Z2189⟩,Z3207⟩,⟨⟨Z290,(R (R Z5356 u20 20) u84 84),Z290,Z290⟩,⟨Z1411,(R (R Z6544 u44 44) u98 98),Z1411,Z1411⟩,⟨(R Z2433 u103 103),Z7844,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3488⟩,⟨⟨(R u76 Z545 76),Z5958,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1583 93),(R Z6670 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u120 Z2666 120),Z3778⟩,⟨⟨Z927,Z6128,Z927,Z927⟩,⟨(R u109 Z1905 109),(R Z7106 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2942,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5197 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1310,Z6390,Z1310,Z1310⟩,⟨Z2237,(R (R Z7734 u44 44) u98 98),Z2237,Z2237⟩,Z3294⟩,⟨⟨Z340,(R (R Z5401 u20 20) u84 84),Z340,Z340⟩,⟨(R u93 Z1485 93),(R Z6576 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3566⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5998,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1733 u33 33),(R Z6700 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2769,Z3864⟩,⟨⟨Z981,(R Z6166 u64 64),Z981,Z981⟩,⟨Z1974,(R Z7220 u44 44),Z1974,Z1974⟩,(R Z2994 u124 124),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5238,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,Z6428,Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R Z7761 u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3337⟩,⟨⟨Z478,Z5474,Z478,Z478⟩,⟨(R u29 Z1501 29),Z6606,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6030,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1815 u97 97),(R Z6856 u44 44),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u39 Z2804 39),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84)⟩,⟨⟨(R u24 Z1096 24),Z6212,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u39 Z2035 39),(R (R Z7355 u44 44) u98 98),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3042,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5059,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1155 24),Z6264,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2156,(R Z7545 u64 64),Z2156,Z2156⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z244,(R (R Z5326 u20 20) u84 84),Z244,Z244⟩,⟨Z1391,Z6516,Z1391,Z1391⟩,⟨(R u109 Z2360 109),(R Z7818 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨Z525,Z5754,Z525,Z525⟩,⟨Z1553,(R Z6646 u44 44),Z1553,Z1553⟩,(R u113 Z2603 113),Z3741⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6084,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1862,Z7011,Z1862,Z1862⟩,(R u120 Z2883 120),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5106,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z6366,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7698 u44 44),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z5366 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u60 Z1417 60),(R Z6552 u98 98),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z3496⟩,⟨⟨Z550,Z5966,Z550,Z550⟩,⟨(R u93 Z1593 93),Z6678,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2713 113),Z3799⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6136,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1924,(R Z7144 u64 64),Z1924,Z1924⟩,(R u60 Z2958 60),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5206 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,(R Z6398 u64 64),Z1322,Z1322⟩,⟨Z2241,(R Z7742 u98 98),Z2241,Z2241⟩,(R u120 Z3305 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5411 u20 20) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z6584,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3596⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z6006,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1737 u33 33),(R Z6712 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u120 Z2773 120),Z3874⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6182,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u39 Z1984 39),(R Z7258 u44 44),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2998 u124 124),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5261,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1353,Z6436,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R Z7776 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨(R u76 Z488 76),Z5521,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1505 29),Z6614,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2552 113),Z3651⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6046,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1821,(R Z6863 u44 44),Z1821,Z1821⟩,(R u120 Z2817 120),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u24 Z1107 24),Z6220,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u120 Z2068 120),(R Z7378 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3046 u124 124),(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1187,Z6272,Z1187,Z1187⟩,⟨Z2174,Z7559,Z2174,Z2174⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z264,(R (R Z5339 u20 20) u84 84),Z264,Z264⟩,⟨Z1401,Z6524,Z1401,Z1401⟩,⟨(R u109 Z2364 109),(R (R Z7822 u44 44) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3456⟩,⟨⟨(R Z535 u12 12),Z5875,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1557 29),Z6654,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2613 113),Z3760⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6092,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1866 u98 98),(R (R Z7021 u44 44) u64 64),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u120 (R Z2890 u88 88) 120),(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5137,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1278 u17 17),(R Z6374 u44 44),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2220,(R Z7712 u44 44),Z2220,Z2220⟩,Z3243⟩,⟨⟨Z298,(R (R Z5376 u20 20) u84 84),Z298,Z298⟩,⟨(R u76 Z1442 76),(R Z6560 u98 98),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u80 Z2477 80),Z3503⟩,⟨⟨Z556,Z5978,Z556,Z556⟩,⟨(R u24 Z1611 24),Z6683,(R u24 Z1611 24),(R u24 Z1611 24)⟩,Z2742,Z3818⟩,⟨⟨Z936,Z6148,Z936,Z936⟩,⟨Z1943,(R Z7153 u44 44),Z1943,Z1943⟩,Z2978,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R Z6412 u98 98),Z1335,Z1335⟩,⟨Z2273,(R (R Z7749 u44 44) u98 98),Z2273,Z2273⟩,Z3319⟩,⟨⟨(R u1 Z408 1),Z5425,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z6592,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2523 49),Z3618⟩,⟨⟨(R u76 Z606 76),Z6014,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u39 Z1783 39),(R (R Z6841 u44 44) u98 98),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2777,Z3878⟩,⟨⟨(R u93 Z1070 93),(R Z6196 u98 98),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1993 39),(R Z7273 u44 44),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u60 Z3006 60),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5283,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1357,Z6444,Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R (R Z7781 u44 44) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨(R u76 Z497 76),Z5536,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1509 29),Z6622,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2574 u98 98),Z3684⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6058,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1828,(R Z6873 u64 64),Z1828,Z1828⟩,Z2828,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1127,Z6228,Z1127,Z1127⟩,⟨Z2083,(R (R Z7382 u44 44) u64 64),Z2083,Z2083⟩,(R Z3050 u124 124),(R (R Z4861 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5078 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z6280,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2185,(R Z7605 u44 44),Z2185,Z2185⟩,Z3195⟩,⟨⟨(R Z270 u8 8),(R (R Z5350 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1407,(R Z6536 u98 98),Z1407,Z1407⟩,⟨(R u109 Z2411 109),(R Z7830 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3463⟩,⟨⟨(R u76 Z541 76),Z5939,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1568 29),Z6662,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6108,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1870 u98 98),(R Z7046 u44 44),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2916,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨Z88,Z5192,Z88,Z88⟩,⟨(R u93 Z1292 93),Z6382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R (R Z7717 u44 44) u64 64),Z2229,Z2229⟩,Z3261⟩,⟨⟨(R u39 Z315 39),(R (R Z5383 u20 20) u84 84),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1468 29),(R (R Z6568 u64 64) u98 98),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u80 Z2481 80),Z3546⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5990 u98 98),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1723,Z6690,Z1723,Z1723⟩,(R u120 Z2762 120),Z3833⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6156,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1966,(R Z7169 u64 64),Z1966,Z1966⟩,Z2990,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5223,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z6420,Z1343,Z1343⟩,⟨(R u76 Z2281 76),(R (R (R Z7753 u44 44) u64 64) u98 98),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3328⟩,⟨⟨Z455,Z5436,Z455,Z455⟩,⟨(R u93 Z1497 93),(R Z6600 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2528 49),Z3633⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z6022,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1811,Z6848,Z1811,Z1811⟩,Z2785,Z3882⟩,⟨⟨(R u93 Z1083 93),Z6204,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z7285,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z3018,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R Z5314 u20 20) u84 84),Z194,Z194⟩,⟨Z1363,Z6500,Z1363,Z1363⟩,⟨(R u109 Z2323 109),(R Z7798 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3382⟩,⟨⟨(R u76 Z501 76),Z5606,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1530 93),(R Z6630 u44 44),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2578 49),Z3710⟩,⟨⟨Z741,Z6066,Z741,Z741⟩,⟨Z1837,(R Z6910 u44 44),Z1837,Z1837⟩,(R u120 Z2868 120),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z1142 u88 88),Z6240,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2096 45),(R Z7523 u98 98),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u60 Z3061 60),(R (R Z4874 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27803 ok27803)
