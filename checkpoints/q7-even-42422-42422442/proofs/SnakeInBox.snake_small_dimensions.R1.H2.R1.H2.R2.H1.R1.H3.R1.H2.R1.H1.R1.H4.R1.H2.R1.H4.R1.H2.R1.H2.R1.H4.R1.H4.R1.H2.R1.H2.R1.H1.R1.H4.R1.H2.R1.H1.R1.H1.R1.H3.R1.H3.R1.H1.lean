import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765730346996776988) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 1130533264412213352) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449665551) (lf 8781695123058330501190) (lf 7449665551) (lf 7449665551)) (lf 17248985321)) (node (node (lf 10268778631) (lf 891797947497889800) (lf 10268778631) (lf 10268778631)) (node (lf 134702859460757) (lf 90169483231246) (lf 134702859460757) (lf 134702859460757)) (lf 1827019) (lf 3195149)) (node (node (lf 117110136348821) (lf 1130500273559961622) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 936845484885409824) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3490145)) (node (node (lf 1315106069726666756) (lf 1062946276330831899) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 14295801989) (lf 127554489745446) (lf 14295801989) (lf 14295801989)) (lf 140203773452463) (lf 98967589650476))) (node (node (node (lf 2483101701) (lf 100067235512366) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 81372987424776) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 134156257230956) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 9887652997285959254020) (lf 792718755963994124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 100617327796375) (lf 1062930883167911956) (lf 100617327796375) (lf 100617327796375)) (lf 15101305045) (lf 3309861)) (node (node (lf 118209782145171) (lf 96767425511456) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 1071971067906097184) (lf 8389107757) (lf 8389107757)) (lf 15369543845) (lf 3449251)) (node (node (lf 12282355879) (lf 1071957876786708536) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 134152230699056) (lf 57729796874311) (lf 57729796874311)) (lf 7047094321) (lf 138550545711156))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 108860778528776) (lf 3288719405) (lf 3288719405)) (lf 9003002017000365523092) (lf 115457101795695841518534718)) (node (node (lf 11678113926) (lf 698140415144149006) (lf 11678113926) (lf 11678113926)) (node (lf 106115288719541) (lf 828744798566613014) (lf 106115288719541) (lf 106115288719541)) (lf 1040479) (lf 3277113)) (node (node (lf 31338296188949) (lf 1044925283906158628) (lf 31338296188949) (lf 31338296188949)) (node (lf 8523341879) (lf 7231952429390097743908) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3539327)) (node (node (lf 15637880999) (lf 140754334285892) (lf 15637880999) (lf 15637880999)) (node (lf 1044949476249747652) (lf 129754720993336) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662517) (lf 139654889193596))) (node (node (node (lf 13355786375) (lf 7822284278442500816950) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 7305793435686459179020) (lf 31339638579237) (lf 31339638579237)) (lf 1108007568553951382) (lf 17248821441)) (node (node (lf 83417800140907063963435012) (lf 1130534357884059662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 8707745990788493377558) (lf 12953526425) (lf 12953526425)) (lf 1153045214564942032) (lf 3342661)) (node (node (lf 18143888187405) (lf 1130534359494672422) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806208974138999439392) (lf 17181212708) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 1941613) (lf 105563585773596)) (node (node (lf 1044936280432214152) (lf 1044949473161969744) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14832771269) (lf 17181474884) (lf 14832771269) (lf 14832771269)) (lf 16577880279) (lf 9371729699350954491928)))) (node (node (node (node (lf 155659) (lf 9298113862040845713436) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 1108013062084804712) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879407022094) (lf 1153052359779008582) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 140753999134952)) (node (node (lf 110511187370117) (lf 1044920334828765192) (lf 110511187370117) (lf 110511187370117)) (node (lf 9002857885867424759956) (lf 1153022669206519822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056403) (lf 3195157)) (node (node (lf 7822230218758660702340) (lf 1130512368188047382) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 1071953475719790624) (lf 2056363) (lf 2056363)) (lf 7852564549) (lf 3211625)) (node (node (lf 15369347237) (lf 1098975073886666779) (lf 15369347237) (lf 15369347237)) (node (lf 6912811079) (lf 101166881374256) (lf 6912811079) (lf 6912811079)) (lf 139654017663150) (lf 116559775957036))) (node (node (node (lf 4630618117) (lf 139649654702126) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 82472499068936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 17181818990) (lf 1744981) (lf 1744981)) (lf 14020088513050138345532)) (node (node (lf 11610988683) (lf 1130512367516958732) (lf 11610988683) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 8560027921910960783380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810645) (lf 3227943)) (node (node (lf 963870386017198226) (lf 114359611818016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953559197) (lf 16375513120) (lf 12953559197) (lf 12953559197)) (lf 7047274567) (lf 3391869)) (node (node (lf 15503646887) (lf 1130512371275055172) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 7305793459875714990136) (lf 44535120437257) (lf 44535120437257)) (lf 7986913395) (lf 116560447045686))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783085) (lf 127552476479496) (lf 106114751783085) (lf 106114751783085)) (lf 12618104422856248672326) (lf 9445881521099734106302)) (node (node (lf 10134659219) (lf 792718756098211854) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7231862349700968775702) (lf 12953526455) (lf 12953526455)) (lf 139653010940118) (lf 3522875)) (node (node (lf 101715094462601) (lf 882796796832153638) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114341567) (lf 1153022670682914852) (lf 17114341567) (lf 17114341567)) (lf 9076870068535266164902) (lf 95667712540696)) (node (node (lf 15637815461) (lf 16845946950) (lf 15637815461) (lf 15637815461)) (node (lf 1044949476249747592) (lf 108864805060676) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16980549813) (lf 9297861658262689251352))) (node (node (node (lf 11208417415) (lf 9371846814931498893376) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 129751768203276) (lf 31339638464533) (lf 31339638464533)) (lf 761939) (lf 3219847)) (node (node (lf 117108257235091) (lf 891797948303196180) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 8707754997987748134934) (lf 516157) (lf 516157)) (lf 942181) (lf 3490127)) (node (node (lf 846763051944411276) (lf 140748629696550) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 1153022670817132582) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15906726061) (lf 1409068)) (node (node (lf 15772000427) (lf 1107999867945271376) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 1153051260133146692) (lf 15906611397) (lf 15906611397)) (lf 17114783927) (lf 95667980976156)))) (node (node (node (node (lf 1204357) (lf 100067101294636) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1130537662861443182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794705) (lf 135253889826896) (lf 794705) (lf 794705)) (lf 140753999036600)) (node (node (lf 1138699) (lf 1130534357481406472) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 127552879132686) (lf 1499191) (lf 1499191)) (lf 9224371956932425629850) (lf 3375389)) (node (node (lf 30238247673875) (lf 1044920335768289302) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362575925) (lf 13153894432) (lf 4362575925) (lf 4362575925)) (lf 16443580645) (lf 3375473)) (node (node (lf 125906229436549) (lf 882806692436803640) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661167575174) (lf 108863462883376) (lf 117661167575174) (lf 117661167575174)) (lf 7449976913) (lf 100067235512366))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 1153011673687425032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 117112149942421) (lf 9445872513900345000124)) (node (node (lf 11611119757) (lf 1044920335097200652) (lf 11611119757) (lf 11611119757)) (node (lf 1515577) (lf 1153022669609173012) (lf 1515577) (lf 1515577)) (lf 1810589) (lf 3375405)) (node (node (lf 1253401) (lf 17181138976) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 1071984262045827104) (lf 16980091061) (lf 16980091061)) (lf 7986798631) (lf 3506557)) (node (node (lf 1035927981531652230) (lf 16845930564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 9076680890955053170744) (lf 128106595147973) (lf 128106595147973)) (lf 16309182643) (lf 109964048269376))) (node (node (node (lf 2617368583) (lf 138553498501216) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 1153051256106614792) (lf 3691421747) (lf 3691421747)) (lf 135804116164807) (lf 141304359002337)) (node (node (lf 7748434236364146507923) (lf 1130511268139532302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 7231871356900223533078) (lf 1515703) (lf 1515703)) (lf 12986944728738600452128) (lf 3473729)) (node (node (lf 101165338640520) (lf 936839992360697894) (lf 101165338640520) (lf 101165338640520)) (node (lf 1144019871287656622) (lf 108862657576996) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1621353597059760200) (lf 116558433779736)) (node (node (lf 12416589961) (lf 1071965573368102982) (lf 12416589961) (lf 12416589961)) (node (lf 1663115) (lf 9076689904751377694788) (lf 1663115) (lf 1663115)) (lf 139104664330421) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 9372081013107238862932) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1153055654421626892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 680011) (lf 3449251)) (node (node (lf 86321931657349) (lf 1044920335634071572) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 127553416003606) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 3424599)) (node (node (lf 8117414155484147122316) (lf 891809493645049904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 8707745999584586399782) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16980484269) (lf 1572928)) (node (node (lf 1417261) (lf 16846258284) (lf 1417261) (lf 1417261)) (node (lf 990906280788394124) (lf 8707800060372300988486) (lf 990906280788394124) (lf 990906280788394124)) (lf 140204310421719) (lf 116558702215196)))) (node (node (node (node (lf 80273610948740) (lf 117659287601196) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709974640019669132) (lf 1152998479547695112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 134155988795496) (lf 1728595) (lf 1728595)) (lf 2072827)) (node (node (lf 7453250302387237781643) (lf 698140415009931276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 6789077440436839301140) (lf 65424767508519) (lf 65424767508519)) (lf 6510321693) (lf 3178789)) (node (node (lf 118207768879251) (lf 1130534358420930582) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 1071965570347876384) (lf 4094074925) (lf 4094074925)) (lf 15906676933) (lf 3195253)) (node (node (lf 1324114369164197927) (lf 936849887965347896) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1646665) (lf 1153030368069730352) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 100067638165556))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 1153018270757289992) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098999269653364932) (lf 14093884496544902529118)) (node (node (lf 1215997189164187654) (lf 1130537656284774412) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 35737953542169) (lf 127553281785876) (lf 35737953542169) (lf 35737953542169)) (lf 794719) (lf 3424565)) (node (node (lf 18143619768329) (lf 891802896575283236) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592311) (lf 91270471270436) (lf 4362592311) (lf 4362592311)) (lf 15638257863) (lf 3408255)) (node (node (lf 15637733541) (lf 1071964473856475204) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147913) (lf 8707755016679445807160) (lf 128106595147913) (lf 128106595147913)) (lf 13724936101522781667380) (lf 123159530176596))) (node (node (node (lf 4765048839) (lf 9371765740242601426990) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 90169349013516) (lf 12282388627) (lf 12282388627)) (lf 135804653068439) (lf 141304358772929)) (node (node (lf 29139004497941) (lf 10403037198) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 101165136543766) (lf 12953526453) (lf 12953526453)) (lf 141302345474257) (lf 3178821)) (node (node (lf 1286299) (lf 1044926383417786406) (lf 1286299) (lf 1286299)) (node (lf 11806208975238779568176) (lf 114360215797796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1908937) (lf 94568469331996)) (node (node (lf 1044936280432230564) (lf 140750777180230) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027415693) (lf 129755526299716) (lf 14027415693) (lf 14027415693)) (lf 13798732086116386258998) (lf 139648178307096))) (node (node (node (lf 1188989884648439812) (lf 1130494775062216712) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 936826793187606542) (lf 101716973625493) (lf 101716973625493)) (lf 1810635) (lf 3178761)) (node (node (lf 117108257235077) (lf 1130538756333289492) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564851) (lf 828752495148040224) (lf 1564851) (lf 1564851)) (lf 133056612319460) (lf 3318163)) (node (node (lf 53330676293657) (lf 11812429872) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910847266820) (lf 8560181054193896308774) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8523735087) (lf 1835104)) (node (node (lf 59926672416805) (lf 16510050422) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747527) (lf 134153707094086) (lf 7449747527) (lf 7449747527)) (lf 16577896633) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 155653) (lf 7822284264148849655836) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651596) (lf 1071984265065775208) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879407054918) (lf 9003056051943247773766) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 17248985273)) (node (node (lf 110511187370119) (lf 936833943771676680) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702322458773) (lf 8560027918612425900046) (lf 134702322458773) (lf 134702322458773)) (lf 2056415) (lf 3244301)) (node (node (lf 6641530511650192507012) (lf 882790749182656534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466523) (lf 11811553312) (lf 1466523) (lf 1466523)) (lf 7047258149) (lf 3514795)) (node (node (lf 1315106070263537668) (lf 1130533260654116912) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1026937276696404100) (lf 129753513033766) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 139654017663206) (lf 100067101294636))) (node (node (node (lf 4630585349) (lf 105564793733166) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 6124994647185017716744) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 135255768875116) (lf 16309215443) (lf 16309215443)) (lf 14020088513050675347548)) (node (node (lf 1206988891270258692) (lf 882790748511567884) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015642742935) (lf 140747420729364) (lf 105015642742935) (lf 105015642742935)) (lf 1843421) (lf 3326245)) (node (node (lf 118209782145159) (lf 138000520839200) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 15570108448) (lf 8389107741) (lf 8389107741)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 11745419399) (lf 1130534360702631992) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 135251742343216) (lf 44535120453641) (lf 44535120453641)) (lf 1657385143260479568) (lf 139650057355316))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 8781541966586139164680) (lf 4362477615) (lf 4362477615)) (lf 1098999269653250196) (lf 141304358953199)) (node (node (lf 95667109314694) (lf 738675560569667598) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639157) (lf 10066591766) (lf 12416639157) (lf 12416639157)) (lf 15101321431) (lf 3359035)) (node (node (lf 31337759285257) (lf 1071946881670430756) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341871) (lf 7305739405685070168100) (lf 8523341871) (lf 8523341871)) (lf 16577781959) (lf 85772107743256)) (node (node (lf 15637733513) (lf 936857584546742342) (lf 15637733513) (lf 15637733513)) (node (lf 936859236700815496) (lf 130854232637496) (lf 936859236700815496) (lf 936859236700815496)) (lf 139104664576181) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 9371846809433940754486) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579221) (lf 107761535320076) (lf 31339638579221) (lf 31339638579221)) (lf 1108003719927611542) (lf 1157564759124213952)) (node (node (lf 83418980840614172431630340) (lf 1130538755930636302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581241) (lf 9076680872263355498518) (lf 1581241) (lf 1581241)) (lf 140752589668560) (lf 3162439)) (node (node (lf 85837127663781805736280084) (lf 1130537658029604902) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197744817) (lf 8781695104366632828964) (lf 141300197744817) (lf 141300197744817)) (lf 8389500973) (lf 116558702215196)) (node (node (lf 3154485291) (lf 1071971070926241872) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 8707908145663846449220) (lf 15906513093) (lf 15906513093)) (lf 16577880247) (lf 7822239225953552613400)))) (node (node (node (node (lf 1161938600137375748) (lf 9371900838335818137628) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130304007577765) (lf 1130538761970434152) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 127557308317776) (lf 1712209) (lf 1712209)) (lf 1153056760913526968)) (node (node (lf 13490004101) (lf 1130531058946473992) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 107761669537806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1728667) (lf 3277077)) (node (node (lf 7822230220957683957892) (lf 936833944711200790) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 140749299908640) (lf 2056347) (lf 2056347)) (lf 7852564517) (lf 3260777)) (node (node (lf 15369412773) (lf 1130537658700693552) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858438) (lf 1153022671488221232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139654017630382) (lf 123156845821996))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 828737101985218568) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327135043605) (lf 17181868148) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085)) (node (node (lf 95118293049477) (lf 936833944040112140) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 96766955749396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353237) (lf 3260711)) (node (node (lf 7896026202252887867526) (lf 1269792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 16509747232) (lf 16980123837) (lf 16980123837)) (lf 7047274535) (lf 3416479)) (node (node (lf 15503515783) (lf 936856485035114564) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 107764488110136) (lf 57729259970569) (lf 57729259970569)) (lf 16577896691) (lf 123157516910646))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (node (lf 12953460911) (lf 129751499767816) (lf 12953460911) (lf 12953460911)) (lf 12617996332616565440534) (lf 9445881521099733975230)) (node (node (lf 12013707411) (lf 828747553117241358) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 7305649325995941199894) (lf 106115288719513) (lf 106115288719513)) (lf 1843297) (lf 3350935)) (node (node (lf 84122707067016) (lf 1130511269750145062) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292335) (lf 7305793448880598712356) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 98966247473176)) (node (node (lf 12416491657) (lf 1044943975603830854) (lf 12416491657) (lf 12416491657)) (node (lf 1044949476249731208) (lf 8560181070686570725444) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443547829) (lf 94568200896536))) (node (node (node (lf 13355901063) (lf 9298113881832055013440) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 130851279847436) (lf 64325255864357) (lf 64325255864357)) (lf 761931) (lf 3227907)) (node (node (lf 99516339626131) (lf 936833944576983060) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 8781541974282720559126) (lf 516123) (lf 516123)) (lf 942183) (lf 3391829)) (node (node (lf 990878240020267148) (lf 1130504673351368752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 7305793449980110340134) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16980484325) (lf 1425454)) (node (node (lf 11745452171) (lf 15570526312) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 9076870048736472842308) (lf 14832672909) (lf 14832672909)) (lf 16577781975) (lf 98966515908636)))) (node (node (node (node (lf 1138823) (lf 105564659515436) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1108016360619688046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 17181573200) (lf 6510223433) (lf 6510223433)) (lf 140753864818872)) (node (node (lf 1006739467) (lf 1130538755527983112) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 129751902421006) (lf 31339772796967) (lf 31339772796967)) (lf 1810525) (lf 3391773)) (node (node (lf 47832447000599) (lf 1130531059885998102) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575917) (lf 1062957271447273504) (lf 4362575917) (lf 4362575917)) (lf 15638241477) (lf 3408241)) (node (node (lf 1026919682631049348) (lf 1130511270958104632) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126457260597382) (lf 8560181059691454447664) (lf 126457260597382) (lf 126457260597382)) (lf 7449976881) (lf 105564793733166))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 7305658325498614562824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 134704470319253) (lf 9445872513899808129212)) (node (node (lf 774704907278172292) (lf 1130531059214909452) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 107762072190996) (lf 35737953558581) (lf 35737953558581)) (lf 16980353181) (lf 3391789)) (node (node (lf 18143619768341) (lf 17181925408) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684992669) (lf 1099008059235991584) (lf 12684992669) (lf 12684992669)) (lf 6912794663) (lf 3539325)) (node (node (lf 11879637157) (lf 1044942876092203076) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 1153029269094957112) (lf 110514274869385) (lf 110514274869385)) (lf 9224480056519836713138) (lf 116561118134336))) (node (node (node (lf 4764852231) (lf 139653010145376) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 1153052355618258952) (lf 12282405043) (lf 12282405043)) (lf 118211661586583) (lf 141304359002305)) (node (node (lf 1220629) (lf 891797947900542990) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 7305658333195195957270) (lf 12416639129) (lf 12416639129)) (lf 1585320401457250336) (lf 3506497)) (node (node (lf 101165338624136) (lf 1130517866820010022) (lf 101165338624136) (lf 101165338624136)) (node (lf 1581121) (lf 8560181053094384680996) (lf 1581121) (lf 1581121)) (lf 15638257865) (lf 138548666662936)) (node (node (lf 15637815433) (lf 1130534361642156102) (lf 15637815433) (lf 15637815433)) (node (lf 15772246155) (lf 1153030369411907652) (lf 15772246155) (lf 15772246155)) (lf 9298262528114529304756) (lf 116558433779736))) (node (node (node (lf 40133852209159) (lf 138004682096667) (lf 40133852209159) (lf 40133852209159)) (node (lf 93091568025196665124454420) (lf 747675606019473422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 104576584825608356753915930) (lf 3482023)) (node (node (lf 99516339658901) (lf 1130531059751780372) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 129752439291926) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3490135)) (node (node (lf 35736342732825) (lf 1130512369932877872) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9076680881059448520742) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 1638472)) (node (node (lf 26941055131661) (lf 15973179502) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298791052) (lf 127556637229126) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 9372058511608756486326) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 123156845821996) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 78074452492296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 135255500439656) (lf 5839167571) (lf 5839167571)) (lf 2089211)) (node (node (lf 1155085) (lf 85221546655756) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 82473304375316) (lf 65424767508503) (lf 65424767508503)) (lf 8389369941) (lf 3195173)) (node (node (lf 100615582834823) (lf 1130537656955863062) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 13959299104) (lf 4094074909) (lf 4094074909)) (lf 15906676901) (lf 3162487)) (node (node (lf 1324114368627269638) (lf 12349300792) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535120453701) (lf 127555160834096) (lf 44535120453701) (lf 44535120453701)) (lf 7315726417) (lf 105565196386356))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 101164197019656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 990909030104334484) (lf 14093884496544902529086)) (node (node (lf 9597698182) (lf 1107970729880502284) (lf 9597698182) (lf 9597698182)) (node (lf 1405154423445291032) (lf 129752305074196) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 8523620447) (lf 3424567)) (node (node (lf 31338296188951) (lf 1130512369127571492) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362592303) (lf 8781397866791225835556) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 3441023)) (node (node (lf 11879637129) (lf 1130534361507938372) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035269) (lf 8781541992974418231352) (lf 128107132035269) (lf 128107132035269)) (lf 13724904574675183108148) (lf 139652204838996))) (node (node (node (lf 9597689991) (lf 7822239241346715402292) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 1153011673955860492) (lf 16308953267) (lf 16308953267)) (lf 135804116066455) (lf 17249050849)) (node (node (lf 46731190542357) (lf 16845488142) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 7305793441184017317910) (lf 12416622745) (lf 12416622745)) (lf 1153045214564942032) (lf 3195205)) (node (node (lf 1269907) (lf 1130531060959739942) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568160) (lf 127554355527716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16040960235) (lf 95667980976156)) (node (node (lf 1044931881714614408) (lf 140754334302278) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15906463941) (lf 130855037943876) (lf 15906463941) (lf 15906463941)) (lf 13798700558169410289718) (lf 6641602569237720039448))) (node (node (node (lf 9740205143286557491204) (lf 1130500272620437512) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702591025317) (lf 9529720846) (lf 134702591025317) (lf 134702591025317)) (lf 2056413) (lf 3211529)) (node (node (lf 117110136316053) (lf 747682760361295894) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 11006148640) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 3375457)) (node (node (lf 1351717) (lf 16845766704) (lf 1351717) (lf 1351717)) (node (lf 1459221260487139332) (lf 8707755006783841157158) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 909359) (lf 2064508)) (node (node (lf 59926672416781) (lf 16846340214) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436399631) (lf 135253218738246) (lf 5436399631) (lf 5436399631)) (lf 17249001705) (lf 7084369465202851627036))))) (node (node (node (node (node (lf 90119) (lf 9298023790048298139676) (lf 90119) (lf 90119)) (node (lf 97318390292645) (lf 1130534363923857512) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182422974478) (lf 8781713137456840015942) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16443580601)) (node (node (lf 13490004103) (lf 10402988040) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 91268994875406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826971) (lf 3162383)) (node (node (lf 7822122132367603810436) (lf 1130511268676403222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 1044931877552914464) (lf 2056371) (lf 2056371)) (lf 7315693637) (lf 3539297)) (node (node (lf 12148121765) (lf 1071953478740197424) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 130853024677926) (lf 1630279) (lf 1630279)) (lf 1144045712696983726) (lf 105564659515436))) (node (node (node (lf 1409392645) (lf 116559910174766) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 6789077433839769534472) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 17181802604) (lf 14430134419) (lf 14430134419)) (lf 14020088513050675347516)) (node (node (lf 95118293049483) (lf 1130511268005314572) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 6125057704176870785044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16980386013) (lf 3162407)) (node (node (lf 819738705199775878) (lf 138001863180320) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559221) (lf 15838576672) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 3219847)) (node (node (lf 15503581351) (lf 1130538758749208632) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 17181311024) (lf 57729259986953) (lf 57729259986953)) (lf 1657385143260282928) (lf 105565330604086))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (node (lf 4362477613) (lf 114358336749576) (lf 4362477613) (lf 4362477613)) (lf 1761367) (lf 140204310388959)) (node (node (lf 1204243) (lf 747682759824424974) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 6125057705276382412822) (lf 101717107974297) (lf 101717107974297)) (lf 17114603743) (lf 3391803)) (node (node (lf 31338296188937) (lf 140748495478820) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953575607) (lf 101166076067876) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 1245208)) (node (node (lf 12416589989) (lf 1130517868967493702) (lf 12416589989) (lf 12416589989)) (node (lf 8560226109437932765320) (lf 135252279214136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16980549861) (lf 6715317487938654404632))) (node (node (node (lf 11208351879) (lf 9298113876334496874550) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 108861046964236) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568553853078) (lf 3162371)) (node (node (lf 86321931657363) (lf 1130494775867523092) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 108861718052886) (lf 12953526425) (lf 12953526425)) (lf 140752589652176) (lf 3293511)) (node (node (lf 85837127663781805736280076) (lf 1107976778201088038) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197695665) (lf 96768163708966) (lf 141300197695665) (lf 141300197695665)) (lf 16980484331) (lf 138548935098396)) (node (node (lf 11745468587) (lf 1130534362313244752) (lf 11745468587) (lf 11745468587)) (node (lf 14027366541) (lf 9076843027138708570180) (lf 14027366541) (lf 14027366541)) (lf 17114783975) (lf 9298023787849274884120)))) (node (node (node (node (lf 1106053) (lf 9372080982320913285148) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 1130534364192292972) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223433) (lf 129756331606096) (lf 6510223433) (lf 6510223433)) (lf 140753999134904)) (node (node (lf 13490135177) (lf 1130533257969762312) (lf 13490135177) (lf 13490135177)) (node (lf 9002857884217955877012) (lf 1153029266276384782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2056395) (lf 3162391)) (node (node (lf 7822230220957885309060) (lf 10403102742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 12348489760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6778560549) (lf 3309929)) (node (node (lf 99517413499013) (lf 1107982275759226928) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 7305793455477668479024) (lf 127008023060679) (lf 127008023060679)) (lf 1144045712696983726) (lf 138550008840236))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 9127067656) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879316) (lf 17181884534) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445872513900345131228)) (node (node (lf 10537246853) (lf 10403020812) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651826838) (lf 101165002326036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832803997) (lf 3309863)) (node (node (lf 963870386017198214) (lf 2056224) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058221) (lf 2097184) (lf 12685058221) (lf 12685058221)) (lf 7449927719) (lf 3441021)) (node (node (lf 100617059360903) (lf 13153894427) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 8560172056890246201400) (lf 57729796874249) (lf 57729796874249)) (lf 16443662547) (lf 138550679928886))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (node (lf 12953460909) (lf 130851011411976) (lf 12953460909) (lf 12953460909)) (lf 12618104422856248672278) (lf 9445881521099197104318)) (node (node (lf 14161191059) (lf 1130504671069667342) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8560027923010472411158) (lf 12953526455) (lf 12953526455)) (lf 1585320401457348688) (lf 3375425)) (node (node (lf 101165338640532) (lf 891803996086911014) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114325175) (lf 107763145932836) (lf 17114325175) (lf 17114325175)) (lf 7047274569) (lf 100065759117336)) (node (node (lf 15637880997) (lf 1130531063107223622) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 8781541999571487998020) (lf 1663051) (lf 1663051)) (lf 16443416757) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 9298167925027583557696) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 17181016076) (lf 64325255864341) (lf 64325255864341)) (lf 778323) (lf 3350935)) (node (node (lf 117108525670547) (lf 10403086356) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 1153030366324899862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892581) (lf 3424597)) (node (node (lf 990895282651873428) (lf 882802294390292528) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 107763280150566) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 139104127590573) (lf 1474612)) (node (node (lf 15772016811) (lf 16846225512) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 1153055658179723332) (lf 15906414733) (lf 15906414733)) (lf 16577781943) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1130538762373087342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 129757942218856) (lf 15101206729) (lf 15101206729)) (lf 1024123)) (node (node (lf 9597722763) (lf 698136016963354636) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 130851414065166) (lf 34638441930791) (lf 34638441930791)) (lf 6510321749) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 1130533258909286422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 936857579513495584) (lf 4362575901) (lf 4362575901)) (lf 15638241445) (lf 3457393)) (node (node (lf 1368103) (lf 891813891691561016) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789254) (lf 8707755012281399296048) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449944145) (lf 109962840309806))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 1153012773199069192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 121510330671253) (lf 9335178535360133824700)) (node (node (lf 1171471) (lf 1130533258238197772) (lf 1171471) (lf 1171471)) (node (lf 31339772813337) (lf 108861583835156) (lf 31339772813337) (lf 31339772813337)) (lf 1826911) (lf 3457325)) (node (node (lf 13745439023113) (lf 747687708499165220) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 7231871364596804927524) (lf 16980091053) (lf 16980091053)) (lf 16040927463) (lf 3359103)) (node (node (lf 12416508069) (lf 1130531062973005892) (lf 12416508069) (lf 12416508069)) (node (lf 128107132035271) (lf 108863999754296) (lf 128107132035271) (lf 128107132035271)) (lf 2007157) (lf 138551351017536))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 1153055654153191432) (lf 12148170899) (lf 12148170899)) (lf 135804116164759) (lf 17249067233)) (node (node (lf 15944596496403) (lf 1130512367651176462) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526453) (lf 96767089967126) (lf 12953526453) (lf 12953526453)) (lf 1585320401323032608) (lf 3522881)) (node (node (lf 237595) (lf 11141341222) (lf 237595) (lf 237595)) (node (lf 35738222010401) (lf 8707755005684329529380) (lf 35738222010401) (lf 35738222010401)) (lf 1908967) (lf 139648178307096)) (node (node (lf 15637880969) (lf 1107994370387132486) (lf 15637880969) (lf 15637880969)) (node (lf 14027415749) (lf 114362363281476) (lf 14027415749) (lf 14027415749)) (lf 2023543) (lf 123155503644696))) (node (node (node (lf 40133852209157) (lf 1130485978969063432) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517816152213) (lf 792711602964267022) (lf 99517816152213) (lf 99517816152213)) (lf 1827037) (lf 3514795)) (node (node (lf 117108525703317) (lf 1071941933398343700) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548443) (lf 130851950936086) (lf 1548443) (lf 1548443)) (lf 1990887) (lf 3359067)) (node (node (lf 53328528777241) (lf 936845489918836784) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734143692805) (lf 1153029267886997542) (lf 46734143692805) (lf 46734143692805)) (lf 1957999) (lf 1736788)) (node (node (lf 24741897609229) (lf 16846274670) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970471896088716) (lf 129755660517446) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17249001717) (lf 138548935098396)))) (node (node (node (node (lf 872488965) (lf 138550008840236) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1152999579059339272) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 17181769832) (lf 14430150867) (lf 14430150867)) (lf 2056435)) (node (node (lf 9887652997285959254020) (lf 738675560435449868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633159703) (lf 828743699054985236) (lf 65424633159703) (lf 65424633159703)) (lf 6241820701) (lf 3227941)) (node (node (lf 118207768879239) (lf 1130538756467507222) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 1044949469739221024) (lf 8389107765) (lf 8389107765)) (lf 16443547845) (lf 3252619)) (node (node (lf 1324114369164140550) (lf 16845832248) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57729259987013) (lf 129754184122416) (lf 57729259987013) (lf 57729259987013)) (lf 7315726385) (lf 116560312827956))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 107761266884616) (lf 1450033) (lf 1450033)) (lf 1098999269653364884) (lf 14093884496544902398014)) (node (node (lf 95667109314694) (lf 140747891376140) (lf 95667109314694) (lf 95667109314694)) (node (lf 1405158271937331224) (lf 130851816718356) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 778327) (lf 3178809)) (node (node (lf 31337759301641) (lf 11007123492) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 7305703376888051138596) (lf 8523358271) (lf 8523358271)) (lf 16577847527) (lf 3473791)) (node (node (lf 15637815463) (lf 1130537660042870852) (lf 15637815463) (lf 15637815463)) (node (lf 114912455598217) (lf 1153030368606601272) (lf 114912455598217) (lf 114912455598217)) (lf 13724936101521842143284) (lf 138553498501216))) (node (node (node (lf 10134560903) (lf 7822284277342989189172) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 1153012773467504652) (lf 16308920467) (lf 16308920467)) (lf 1108007568553951430) (lf 17249050817)) (node (node (lf 46732801155093) (lf 1044920335231418382) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515701) (lf 107762206408726) (lf 1515701) (lf 1515701)) (lf 123709958095056) (lf 3227973)) (node (node (lf 1269899) (lf 1130533259983028262) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779502624) (lf 130852890460196) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16040943787) (lf 98966515908636)) (node (node (lf 1044936279761125512) (lf 13959913552) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13624713357) (lf 134153572876356) (lf 13624713357) (lf 13624713357)) (lf 13798732086115580952630) (lf 6715389545532692463640))) (node (node (node (lf 1188989885655097350) (lf 882790748243132424) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 134702591025301) (lf 1071934784021987342) (lf 134702591025301) (lf 134702591025301)) (lf 1810587) (lf 3260681)) (node (node (lf 99516339626117) (lf 1130494776001740822) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 792724797103849504) (lf 1564827) (lf 1564827)) (lf 7315726437) (lf 3408225)) (node (node (lf 1315079681447600132) (lf 1044931880975925296) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14295834821) (lf 8781541983078813581350) (lf 14295834821) (lf 14295834821)) (lf 8523735087) (lf 2080894)) (node (node (lf 59926403915789) (lf 2097307) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747471) (lf 17181491270) (lf 7449747471) (lf 7449747471)) (lf 17249001657) (lf 7822239228152575868956))))) (node (node (node (node (node (lf 155655) (lf 9371810766343270563868) (lf 155655) (lf 155655)) (node (lf 130303739125925) (lf 1130537662458789992) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407054862) (lf 9003083073541012045894) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17248886969)) (node (node (lf 10268778629) (lf 16845438984) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759972) (lf 96766553096206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1728715) (lf 3244303)) (node (node (lf 7822230220957885309074) (lf 891797948437413910) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 1062946276330831904) (lf 1400987) (lf 1400987)) (lf 7315693605) (lf 3178857)) (node (node (lf 11611185285) (lf 1130534360165761072) (lf 11611185285) (lf 11611185285)) (node (lf 5839069255) (lf 17181229094) (lf 5839069255) (lf 5839069255)) (lf 131407344877742) (lf 109962706092076))) (node (node (node (lf 2483134469) (lf 123156980039726) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 7305586267904576503816) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771796639890) (lf 135255903092846) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 14020088513050675216444)) (node (node (lf 10537246859) (lf 891797947766325260) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 7305649324896429572116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3211559)) (node (node (lf 963853893275631750) (lf 138001997414432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559213) (lf 15972810784) (lf 12953559213) (lf 12953559213)) (lf 7986815079) (lf 3375485)) (node (node (lf 12282290311) (lf 891820488761327684) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 1153052358302613552) (lf 57729796874309) (lf 57729796874309)) (lf 1657385142991847472) (lf 109963377180726))) (node (node (node (lf 1006706695) (lf 123159530176596) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 8707800026287440527368) (lf 11879702701) (lf 11879702701)) (lf 65426780905495) (lf 9445881521099734106334)) (node (node (lf 1543675923) (lf 1130494775464869902) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 6789140491931134230550) (lf 12416639157) (lf 12416639157)) (lf 17114587351) (lf 3506491)) (node (node (lf 84122774184073) (lf 792724804284579878) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 9076626836764408348708) (lf 12953575599) (lf 12953575599)) (lf 15503777959) (lf 94568200896536)) (node (node (lf 11879620745) (lf 13288824902) (lf 11879620745) (lf 11879620745)) (node (lf 1044945627757707400) (lf 17181376568) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16980549845) (lf 7084252369413516525592))) (node (node (node (lf 13355835527) (lf 9372080996614564446262) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 1153030365653811212) (lf 33538930286613) (lf 33538930286613)) (lf 778333) (lf 3195139)) (node (node (lf 99516071190675) (lf 1130500273425743892) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515673) (lf 8560181045397803286550) (lf 1515673) (lf 1515673)) (lf 843877) (lf 3457359)) (node (node (lf 85837127663780156267462668) (lf 1130538757541249062) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194305118384) (lf 7231952430489609371686) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127639725) (lf 139648446742556)) (node (node (lf 11611234443) (lf 1098992668690514000) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 9003074065242245660740) (lf 15906513037) (lf 15906513037)) (lf 17114783959) (lf 94568469331996)))) (node (node (node (node (lf 1138821) (lf 98967589650476) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1130537662727225452) (lf 130303739076749) (lf 130303739076749)) (node (lf 663625) (lf 130855843250256) (lf 663625) (lf 663625)) (lf 135256306679992)) (node (node (lf 900803497552822404) (lf 1071941932593037320) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424645268) (lf 108861181181966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1663131) (lf 3277079)) (node (node (lf 1237015) (lf 16845553686) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 140749836845088) (lf 1548349) (lf 1548349)) (lf 15906709733) (lf 3285391)) (node (node (lf 125906229502117) (lf 140749300785200) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200129735) (lf 107763951239216) (lf 126458200129735) (lf 126458200129735)) (lf 7449976937) (lf 139649520484396))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (node (lf 131403384938639) (lf 140746615422984) (lf 131403384938639) (lf 131403384938639)) (lf 102762974726246480931749908) (lf 9445872513900345131196)) (node (node (lf 11610988677) (lf 16845471756) (lf 11610988677) (lf 11610988677)) (node (lf 9076653868811560468630) (lf 8781478922788425629716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2072797) (lf 3326247)) (node (node (lf 963870385950048390) (lf 138004682096672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 1062977062656868384) (lf 12685058205) (lf 12685058205)) (lf 7986798663) (lf 3473789)) (node (node (lf 127005875364007) (lf 13154607172) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 8781532985775163473976) (lf 114912455614661) (lf 114912455614661)) (lf 16577880275) (lf 139650191573046))) (node (node (node (lf 1543626759) (lf 139652339056726) (lf 1543626759) (lf 1543626759)) (node (lf 105564995961004) (lf 17180983304) (lf 105564995961004) (lf 105564995961004)) (lf 103367511432038389123694614) (lf 17249067261)) (node (node (lf 14161207443) (lf 882790748645785614) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 9076536757075279380502) (lf 12416639129) (lf 12416639129)) (lf 1585320401457348640) (lf 3408193)) (node (node (lf 828746454143238280) (lf 1130512369261789222) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 1153029267752779812) (lf 17114325167) (lf 17114325167)) (lf 7047258185) (lf 105563317338136)) (node (node (lf 15637717129) (lf 1130533262130511942) (lf 15637717129) (lf 15637717129)) (node (lf 1925323) (lf 9002902928456405270596) (lf 1925323) (lf 1925323)) (lf 139104664461493) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 9372081002112122585152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 1153051256375050252) (lf 64324987297813) (lf 64324987297813)) (lf 778315) (lf 3416479)) (node (node (lf 117110136283283) (lf 16845537300) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 114359276273686) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3359063)) (node (node (lf 990895282651873420) (lf 1130511270421233712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 8560172046994641551398) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676909) (lf 1490998)) (node (node (lf 15771984011) (lf 15838961772) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472298791108) (lf 114362497499206) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16577650871) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 116559775957036) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 140754334629998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097864) (lf 130857453863016) (lf 15034097864) (lf 15034097864)) (lf 1040507)) (node (node (lf 13624270987) (lf 1130484879725854732) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 17181032462) (lf 31339772698647) (lf 31339772698647)) (lf 8389402717) (lf 3522845)) (node (node (lf 100615582834835) (lf 1071941933532561430) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389140541) (lf 13288128544) (lf 8389140541) (lf 8389140541)) (lf 16443613413) (lf 3482023)) (node (node (lf 1324087980348203014) (lf 1130512370469748792) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 126458200121478) (lf 8781541988576371720240) (lf 126458200121478) (lf 126458200121478)) (lf 7449944113) (lf 117659421818926))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 96766150443016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 134704470204565) (lf 2089087)) (node (node (lf 3154239499) (lf 1071941932861472780) (lf 3154239499) (lf 3154239499)) (node (lf 35737953558553) (lf 114359142055956) (lf 35737953558553) (lf 35737953558553)) (lf 6510338135) (lf 3391797)) (node (node (lf 31337759301653) (lf 792723704772952100) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 7305658340891777351716) (lf 16980091037) (lf 16980091037)) (lf 16577798375) (lf 3383707)) (node (node (lf 11208532105) (lf 1130533261996294212) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 8560181064089500958776) (lf 114912455614601) (lf 114912455614601)) (lf 68727329169461) (lf 139650862661696))) (node (node (node (lf 4764917767) (lf 9297969755648862617644) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 6051198665889813790732) (lf 16308936883) (lf 16308936883)) (lf 135804653068487) (lf 17249067201)) (node (node (lf 46731190509587) (lf 936833944174329870) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288703129) (lf 7231952421693516349462) (lf 106115288703129) (lf 106115288703129)) (lf 141302345490641) (lf 3547567)) (node (node (lf 221195) (lf 16845684774) (lf 221195) (lf 221195)) (node (lf 35737953509409) (lf 8781541981979301953572) (lf 35737953509409) (lf 35737953509409)) (lf 1908965) (lf 1277980)) (node (node (lf 828759099600830600) (lf 1130538759688732742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906513099) (lf 127556503011396) (lf 15906513099) (lf 15906513099)) (lf 69826975031351) (lf 138548666662936))) (node (node (node (lf 1188963496369373188) (lf 738675560167014408) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322573461) (lf 891790796242812942) (lf 134702322573461) (lf 134702322573461)) (lf 1810643) (lf 3547567)) (node (node (lf 99516071190661) (lf 1130534358286712852) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056381) (lf 17181098006) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 3391835)) (node (node (lf 53330676293661) (lf 1130517867491098672) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459221259681832964) (lf 108862791794726) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 1040495) (lf 1753174)) (node (node (lf 26941055082509) (lf 16846323828) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432455) (lf 130855172161606) (lf 5436432455) (lf 5436432455)) (lf 16577896681) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 139649520484396) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 6789068426640514777096) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309199059) (lf 130857722298476) (lf 16309199059) (lf 16309199059)) (lf 2056427)) (node (node (lf 1206988890263601156) (lf 747682759690207244) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93696104730989123407855638) (lf 9932374036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369885) (lf 3260709)) (node (node (lf 118209782161559) (lf 140754333909014) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 1062963868517138464) (lf 4094009373) (lf 4094009373)) (lf 16443547813) (lf 3342711)) (node (node (lf 10847144912193109417990) (lf 1130531062167699512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 130853695766576) (lf 40136939708425) (lf 40136939708425)) (lf 7315529777) (lf 123157382692916))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1153029265873731592) (lf 35737416622125) (lf 35737416622125)) (lf 1098995421161226388) (lf 14093884496544365527102)) (node (node (lf 11678113930) (lf 698139315632504846) (lf 11678113930) (lf 11678113930)) (node (lf 1405158271937314840) (lf 17181081620) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 8523604055) (lf 3211577)) (node (node (lf 18143619751945) (lf 16845668388) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309039) (lf 96768029491236) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 3506559)) (node (node (lf 12416508041) (lf 1130538759554515012) (lf 12416508041) (lf 12416508041)) (node (lf 128106595131529) (lf 127555697705016) (lf 128106595131529) (lf 128106595131529)) (lf 16980549875) (lf 139653010145376))) (node (node (node (lf 11208302727) (lf 9298113875234985246772) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 1153018271025725452) (lf 1482805) (lf 1482805)) (lf 999917328870719638) (lf 141304224555201)) (node (node (lf 46732801187861) (lf 1071941932995690510) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 8560172038198548529174) (lf 12416622745) (lf 12416622745)) (lf 140752589668572) (lf 3293509)) (node (node (lf 1286173) (lf 1071947981182058534) (lf 1286173) (lf 1286173)) (node (lf 11806208975238511067168) (lf 135250937036836) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 9224444023324234301610) (lf 100066027552796)) (node (node (lf 1044936280432230536) (lf 16846028880) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15906463885) (lf 135253084520516) (lf 15906463885) (lf 15906463885)) (lf 17114783987) (lf 7084324427007554584600))) (node (node (node (lf 1188989885655097348) (lf 1130511267736879112) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 103915996881045) (lf 6493992582353198022670) (lf 103915996881045) (lf 103915996881045)) (lf 1827027) (lf 3293449)) (node (node (lf 117108525670533) (lf 792718756635082774) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 1071947978161569824) (lf 2056383) (lf 2056383)) (lf 7852597349) (lf 3473761)) (node (node (lf 1315106070263595045) (lf 1130531061630828592) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 13490495621) (lf 1153030367398641702) (lf 13490495621) (lf 13490495621)) (lf 140203773485231) (lf 95669054717996)) (node (node (lf 90671650296583557193433100) (lf 2097403) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449698375) (lf 8707908146763358076998) (lf 7449698375) (lf 7449698375)) (lf 16577798329) (lf 9297978754052024352796))))))
set_option maxRecDepth 524288 in
private def p20935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a126bec01701851b0e39b86c305d935ee2ab84f89af30a5c6ae4d778066023a6bac53907720e4a6b9c07f0b52358e2ed8d630d5d110e2f782aa887f10fc23b84428e3b17bc23146878e3a1a1c05c4d71895a05aa6b7c487090211726b6c2f304611a36391868c8df3139c372c2970339031e063811487d70a742978d5d0df21b921eec3eb07ba1242228c451092135ae08f81509ad3156c6b3c5831acb177c27c4d638d961c7a38dc7230e35344e025807f8a62344a03ec07d000201fa6b0c02306f134062ad85868db707b418645dd9a021b6a2ecc5dd09d617626afc531053a06726aec5330339341e09e82971a0e01f26adc2210335356610e80c29aaf1c342a84d4199c6350237cc6f90d59355627e85509aa714f42f984f70b19354667b87069a9f088c0cd44658ab20f22231c46308fe1192653c06d194d16ae20e84608a3b16ac28e84f89a9b012408a800300f5352e14e8d408a5f14bc223838a9a9334b4026870d0cff01ec156c6f90cfd0aae15582f905591aa605c86a90e3a1a1a6a3c011001a04926a2c00d024d350e0cd8d0500f53506295805503391c3e0638137052e067408a86ab0d1f1c3c347428f80ce0e4a145c28f05e20a2a69fc4a11a7b130c26e4d3b81ea12b421e4d33882a34ca42bc31706220c4c42b4d39961a04b60a18a9e825304b400a8128999717a46654d37953e2c3409b8ac29a6b03240814d3389421372698c017014e312a38bc72f0d6b1c5c35a4d2f82d603246254d2d8a521542695c521032534a621884909a4f0d2c1524d258192049a607cc0f1816163c6064d218c3603020b7c15902dd1ace69086b2990b1464642416f896205ba691c02703fa0602690c72b0e71347e2a281b09a3b198427144e5849a0b8c1b744e389ca11d427146c98e821aee17686d70d910a7e14f873b0e421aea68dc15902dd34661718366883f107c2d947198e4a1c6205dc0950175345e32185829a2b079c00c4d1385320672688c34706cd343e02c838a9a1b094c1864d0b85ea0c1c1084d098a8213e2683c19d1a0b162433c4d0380f21a6e34d8d018e4a19ea67fc5890e0d33f639686ed8e421bb2389c6150e2533ee01b838299f313e430e85af09211ca619d83588cdf1ca433786fd099d33de39186e299eb11f424783f0800b001404f46258c2a1892679c05d011d2a6609f8139028a2a62678c2310b0d188e30a862299df068c2c34ced8c2a0c743124ce78c3a339a675c501074e0dda674c6830d39339e2d68490805709a4281802b0305339602a82970336338e15d86a50e461af2670c0c90209336e66d84ce99bf12a41be83f099830cec6604cdd89a2336e1ae8cd98e021c0c3694633898a186c32c83490c990dc62578632821b186431886330b56145c27c4107820e0044086436f86e20bbc1b74669802e005405d4667801619a43334cd180d6334266bc61b0bbe192c23f85b299ab134431f8cd398761bea638c24918e1334622d8c9a999f140c0c04ccd85a61842665c34d0c9133262e6860e998f0ed429c8394998b094c1534cc380820422660c31706b932fe65886be997b1c8c3834cbb83e2093a360c70f0d8132e60218018996f10742484cb587621a8a344c7250d1132ce47088df092132c6392869a995f0ed4351c539072519b633686a28133057404c4cad812e02ea655c547046532a60c38018994f151c1c94ca581920492651c41509b93286199816c81ff03fc0768018993f03a407c801882db12b40b64c9d895210ea64dc543072d1bce37984d09933151c1cb4c8f82b2323a64bc54703611b7636e86838e3a1a0a345c70f0d15325630c863299271c9436d46ef8e6e1bba373c6930df919ce33986e699231cac35946f3987a1bf2378c7030de519c633886f0990f05646434c8f89620ca40b746df8dbe1be43504c6d864e31b234ac4b10d29321e2598c86991b0b8c2ac86108c93186c3244c8b8db61c943844c8982ba02ea643c33702dd32162ad857285c3092c17045a58e221692641c6b90e421cb2640c53d0b0531fe0f28232831307942b78189042531f627a84f70b0531ee27684ef0b0531e633a873098ef026c2b08c6c8e6b15dc63985a78b4e1c4639a87370e211c56339871498af0c7c62b4c7598761c9a639c617098215dc31c4c71864e0d9a170c2e106cd0abe1578301047531be056816e98db079410b4c378c2e15dc61b4c6b87a21242634c619066a15c431a4c498c2a3122633c6cf0d271cac3494c6598a20d62631c32d03ca091c0c28c6107ce084a630c185065a084235bc72b0d6d317e20d842c98bb106c2264c5b81a616d421e4c598ac6080a62bc49f0ac618a262ac25303ca0cb41864c5382aa127c0b14c51987a1b3a627c32f01e60d82626c32d030a0862625c16f02d60cbc0844c49893e189a623c0fb02a5311628e83828b171a642c4c7230d4903062c484f30b1502fe05f801301811b563a083590cef19dc36a4c438102310608d8150987f107421e47138b4a18a43898c3d8e561ca261dc7370e6930e604d8216880f11ac20342d585aa0c941b34c37867a130431f8c3586ba30ce39a87370d991a560ac80b1066605ba33ac6750d2930c620884b909a105b60ac80f502d90d860ac816c86bf0d84174835e985f055424c831502ee058a26ac08d02a5134e121857b0b4d119e26a846709a5) (ReplayFast.packedGroup 6 0xdaa705c543071d15f62be863e9c1303640b14c83990609c2703c3010425381620e84389c07026c0b34e0182020d826ffc5c90c6137f62e386308d931b243204dfb868e0db26fcc4c1070e175c20d84489bef175c31e4df58986137a378c6f10e7d37ce2a18d809be30b346b94def834208c2569c4a71a3528ce0358390944f0d14165836a94472b4c513805900ae288a513cad3146601545134ad38092012c0268ad29bdb051c6924cbf9b5e09ac65f4deb808e01da6f4c14316be1a6c03e4de78cf2162437b4d7d888a35f26f2c5330335378e6818b6294ff019453f4d7d80c635f40974de18042340c6e54ddf845e030a6eec0671b3537062158dc09bb7008c62b4dd98dee0a5c6714dd7855a1c346eac52b0aa1374e222838e9ba30a5c3b74dcf812602e26e6c6c30d62080a1b1c363061905f6134817c9b7f14846df4dcb8a062d8a6e4c02300f5370e00e804700f136fe02183829aaf0ab46ab4db3808236ca6a7c52d1a9d36f60368cb49b6f14b43804daf84d636ba6dac06b0d45326629c8c98997b14b400e8cbc9b5f142c0c14d938a1a0dda6bac3cf0abd356612982a8997f32fc15d4cff8a5a012c65ec22900f234140cd4c99876a0a3a5b1c02703ee06025afc02d04d2060a372c0550dc92d0e017839d1686060a5aac25306960aa25a9c47508c12d1e07d8c3e968b046406842d5868e0b525a1ccb10e1234b25a0c47f09b92cfe01a8214967b0c9c1b382fb042d18ee364863a96771a0c0054b3980c235d259bc29719fd2b1e0798ac5865e2a9e2588360954b016c05d4a578b122a0c6ae801714ad2a0e29980590b1235640cd4a7f845e15040d843b98b7e13e2027c3b9009e29fc5ac4a8185960d9a395c25305090ee66e18db70e560ee252cc5a116b11cae5ac85a10e550ee65a883b916b51cae027805f0376326459e46dd8b9a10e2282c505012600a40fd809f0dba0dda36cc4390211199e63e85f2818b01546c940b78a7e0e5a027cdb70ab236dc5ac80b7009e2d642d08b3e809f36dc5ac804f016f2a0c1fd8b531506021452c404f950202dc6db8b59009e2cdc0428aa4809f031402781d1168214040428399197a2d1c1fd8c9b1685013e0278399052e33fc5a640c5876636d205bca811b6e2d6405b8ac703a202141cc83b319362b1205bcdb7010a02341cc8b590e561b646d78b59166e36f40288b59016e04ac1488b39033902de0288b59018a032459c819b00a22d641fd8b4b154e140401685510e1202dc3334b398b121c1c1fd8b4b155314042a846d98e561b645ac8daf07da2d641fd8b548e5707446db808507320ecc5a28b5914b21cac552c3fd072e14fc59d472b80a22d34280872b19a22d7a36ccb591b6a36dc042808d16b20ecc36c4a5987fa0e5c29f8b6294af0a4409546d9824e03140648b4d14b22a9452b8aa900a2024c01486d894b32d340168b3914b22d6c0288dbe94ff070c53f4dc781de03426e2c4ff0aa1370e1fd8b589b8314241bc4dbf81261b6259bc3fb166d36f6295853316a529fe53f8a829b770ca41b04acf896205aa36cc6d919d52b3621d848707e12b2e24084dc958f0fec5654ac5959a2b1c5648acf158a1404028872a9b6f36dc5404db9848a30da6dbcdb116b236d61fd8b509b6710dc6224db180c20e426d7c3fb16a502661e880989b2f24e449d8490855f0d2c15746d98cca1b6253fc5a1037629fa6c8c0511b2135e6295819a8cd707cc131866a9ae719841b74b558b362d526a4c4a702d5350e2808d2c9a5f151c1ca4c6f8932133a62cc04b1a85315e1d28d4898970564697473782b2312a395c52b1b2d1c960258d7e8e470c8462c4721808e3642381c2991ae51c060258d5a8df3015437c43eb80b20faa37bc0591af104b60a2812c82c705540b146f5896231ba0b2c15502c9059e0aa81668c77185c31d46418c2e190231ec6170c7918e630b86388313091c0c446d78c2a315a313c6150c4d18a630a86288c7f185c31f46978dae1a5a374c7030e011b1e38186e88d731c8435c46c58e561b12335c72b0cd511ce39b84728d031c9434046658e461992239c6f508e51b1637b847285db1b1c176466b8d8a0bb2005c66b00151996332800a9b5b13dc2b94d7182b235c26d5c53f071d357602c8d5c883f187420f4d238a0e348a1b8c61906e131c61a38c7081a3056c06845b38c3a16ca323c61b0c8d192e30d864a8c9b186c326416982b205a20b5c15902d505c60ac81708abf187c2af46318c3218c2317c6190c5d18b630c862c8c6b186431a4c49864631226c3c5431b0d325e0368c9698d312bc6344da986020bec1534da7883a11726d2c5c70cc533fe28082778a5633fc0ce421b84ee0c3210ac21505e6086a6d1c061072d36862a183929b3f11141c84d9d80c2366e29f8392997b149c67f8d4a8d4b14a43528cbd1a5931561a58c548d9715042c146af8d961aba371c47708b91a9635286e3033a0e2c1488445025536661a982be99ab12ec66a4d9780fe33fe67f85509a6312c469846eb8e561baa6cac06d193134a60668490886b10d46944d938a561b926c8c52b1ab5363e27f8d2c9a2f156c68b4d8d991634b26c5cd0500ed114622b84509b1314e41cc83929b0f01ac22d83948e1f01543874d85895210f26c1c5391b0301841c94d73809614c46b94d7f8532338c03f46858e46)) (q (ReplayFast.packedGroup 6 0x57445880d503ee2cea06ac8b11112278406a89ca96773b344a040d5809a0e8c00e80790cf61a0428280d481af32a42f88979196a278406b85991405035e654848f08fa035c1f848f18b7e18c206bc5f1196a22c40ae815b003225e418382f5197208444a081f7008223c444488b1003605641bf83811bba23743c48759008e024c28280d7167532d60ae815b196a0064654809d060e0bd4181848b0a1e3b3c2ad8d09037208442b98cf506fe34bc2f08ed38b7e16ca768c9af07522772767cca913ba25e42cc89f29d9b32e41f84ecb80f234146a74ec9808223aa763c8eb02862662762c95107522522761c04b1b16353a760c9e3075226e265acca9091e11f465a83f09d5f16fc2d985fb0c6132d665a8ca90be225e40ad815d116222244f089591d5e26cc65c81da9d5f012c00e83a900f219ec33c8c930b120ddc273870103363abc46e4ca98be232a44f54ebd9d7a0842758c401118932a6183815d02b60bd47588ca904213afe66c8c309d7b056c0ae8ca89d7708cc74c4eb9803a008c4514eb19ace02741f188850ab20c1c17e8eb91d6208da75cceb905ea0bf468c4eb992f23ad675a8eb7848609043c24eb58efe09143c94eb1993221f43b94ce999d2027a754c2c705113a3630386050c61359e04e855b1ace3aa4746489d8042007444e4ea98a1e15cc29a82f5090a0bf423e85830c9e18c42fb864a9d1b17c44f545cf807e173a6b3c5f113d614d404e855b090a0bf46b38ea9091614d417a83070422027428d855b060618042d984f89acf02742ad82f5060e084428d85351acd21f64d7839f138d17c604e85f11d1a3ac41f183991b3621f4759c3ab135d21f6440839d10f93ac644282f5060e05740ad85f11d6232e41088979075a22ac5ac81f70ed13ac675883ab075a26aa758c883074e21f2655c30705fa05740618cab051d3a9e20088ce8be317c4746c9790b2e27ca6f0c04711b1355e2cb89d08be302744428de11d1a17c40ae815b197226bc280854b138e14fc6cd80191a2e3a9c01f89f9133623b429381431aae01f22f8c55b0a36121417e89c70a7e13e41cb85830be2192a746cde102ba056c65c89af110a22b400e8e8c9bc322b444289791bc224f2757c21d1d313ab62d0859713c537866f085970096011c4f989551d422362755c53d1a2d3aa632585829d4f027428d855b0606122c1e3853f09f2345c30185b29d4b010469a4a139426150429e89649427284c2a2895e9d4701341c54e9f8ab6342274ec5270aa13a462ef8e910b65251646484011309199620088c88a0f1a6c03b409d92f227bc747809d08fa00dc74e409d813a2212282c093013d02764568e9f1d1e141c4a28ea3013a167406acc8911b9027602681fb0036024c2ce85051366010c020894111e2348c34c869d0d42199434182ad013a035403b4505873e1412751cea30b3a272a751c48f08fa14fc1c983af07e92516247847d07e5141e247847d07e625142838b630d420ab474f8e8f003605746578ea31bc6370c026804b1bbf234c6ef894c9d47141c5b186a1055a006c4e3804d073e01dc4d7804111da27f40a1860713353a5e4e383a313b92516247815b08fa05747518e9700e2075c30389448bbb177403c4ea3837224f2750c15d1bbd3a7e2c989f2818f012409a80c69d3b123c1fa4e9b9d360894110895e9d37123c242847d091623141118cb29d3305740614e9799720fd274ac30705fa33c2749cd0500f13a46300864a9d1f056c0ae80189d1b013429485011aae01e2745c4991c113a260bb81790e85173e1418e788b87170c2e784f89d0f02b40b84e85890e12042304e8389762102740c4ad0cb6171c73fc3370c6139462598e509cdf12cc7374e7d81e60a2a73dc5170ae613dc2e94e798a3e064a738c4b31ce139de0d181d6834f0b3c0d381d68473179c263864a846b08e417d82349ae303d46b84e75834236a41194e738ac609142d2464d869e1932627c4a7189d39c60798e6e89c31294262865109c139be19b83609cdb0cdc64383e706e139ae21280d09cd30b94733c65d06d50b861a382e09ccb0d1c19482e50cc20daa72cc2e51cb110b6216872c9c37034c70d4dcd83c63732731c5af084d1ac636186b10401398616c836a9cbf17a43254e5d894237d272dc6d70e4e30ec1a08e269cb30ca41b54e578a3e146c31a4e5586560db61a3824b06d9194e19583490ca60b8c1b54e5383c609041014e51866e3252727c4c50caa137a726c33702d9392e2fe84629c93147c3074e4788221332722c4c509bd1bb632d8dfe8b4b0cf42bb84c10b4910b6376842c9c870d643668c3b1c4d39060d68d269c7f131432a84a309bd389e2608e2695030d145404d7385ca35ca71ec31d0b6e189a378c6f10899388e1938e231c2938ee32e836e9c7306141424e378a320e0a641c251190538d61ac8e3398a218a2718c5770b49320e2db8c829c5f03ec21e47118e22168a716c25119070c7464186269c5730ec31f4e2988420342713c5770c7d389604081509c47321c259820d19293886191849f0ac218a270fc185050d37ee19382491bf5387620e845e9c3716d41444e19894a37d2565cacb07e5385e07d82889c2b0b941b74e138e621ba42664e118692195c1b645a58b4a18fa333c53d0ccd383e1a282cd06cd1b2630b85d704a21b22706c345059a) (q (ReplayFast.packedGroup 6 0x25d439089508cdb1b841e2888f0cd91c8646b8e930e41223e4f7830705fa035464482308cdb1b844bc888f1d3619b402380790cf216246bc898e911f02d4336c5970cd91b8603783c51b2e00e41f589ef0dc20f9c47546e1878a01bc1f589ef117a01b403c807d008e04fc6f08ea10cda165c490466d891e121423e848b191232ca1f5c3eb00de00f420580710a3b0f2c3b943eb80de0fac1e28d970cda147403c466d93de19ec64985a1111d1476025889887d701bc4f785a10a390f16037807113de0fac44d866d00461b8420583ed07891b8645089ee8cdb27bc0ac815d116216841f380b3117607c410786e10cda2d6245ec67b192622ee38088a0878b0f143b948b193de00344588c930e02168445048b1916219ec03c48b182ba013402580471bbd226e4f78971009a147403c867b1926223e1f383ed12ea33ac4b6466d8cda333a1f5c06f07d6226c6ab89ef009a01e433d8c930b2e1c0444748a187ce0fb44d5489b93de008c2cb888f87da26e21f5c3eb128a019464443eb860e0bf411983eb12e2261420080bf1191147601183ed12d90fae03789ef07ce3ab2037c08b00de01941f5851d131e251a28ec08b00de01941f589ef113632f428e88b1003a223c45048b18116011403c86790b1235e42bd89f28a3b022c022897d11622564501801d1d950fae44d89ef197a01bc4f7855b0116018c032889b008a0fac28e88a7129a241c00e80790cf216246bc8d4b043a3abc4ea451d8116011444d806f00ca018c4f7855b07d622ec28e853d1a2e22f245dc01d00f219e42c48cf7121a27bc2ad852f117635e410e8eaf13f122ee2ba89ef1426259468b896887d7272c45889591222007429983eb00f2282433c8e991d5d22662d089468a3b22c444c889f11760e941f5406f913601bc28e89ca821b18ac6db810c8c57121417e8303091616cc315864a8a3b234c4b888a713de27746e186790b1236444a6808b19de355a037c08b008a01bc1d288dd115a007403c8679055a33dc3868917119214742cb88de8a3b01a446088c90aea168428e4917811601a44f783fb0802147467789168a3b01144f7852f1a8614741f189ae8a3b065450989ef1356278c4f4855b0a3a363c4f348dd91ba007445648dd91b20e94045804500f219e42c489791b222552380c50106ed01be045804512fa22c446e801d131a01e433c858900de244403489590a661c02037c8dd0116226c038810f19fe01ba6dbc55b0c86161267fc9ef0802280c677c5410ab633ba65ec98d139627761d683ab13860f8c4d3498d874a27aa4a2c94512e122ae2968d4f033608a4464489b85fa022c033830700da08c4035804513de22ac06a83e3113626144b68947119225f445083ab1979226e4c6889b11be165c46e489b913619e42c4898f0e4236dc501498f92b2165c4af498d93de0f8c47fceb313d522ae04588ff115627ac1d689dc9157019c0368045115622c446e88811d1922ae022806d00d6019c2d080b991ae22ac4a8889b0126088405c489b80fa370c44d48ff85fa022c033830700da08c403589ef128e23244be88a111fe25d400e83ad19fe370c4c286790ab614fc2c48d4b131a1614321898e8de71bcc3144ec792a2088446b4ebb858e0b7c09449a19d76268244dc89b0272226275ec11f02993aee20088ca9953228c654840113c53abe29e85869d3308742c4819a9d1b370c04980b9817219e26f1c221027a0a5c6f58d05032d365e0ad815d00da0062681c50d005e340c0c04d67809601e20bec15b02ba05f205cc685017132e64ba89e31a9e254265ac49f064618a2655cca911451b4635a86d099530ff459dc3fb13a1228e247848508fa122c46b8cb307f2234a44ac8c512be0ff44a843f19a2e043206ac53f1a0102761f182168117035404e808b1d1d027618382f51d7a03540ad815d02fa02743b4897903ee24f204ec773112a027406a83f107c60c1c17e8b3b046e08cc65588a29677027406a83f107c60c1c17e8c891b3608c4451c1c31145225606a897905ea0bf474c88950ed6088444f81bf06ce3ad2451c8a311620e7445349e1935e27ac1ce89c6913b250c20088c2911f165c45b488985a6047c2f782a89107123c242847d0916229c0fb8d9691032374110895890ef193c31843f1891e035423e83f10f0f056c0ae8037003117c618382fd1d750dfe1fd88ce82fb00d400c40d7873a1dca06ac30705fa057465480d706fe270c6b389e301aa08cc061840111ad0356654837f1106035c4e1804d0f0e25e445585f101aa056c0ae887716b207dc0e0899902fa0064026888100820e7c4d5417d933223ac763850702f922060fb80791bc619ec2868cb1135605f4764487792f232a42f880d7037203523c3c15b02ba227465c8eb886ff32a4247815b08fa05741bf87871d9a21da3c3c2f5060e05ec108837f12f202742f88ca901ae0354287878711020fe444747878ab615cc59d82f508fa3a340eb437f9952035c74b80d706fe229c1fd8c8911290dfe654848f08fa0fc444489e102b6057400c82f5060e05ec108837f0f0d278606b848f090a11f424589e1196a365a4f0cca913c122264bc81f71952035c44489e1196b0fec64488c296770bd423e830309163abc68449e1891e056c23e815d1d9922260fb848f02b611f40ae8ecd12710356247815b08fa) (ReplayFast.packedGroup 6 0x156e25f8df6891f13141a6864a891712ec267447d8bd20aa21f8c4b718dd0fae45788ad09210fa62678cd30c790f6e1a58dee878b173471743c38b9218ba1bfc32d05ba06147038e1e8607127c0b242fd8ae20dc213bc5e51ac9083e01d820f032507061ed83e9092104360258d7881ab0efc6c140c380ba03240a3812a817314fc2c1408b801a0e4a037c37d0795019614b8276807b018c0614039807222141f8808512f200f404582fd00be0c1c02d82310ed6019403089ef11021dcc4f083e301aa0e844e34065807a022c03084850916017422f89ef07d601940e7806e80cb0184032406f8116018402d82fd00be0c1c1188e9b01721e543cb8387110500f61e189ef090a122c1f3837f07da0434747806100be016c02e845f009e00f44f0853500dd00f60ae8159016607c401e8302821b27bc1e183ed06fe0f9c23e83c5011e04346cb82e703b104364f7815d02b202cc0f8837f13c204340e08941136600f6286803c878b0f0c4f7815d02b202cc2b483e700c2017c02d83c488fb27bc1f381c31b020fc41f5805b00dd0fc61e18e8e878b3a5403743c3801a00c4045437f82b2057410780b286070dfc4d341c182b2057405981f10382140401e8a58838316844d5403d805e00f2086c93712da00bc08640d59d8e25d205cc30705ea1dfc0e7821080df01bc247848508fa122c4f189d107f632ca037c30705fa08cc0374071805e14340c0406592e2261402d8664807327bc032803910fa0f8c74b406f817e32ac4518401138500e6032839912f200e403789ef060e121417e848b0a72365c038808b00d6019c11881c11d3602e41c7889508c227cc17e830704620c0c2ff82a50f2203541fe890b052e266206ac8c1052e232a05cc0391b2e2554037897900ca01c4045806b00ce27bc1f88539073223640228485091602e42ff8461071d02e64868de3133501c603289ef07da01bc0388c991da101c64f780391b2e01bc18382fd04620704032839913de0fb403780b91b6a01c205cc9ef00460fc44d588cf07fa26e2038c0391b2e25e403289ef07da01c47628ec11d8602e41d483fd119d02e64858139125101c61f389ee80cb25e401c89ef00de0c1c0ad82fd02ba01941f880711b2e326411880d5003201141f38e9b00f219e42c48685017222ac44f8dcf118902e6247848508fa122c45b8dcf19650196032807180e2271a032c03902ba056c00c806500de27bc1f680391b2e25e418382fd008a01ac033823103823a6c05c81cd0786008c03c867b0cf2324c2c483771972139c0cd88c507fa257a1e1c903129226e44c8852d1a0d070629c8d00817302e42cc89ab1972008c74940b9928626e401085dd1b25019603889790072022c03280451386365c0358067017101960458979007227bc037850f060e0bf403283c30a72365c03382310f2a3a6c2ad8585038213e21e1c08b008a01c44bc806f13de229c1f5801d00f219e42c483c280cb33d4045804500e225e403789ef0762229c00e80790cf216241e185350be20194031894d120e276468b8d5f13a90f0e02289d11a9e25340328caa80e30f1400e88ad13de0f141f8838500e20fb41e143f187c60f9c75c43c593de0fc41f385df07e20e144bc83c5195218ae03280ba87870f0c3b943c5860e0bf411980bf070a228c65583c512a1177e1f889ef00de143c2ad85350bbe15cc1f381f1041e18ac4f783ed07ce14d42ad804d0b0e0874336822f1a060dfe1bf89aa8cdb27bc1f6804d00f2340c33c89490b123792315c04d16b201e433c858907f6161c461821d045e379449a45df93de0fc401c815902ba15c405943f1811627bc03783f10be2018c032850f0a6a156c27c804d00f219e467b85890b0e160c10e8de511f614bc2ef89648be314d42ad830705fa33c428785350ab613e4181848b0be216cc2df81b91a1615ca2f8c50f0a6a35a21f8c97907e227cc20088d887e3013403c86790b12022c03289f31a9e25521f5c50f0ab614d427c85830383121417e830309163a42086c9ef02b2057405981f1041e24dc286803d86ee1b7c0c0403992f20034045803b007200f400d806f021a0fc41f585f10c560704336804d13421c843ae867f11391d7675389b88e430034045803911ea100445f467f8e42050c33f86a08cdb269c47489390eba2652315c00d0176022a2f8c00d011600f443e43eb80de0fc429d800d011627bc287855b07d634221f8c62b021a003404589ef00de143c1f8800d129a257c2f88eb08c570434006808b007a01bc4f78195009621f431585f11d3619b433c85891a9e066c29989d08cdb006c03c462b801a022c28783f18ab614d427c83eb8cda156c17a847d0b060fc431543c58096065403c86790b12353c59d8cb8821b0034045806f00e20f140ca83eb0a7200f44d7803d1da2012c00d80790cf619e464985891a9e0ddc01d89ef09ce14340cd8943043a143c17a847d0ab613e42c2810d0cdb02bc2b943c580de0034045803b078a255401e866d038226bc49e899b0ebb14346f447218a1a2d7a370c6e10e96036c3ae46e181be03743a1466d801a022c01c88ec87d70034045803b02b612142458cc703ae0b9c2ff82d1024a11821e2c00d1b1201be4f7806f078a0fb447f43c593d601bc4f783eb078a008c45043c587d60f1403789ef0dc219b4022806707ce)))) (q (q (ReplayFast.packedGroup 6 0x2d9238ec11f0e39243616f890c968b039c5a24d43897612dc4274d3b89761df2680c0691a4930e62f88303060230e21cac06b0729157e2a384f883df07bc2af4cff99fe28f46808a489a630c7c0b14d2f866218d2695ce2b0df5349e17c82ef050d346625d833d19b9041606681049a2f12cc31a4d11867a2282685c3251a21095621082549a0f0eac5ea4d03862a059267fccff17ae0e7c5f94d01873a290267fc3a507562f224bec31712f92d162128b4499fb14b46724cf58a260e0a46fc74502ea1d5a2e1c3310b8618d21f4c4bb07d1232619788c911be0a2212ac2551b8d2d1612a8b449013125c24c8495101133c65f78c0b074a29123fcc31506260c5c3fc4cef9d121d840ba874e99db13d42134ceb8ee205dc3ab4aff844a088457f4c5198a20d7a66ac22504422e125cfc229173d333e3b4823f0ed5331e19d8cc11136207265ec74502f21dc2460c6e908cd004e00988c099730054006810a8d67394c359889893f312ac4fc460b993e054a28bc11b035a0aaa287c50f0a2e182a1edc2d1034236a41ed4cb780c6049a655c51b032506c603481b09953155430843ef8086064c28d83ee8c5f1a54127456d8ada1714317493985ca24e263cc5170ba503c625880f118f1279e08b89e68dab1b542ad48f58b9a385a312c33311e907d618c81f504d60984312436986560d141b44c89865629d263fc31104e131e6056816a98ef08341274c678d9a30ec4dc4c65862e18a2629c5e108461172626c54319f1221606e8c5e8bbb0b442ee44c98992124217ec0c10a910a3619a82fc830f0ae41468884815f061c05748f1866a23c204bc097189909be1378c52989b12a41fa8c4d07e531762f385aa989b0df420b4b9d864e093470840af815e08425afc24703420d2c63f4b59876e023a12ec61d04ba0c325a1c347064e091c68c4b3b849a0b8c71d4afd8b8e31a24f5cc531892034c4f548b793ba31e43ca474186461ce43a089e1116d0da632e836894eb12ac6fe4a5982260a7a509c25905510ee625783b88d77076435d81de877315ac2e2862c86e312bc1b886310aca15ac1dc4a09868a0da61648368940714e427c49f98b8e18b24f9c34d0bd2195c32549eb8b6a30fa4f4c0871cf1278619189e093cf09642ee46bb806a39e214fc3410bae0a7c2ad46258d761ccc312422b845636a24f1c5b50c1927863498c3d18a609b462445118a22174a137c26f1891277618d849d01be058a4ecc33906b52746191849f0d2630f44e849d58066040a4e8c30318ee18a24e5c5370be516f61988dfe8b730cc416c8e6689d316f427485b893870d1c44a49b9867a389a4d9c313040122ee2bf88ba8c5700340824237846e18ac119444189520fd42438440935f10744d5c37d1939064628b857281fb03f40c8828a934f1c5c31245cb8a3615ca0d2c1a50469170612985cb0b8206ba36dc61f0db5268620e899b89520df421c499989e615ca4cac4a9187d21de19885c910ed26462548cb691d71724327867e918712c419788ea91471094248489b86260d7236fc721065e05642588ac70dbe226c46188a2820317342568100931f0d3472f498d850a147c1444101820230fa0f0c1d903c2017c0d84985806604124bec33d06b907fe0f181fe92f312a41f749758cea1cfa4b8c727187624424b2c49d12c925b624e831512cb036c0b1495f80b6017c1184959823639024aac0db18bd16162a0858492a30c8c62945b3884617842e085b2928f026c4a3494d8e4e252661d855a915b2bf453a82291611188e67e8622844f0a4c113463b8062023a19fc4ad115909d613a830c844f0cfc14c82270c75251e33a8302928b2f1c57b8943827a293a4a0c2530bd20a9a49ec05d025524e6126836e926f2e7c5cd858f173924d61cc8550926723646264931821e3172494c339056e0d6a490c25501920a1248bc3170c4d244625f8898921b173407d828a84071584101490b8b9231a2483c5c90662193c25786308afb13042be490388ee121c1fa48ff926224cc62a48fb98f20c0a0f4c61f03d20c320c7c32d031e172c14348f5816205a2476c41d1a7523a624f832311d2058a0c6c18d01ee0a2a475c0fd1d0d23a663c8c4891bf03ac07e8018917b12a445e48dd830a0a2a46cc30105e60a1a46bc08d03c1234e2ac86128b67095c2d948cf8ab2183a465c25303420a9a464c255003122be254837d115e10e2462c0fb1155230e0758018851b319c1af421984320a32460c017025522fe3848cb102fd0f2e1e58da3078122f61be83ee9177160427c48b78cee0d6a458c3330162085a390c32f0e4122be24383ee915b0cb408080b102e122ae1be843e835f13e42f681af054d08661808218914f09d410c45ed8bc617b427c48a3865e0d82450c61719a9227e0258de2913b14345a1489b801e34c2332c5cd0cc922661a1857c912b0cac73441a78102069a447c1751d15221618d8e0891070cb470f488180a2356a2adc3410ab50f0e19883c286070c8c181487d805e364a3cbc0591bc91e5624d8e3c8eff00b46e0475d80ba37b2390c4ad1c0114be02b852e8deb319467646df82b21bd2342c32902d9083e28d820e8cff12cc73f467980da34ba021c0431a5519b625d84111c61199612981011d5117c6191849f0d2630f40b18e1b1891177e24d80db0646058a2eec1a11a4d) (q (ReplayFast.packedGroup 6 0x4e0db8957036e071c0e5858b12f6088c10e830505fe0a9c02e871b0afa023430f861d0c3602f40098445071a176c27c858d0b52147c508457d836e071c0e5897b04460c1417f82a7016a0e1430d8863098215f439e86730b4210222c5c1c70b1625ea2ddc59512e614fc4c3458b836e1c1c25285048a6f051c06486d88a1714f42c645078c3e187429084f88a0b073c4f644e9843a1632252c61f0c3a1294274852109f214fc2ce85970b4213ae50683e313c913a630f861d09d213e4292853f1552165c4dd44e98a36147c274852b0b3a2572274c59d1b8a283a252c4a5139207ec4d844e78a5214ac4a744a58b3a168421844598b2e274a22bc5a113c910c64f883e313bd0bd64ab897b1b22236a14ac9cd136a0e7c44542938a0213fc4de426d882a36fa110c5331102162c03841fb8a020e7469641c18af222820dec3210ac61bca0cac331094a1bb2051c6e918dd027e06d817512a21b9c1f840058bf6027c00281c3170d001600283991b9e17ec0518be11b1e293a051c5fb000a035404f80a3037a2e1a06acde917f9028e2fd85f71b9e001404f8de91bda028c64c81c101aa295451c8a31005e09ac6d7869f0d82065415f41c180462a5c6158b871bd606e433d8b61196236ba051cbed16ea28fc5e981b919322d3c54680211bd61a6c6d7409f8bf617dc6e78005013e028a0cac357145d028e0ca839917c230ac60980a31bd2293c5fe80231b1e361c64c8af7152e0a5c6f78157997e07245b040a3839e074c5b08ba5005e36bc34c85890146361c5fe85330f2e220410e80bf152d028e6d786990b122bdc37b829700aa2ff40cb8c9904422a5a04fc399081637b46f181cf03a6070c6c38b8717c230ac5b08ba515ee00bc14b80551b5e1a642c48d4f032e30a41108ddd152d00162fd8005013e028c5c340d5839e06e451a40a3838636f46fe409f800a17ec60985fb000a028c4fe8dfd0aae0e6401b83830952074c0e7809f1b9e17dc6158bfd16c22e94135850b02ae1a6434f85890d82357437b829115ee035421e8c3f084224f40988de5057d035606a80c282af05fc5b181f914da0fb461240d58bf617dc61581cf16c2373c13581d30852035422c8af702ae038e09d8b2c81ab10c40e08dc11849028e2fd89fd0bf617dc04f8c2b01460e646c38af71b9e155c29b80d5149e2d8409e8dbf0852055c1368abf071e178422b80e309f1055e14b82bb0d7a055c2c486f88147373c2fd83991b0e2bdc14b855704d6142c06a80a3070610a40ab89430575055e35f86bd0e3216246e340e3879e10d2051c01b008237dc65f409f8bf627fa002c5570a6e0014045c61d0c3e13e2002c5fb13fa0e64002809f000a0e6429b808a813f00942ab85f70a6e0e0c1f083d5086a377a012c4571c1500161f28dcf0bfe17dc2fd8005004a073c0e983e3042a027c5388a6714b6297c5378a5d04d6142c0fc817f0d3216243cb836f04861e1204fc02507ca0f8c0e781d3042a373c2ff85fb174a2cb41ab836f184a2d840fe8784804b17ec2fb8dcf000a0f9435081fb170e012c536801d1b1607ec2fd83e514da17dc6e786a1000a2e1c025809f004a0a442f48d5d033a065c296821d0182302204fc01d170e012c61583991b7e2d8401ec5071b5d00960fd85fb07ca29b400e85f70aae373c3508005170e0f8c1ea804b185614dc2148381004a01dc33d867d0d021a2465887190d8236bc5b081c9174a028c12f819303e20bd4282809f0122038c3cb86f715ee2a5c10e803c81c7012c4ed8b7f086a191463e85f30182116410e8aed052e065a051c0a30336139c27585ba81470aec14a8293043e028a012c4290bf617dc6158dcf157e012c00e8c2500ee09b400e867b196236bc5b0802503922e92051c4e9057e185418b8357047e027c05181570012127c36180e30d22058a0fdc5fb149d009601281fb0d021a240718009013d28666718d5c8d4317ec3508dce800b0f940e181b9037a2d8461583e3000a1a8652781451659001650c80211b5e1a743508683055a00140fbc04d00ed00160108b9914ce07dc0028076943328e450c8a511a4607dc013869d197e1a0c1488505143a29fc2c98a5296ff2e645bf8ec3181137f65278bfd0746304a6fbca4f02862afa6f1cde317f937be0118b87174a227c57b4ded949e2f841d48c129bd3293c1cf8be09bcb0d5c5964de397c20e6c6094de180b6023a6efcc3f071d01e600e80789a1f14cc6874dcf8bfe17ec5e34dc78b7613ac3724dc18b3e2e926dbc6931b531bf46184da3894637d223cc48708f210e26cbc4c31c39364e23f84da8c5700543154d8f873e04f45fe8d8715ed0dae1928d2706d53626250843908fe137a37ac311048a158c37a4219865a061410c460b801e0034044860a94b3094452c4d83848a226a6bcc253058a385a6b4c317048a158c719889a9a5f1724697466d8ac219b26b2c24506b1356e24c87569aaf0acc1ac4c898cba3222695c34f0c91335629c838e973f15946ba442d8f2a16dc2164b658636058a4f3c34307d1250616389408adb0cd42b6488f859e279a2bec3430af919961978664860f0c6c44742f5860e00e42b082f5042d1a9602c86a494af018c52b46c986821b22379c4970de509760ad825c950f12ec69584ce947b28f41d38a48950b2d945428a9504462a1a5b2ccd5173e) (ReplayFast.packedGroup 6 0x6e00f801b136101966aa8065136d006e4ce801b0a020eac104807b19261c242a88dd509ce33444b3407b8756140403d82ad0e1a37544ab407b933a01ec1d582670616258c3bf88e48617012c14a80c284cf14041d58d610852006c4ce8209007e03244ab804b018604c40a281090316249c30f848d0616120c23d8c4d13f508261d585010a4e154438385891a26255a03dc3ab0a02008c03d85270aa2065e3848c9306ed01ee28f83ab0a02187c246861d0616120c23d8619139213e462685250aa21c243868c93055a358403d84290506174a03dc96711f2012c0a180c2809b0514492401f933a004c2a581df032e0afc026801b003e03244ab807b041213f427f8065141d082600e83a51baa315c3868131055a1a946e1806311b5013600f8437009901ee4ce82bf041201ec0a2892c841313f427f88b907da283a03dc197057e255c1d28dd504ce1c3200fc957052a141c292807b003e23ba03dc3a50c36315c62c84fd0af608740608065141901361d2804d070a141c29285210a96004c30e86191b7e174c1e4825f030a0a0c1f2820912ae01ec14ac14311dd01ee03d8c590cfa08743608d99049d082600e801f112d065e009854b03be01941b9838b0b1e27c200dc99d032e0724009801b057e116c4ad8913009614c4689813d0d5a0ab425289b5004601ec1cc82950e4a097c27482091cf2064c50384ed1ba61c0a274c00d007e23cc6cf870e894b07244ad8d130d5a0ab409e82090086097c39242098392256c025820900ee22ca22dc1970036116c03284a50b1e2572252c065057e012c68986ad055a163c48a813d0e4a097c25280c3136d12960328043041222d403bc01d00ed116e00d8197057e149c032845b12ba23f44b084fd09d215443838cf70a5e1292274c3a5094b02e44a7445b80ca149c025807f0b121c1c22d8919122a35541d280b91211019630f861900c9116e025807f0d5a0ab409e807d027a012c03f86ad055a030c1d2838a8173187c30d80b8871727244d889f50a7e141a15fc013110d019610585ca8037065c0e480130036221c4ab80650a8627ea061c3ab1b91019630f861d0a0e13e427d80c313da012c032890e818727b41d589b08037065c0e4830505fe0a94009801b0a0e030c511838b057e222c43c8b3710fd0afe1c5845b057d0e2e30e861b12262474484890509ce17cc222838b1aa207ea22dc297027a116c37b80c51399116e30e861b0d561ab434782ad1a9a01ec22280230be626fa15fc95b11fa253c4a5813d0a02376a00dc9570026065c0e4801b0a7a282c449891d13ae0e94062813d0d5a099e156807c803714940098a23032e072418282ff054a152400d82971212246415f87070b1215ec3cb401b8a4a06742c487070d561b0427681c90026187c30c89c9057e099c10e82470ae6006c22d888b1122163c446401b8a4a004c00d888b1aaa223200dc4ed0a4a04f462c801b0575116e009813d074a0aec14a825f0085006e12f801b03250afe43a8913074a371448f85f51235099e30d826710b215dc4fa42678af627d20cbc01303be155400981df0a2a022a061c88713920e7c4d84013836e071c0e58013073214140cb80c31be60c1417f82a50c3a120c30d848908be17cc29e82668187141400981c7057e030a1c6cceb0ef1065e0098399032e361c15fc5050396071c0e7861f0c3a183c28f84f90a7e099e4bd821f8b2e27d20ccc59713c9065e0e380130a0a030e02989c9074225ec2ce843080a727241ce89b0806b165c50b4013839e004c01a8053139900d600981cf0b1616240e5899f036e256c0e3897f006a244c67b861b00b214cc3cb8d5d1a1e353c440821d052215f42228d531409014e0e781b7038e072c009897f0b1616244cf895b006a244c30f848d0616120c23d8053140a14b4111819901860a646268a0a818728144bf851b0b262802029ccd1071900d630f861b00aa1b9414b8d4f0a4a065c2748a048027162c2c481cb038e187c30d897b0026014c295890f00aa1b946a5819b1a9e268c4d2821d0a15004e0db81c712f612943848c93002614942958034802706dc0e381cb0b1625ec252870b0d82162430e861b0026014c6c8819b033a0874148857d0186150c22d85f2818733dc2c48d4f033a0a44322819b043e08746c8848d0c3a0bdc24182ff08f6186c244858d018617cc29e89d310e632cc47b8d0f097a0d9c4978357028214dc15f808d04ce1b24434458d8c3e186c222838b0b19191630e861b134614f42f9844508b60e2c4cb457d8522072c4ce858b0b12353c67b807f11c628541c689d71afa343a29bccf71a1e111452b4053836e255a01ac1b7006a187c30e847b0912141c27c894b0a3e062c4b1877f0a6e2392009c01319a215f4029458d8a16274a029c1b70026071c30f830905fe186c0298c810465014e4a78053017e231a009c1b70026255c2bec0591391004e0db81c700260e3417f8309046602fa1c6c1cb039e187c30e853f1c9213e2009c013036e071c0e5858b12f616241c68d9111c60a64466438d8b42254c1db877280270c1417f81b703960a9c0e3858b12f6162430f83090c36004c1188791071a364411180bd11c10e3630f861b118e089405e8960802706dc2c58589002606644ab4013836e071c4bd861f0c36087400989670446285405ec53f0b19))) (q (ReplayFast.packedGroup 6 0x14c05e8059194e152c00d858f0b3a27d4031897a80a7329c0294059817a152c02d801300b2077205cc2b313b101c66f9845e80b302f402d89ff00b210a40388013060a0bdc2c18285133a255c477802b04d21a642c480b9053217d44fd40b992ae0bfc1828d5d1392361c153879880e310a430f82ff0c320c14152899d12ae243c14b80c50d4e32c401588ef1b6626c403881f1032202e44f840598026016449f421f852e350202cc05b017a087c2a5847b0c3612244ce895703b614ac3078d871392016444e89b1006e33cc0a3843d11de38dc01589f10d3216240cd858f043a03044fa421f80b602f410f80610a963684307421f80b6267449681db12ae2724487813b1bb1076e0ed899c817b27b430e861f0179076e13589f6817b15546bd40b98ac620d202dc05b0b0a27b202dc55100b602e410f407980c20b9c31d405b8aa201e402d840b0b3a10c4029405b8aa2162c2c289ff0c0617f405e89fb03b61224241845d00260d9438487071962162417a893b129e372c6c88d4b11522354484803100b6052404742f599ee162411e852f12ae0bd4487814914ad076e11e81da8b1706fc4438ca7009b01343b9455192f601e43b9855103a2221a2a8c3a5075627244d880b913ea163c1f189f08a4f087465d4429802624fa03cc9ff085201e44bd41db8026076a1b2cdd50aa2149c4b34079890611ec30c861b06ca01e2214c58513da16844ef437b88520dea2c2c60713fd160e019805d028e023a2bec30105e60a1229bc5371035157e2af8ac1145604d454e455f9532287c0998a248a9300446a24545962610ac59945378fce05dc4094533888e2c5a296c5c91cf914a62a585a685d7152c2694065897e185c20d8495099a1bec61d86ef0c7a18e422482eb00c9122e2458a870dfa30f42c986288a4312642458cd90a290d6e18882b906b509e625d841304f2226228fc4c50c8d146e2bb8a868a2b0c540da450b8646059a283c65d1c2913ae05a84ea880329e45908401162911f61a2847c8a0b0b046624343897622620e0c343038113ee19382e089d72bfc45644e981a6058a174c2e91c4d139e18f8964894b19741e1447d85823562239c24b075d116e16c824b1a151166337862888af0b2c63843ff8cba38321d7c32906cd050e0a18a9a87170d2432b8e5886f3193c146437799b20d6a0c3c173030d0d3619b817085fb0c9417e430b86620a22184c253069a11f217ec25305820a2215fc2dd11b90a561a18a8685271bf461e879484f70d344a0427999a61332133c24918d908b634a8572835306a45c842178986117a104c2d71a1507ee25384de83bf0a6450c40db81b62a7a0e6c253065a38e20e2c243198106d619e835a8357026c47d8cb483532e8c2238ad48333052449e41978ba235e2095c3210ac6125c314410d94f60fec58d407d876636c203dc2c7199101e626e866280cb0ffc23940638c3e186c1168584809b0e944e4403591be1de200dc9c913da0e842184013803606e40098035139a06cc4b9804d08b100d600d80350a36151c0d981b900c625fc4c1861f0c36163c2c1898680c7006c01a851b0a8e187c30d80630b3a165c2c18a0c806b187c30e855e8027004c01a801b0372222c0d9887b0c3e186c2cb86cb112100d601a8063803606e44f6404d8c3e186c3654035803606cc30f861d0a520e9401a85211a1201346aa806300ca165c275406593060f8c4bb40638b4216544c3404d809a006c01a85070a8a06ac0d483a50a521c1c67b8ea3088a1c34156806300fa04c409580c90529018e487852f13f5013600d80350c3e18742908d09036a06cc4b58597134500d61d2807b006a26f428f801b036625bc30e859d136e165c74f89ba806b0e94294801b036a00d46e2870d055a01f40268992806b00d41d280230e0100d627f83a51b19006e4ab82bf0036019403185890e0e00d41d2807900ca34b405ec4ff13ed01e630189fe806b018c2c487070d4e324c032801b038a00d405e80790a0d00d601a80bd817a25ec1498dd50756165c1c540bd8c3a186413d851f0ba610a430189c10a020eac6b04035817a25ec3018034817b0f8c05e810d075e25ca086c0bd075e16744e740bd86120bdc23d84891b7e0f9421e8217032d01e603c85a10b7501e64bb89c50a7e0662031c04b00ca006c0e2806307560e9403c4035806a02e44ed407992f6353c1c5406380ca006c0e680630c06270401181de80c701940e6820904ce012c00d81c500ca07340fd870d055a01e43838d4f1b22043410e89bb11a2229404a82791a96241403180bd150626a205ec61f0c3602f213cc9bb0c3e186c28589be84cf01940e682090e1a0ab40118d6684130a4c6ea41fb8a56012c4b780230a02077c4c585510a021c243868c93055a35843bf80c30852239c098803f04f2042406489010272248a0efc5010c3a186413d851f0ba610a41bc8c8b1ba9073600d81c512f6012c0328d4f039a115c032810d043a34820e6c04b1a9e141c032801b039a077c29e89f483bf16740258d4f0a0e07ec29f81de83f70f8c50641df8a0e043410e861b05f9065e13c804280cb006c0e689ec8037019400d89ec80cb14542aa808a803f187c30e8a0280370afc00f80130a96077c4ce801b074a019403dc0230a02065c0fd4065874a14a403283a50e1a0ab4492814500f9) (q (ReplayFast.packedGroup 6 0x1a5401a840d1ab623a43cd87610cfa1ecc61886fd0d262d9406989ae881b1a5401a8d5b11d21ec43cd8761081a12e426886fd0d2627743d9831b15fa1ed425483ea91d3104434a80350eda1d5c6ad84b909a21bf438286930cee30bc18380b901a61d143b782d31d79201624b84991009239e24c849510051fc624c84950fe12396555842b171d22de20b8b1a91471eec3b387a3116e1f022ecc15b11450676298829d0bb21c7c357819c91a7234c05480188dc31b843b1875101b21e721b0c33306c1047e38e8ca7023d238e15987a891c31ecc3da87950f35229e18b84a5867212922b7c47716a50c0618088a68ad315bc2b484f891a7234c00c435b867a0d6a13ac01304e92376211846088db037423648d39a2a026216dc2db048e06140408e7681730c4405c40ab823a234a052c0a5015522c60308b588b73132c3318b2c894b12e416bc2b70301082e16b85b90b921294283820b1a4d00d62658695071a08e42658695071a00d445888dd0ef522c63be84cb0d2a0e3401a875705ca31c43b583430e7230f434986210646312465a85b50ac22384458824d06fd23862658695071a1d5c6ad841d1b0a034c0b3809b049a2cf246ec65d1271236e20e84a907892356030846291a7046400c48d1823203940a648b18eea1dac3b6877d11621dea264c65d1c4502f62f380bd08c50f7e1ef84c8919f00540068108919b15b413b48cb84ee34aa464c31319b502ae05580188bcb0cdc327867f07720dc42df85e4850b193c2b6828511e2179645d85e51a5503b621080ec8b5f16bc0678426918f0b1c5aa48b986360592278c4f11b5922d625184d7082a1c32459c05d025d1c8e2b089028b6312442d884268e2f1c5c39148b1868622be63a87948413092410448ad8d2630e2454c32506d922961e08543079518d6190863491430b74309489d8cae37ea44bc9d10df9224e1a486571cc1224612985f088fb11f46808504911b0ae4445c33d0f2122062b186b2875f16dc37a42c9868a0b241d7487f867a090c61a889890fb0cf46b4428d851a3694634487b862636e243cc24306763372372c3230dca34642c98d1090eb10442bb8d108de7158c19084110de512260f28247091103b607689aa885b10b44be42d584920b52439c6611c1921a625c81da90c717344d048598b9a0bf212dc25b1da5206e2f585e109f11e5e08d80ac8f23319c36640bd8c9e02f429f83370c9e0dc23bfc11d190e02b605380ad00311ca615c86918ac61a42392c40d09a1119e20884668e37125c267430b858e0c2a32cc65905e9194633081fa89c313843288e6c8e33130c2d54713993e00641c0843a8e1b006c24846d98cb60a3223cc03700c2023a0d5c37d0db216d445784790ac206ac66f470b8946328a381c29716ed1c0632c84de8d131a243f5430b84a60c2a37cc3d51a52330a376c34b1ce91b9619186f28db312a44748c4901a61cc44a38acc88db1e54029873108da1ba40ed46cd86263592365c3131a31187e5fb844715e910b636986e90d9a30ec19e84bb092e187c216451f8caa147a364c0551abd1b162538d3c8c6b158c31a46c3866e0dda31ac411092e1c4a216c497085912b609e8a2c81ff12b407f8c3e861b19741958370854712bc31a42a185460a84186444d8ce21132352c06d1b35001630680050c251a8620a89788d370cdc68b46918642091462886288d131fd43ca87f08d030c1c373866e8cfb36dc4ee467b862a336a2e0c2c70b8119be0ba83f0887b0d1c21e4079876e01e2323c2b514b1047e169811e88630044218464582e625b2282c3450a0912862508e0486130b1c18441978662065a03bc65500ed18fe1db8d9c83eb07f40fa42278452089a2e0c34b0b8113ae16f88f486ef193c53a42398692195c11c418186ee133a013c02719d20602111c4eb115a29f41118a728c7b0acc1288c7e8c770b0c465435f9d7e0d7a31cca4f15ee04d455f434d89660d3230fc63f0b22134214fc2b304a20a7a096c12d14760504510412d825a04fc556461d859a04922e8c5d1027204fc54d45d1944204cc51445bb85c6234a2c6c14502722b622c5c4a3159509be3498c3d13c209bc57c4585881e39ca138c5b504e1154616888ce823f047c221452f8cb63862247c4c718b9123620a84e287f30fe453b42c58ba22d1a144c253058a0a22244c571116107b60f68b9e890708fc394447b8caa0bd2239c4c30cb6137a22cc4b703b510f617184728863005c00a88c887ef185c1fb83f90d8a1ce431c442d862e38cc1ae4429898a19641a4864a87d71a4c61e89ea86cb10f47528438866b1a4c61e895118b6189a17fc33d07d10bd62538e44854b36bc2d486990e36176a044c4c50181020e04480830031030e318847504ee192a025c5010096375c06141af89e60b1c12984f509da06ba142c33511e215b464a856709f101de2f4848e80cf019c1c84047808e01da0fcc5e91999076e24a84ce81b705d406d417f8986369a05ec4c70bce191a031c2c71989016e24b84bb08b1016620d8053893610b200dc0630036016405e805b00261234241847b091224fc4ce850300a627246968709196200ac4778db313ee076c6d7817f0042009c44383eb03760fb44bd81f913e1018e00d8059017a26c46538013127e140c4e48d2d0e12324c43e4053994e016200dc059017a) (ReplayFast.packedGroup 6 0x189c069809b0ac216d410c456b9216044e150876b022615b4263856a8adb15ac39084848ad73adc2a086fd0e0a30f433b8cc71026107e095883e82270a843b589070226172419884b71d6e16fc2bc82a304a60b1c2b2856b0bda15b420f84f90aaa33222b6ceb70fe215b419d845c8b7f1f0c3ec85bf0f9d15e625b829506761854247c7f704ea1fb2089c4b3120e1724697856106620a843b58eb70e42044c12982c7050e05ec2b68579102e123c40f456d9072123c4204113849e044a14ac83304ea2102089c76b1d6e12dc14a844502521dac75b84b715aa044c2b688110c9620da427c83909ce1fba14ac7cf0f961f4c19d829485431ddc150876b06ee1c5e01a877b03de1da2378c0d30c590bee25482fb1b5119ee3b48c8f01360902336c4830fad14b62418c310a5a2122120c1e304821c5c0954649813a1df22f3c09d10a9131e24b84990fe9117666d867b0bbd0a8622e82a10ed5123e24a809c8543123c426849710760a84324448f9076090c19d83310b92241c151866d109d11763b5877105421172242c497092a212222ec243006a1bc203dc4c70bce123c431841d0c5a1ec422e8ca50d4601ea150ccbd158e33aa115c30913e609ec115848505411f862aa860e8ecb05344598c468eb317a43314723892e04ac2098e1289d30c7c274862c8e271bcc37e46f1849e2c0a363c31f09d101962ad85d70e7619c403244cd85e635d220dc6fd08b10c0e1818cb501361c8a1a4c4130379019624c8155083601941a48448880f1ba4363840709991b5624b809c84ab1d940958758841b22f41068cde81df125443a40cf84aa03bc0678d848d630b74307467b82ee18520ffc313047e07fa275c31502ee13aa328c4b902e9079e0f3809889d71264275464d849e3ad458544eb8972104443c425785be17342758d790c26183412b89ca8c970c4c43f46499d7e0712316c5cd1329185624c867a85af12dc19c8317092e0b5a2e2c4a905f50ee60a985cf0c250996254871284c3045c509420183c6158c30a820104c207d41dc42018c2a1ac413289a70401170e51e8a44824f01ac09345bf862a21fa2ccc00d0205160612c80e91c5114d61698d6a877309046e64377895e16f213bc64f07720ddc2e389f905e20bbc66b856504ee13e432485350c110dc62f6836683db0d3c32783b90b020dc41788599117607b427c45998c9e16fc66b458189e61604465457f8ad6170a2bcc1e304461b444d9403b866e12cc72b803a8a1f1adc36781f0895b0cf436a42f98af2090c5d3425b8c9e096a142c34f0c9e0a12061c0c30b920b7c17c888281ef039c07b8018850b0a1423a864d0c9615fc256425b931e17a466582d308fe11d42c0857f04b613e42e2850f0c5915f626186508abb034c701433586460cd211ac235071d0fa615987c4878709143a342c18b322cc211ac0670a7e329c11a4207840e15f2115c2c10cae17a43788ccb045615741e1427589760d042eb827508d20fa23bfcc75025509d62ad811304e91bce16388908b0f0c94706456d822620ca2b3c5cd0c25150625b84ce8a0b068413d43c39d5e161c2a0850481870cb432785c9078615b42b380c28de3195c50446e783d6178a12ec81f04ba20da185c5c906150da6089876e84eb175c378406980d2049a0d7c32b07fd048e12483688243252437d40fd8bde0d2c0ac832f058e06bc12985b3118e048c36d84f9024217044c680fd00320a1c0f582748b7b19742de46bb8cba3952350c65d06d918ee0d081dc8c6b076c3ba45e3869634322efc3130fcd07be2bd81ee8a5b1b9c27345218be21fda272c5770af61f8213fc577105105d60ba85de825b04b4460427584fe09d2256c64f11990c061968300890712e4379447982321dfa1bec37d0d41105e09d84ac86b705e41ad43f785be14b21f5c0350eed096e2f1825a87a70c9444943b3876611e21b3c34b0c7506be1a581ae84df0c8c137434989820fda17dc32307d5030e32780c283eb18540fa42278c2e089a15bc1770a410a5624a88c884270adc109425d862624a2111c33b047e226a109c31513b107c6189848283df090431a41b78c061aea01fc3d303dd00ee0c9803f00760d32025c3ab009506c62fe8460806b07c45a18034831330f471088ac813b15e414a403583e2139405f81f1049a0c9c707818903e20934193809d006a325c0df81b703860d9c17d821104260fb41f383c0813b06240f88035192e093419382e303620d9c1e483c705f60f9404e403583e20934193803504460d24474836684470304111876a831323a40f8824d064e00d41b383490996104420b80c10ed62c8453c8225160102be0f280af03ca06240d188bb04ba234a479c47708ea117a478c597164123be01b8033087523a617181f091cb23945d048d99b6a1172460cd39145922fe481845c8a772a7c594842b162106160c288d918c114461718ca888872adc522813515dd0d8e2fd83c6835b339c2884123835a048c221420580260c9c10283628363325c2fd853b0362118a051c0a30e7d177e0ed86e70bbd0b1625582c4916f0f0401b83c8881b1b4c1ccc411118107c60f8840d121600d42dc41f18bce103401a88b707322cac12f81f1030a156457d8b230a0622fc74e48b7806a132c20888b68f63107422e806b0b5519f619e8339106d170e25785c2881b))))) (q (q (q (ReplayFast.packedGroup 6 0x204c07d881d062e1dac19d82a1096e3adc66d40fb81621dac04e83d310260cec15084b711d63adc22e409d903e02c404e876a819f088c36881fe816301a406780b101fa1d5a058c0690162040446d8777096e033c0b8814f0ed1033e03480b10996236c080890d0b9a0b7c07d812106a60534623805d039e033c3098cc90eb204ba090c0690162173407d812105fa1dc2090c15f024201a4058810111b61ddc3b8822b08ce1bec37e8c3b02c6156c3be412180d202c446d877701f6204c42c822b08ce2044090877c829f053c38d877a82e301a43b886850ead058e61e81630dae1eb20b1c12b0ffd04061628197095603ec16f83c508421d92077c83510aa156c42640b1820201a40588e7101fa1da40778777029e11643ba414f8dfa1c1461e86771b060ce40b1883481df01a405882df01dd040622d877081fb03cc197815904a60d2c0e0828881df2d14079832f118612c40b880a7015a02ac040814e81631da43f880fd016207143f7824501de07b43fb40b18fe203f40f6818b0202350c03480b10cfa0c7c1228cda820301a416f810083171fc40c580fc838b03f44e18068831701a4058818b06ee20ca0c5c1ed06ee21041a0851a81630b7c198861901620c2a080c5b30b920cc427782a30aca13e440d87e081fb1da4241877a81df12ec19e845c8163094c4ac80f702ba1b9a04fc281043501ee432855b10e101a63a280138026027c034861b00f624ac62a407b80261a5404f8013048e004c1f5809f05aa01ec19680ef0136131c2a086fd0d2602c468187f505ae1fb2077c1e518c102c63f789d1107d01ee0098069050a027a034c0131216027c16a84cb0cc623fc009890b013e0b5403484b7052a02c433e82d7092e0c5c41b848b19b501a61f5801381de0cfc03d8013158a034c0778721090a0cbc0ac809f00d203f425c856b0dfa1bac61e812b038a206440982d718be20442da834b04a60b1c1b386db050e062c2f640fd813e03f42418813114e2042034c07b00262b1407580ef0e42121441f881d048a0c4c08084b919b60cf419c8855106a0c24034827a8203027c07e84a51069004e03d88c301de027c3bd849702021ddc2a086fb0dfa30ec3778c3d0256004c0b1855b0456207a009c4b7068e0b64197815904a6199436d80130389040611c81010ed234ec09587310dd218d2009c5c105fa004c218847d03d600642ea89311c8101ee077833f013e084c03d84b901de131c10c825d03b62064409881f05ae1414408425d898e12ec0ed88130fce1fe4372842d0b3e016a10cc0ef013e21343fa881d107e12dc1228615067a0ce442a8505106901ee10c825d0efa01ec192834989061f9a192c4830ca2205a12ec21901de131c109825d0fde21f43f3425d8976086407784c704260974398812b10261044372425d8cea1ba44a886f109d1086607784c70fea207410c877d00f614b210cc0ef042620fc2638874842703bc1e9833f064a03bc263825d0426086440c87e7103a1c4c2a042199a86131c0ed884d0fea21542a082190dfa216434986c684bb03bc26382131a8609740ed8819102209d440f41db825606f41a4873108161ba40ed8541108a1fcc0d5884284bb02c4426421984ba0864190856300b5084e07784c70efa12ec10987e7103a05d440b85cd0952268420e8335102a1bf439242138976084a12ec6930d2e1bf439981db02562122109c0ef042618b40698411098e13440de86fd0fea1a4c6984213898e14b424187f481df241c1bb80ef0f9e1f2c43d87d881df13bc04f83310b920a8c2b2837106ee241c109872104ba123c40f80ef102d123e29086d30dd221ec434884a84bb20cc42088390682125428d421389de027c19885c9054615941b88377120e084c2b6825d0eee19bc247425d8df61c1461d867704b915b614a883a8ad7076c2a0884484bb097429088190ab62042109c4ef066217241518565013e0dc41bb89070426119a274c7f11861084e382867709d2204440982130fcd13a638286770dfa1a4c29087ef109e126427445218cfa360a277c4ed09de15fa1a2c669196d0cfe33687ca8027094c2f18013050d08ae32b88a883d30e8c5f941c18db617020cfcaef088e2fba0c7c937031e164c2cb8c14831f307c2ce8c1683131aa40cf418583d60262089c76b013e32f41bb88df0ef61a5433d409f8ed60a84089809f07a6063c0f48189030a1f5c3ec87c30382102c20981ab0fa107a63908188831f32240c4c7d308b21bec61d89110fb1061624b84990f91050e0a18a28813f044c3b582a1013e0614129837705b20c94222818910b2199423e84c70baa15042f389e70a421bf20c4c18504a60ddc16c8325088a12142a085e70df61bf42f88c3b0312063c48887f6831f094c16c818f068a0c940ac862503d217b423e41898a821bf461e86d50256207a0c2c3250c3608aa04fc1130ed60a841bb82d907a602c424b85410dfa30f4192809f013a04ac40f833f0fee09340c440b1906a09d442a409f890a15042f3809d0dfa212c3758c3d013e04ac3fb881f0c4a02c40698c5f0b6a09340c242198fea2124273881c838b04ac40b416382562042089c2a10ed6044c2b5816282cb0c5c66d416382c61a5425b84c70a821c1433b833b0486071430a87f482c71a544028541107e1fbc37e83230d2630f40b181650c52) (ReplayFast.packedGroup 6 0xfac111877a830f05dc0f3809703561264340818707d63ad20d5c14f0ead05de0f380970262053c67781ab03da05dc34083eb03b506ae0a781e7012e04c467781770d020fac326864f03b505de0f3814f0fdd025e0a781e709960e3404b862102ee0fac0e24177812e08043a284b7092e0c440a781770822134437e8705187a19dc3138629017216d42b0803b034e132c3ba876f02e202540ff4177834e12dc3ba876b0eae05dc205841303561dca04bc77b03ce193c1bc81ed0c9902560548095012d053e10081e70d2a00ec65e814f092e088e3a287290ed1053e0a786c30ef5053e0f38239006a00ec65e82010446053c24b81c508da0ae434888168473079c11787770472069c3ba423984461dea0a7c1c5103a121415c814e8447079c32785e5044508be1158cbc81330bcc04c422b8d2a00ea111c3790c9908060f3877083f31a4c20d41ef848a1e220f3c1e7113a07bc11141bd88221e0425c81bd0f4107be0f381ef0652195c1b641ef83de08e43bb86810ead07d634a81c483df1d140f3889d0075079e3298b9d0ef61da40f7876a838b00ec19f40dd80d21d2a06cc0d901ba200a0d1c4710805064e15c81808227044c3e6418b987a1a4c1918cb502ce158404d8b3c82ef0c540bb849910f105ee0e282648257174454f41018936320a07ec3110401033e24e8954802704c400940a98152079a057c22f015d010e1f086f880771da407e803b013a3224172877b008608e432b87771c2a092c08087730c1613542ac85bb03f239e421b818a808703f401d8c890ef604ac3938c3b1a76033c07e82e50496010c0d180fd0076322412d404381fa092c70a803b05ca322404e804303ea03e42e781930aae183c12d808d02f507d6021815313d210fa041c0831882006202ccc7b032500ee3b4803b0ee9012e04d82410ed500ee07e803b0096088c1c5877b1a761df43ca87271876226421e876a8097027407e803b092a1dec3ab876d064216dc095815501be1cb439880590d7219d43bb816704721df438b876b068e0b8417888890ede0d041288e2d03ea09ca01dc04b01fa027401d865d05ca0cac44a83ff068e0234646855909aa0ee40ee8cb91a3d00ee32e82e5065600ec6438e591ca20ffc1a383ed0315012e07e804b045608e412dc7730ef634ec391422b80961dcc3bb84b70e461dea025c22301fa141c07e865d065612bc318830d05ca2f1c098809d009614442aa8b610a8630741348bfd157e36cc06b8be0844702743b641b396da2f5c0628adc8097010c0d981c703922f845c38a4f0096307210dc2e502a1086606f805882f705ec0a8418189760602100c3391aad078e167863a834f0a4c22c41a38ab2235a0c0c33d030103f607e876882c70f9421d40fd8ee203f404e83130eda09140d1824f0ed60cec0f181630ef6125c095856304821cbc71a809b0d6a08046b889b3130209ac73d898882c7068c3b5824f013a1db407e8e6f190e00ec06980e5013602b40b181a70edd068e0d1877b042704ac39886e9092e088a0d1c0fd190e39bc07280ad013a00ec1228411034602040f682e70efa07744dc85770a5107c645789b8832f15ec13f40fd8ee21da407e81770932097419e80fd02ee07c43be4117822e160207ec0fd0432027410d87ea81fb12e40cb80b504261fdc07e825b0fe103f60cb80b504261fdc20884cb0a6e027407e8e1304a903f60f6827701f9084e20885771372101c39f41978ee2065c67587570ed207c624184eb0ef607b43b541978ee233ac0f88261062a12640aa809d0822084c25c84d10dfa1c1434986770efa30bc6818d19032e026c66781850455098667582198fee21ec3f341f199d607c424c809d0822084c25c821909a107c6675809d0fe207c410941c582ba07120ffc5e903fd09761228ebf113508ae1158c3084b709dc263423f8aea175411e82b10dd9086e10d846684571c1433b86fd013a203c3f380b910ea204440f8c3d0d2612a413b85e9103a07fc19a8381060507c63f38c3110f6086c3fb40fd8fd2088c19d817703e21bec37e86ff0e0a30ec61e87150cee0d0c34486cd01e60acc07e864f03f2104417542198dfa1c1433b8218844712e4723421b8fce1bf43828c3d0cee095405c82230fda096c3f442198d2605544ee88b916ca205c0cb884a8427203c43d883084071fbc4ee883883e307c4415415b8216056c69441ff85a6145c1a58261003107c60bb87ea83b71e1424187b4838b12a424883d104c90706220804304dd06d63da80fb0f59065e18c8617067a1b2c33581b4831702342ac81dd192e0f1a0bdccd106c505c607c8381087d02c618880b082c7078c11f83110566143c0f8863d0d9e16d464882030d35053e122835e8243201c2ad87fa81f7156c61980b881630acc256409d813a02c407d8cbc820312dc39140fd906605dc3f640fb958e02c4675809c81e71d9c0bb87b681630f4c69d8769016204ac3938c3b08b6033e3b588990ef902c61bb877a813b01a404e8493016221dc07940b1813a125424c849301620a8425b876b00d2033c079cac7098d033e2de80fb01fa03cc1a683f71c9a026c0bd80cf107103f63f7864b0fed03ee3f38e4d102d027607d80fd01621dac04e82a1096e133c37e8705187a19dc111841e81f7241c07d40fd87a603ee05886490ed50276058809d07a6)) (q (ReplayFast.packedGroup 6 0x25601d84cb02e2045c04a808280b7012c02d801300f7057c46f405b8096016c009803b02be132c1c6877b04161db202dc03b00b613ec025801302be33aa02dc05b03ea1dea02dc7b50f26004c04b804b02be03cc01d80350eee12641a187390dd6069c63487b30b6a037c62f404b80f6012c46f80128097012c21e86951026084c02d404b80b6027434a8c8f00961da204ec6951046076c04b8e8300b6204c3bf889880f708ac3ab406984a60c9c51382cb15021cac0a68153040a046c0be405b82ca1d5c3bd806900b601ec3bb8035035e10f404e8e6f01a6321c04d84bb0eda1dac3a2876f0ed20d0c15a825106321acc39c85610d6e09c434d407b80b61a5404e81af0eda1d14323876e80d308bc009405b899200ea009c07b0c42059402d809d00d2044c1048013099600d419680970cc6095c051407b80b60274485877a80b702bc05c807b0c42016c0bb81bc80f7016c417807b191202e6057805b03f2126402d88750f3501ee05780c3092e01ec25d8013099e1bf43498951017205dc01d86e0817302bc061807b0976016c3ce817501720372061c0af093201ec25d805b0226133c37d86fd18761a4c37580d90186036c07783eb04ea033a077c49900f612ec26786fd0d26016c3c084e70f39036e42f82e912c9033e63481230b6a033c42d40c3815e036407780130186041c06d40ef893201ec25d84cf0dfa1a4c02d86450f39036e02d80db10b90366061805b01b9030e02d80b903ea20ba05cc07b015e126425d84cf0df630ec0d5855b0076016c3cc81ff00b620aa057c05b00261faa03dc1f900b701ec057805b0172030c25d80d90932133c37d86fd18761a4c183875301de17143bb40ef8ab61d3206cc0c3097602bc07d8497099e1bf461e80d907d6060206cc0af00b6030c07d84970976133c37d8c3b00260482061c07b015e016c05c8231093207b406c82fb0eed02e604b803b035600d406183f10df630ec07781ab01860fc437e814f035606d406181ab07e21bec61d803b006a025c05c80ef82ee03ba05cc0c303560fc437e87050cee02e40a7c9e105ce2c3205cc09710de02e443340c3835612dc00980c301f6125c26786fb187604862ad87ec818706ac25b803b0026044c04b8801101a125c26786fb0e0a30ec33b80b909f6048202dc0af00f6030c0a7815509320c6c16681650976133c37e8693187a22e45b2809b01a6061c0bb805b189215842da81c0830f126425d84cf0dfa1a4c183875282ef044c1f58249064e225c1f84155818605dc0aa801306910606009825482ef02bc07d4155859a31c4089414f838a030a07dc0130fe9030e05780970b7102be03d8c89015e059425d807b018603ec24c84cf0dfa1c143498677060e1d3c05c874c81f7059403d80c30026356c3a181930ec102be03d8c89015e059407d814f093212ec26786fd0d262d9445c83070e0a19dc374831b02aa185c3a3874f067a0adc44d826303e60bb20a7c1650026356c111876081f7069c03d40d9812e1a043aa40af822601ec01d8457034e00ea03dc0130226025c0578809029e036425d84cf0df61bf43828c3b0d2619dc07d831b04720c1c45c89dd0ab6026c3f1807b0076016c4f085610a2a099c430414f802602bc40480d90976133c37e869301f62d943708013015e202406c8113007607140c38013015e202406c84bb099e1bf434980fb13ba21ac4f082d3012e132c3318bc681f702bc009880901b212ec26786fd187a1a2206cc0af0026025c45140af8026053c25d8203015e06ac11c80d9062203ec6ad818081f70ae41f440d98026053c10180af0356041c25d823901f6080400980d881f7004c08986bb0f8d02be05780fb03ce05dc3d441e781f6004c3af40af822602bc24c868102ee0fc437d86fd18761a4c2ad88b910c21f8c04d81e7007502be2578013012e08fc37d86fd187608dc37581210ab61f1419587fd092a02ba11fc01308b21d8a11bc03b0026025c61d8b3b0241080e0a78013046e080a11cc1ab0026126426786fd0d261b845b242038026080c0d788e68407053c0d784bb099e1bf43498013040508de6ad8223867a0c4425d811305fe0604543823f19b507fe0898187867a2a1c2ba8b5e815f02bc44240d981b22a7a0a7c013029e025c0c3822303fe1a4c37e8d3b099d061e00981868463004c111c0970fed080635d811283ff06ac04b83070ea907d659d803a838b044c22b803a802707d400981c483f3025c41841f5838a05940fa8c6706b507d63b8843d022507b604b885483b7025c42041c583ea044c24481c503da0cf411580690786103444d81db06b907b619b81130d4208ac3e741c5845607120f3c57104cd076e18887da838b025c3ec41938622064a0d5c3eb0075069e04b84cb0519061e04b87bb0ece05de0fc89dc82cb025c3be40a387d612dc3ab877508b2069c05186fd0eda156c19686f30edd053e04b8499092a202a089c0971a761dac3be889907321cfa061cafd007502be2da865d0c61025e0578097013a079c2658695071902be04b8069018602740f2832d069e0b6c1238c61046e02ec0578230812f025c3b640c3812e030c009c0130ed9030e04b82010ed6044c01d83eb018612dc19d877b0486125c0b240c3812e044c01d80c30ed9025e0bb81e7012e04c40a78cef030e07b40d584990d02) (q (ReplayFast.packedGroup 6 0xe9c3b9407380e61dca0fac3a50ee507ce1d1877283e30e843b941ef873e1dca0f6c39b0ee507ae1c4877283d30eb43b941e78a9e1dca0f1c54d0ee506ae0d58bf283bb05dc59340f3837a03ca0edc4550b5d036628980d8832b065401d41d7802a16620e6c5491a690716204846f080907062d5841d11b106f601d86551b4506d620e87b10b5604640bd4099822602620d7cd1d007506b62f088dc83572bc42238c1a80b3016456141a782c21d0a0d0c4a3042a09b41f94193948205145da418d8936188c217418b819219842ac818d028e0b8c0c589d50ace26120c6c18d082a046a0c6c66101923344035861105ca18720c5c57d01de04a2091c4c30245061e2b1875280db151c03684c3072d06060a587708187030c3b9417d872228cc0a8862a81b7157c0c080da82ef2bd409c8a4c82db05dc0be816c80cb019428e4181826e04f4510417d8b4223c20bcc179160e2c7c2d08b2e82f305e42cd859d160105e6582859f163905de58282c1163905d61ea899082e70e1c3b9411b8792046c3b9417199fe1dca0b6cb010b2a2c220b2c4a31a79058e30681ad0c21057e0e4836a82ab11dc6c9414f8cb6171c4fc8d8907c6138a0a5c1730ead047618a8917196a16d42b082bf1106034c7018300823733c408d811d1481050e3c981730eb504ae0998ab0819f14c406741238dc6137a090c2c3039904761d08a4882370eb40f440d581aa29f208bcbc302762bd2089c477168103ee2e880fa81fb2c3420b8ac281f704ac5168135158503d62b78d3c81e70e3c705853f0a3d029e053861281e3131438040ef865221ca076c5d701710396602859d1801037e1be84811a650376276899881b7050c56c40d9877e33ea06ac3fb1631033e14c85a9054a176c000871f0d5e01fa009c0130fa9030e60e8be1073a2ff205ec58f15e102e625e864101631cec39e86710ce6068c22440af89861c2a053cdcf13c6245a052c9b912ea277204ec0d50ee502666c2855d0b1501662998b2a806b027400287770132130c2538d3d081611ec04a8695006a01a4385811f1ce60162051c535076e1c7204ec0050eee026423d80950f421f0419e84c30f220acc385811f0f59026600980950f7a00143bb80690f72126c34a878b0f3e09142b18c650e6619dc07e87ab012f14d4046811e812b004c00287770d2a12cc04a84730f7e1e2c19e8e6f01ca00143bb8c8708f202b43c882b11c4901a607a88ed083a05b46b8808305e2029c03481491cd609942fc88d4812b11e405e408381e2052c56780a7015501ee25880ad0032026468d406981ea35c4468814d023a02b2032c5c300ca302c1d48bd680cb0eb4683405b866634540528210800b2b1c002876c806b1e843d18e730f01001601d80351cca00ec23d800500ca07ec271847f0d2a39b4041807b00b601a2041c4a701ea058c6b84065800a00ec23d84a70cb61a5404180f51ae2025c2da8603029a054c087805d015a03b404e80650ef60a7c04a4065807611ec002865b0d2a020c0b6830f1ae2129c07a80970b6a180c0a6815300ba02b421082f702b210ec1ee84b5013a043c41f88330bae156c032873b08d2113204ec8410cfa215441b82b30dea1e3a04bcd85087e11fc1f284dc810700ec34a865b000a11ec034808300b700ec34a877b01e2129c22282e700b602542ad80b10e761dcc0f786711bf102563c185850f4d020e01d847b000a196c34a807b80d21e944a688e080d3210402c885480b71c2c20a808d0ab212041f783c91b2a077202cc7af0f761e3c1598339075d0016034803b091a03c434a82d3006a0d2c23d8445111e0684621805b0032352456981eb05e21774153875d00b201ec0f185f7000a1dca03dc1c907710166119805903ad01a601d8069007600d422280f10d2a0b4c2538159111e310c02d80191a922b4c1e882f1069606842ee82a70eba17ec73181dd116a0fba02dc88f00f500d602d8c4f006a1db2032c94d0c4d016e01a8ac7002620b201ac065006a016c01d847b1942333c0418829016201a4410408381ea352404d847b19420c743be8769097e220202dc065006a00ec23d805b105207c4412405b806a00ec23d805a80d303d46a482d300d101ee62180ac80d3045c3cb814c80cb019401a87710ed61a1432c805b8eea016c3be4065802600d441e88270d0a0e2c423885300b725c43ca40358ef600d43b5404b832e2e9a01ac0350076016c19b8ad306a6012a02dc03b08f61df2025c65b1ca231dc0fd808905f100d63b8803500961dea01ac0130ee200d442884b11b76039464786850c6e111432e861902b219fc72883df0b5a109a01dc0130ef100d601a838b10aa00ec025c65f1cda347201ac013006a21042708013107900ee00987be806b21b423d886e802700ec009803502f21d1201dc013006a0d4c265822b071900d601a801300f6012a01ac03b0096057c00984cb071a00d427d876a806b012c04b877d007600d43bb84b700b612641a18739187a31242da82790ee601a43b780830eda231403287748107004c025815f09960e34172805b187a31242da803b006a1ddc24c82190eea22ac12680d3031501a6009804b02be126401d80970efa09e43b984cb071a0b9402d83430e7230f462485b5196a15841938a81144e02543ba87950eda0634034825301ce0a1c041815d0409) (ReplayFast.packedGroup 6 0x59401c81ab037a0c6c17482bf0036033c167840b023e021c02a80910412314c3ba877d013e04542f5856904f202a446980ab007504561748c53057e0b9c30784630232234c05f827918c631e204fc57709820234100832504a60d5c11c81bb038e048c4dc87390e7a30f43398b7708060a7c23585f50c4e2fec14c87ac8123020404681ab037a0c6c15f801b019e0b9c08f80870262366c6f98ca71b02183c27a84ed0122174c13c825f0efa15dc6138a95007e2e1202ac2e900f602040468165007206ac0de831b057e006c06782e7023e021c5da8df3194e3604307809109ea13b413c85d3168a006446982a1064a114c481867d04a6053404d80d300aa076411e83590d9e1a4c0b382670ecd024617482bf07ae176400c815d0542108c22980dd029a31e46318d15013d01ee0d5831b057e0b9c046811f0102021c34a88d100f609e406e8d81176a009c3b880518d2a0a541598782804f2b1c34a80510f01000e040808d007206ac18d82bf0036033c173808700061a5456388d100f602b400c8279012213c463c8cab01ba36045d48b4b14c22f3c196802704d6014614a879a80070204046803905d20afc00d80cf059e0b9c04381310516053402881151be6329c02a8002822b2f2c2318b8d0b3a165c01e8eab17990156174860f1d0a0a0c0ad405185d20b3c0dd81c7000617d46f98bcf17522f2c56d8b6b169609ac10f400380360ba422284631d0a366c6c0815b0a4a097c0018adf16de2f940288bac8007079c0018baf17622d9c56b80550aee0672001c11500062b240288b34822b2dcc5f58ae30af63392001c00305320a6c568400385761afc35e8cb10d1a060c00080031afe0454568428b811a0ba400d808701560a842298bc883570adc04540cf85d2107464e80e902f5014602a8d7e80732ce4067803903a60be40e181d5039e023408f8051060e06ac0a3828b06621e7447187b2866308040918bf88357118c10b85fb08ee0bf2091c13108562d4455a8cbf028e0caa067c1d516722ed2028c5f70c02048a01cc0390bee180459c8122807f01446bf403980722ce45e74039807e022c0e985610072070c0ea81cf02ca023404082e9088a17ec0d5827506622ce40674331888a2ea45b38bb108a616a410a8ad6807f155c2aa81c303aa073c0b2808d0102021c045803f16722ea2045c2bf05f900fe04582e9088a0b0c2fd81ab0bb200640ae8275084613e401f863f019f2d2c5b580cf17a10cb61968bcb0a12300a196c50109fe2f3a195c70315c90ca660785950b223052193cab51566035c55c4325907e1edc3b087a51cb61e1204fc351013d0a8615f815d18d507e620e8c9c83db07b45ea8bc903e22f5a0f6c1ed17de035c60541ed83da07e45f9403b854200ea14ac295007509ee13d803a84eb09d401d4113822600ea102c205007503d607a803a8647365c01d415582aa00ea105c20b0075085e10b803a8423084401d4219843200ea078c0f1007501b6036803a8317062c01d40af815e00ea04cc099007506860d0803a80e301c401d4123824600ea190c6c50075053e0a7803a863f37c401d40f381e600ea077c0ef00750c7636c803a81bf037c01d416582ca00ea18dc52f00750c6645a803a86271c6401d43118e1600ea186c58b007501de03b803a861710a401d42f585ea00ea0bfc17f00750226044803a8613123401d4307894200ea136c26d00750c0e6c4803a860334f401d42ff9d0200ea17ecdf500750bee72e803a85f335cc01d42f79a7e00ea176cd3300750bae319803a85d3130c01d42e1898a00ea16dc41500750b6632d803a85af195401d42d589c600ea167c4df00750b1e26e803a858b136c01d42c389b200ea160c4d700750afe251803a856f198401d42b589da0e0a157c23d0ed20dfc3b642899c9e00ea09fcb25027e292a0d5ccaf1add02de03080b6833f06ac2d0819e82e30f1c0b8413d827a0a22153c06100ba392a152c60701b50a8e0b98ae485130a24514413d8b1a2c3409e8ac2834b091c0d242a1884a085a14fcbdd17f2035c60c4295989e00d2149c57718110a360b98bfc8513105c51d424981ae0922143c17317e50a1608b8b26850326e42bb85a683532e242fe81a884ff0f54020843519e9002e343800a84f705946d8403d97b2305406b8bf48043008401e4279817632b41fa42158a62085213bc4511c1509d626c870c84e70ff41fc427180d63494096426f949607cc5fa426791161f9a132c1ff0b49098e6538e0b1b5628cc157416782ce12743ba42619a0a011a12ecc1517ea07d4525425b9496095e5ec8203182909565258bd903de2fd20fdc1fb17b1094e18a85de84a330740f48c12849b2aec0a08bc084932b7409d8baa84830f5421a40138fb238fc009423f8b9a228211ccb9b171e035c5c8423785de35b2119c3c30e9d07961a581e512bd067e0cf8c1084632a2c54780d7152108be0b987768457298c06b8a64800b00143bb42239836035c5ef4219898626420aac155042d0856364829d1ac503b60b980ec84272b645da84471789016e01980c900ba051c02d81028423105466f420b8ade37d2104cb23162e035c58842059bea044e23b856f1be6085a07ac4c308be11dc7258df480e3130c089807101e901d603a877284070eac3b9420186ea1dca0ffc40f0ee507ee1d4877283f3)))) (q (q (ReplayFast.packedGroup 6 0x7e3be81ab01820adc00f8777061236c4063401f85ca0adc022801f0356014a022c2e502b5007e0ba801f06160adc17282f90c1a054c0a8818b1b66092c0d580c1032e021a00fc2f9003e0114165815302a20adc0c5809c808b007c0d58005056e0b942fb830302a60544064815f197204ba00fc1ab035e144c1dd82b705ca17dc0e4824b003e01c40a9815107c60b84044877701d20604097804505ca04c40cb8173180e2eec521802116ad060615b85ed099a38320bac175076a06ba0bac53903560e5410d415f856e057a0b3c2e903f20e0402a4087856e0be41848cd503a6021a0adc1530316054202ac0550369027e04f8b22827f026c054413580fe2db2029c6110c26382c02981708247056c58b410583f20c8c2c18170819b0afc180877704f605cc0ff8bee8097026c34a824f1d6a012a063c1730525002e04980c7001607cc606400b8016024c1378bf0818f002c049826f148d024e005825d0126002c12a409387ca002c5fa8a69018e2aec049801f0c0e2b3c09f8b2502a6069a049c00b01262fd2063c9f113de09fc049c2e9045d01d602080cd0e6e0412005c07500160dcc12d4075801601d409a8c0c80eb031c00d86a3001a335417485391b6a002c1b989ef08160b0c30080f301260c6c03a8607056e086424881670246026c1528aa10a8a1d420b3c695027a1d1c3a9874f1ce61f6209ac37303f6292a063c08b19a9007e15f82ce8017002c60a80c70016007c4f78cd50d46003467a821907aa0bda063c00b17c614e46da8ae119aa11146538b71057e007c4f7809308a2308c10a85a917ce18045f4409385d206b41e78d7a803f28044db8513003d01d60a885ff0c0e082a005c00b149501ce15f83d504ed002e0b380c700e601d40f48c0d0016329c5c182e9088a07a460689f113de0afc1ea849108a2114c6118af3042a04d42d48abb1b663082005c679170614ac51980671b562bcc1f28a93183e29a411480930015031e0f48c0d018e19e45c18a331c16019c5798c2307ca2a4c364826114d1031e0f48c0d13e227bc1748175194e2e0c1f28a6905d211144f889ef057e0f54248845108a6308c579829d0d921aac356868f055a031c0238abb1526010415a828e82ff0e441c7801519d9059e2a5825682bb088c5fd4149828204ec0a4415b964607c458d4149956a1d745724123883a041208ccc13149e07cc5fe41118b520852005c00b0222062208ac141157903960728115023207d45488225182d046650d8225149904565fb8225151d044e5278c1d04062f82043cbf7010e2f6a072cb9b146e07d45c840d98a9233ca067ceb5049e08e205dc123176902ae5728add01ae2bc2054ca2d1646080c588409f945a07d458b409b83021d12043c1ef149901c667a80d90082054a029cdb302a500ee2bb877c8033090c3b5400f80060e1417482bf0622003c20e88ef064605fc00d8054801f022c15b808b0076047c00183850636003c10b84631c9610642fd814d01a60064013812300a21ecc029883e8033003c00183850116392c0a6803301a600ec23185fb0412085c2438071022606f418d801b05d204c40ad825f0bea17ec2ea840b0eea1df42bb8c730e7a1c5400c85611d56168c06b8bda803331cc39c869308160e14481809b154a08c400c883f0936142c3f7401980320914157401983d60e1439a823901ae04540dd8add16da26b41aa8a19044e3392007c2e9019e022c04f81bd0efa07fc3ba81490076000c1c280a9001e17ec45f85610ee20064132400f829200ec001800f024500662bb877106ae26e408a8710801f00ec04580cf013e0ba43ba80a90292051c001838518a606f418d801b023e003c11e8167003222fc3078c79040e318200cc003070a0ba462985eb00aa15a459f400f823201740018385003608e400780870031003e0a380030262003c02a81bb038e057411140a9829201740a381bd0636006c08f8003070a04c401880bb0156015405480e50c02088c09181670472071c0dd815c82cf0d5c192415d82ce2acc5b6815d1699059e06b8b5b15722e040aec26903bd048e5df811581ae2eaa072c60f03a6239419282450ed1033e08c805d028e02b4567409f80060e1401d8209028e1804048c53b0ee900ee173800306e600dc71b83831b7e311415f830107ca0f54174801b035600ec1c28055042e10640a680d30bb20c6c0de8c7b0122042c49987690efa15dc5358b5d03fa307a048c07b0122009a02ac2e901561154150403b806e00ea01cc2b7059d000e17482bf059e0adc00180810f0e027c06c82e70072015204fc2f705f610741ea831880ab000c046811f0102021c17483831b7e0afc276830107ca0f5400d85d90032234c0c2824f03c100e6173831b0102000c3c38373011a0ba4656805500e208140a6803904ea034c0348027083201ec048c2950f6620fc2db8563031901ee34a876880ab0b9c04080030f0e023404382e9057e0c041678275083a076c01dc0d9188a183a01cc2e9017e08740408cad010e0b9c0de80030f0e0234098811300e208140a683e304ea36cc00d841d02b603641c1825f0c1e31ec6f9803b037600e407285970b262ffa01dc05503c600ec5dc8ae919ca2dea02acb7918022edc67e8ae68077078c2c78bbb16fa33945754039972e2e4c2c78b94800701ec0018081011a) (q (ReplayFast.packedGroup 6 0x5614480c0801b002c016800902e204c404f8143001a0b0400c400d8262050c17a804a801700b401d82e7001600340798a331b6236ac054819702ee1d12006c00b00760b8c16e82e7001a0ecc0798a331b560e4400d801d058200640eb809b01f60132005c2e700160ecc16e82e30076003403382b100360f8c519838f1b560e4400e81a505820b6400c81d70085002e01d82e305a20b74173802d0562019c5198db1071e36ac11a84ed09e6069411e877702260b642b9800b002a004c0208857111612b43ee401583ba0da405e400d85ce1d14016803d00ca00fc28c803b14660e3c1c884f3002a003402482d9008e08b416e8102809300ec016803d00ca382c51986091b66011e0ff8442807f00ec01e802d146636ac19481dc807b36c401dc165037a0b8c17382d1011617f400d82dd0c0600f401f80470076041c04d809080770afc17483b307c60f941ea81a10bb2091c060804900d600ec04d804d89ca2c9a024c0c10766026c0928b2700761392023c03f05ce0b7404585fd0c06006c01e82d1008e01ac1c984ed009201346a38382809b0b9c171802d027d0126023806b1b3600b417182e701160b6401f804903a2063a023c02d05c60b9c04582d905ba17f4301801b007a00fc024810705d2011c0d8404987c603746c0813e808f0b9c17182b100860ecc03c8902808703ec00580130082222c3a3403f85ce0b7404585fd0c06006c01e82d9057e0b4417181bd05621a5401f8015001a018403588cf0e6e2a9c07d83e7061e004c119800b008219f472140418fca158c3ef403f8116006c17482e700321a5416e85fd0c0600f416c82d10726037401f81b1084a02b4481403f85d2056415f845304ea0f646a38c4a807b0afc174841d06261ec415080ff06c900ee1748461062601d407d402d85ce181c0168607011500b61688129003900a613980d4804700741db82d4803b00a4011801d057e0b3c06182e91b6100a600e8af7005200b40ea803b026e04ec551403b82562c3a016c01d00061d12014c01d01021d1400e808103aa073c0e9803305aa22c46f081c300462bdc071836f177a2da45d98b8b16922a2411082450ee1008e00e8053003a0ecc010c2bf059e0ba4038401d803a04640108251149d008666a82e9057e0b1200ec01b15ee0074089802113fa293c60e81f517fa008c61683d507c60f94653809314da2e1c36486a70d5a32c41568d23008e2d8454b826d0432019a011ca4f03ea2ff44fe801b00e5008600e811315ee18e46d98113003627f45278c2b183a07d45fe83e30126163c61486a51b562e1c0398445022230b200ec023070a027400e8639128a010467a83230eee00a42ff8c2c803b008c1c2809d07ca2bdc02b8a4f14da00740458777005230b42fb8dcf185600845b081b9170e379c0fb40218042293a015c01f0e89008e011800d195e2ff2011cbfd19aa2bdc0158c99152e293c02489fd088a0ba401d80230c0a17dc5e38c2d08c216ac742856f053610946538b87007e01fc298825f0d561c3c0b186c1157e0af408480950215008e2228a4f009230ac0168c2d1b9e008c5c381b900422d82011ca4f17c2008c64c8a97113e0a5c0ab8ba480772bdc4a285ff0c0a30b4016cc2b0b52329c10a8b86805733d41ea801b1b7a335417481c10432373c2f78dd112d100a62238af6803305641f2816f159e0cbc1208042802315d404d82eb007500264f6804d110d001e10480090e8a001c17380bb06ae007c3b84009801205c409880c701760c9c09980ab00ba023c0088199018e0b4405d400982e2001c11e80811aee160c0048777005202ac1b482c90ee2006412281e50ed100a60b880810052082415b809a805305c40408d770c5608fc0eb400981021d12003c1ed047205c43bb81d10176001c0e38171010235dc02f858303a202ec0158029001203140d980d716ed00a657280d715b900263538cb102e2074405d85830056002411583e7007a05cc27e8171010235dc5e489c716a200bc6d7818317fa0a7c12f83d9119e10cc18c40098d4e32c46498171010235dc0b98bc916a214040148008805705c40408d7700be2d6c5f98bd715e22e04286802f0dee1a9c6498cb10013060c12f837b119d001e3bb8287019202c411c81ed019a08bc5e480e716a200ac13486990d3a1a7c2c486830d161b040748b770a5608240038bfd04560f9c01e81ed05860b044e382bb0b1e0a4414c8bf702ba14f42fa864307b217cc29184f719f1001e016816101c2001c004819b0a4e0282074c239037605c2073c171038e08e2064c1710472074406480ba819b2acc06b8ab4816305c411c801f0e8a074405d80b101930824063c141064d02c611c8171003e074405d87450b06082409d8af104920522046c09b00b100e615f80388103051c001405582ce03e41748054800702340408385000636c2040c0cd001e007c3bb805308160b5c17380810a9617ec0e1805904260aac3be8173010e0cac3d2408786ae0a02040c2e7029a014c16b82d9019a003c3bb82c10036021c307803b1b66057430f808118f631f405880e9086605ea058c5d301ce03dc21382a0810f014c066800f0816175416b877700761df425e8173016231ca029c08d00a636c4038c28d0eed014e00182fd070a23ca022c2bf058d007e00f82bf01e1007e00f824b05f1) (ReplayFast.packedGroup 6 0x13040ca887f062e1dea00cc00100120ae415f82c718c61db200ac0af00170004188877d0002002400d8777057e12fc0ff8173137215dc39e867308060f3400580c1002a1d5c0ac849102fe2fda00ac57703fe00244dc87390d261dd400a8645003a1dba005c777097e15dc0ff8173001226e439e8673080611c41e6873b0ce2009405a835300160afc00a80b908961dbc2ea810f0696098c00382a9138e096400c402582e626e42bb873d0ce60712011c0010089008615f8288803f07fc0b981a3089d00260048770803b000403b8745012e0b4c3bb801d0aee0304188800302e628cc5fb401d80ee1df2009c2650025006600083050b61003616e800c802b0d04076400f801e020a008c0a3023d003624f811c80171dc419e877c801300e4000c0010012007c170800b032e10f4008400b85d20004015800d003e04a4004800b05c6045a006c001001206bc15b800b05d200ac00f82cd01de161c0088117039a045401986e1155d002e04480010016092c18f400b80020adc174802b0016007c094836906120034151400b85d21dda004c001004206ba000c00105d200143ab82e10efa1dc44dc800b0ef606543b68739187a053c004877480170b843be8771000226e439c8c3d0d260c5424f8cb5189215842da801700321e543ba80df01320b9c0ff82c1014e005400540198ee20b843be800113721ce461e86d70ed2127c349876d05be047200bc9b90e7230f462485b5196a158436b833d062a30dc3a082ae8007000c0a8400985d21ddc3ca877b05b20c24006828c80030ba423f800900020074003801700d634944d540178012000400c801d002e1d1401182c100522cb2011c06f000d005e174847508fe01f400b84390c06008a00ec0190002002403682e9090211d423f801d1b6201f41db83cb08721b7427985c70422037c1078191041a076200ec019000200243a282e904e20ba400e86130c1e0b040378e0a803b036c21b80650582251200cc00100121d14174847508fe14e459c8cd507620e5c21c806b0c0a04f200bc2e90049000600480170002006400b8001003a00243a282e9005a04b40be862b072e326c2a9860e805b0b7400b401d80121d141748ac501d6049c00c82dd027900661748db1167201f41db88a50d61000600b80090e8a0ba40008ac501d609f4093813d00c21b7a000c017032a0024036874505d2026c0008549025201ac0938cd114663aec6708063072e04b417784f30aa60edc4908121038e172c0bc4001800203ec13e80fc8003097c03682e91b622ce403e83b7114a0f2c16a8b2b0a4a180c5918d37161a0a0c4c28669009e140c49a87090e0e32c42c48183000200bc09a401780121d1417480170032026c083801d01f634dc6d883b70c060b5200ec01700120ba4094806b19a228cc1cb84f509da154c2e982d905a2184200cc0170e8a006400e812d000e180c184401d80322a9c17982ef08ea05ac1b08017001201b41748db1167202dc1db8aa505aa08ec12781b68033005c00482e9119e0e5c27a84ed0ba60b647288c8707ce0b5200bc00905d2005c00c88cf072e326c1c88553003a183a00cc0090e8a11d423f8aa702d60bc400c80fb01a20184056401980120ba400c401780121d14174809b020e005c00cc12919a21544519401785d203ec69b8db1167202dc1db81d102d9002600c8021005a0064174877700120b542fa8058801300c401680190e8a0ba43bb82e1006e0b5402c8b1b0bfa17ec69b8b23116e002408480cb0b2a0a1404485dd0ccd002601b82d500320ba43bb802d00b217ec08d80310bfa1d1469b88b7010a1b7c4c280170cd2032c44180b3061a3aac0044037805a0064174877705aa01642fd8122806300b400c82e90eee00c423f805905aa17d42fd899b024500ce174847f193a04b41de80d8805b0064016803180320082016c2e9068a043458b402185822cb200cc01905b60082014caf70272293a010c09b00420076158801c804b0b4409440218032119404d80190e8a00740a081450276008434a82d505b200942ac83c115e216542cd8285190a2bca012c745013600740a081450276008400c82e90eba15645678ab907820fb42cd824c80430ba455b8a450eba2bba00ec6950ee20b843be888b0ed1006600382e90eee00640b98bb48033001c3a282e90eee04ec00c80d905450066174877702e6064a00ac54b010d003600382e9004a3354308400b800e184a004c0290801001e00382d5005a002c003811b05ce00243bb81ed006e023c02e81d1056217f40cf81a8801300b4005800702360b9c0f68037011e01741538154800f0b9c003800b005a0024006800b056e0082004c00b005a001c004817100320ba41608070801b026c04f4007801600b417382d1001a378401b8d4701ea001a006c00b001a0b9c0e882e3037e08dc00a8037011e017401880f5003a1dda018c3e502dd007604685fd00e1005600682e7037e074411b802d00160b740038015011e017407a4015800e04140198031064e05a4370400d817e003400a82bf05ce002c016809f0512030407282e30c5e026a00ac00d03a206fc54282bf0029003600682e70e91003617182bf005a002c00682dd03a2072c00a801d000e082406780f50286016c1b0401d87c6063a006c131001600b40b88009001a022404f80190285))) (q (ReplayFast.packedGroup 3 0x8cc3a3831100260bfc0c3400b8012002c3be8015001a007400c800f0ea21d2c4dc8739187a0c6c3ca8752801f00241a98321012a00d4007802700221e343c480d300a204043c14019803a002400c800100120c4408f87690eda1dbc159888a803b00243ba89b90e7230f43b68795063a1dea00cc3530ea2026c3a180a50e9500363be801900121a544dc87390d2630f43ab8195001a1dea00cc00100120afc00c82c6802b007400480150efa008e3b6888d0ed1007600a80090efa008c00cc40b032a1dec7398768802b00640048029002a001c5864019801200a43be82b9003200743b640298d2a052a00ec0090ed6) (q (ReplayFast.packedGroup 2 0x26e439e87150ce61cec3388739187a13042bb801b03fe001c3bd8003021e01543bb8173004a007c20180b50baa175c23589170b6a183c2a5828109a608f43b583db0edd00363ab80170ef500163be800b00120014390800d10f601ea006c0090052008a002c0050d2a0032002c06900090036000800906a6) (ReplayFast.packedGroup 1 0x210efa001400483530016053c000809b00190006000800b05da1df40058009029e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20935 : (runProg 6 (evenMask 217) (s20935,get4 s20935 0) p20935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have good : Claims4 f s20935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5137,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1117,Z6656,Z1117,Z1117⟩,⟨(R u39 Z1996 39),Z7783,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u84 Z175 84),Z5994,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1352,(R (R Z7088 u44 44) u108 108),Z1352,Z1352⟩,(R u109 Z2319 109),Z3373⟩,⟨⟨Z504,Z6248,Z504,Z504⟩,⟨(R u93 Z1493 93),(R Z7426 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3762⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6473,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u102 Z1756 102),(R (R Z7612 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2831,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5223 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,(R (R Z6757 u44 44) u108 108),Z1154,Z1154⟩,⟨(R u109 Z2116 109),(R (R Z7824 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3158⟩,⟨⟨(R Z272 u38 38),Z6054,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1400,(R Z7197 u80 80),Z1400,Z1400⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨Z554,(R Z6302 u80 80),Z554,Z554⟩,⟨(R u29 Z1509 29),(R Z7464 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨(R u84 Z967 84),Z6518,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,(R (R Z7670 u44 44) u108 108),Z1824,Z1824⟩,(R u56 Z2859 56),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5267 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1205 56),(R (R Z6849 u44 44) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2187,Z3237⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6106,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1440,(R Z7296 u80 80),Z1440,Z1440⟩,(R u45 (R u39 Z2396 39) 45),Z3585⟩,⟨⟨Z577,Z6378,Z577,Z577⟩,⟨(R u29 Z1566 29),Z7512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨(R u84 Z1024 84),(R Z6568 u64 64),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1865 u108 108),(R (R Z7713 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2976 124),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,Z6992,Z1309,Z1309⟩,(R Z2238 u108 108),(R u124 Z3309 124)⟩,⟨⟨Z480,Z6156,Z480,Z480⟩,⟨(R u84 Z1456 84),Z7357,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R Z2485 u80 80),Z3641⟩,⟨⟨Z682,Z6436,Z682,Z682⟩,⟨(R Z1632 u64 64),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2734,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u84 Z1041 84),Z6606,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u102 Z1961 102),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 Z3028 124),Z4978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,Z6666,Z1133,Z1133⟩,⟨(R u39 Z2002 39),(R Z7793 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z182,Z6006,Z182,Z182⟩,⟨Z1356,(R Z7127 u64 64),Z1356,Z1356⟩,(R u109 Z2323 109),Z3413⟩,⟨⟨Z509,Z6260,Z509,Z509⟩,⟨(R u93 Z1497 93),(R Z7430 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u84 Z922 84),Z6481,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u39 Z1771 39),(R (R Z7636 u44 44) u108 108),(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5234 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z6772 u44 44) u108 108),Z1167,Z1167⟩,⟨Z2136,(R (R (R Z7829 u44 44) u64 64) u108 108),Z2136,Z2136⟩,(R Z3182 u64 64)⟩,⟨⟨(R u102 Z283 102),Z6068,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1409,Z7209,Z1409,Z1409⟩,(R u109 (R u102 Z2360 102) 109),Z3501⟩,⟨⟨(R Z561 u79 79),(R Z6318 u80 80),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1529 93),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨(R u84 Z971 84),Z6536,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1831,Z7688,Z1831,Z1831⟩,(R u49 Z2895 49),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5296 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1229,(R (R Z6863 u44 44) u108 108),Z1229,Z1229⟩,(R Z2210 u44 44),Z3259⟩,⟨⟨(R u65 Z434 65),Z6122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1444 84),Z7310,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R Z2433 u79 79) u103 103),Z3596⟩,⟨⟨Z599,Z6410,Z599,Z599⟩,⟨(R u93 Z1583 93),(R Z7521 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2626,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u84 Z1028 84),(R (R Z6576 u44 44) u108 108),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1869 u108 108),(R (R Z7734 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2985 124),Z4919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R (R Z7017 u44 44) u108 108),Z1321,Z1321⟩,(R u45 Z2298 45),Z3320⟩,⟨⟨Z489,Z6198,Z489,Z489⟩,⟨(R u29 Z1468 29),Z7365,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2492 49),Z3686⟩,⟨⟨(R Z718 u80 80),(R Z6446 u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1654,(R Z7587 u64 64),Z1654,Z1654⟩,(R u102 Z2770 102),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1077 93),Z6622,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),(R Z7762 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u124 Z3032 124),(R (R Z5059 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5210 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z6692,Z1142,Z1142⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7801 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z194,Z6016,Z194,Z194⟩,⟨Z1360,(R (R Z7152 u44 44) u108 108),Z1360,Z1360⟩,(R u109 Z2328 109),Z3451⟩,⟨⟨Z515,Z6270,Z515,Z515⟩,⟨(R u29 Z1501 29),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2550 113),Z3826⟩,⟨⟨Z929,Z6494,Z929,Z929⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7653 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u56 Z2843 56),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5246 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,(R Z6805 u64 64),Z1195,Z1195⟩,Z2171,Z3207⟩,⟨⟨(R u102 Z293 102),Z6078,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1413,(R Z7247 u64 64),Z1413,Z1413⟩,(R u109 (R u102 Z2364 102) 109),Z3527⟩,⟨⟨Z565,(R (R Z6346 u64 64) u80 80),Z565,Z565⟩,⟨(R u93 Z1533 93),(R Z7475 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2590 49),Z3878⟩,⟨⟨(R Z988 u81 81),(R (R Z6544 u44 44) u108 108),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1847,Z7695,Z1847,Z1847⟩,(R u113 Z2939 113),(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5305 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z6877 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2229,Z3293⟩,⟨⟨Z455,Z6132,Z455,Z455⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7322,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R Z2459 u64 64),Z3617⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6418,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1604 u79 79),(R (R Z7532 u44 44) u108 108),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u84 Z1032 84),Z6586,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z7739,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,Z2991,(R (R Z4927 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z5852,Z141,Z141⟩,⟨Z1330,(R Z7035 u64 64),Z1330,Z1330⟩,(R u45 Z2306 45),Z3333⟩,⟨⟨Z496,Z6210,Z496,Z496⟩,⟨(R u93 Z1485 93),(R (R Z7377 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨Z722,Z6458,Z722,Z722⟩,⟨(R Z1658 u80 80),Z7592,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u102 Z2780 102),(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1095,(R (R Z6636 u44 44) u108 108),Z1095,Z1095⟩,⟨(R u102 Z1972 102),Z7771,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z3037,(R (R Z5066 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5216 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1146,(R Z6730 u64 64),Z1146,Z1146⟩,⟨Z2083,(R (R Z7820 u44 44) u108 108),Z2083,Z2083⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z244,Z6038,Z244,Z244⟩,⟨Z1369,Z7177,Z1369,Z1369⟩,(R u45 Z2333 45),Z3488⟩,⟨⟨Z542,Z6280,Z542,Z542⟩,⟨(R u29 Z1505 29),(R Z7457 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2554 113),Z3843⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6502,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1818,(R Z7659 u64 64),Z1818,Z1818⟩,(R u56 Z2850 56),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5261 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1199,(R Z6828 u64 64),Z1199,Z1199⟩,(R Z2183 u108 108),(R Z3232 u64 64)⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6092,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1425,(R (R Z7272 u44 44) u108 108),Z1425,Z1425⟩,(R u45 (R u39 Z2384 39) 45),Z3566⟩,⟨⟨Z570,Z6366,Z570,Z570⟩,⟨(R u29 Z1554 29),(R (R Z7494 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨(R u84 Z1019 84),Z6554,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1854,Z7700,Z1854,Z1854⟩,(R Z2969 u60 60),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R (R Z6952 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2234,Z3300⟩,⟨⟨Z471,(R (R Z6142 u44 44) u108 108),Z471,Z471⟩,⟨(R u124 Z1452 124),(R (R Z7346 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,Z2475,Z3632⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6426,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1628 u64 64),(R (R Z7539 u44 44) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u84 Z1037 84),(R Z6598 u64 64),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u102 Z1954 102),(R (R Z7749 u44 44) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z3022 u60 60),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5980,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1347,(R Z7074 u80 80),Z1347,Z1347⟩,(R u109 Z2315 109),Z3351⟩,⟨⟨Z500,Z6228,Z500,Z500⟩,⟨(R u93 Z1489 93),(R Z7400 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3756⟩,⟨⟨Z796,(R (R Z6466 u44 44) u108 108),Z796,Z796⟩,⟨(R Z1736 u33 33),Z7599,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u56 Z2796 56),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1108,(R (R Z6646 u44 44) u108 108),Z1108,Z1108⟩,⟨(R u39 Z1983 39),(R (R Z7779 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3082 124),Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5141,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,Z6658,Z1119,Z1119⟩,⟨(R u39 Z1998 39),Z7784,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3091 124)⟩,⟨⟨Z176,Z5998,Z176,Z176⟩,⟨Z1353,Z7089,Z1353,Z1353⟩,(R u109 Z2320 109),Z3375⟩,⟨⟨Z506,Z6254,Z506,Z506⟩,⟨(R u93 Z1494 93),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6476,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),(R (R Z7613 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5224 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,Z6766,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R (R Z7825 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z6062,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1403,(R (R Z7201 u64 64) u80 80),Z1403,Z1403⟩,(R u109 (R u102 Z2357 102) 109),Z3496⟩,⟨⟨Z558,(R Z6304 u80 80),Z558,Z558⟩,⟨(R u29 Z1510 29),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2574,Z3866⟩,⟨⟨(R u84 Z968 84),Z6520,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,(R (R Z7671 u44 44) u108 108),Z1825,Z1825⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5271 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1210 56),Z6852,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2188 u108 108),Z3242⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6114,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1441 84),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2409 109),Z3589⟩,⟨⟨Z579,Z6386,Z579,Z579⟩,⟨(R u29 Z1568 29),Z7513,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2615 113),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),Z6570,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1866 u108 108),(R (R Z7714 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2979,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1310,(R (R Z6994 u44 44) u108 108),Z1310,Z1310⟩,(R Z2239 u108 108),(R Z3314 u120 120)⟩,⟨⟨Z483,Z6164,Z483,Z483⟩,⟨(R u124 (R u84 Z1457 84) 124),Z7360,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R (R Z2486 u80 80) u108 108),Z3642⟩,⟨⟨Z694,Z6440,Z694,Z694⟩,⟨Z1641,Z7553,Z1641,Z1641⟩,(R u56 Z2749 56),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6614,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1962 102),Z7754,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u124 Z3029 124),Z4995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5177,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1134,Z6668,Z1134,Z1134⟩,⟨Z2030,(R (R Z7797 u44 44) u108 108),Z2030,Z2030⟩,(R u124 Z3100 124)⟩,⟨⟨(R u84 Z183 84),Z6008,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1357,(R (R Z7130 u44 44) u108 108),Z1357,Z1357⟩,(R u109 Z2324 109),Z3417⟩,⟨⟨Z510,Z6262,Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R Z7433 u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2531 49),Z3797⟩,⟨⟨(R u84 Z924 84),Z6484,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1789 u33 33),(R Z7642 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5236 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,(R Z6782 u80 80),Z1175,Z1175⟩,⟨Z2156,(R (R (R Z7831 u44 44) u64 64) u108 108),Z2156,Z2156⟩,Z3195⟩,⟨⟨Z290,Z6070,Z290,Z290⟩,⟨Z1410,(R (R Z7231 u44 44) u108 108),Z1410,Z1410⟩,(R u109 Z2361 109),Z3503⟩,⟨⟨Z562,(R (R (R Z6322 u44 44) u80 80) u108 108),Z562,Z562⟩,⟨(R u93 Z1530 93),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨(R u84 Z972 84),Z6538,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1834,(R (R Z7690 u44 44) u108 108),Z1834,Z1834⟩,(R u113 Z2921 113),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5297 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1232 84),(R (R Z6864 u44 44) u108 108),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R Z2211 u44 44),Z3260⟩,⟨⟨(R u65 Z440 65),Z6126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z7311,Z1445,Z1445⟩,Z2435,Z3613⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6412,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),Z7522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u84 Z1029 84),Z6578,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1870 u108 108),Z7735,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z2987 124),(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5736,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,(R (R Z7018 u44 44) u108 108),Z1322,Z1322⟩,(R u45 Z2299 45),Z3321⟩,⟨⟨Z491,Z6202,Z491,Z491⟩,⟨(R u29 Z1475 29),Z7366,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2496 49),Z3708⟩,⟨⟨(R Z719 u80 80),Z6452,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),Z7588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u102 Z2777 102),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6630 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z7764,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u124 Z3033 124),(R (R Z5060 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5211 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z6694,Z1143,Z1143⟩,⟨(R u56 Z2047 56),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u1 Z195 1),Z6024,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,(R (R Z7153 u44 44) u108 108),Z1362,Z1362⟩,Z2329,Z3452⟩,⟨⟨Z522,Z6272,Z522,Z522⟩,⟨(R u29 Z1502 29),(R Z7448 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2551 113),Z3827⟩,⟨⟨(R Z934 u81 81),Z6496,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7654,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u56 Z2844 56),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5247 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,Z6809,Z1196,Z1196⟩,Z2172,Z3208⟩,⟨⟨(R Z294 u72 72),Z6080,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1414,(R (R Z7250 u44 44) u108 108),Z1414,Z1414⟩,(R u109 Z2365 109),Z3528⟩,⟨⟨Z566,(R (R Z6348 u64 64) u80 80),Z566,Z566⟩,⟨(R u93 Z1534 93),(R Z7480 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2591 49),Z3879⟩,⟨⟨(R u84 Z1016 84),Z6546,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1848,(R Z7696 u64 64),Z1848,Z1848⟩,Z2942,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5306 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z6880 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2230,Z3294⟩,⟨⟨Z459,Z6134,Z459,Z459⟩,⟨(R u124 Z1449 124),Z7323,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R Z2460 u44 44) u64 64),Z3618⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6420,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1606,Z7533,Z1606,Z1606⟩,(R u124 Z2662 124),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u84 Z1034 84),Z6588,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1917 109),(R Z7740 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2997,(R (R Z4930 u15 15) u79 79)⟩⟩,⟨⟨⟨Z150,Z5938,Z150,Z150⟩,⟨Z1332,(R Z7069 u80 80),Z1332,Z1332⟩,(R u45 Z2312 45),Z3335⟩,⟨⟨Z497,Z6212,Z497,Z497⟩,⟨(R u93 Z1486 93),(R (R Z7378 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3722⟩,⟨⟨Z789,Z6460,Z789,Z789⟩,⟨Z1712,Z7595,Z1712,Z1712⟩,(R Z2782 u120 120),(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1098,(R (R Z6638 u44 44) u108 108),Z1098,Z1098⟩,⟨(R u102 Z1974 102),(R (R Z7776 u44 44) u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z3051,(R (R Z5067 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5217 u15 15) u79 79),Z35,Z35⟩,⟨Z1147,(R (R Z6741 u44 44) u108 108),Z1147,Z1147⟩,⟨(R u45 Z2084 45),(R (R Z7821 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z247,(R Z6042 u80 80),Z247,Z247⟩,⟨Z1370,(R (R Z7181 u44 44) u108 108),Z1370,Z1370⟩,(R u45 Z2335 45),Z3489⟩,⟨⟨Z546,Z6284,Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2555 113),Z3850⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6506 u44 44) u108 108),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1819,(R (R Z7667 u44 44) u108 108),Z1819,Z1819⟩,(R u56 Z2852 56),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5262 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R (R Z6832 u44 44) u108 108),Z1200,Z1200⟩,(R Z2184 u108 108),(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6094,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7273 u44 44) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2385 45),Z3575⟩,⟨⟨Z571,Z6368,Z571,Z571⟩,⟨(R u29 Z1555 29),Z7497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),Z3883⟩,⟨⟨(R u84 Z1021 84),Z6556,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1856,Z7701,Z1856,Z1856⟩,(R Z2970 u60 60),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z6958 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2235,(R u124 Z3302 124)⟩,⟨⟨Z472,(R (R Z6144 u44 44) u108 108),Z472,Z472⟩,⟨(R u84 Z1453 84),Z7353,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R Z2482 u108 108),Z3633⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6428,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1629 u64 64),(R (R Z7546 u44 44) u108 108),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2708 113),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u84 Z1038 84),(R Z6600 u64 64),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u102 Z1956 102),(R (R Z7750 u44 44) u108 108),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3023 u60 60),Z4953⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5984,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1348,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1348,Z1348⟩,(R u109 Z2316 109),Z3352⟩,⟨⟨Z501,Z6242,Z501,Z501⟩,⟨(R u93 Z1490 93),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,Z3758⟩,⟨⟨Z883,(R (R Z6468 u44 44) u108 108),Z883,Z883⟩,⟨(R (R Z1737 u33 33) u38 38),Z7600,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R u56 (R u39 Z2797 39) 56),(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1111,(R (R Z6648 u44 44) u108 108),Z1111,Z1111⟩,⟨(R u39 Z1984 39),(R (R Z7780 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3083 124),Z5127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1122,Z6660,Z1122,Z1122⟩,⟨(R u39 Z2000 39),Z7787,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u84 Z177 84),(R (R Z6002 u44 44) u108 108),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1354,(R (R Z7100 u44 44) u108 108),Z1354,Z1354⟩,(R u109 Z2321 109),Z3382⟩,⟨⟨Z507,Z6256,Z507,Z507⟩,⟨(R u93 Z1495 93),(R Z7428 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨(R u84 Z920 84),Z6478,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,(R (R Z7614 u44 44) u108 108),Z1765,Z1765⟩,(R Z2835 u120 120),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5228 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z6768,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z281,Z6064,Z281,Z281⟩,⟨Z1407,Z7202,Z1407,Z1407⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R Z559 u79 79),(R Z6312 u80 80),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1527 93),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2575,Z3868⟩,⟨⟨(R u84 Z969 84),Z6528,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,(R (R (R Z7672 u44 44) u64 64) u108 108),Z1828,Z1828⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5292 u15 15) u79 79),Z88,Z88⟩,⟨(R u56 Z1216 56),(R (R Z6856 u44 44) u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2189,Z3254⟩,⟨⟨Z406,Z6118,Z406,Z406⟩,⟨Z1442,Z7307,Z1442,Z1442⟩,(R u109 Z2411 109),Z3591⟩,⟨⟨Z582,(R Z6398 u64 64),Z582,Z582⟩,⟨(R u93 Z1580 93),(R (R Z7515 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2616 113),(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1026 84),Z6572,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1867,(R (R Z7716 u44 44) u108 108),Z1867,Z1867⟩,(R u124 Z2983 124),Z4909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,(R (R Z7002 u44 44) u108 108),Z1311,Z1311⟩,(R Z2240 u108 108),Z3317⟩,⟨⟨Z486,Z6184,Z486,Z486⟩,⟨(R u124 Z1458 124),(R (R Z7363 u44 44) u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2487 u80 80) u108 108),Z3649⟩,⟨⟨Z695,Z6442,Z695,Z695⟩,⟨Z1650,(R (R Z7571 u44 44) u108 108),Z1650,Z1650⟩,(R u102 Z2768 102),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z6616,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1963 102),Z7757,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 Z3030 124),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5192,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,Z6676,Z1137,Z1137⟩,⟨(R u39 Z2035 39),(R (R Z7798 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u84 Z187 84),Z6012,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1358,(R Z7136 u64 64),Z1358,Z1358⟩,(R u109 Z2325 109),Z3422⟩,⟨⟨Z511,(R (R Z6266 u44 44) u108 108),Z511,Z511⟩,⟨(R u93 Z1499 93),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2532 49),Z3799⟩,⟨⟨Z926,Z6486,Z926,Z926⟩,⟨Z1799,Z7643,Z1799,Z1799⟩,(R Z2839 u103 103),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5242 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1181,Z1181⟩,⟨(R Z2159 u44 44),(R (R (R Z7832 u44 44) u64 64) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3205⟩,⟨⟨(R u102 Z291 102),(R (R Z6074 u44 44) u108 108),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1411,(R (R Z7241 u44 44) u108 108),Z1411,Z1411⟩,(R u109 Z2362 109),Z3505⟩,⟨⟨(R Z563 u79 79),(R (R (R Z6324 u44 44) u80 80) u108 108),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2588 49),Z3876⟩,⟨⟨Z979,(R (R Z6541 u44 44) u108 108),Z979,Z979⟩,⟨Z1837,Z7691,Z1837,Z1837⟩,(R u113 Z2927 113),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5301 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1238 84),(R (R Z6865 u44 44) u108 108),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R Z2212 u44 44),Z3261⟩,⟨⟨(R u65 Z441 65),Z6128,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),Z7314,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6414,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1592 93),(R (R Z7524 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 Z2634 56),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u84 Z1030 84),Z6580,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1871,Z7737,Z1871,Z1871⟩,(R u124 Z2988 124),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5745,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1323,Z1323⟩,(R u45 Z2302 45),Z3328⟩,⟨⟨Z492,(R (R Z6206 u44 44) u108 108),Z492,Z492⟩,⟨(R u29 Z1483 29),(R Z7369 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2506 113),Z3710⟩,⟨⟨(R Z720 u80 80),Z6454,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z7590 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2778,(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6632 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R Z7767 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u124 Z3034 124),(R (R Z5061 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5212 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,Z6696,Z1144,Z1144⟩,⟨(R u102 Z2067 102),(R (R Z7818 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z221 65),Z6030,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1365,(R (R Z7154 u44 44) u108 108),Z1365,Z1365⟩,(R u45 Z2330 45),Z3456⟩,⟨⟨Z536,Z6276,Z536,Z536⟩,⟨(R u29 Z1503 29),(R Z7453 u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2552 113),Z3829⟩,⟨⟨Z936,Z6498,Z936,Z936⟩,⟨(R Z1815 u97 97),Z7655,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2846 56),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5256 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,(R Z6817 u64 64),Z1197,Z1197⟩,Z2180,Z3209⟩,⟨⟨Z300,Z6084,Z300,Z300⟩,⟨Z1416,(R (R Z7258 u44 44) u108 108),Z1416,Z1416⟩,Z2382,Z3531⟩,⟨⟨Z567,Z6350,Z567,Z567⟩,⟨(R u93 Z1535 93),Z7491,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨(R u84 Z1017 84),Z6548,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1850,(R (R Z7698 u44 44) u108 108),Z1850,Z1850⟩,Z2946,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5312 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z6882 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2231,(R u124 Z3296 124)⟩,⟨⟨Z460,Z6136,Z460,Z460⟩,⟨(R u84 Z1450 84),(R (R Z7336 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R Z2461 u44 44) u64 64),Z3619⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6422 u44 44) u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1618,Z7534,Z1618,Z1618⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨(R u84 Z1035 84),Z6594,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1951 102),(R (R Z7741 u44 44) u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2999,(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨Z156,Z5968,Z156,Z156⟩,⟨Z1341,(R Z7070 u80 80),Z1341,Z1341⟩,(R u109 Z2313 109),Z3337⟩,⟨⟨Z498,Z6218,Z498,Z498⟩,⟨(R u93 Z1487 93),(R (R Z7379 u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2512 113),Z3733⟩,⟨⟨Z790,Z6462,Z790,Z790⟩,⟨Z1727,(R Z7596 u64 64),Z1727,Z1727⟩,Z2787,(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1101,(R (R Z6640 u44 44) u108 108),Z1101,Z1101⟩,⟨(R u102 Z1975 102),(R (R Z7777 u44 44) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u124 Z3079 124),(R (R Z5071 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5220 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z6747 u64 64),Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z268 u8 8),Z6046,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1380,(R Z7191 u80 80),Z1380,Z1380⟩,(R u45 Z2336 45),Z3491⟩,⟨⟨Z547,Z6288,Z547,Z547⟩,⟨(R u29 Z1507 29),(R Z7462 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2556 113),Z3854⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6508 u44 44) u108 108),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1821,(R (R Z7668 u44 44) u108 108),Z1821,Z1821⟩,(R u56 Z2853 56),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5263 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R (R Z6841 u44 44) u108 108),Z1201,Z1201⟩,(R Z2185 u108 108),(R Z3234 u64 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z6098 u64 64),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7274 u44 44) u108 108),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u45 (R u39 Z2393 39) 45),Z3581⟩,⟨⟨Z573,(R (R Z6374 u44 44) u108 108),Z573,Z573⟩,⟨(R u29 Z1557 29),Z7503,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2612 113),Z3884⟩,⟨⟨(R u84 Z1022 84),Z6560,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1857,(R Z7704 u64 64),Z1857,Z1857⟩,(R Z2972 u60 60),(R (R Z4896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5601,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R Z6970 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2236 u108 108),(R u124 Z3303 124)⟩,⟨⟨Z475,Z6146,Z475,Z475⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7355 u44 44) u108 108),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R Z2483 u80 80) u108 108),Z3635⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6432,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1630 u64 64),(R (R Z7548 u44 44) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2720 113),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R u84 Z1039 84),(R (R Z6602 u44 44) u108 108),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1957 102),(R (R Z7751 u44 44) u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3024 u60 60),Z4954⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5990,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1349,(R Z7078 u80 80),Z1349,Z1349⟩,(R u109 Z2317 109),Z3355⟩,⟨⟨Z502,Z6244,Z502,Z502⟩,⟨(R u93 Z1491 93),(R Z7411 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2523 49),Z3759⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6470,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u102 Z1749 102),Z7601,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u39 Z2807 39),(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1114,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1114,Z1114⟩,⟨(R u39 Z1987 39),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3085 124),Z5131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5147,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,Z6664,Z1128,Z1128⟩,⟨(R u39 Z2001 39),Z7791,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u84 Z181 84),(R (R Z6004 u44 44) u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1355,(R (R Z7111 u44 44) u108 108),Z1355,Z1355⟩,(R u109 Z2322 109),Z3385⟩,⟨⟨Z508,Z6258,Z508,Z508⟩,⟨(R u93 Z1496 93),(R Z7429 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u84 Z921 84),Z6480,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1770 39),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5230 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z6770,Z1160,Z1160⟩,⟨(R Z2133 u97 97),(R (R Z7828 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u102 Z282 102),Z6066,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1408,Z7206,Z1408,Z1408⟩,(R u109 Z2359 109),Z3500⟩,⟨⟨(R Z560 u79 79),(R Z6316 u80 80),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1528 93),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2577 49),Z3873⟩,⟨⟨(R u84 Z970 84),Z6534,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1830,(R Z7684 u64 64),Z1830,Z1830⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5293 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1228 84),Z6858,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2209,Z3258⟩,⟨⟨(R u1 Z408 1),Z6120,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1443 124),Z7309,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2420 109),Z3595⟩,⟨⟨Z593,Z6402,Z593,Z593⟩,⟨(R u93 Z1581 93),Z7520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2617 113),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),(R (R Z6574 u44 44) u108 108),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1868 u108 108),(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2984 124),Z4910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R Z7008 u64 64),Z1319,Z1319⟩,(R u45 Z2297 45),Z3319⟩,⟨⟨Z488,Z6188,Z488,Z488⟩,⟨(R u124 (R u84 Z1459 84) 124),Z7364,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u49 Z2490 49),Z3684⟩,⟨⟨Z696,Z6444,Z696,Z696⟩,⟨(R Z1653 u80 80),Z7578,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2769,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6618,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1966 102),Z7760,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 Z3031 124),(R (R Z5058 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5209 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z6680,Z1140,Z1140⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z7799 u44 44) u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z189 u72 72),Z6014,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1359,(R (R Z7138 u44 44) u108 108),Z1359,Z1359⟩,(R u109 Z2326 109),Z3427⟩,⟨⟨Z512,(R (R Z6268 u44 44) u108 108),Z512,Z512⟩,⟨Z1500,(R (R Z7443 u64 64) u80 80),Z1500,Z1500⟩,(R u113 Z2549 113),Z3823⟩,⟨⟨Z927,(R Z6490 u64 64),Z927,Z927⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7645 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u56 Z2841 56),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5245 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1193,(R (R Z6792 u64 64) u80 80),Z1193,Z1193⟩,Z2161,Z3206⟩,⟨⟨(R u102 Z292 102),(R (R Z6076 u44 44) u108 108),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1412,Z7244,Z1412,Z1412⟩,(R u109 (R u102 Z2363 102) 109),Z3506⟩,⟨⟨(R Z564 u79 79),(R Z6336 u80 80),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1532 93),(R Z7474 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2589 49),Z3877⟩,⟨⟨Z980,(R (R Z6542 u44 44) u108 108),Z980,Z980⟩,⟨Z1845,Z7693,Z1845,Z1845⟩,(R u113 Z2933 113),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5302 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2215,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z447 65),Z6130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1447 84),Z7318,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨⟨(R Z615 u108 108),Z6416,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1594 93),(R Z7530 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2640 56),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R u84 Z1031 84),Z6584,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z7738,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2990,(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z5752,Z139,Z139⟩,⟨Z1327,(R Z7030 u64 64),Z1327,Z1327⟩,(R u45 Z2303 45),Z3331⟩,⟨⟨Z495,(R (R Z6208 u44 44) u108 108),Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R Z7370 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3716⟩,⟨⟨(R Z721 u80 80),Z6456,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1657 u80 80),Z7591,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u102 Z2779 102),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u93 Z1088 93),(R (R Z6634 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1971 102),(R (R Z7769 u44 44) u108 108),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u124 Z3035 124),(R (R Z5062 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5215 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z6700 u64 64),Z1145,Z1145⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7819 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z233 65),Z6036,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,(R (R (R Z7157 u44 44) u64 64) u108 108),Z1368,Z1368⟩,(R u45 Z2332 45),Z3458⟩,⟨⟨Z541,Z6278,Z541,Z541⟩,⟨(R u29 Z1504 29),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6500,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7656,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u56 Z2847 56),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5257 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,(R (R Z6822 u44 44) u108 108),Z1198,Z1198⟩,Z2182,Z3211⟩,⟨⟨(R u39 Z316 39),Z6086,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1419,(R (R Z7265 u44 44) u108 108),Z1419,Z1419⟩,(R u45 Z2383 45),Z3564⟩,⟨⟨Z568,Z6354,Z568,Z568⟩,⟨(R u93 Z1536 93),Z7492,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨(R u84 Z1018 84),Z6552,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1851,Z7699,Z1851,Z1851⟩,Z2965,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5441,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z6903,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2232,(R u124 Z3297 124)⟩,⟨⟨Z466,Z6138,Z466,Z466⟩,⟨Z1451,Z7343,Z1451,Z1451⟩,Z2469,Z3620⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6424 u44 44) u108 108),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1623,Z7535,Z1623,Z1623⟩,(R u124 (R u84 Z2669 84) 124),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u84 Z1036 84),Z6596,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u102 Z1953 102),(R (R Z7748 u44 44) u108 108),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3018,(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5974,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1343,(R Z7073 u80 80),Z1343,Z1343⟩,(R u109 Z2314 109),Z3339⟩,⟨⟨Z499,Z6220,Z499,Z499⟩,⟨(R u93 Z1488 93),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3735⟩,⟨⟨Z793,Z6464,Z793,Z793⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z7598 u44 44) u108 108),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,(R u56 (R u39 Z2795 39) 56),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1107,(R (R Z6644 u44 44) u108 108),Z1107,Z1107⟩,⟨(R u39 Z1978 39),(R (R Z7778 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u124 Z3080 124),(R (R Z5072 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5221 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,Z6753,Z1149,Z1149⟩,⟨(R u109 Z2115 109),(R (R Z7823 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z6050,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1383,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1383,Z1383⟩,(R u45 Z2339 45),Z3493⟩,⟨⟨Z548,(R Z6292 u64 64),Z548,Z548⟩,⟨(R u29 Z1508 29),(R Z7463 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2557 113),Z3857⟩,⟨⟨(R Z962 u17 17),Z6512,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1822,(R (R Z7669 u44 44) u108 108),Z1822,Z1822⟩,(R u56 Z2856 56),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5266 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R Z6847 u64 64),Z1203,Z1203⟩,(R Z2186 u108 108),(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6102,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u45 Z2394 45),Z3582⟩,⟨⟨Z576,(R (R Z6376 u44 44) u108 108),Z576,Z576⟩,⟨(R u29 Z1564 29),(R (R Z7505 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨(R u84 Z1023 84),Z6564,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1860,(R (R Z7712 u44 44) u108 108),Z1860,Z1860⟩,(R u124 Z2973 124),(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z6981 u64 64),Z1307,Z1307⟩,(R Z2237 u108 108),Z3306⟩,⟨⟨Z478,Z6154,Z478,Z478⟩,⟨(R u124 Z1455 124),Z7356,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R Z2484 u80 80) u108 108),Z3639⟩,⟨⟨Z671,Z6434,Z671,Z671⟩,⟨(R Z1631 u64 64),(R (R Z7550 u44 44) u108 108),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2731,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u84 Z1040 84),(R (R Z6604 u44 44) u108 108),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u102 Z1960 102),(R (R Z7752 u44 44) u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u124 Z3026 124),Z4955⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z5992,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1350,Z7083,Z1350,Z1350⟩,(R u109 Z2318 109),Z3357⟩,⟨⟨Z503,Z6246,Z503,Z503⟩,⟨(R u93 Z1492 93),(R Z7419 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2524 49),Z3761⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6472,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u102 Z1751 102),(R Z7604 u64 64),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2828,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1116,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1116,Z1116⟩,⟨(R u39 Z1989 39),Z7782,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z3087 124),Z5136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20935 ok20935)
