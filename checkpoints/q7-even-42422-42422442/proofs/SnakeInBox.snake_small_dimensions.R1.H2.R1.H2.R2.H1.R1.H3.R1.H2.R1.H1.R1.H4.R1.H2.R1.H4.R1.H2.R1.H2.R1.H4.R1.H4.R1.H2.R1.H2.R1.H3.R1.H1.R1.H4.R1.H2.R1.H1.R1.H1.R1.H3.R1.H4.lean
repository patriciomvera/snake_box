import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 8781695132953935151192) (lf 57349)) (node (lf 127005338427527) (lf 9371900838335818137628) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906183) (lf 9298167918430513791028) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980467885) (lf 127553751547952) (lf 16980467885) (lf 16980467885))) (node (node (lf 11342520453) (lf 783720904101576748) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704738771093) (lf 123158993305676) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 1152999579059339272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704491029) (lf 1144019869408149568) (lf 5704491029) (lf 5704491029)) (node (lf 1107986125593821334) (lf 7822338313941447966760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 698136016963354636) (lf 1728667) (lf 1728667)) (node (lf 1157564758318907584) (lf 9002749776382260445198) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8117414155484147122316) (lf 7822131141761518780444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 140747891441684) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 140748494602276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 954848888547205148) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 5167996997) (lf 116560447045686) (lf 5167996997) (lf 5167996997)) (node (lf 1135035764260307116) (lf 127553751547972) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 9887797112474035109892) (lf 900827139535339566) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62125695688745) (lf 9371909846634584522782) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 139652204838996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 747672309497905160) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 954862087519248516) (lf 954875276826345539) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516123) (lf 9298239969427482083368) (lf 516123) (lf 516123)) (node (lf 794719) (lf 972862741059141644) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 8781623034677966864398) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 6715389547731715719196) (lf 1843359) (lf 1843359)) (node (lf 17248559293) (lf 8265096203806836424750) (lf 17248559293) (lf 17248559293)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 140748628820006) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 864777994370547742) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580068) (lf 94568603549726) (lf 127554691580068) (lf 127554691580068)) (node (lf 794701) (lf 112163071557696) (lf 794701) (lf 794701)) (node (lf 1080995317913796782) (lf 1071965573368102982) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 963869282075697204) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 6715398561528040243240) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8560181037701221892104) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419851410) (lf 14228414548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 7084369473998944649260) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 1153030366190682132) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 7896017197248293535772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130522264732368932) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 130849266237488) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 1134993975838007326) (lf 4765048839) (lf 4765048839)) (node (lf 11068316686594672508940) (lf 8855247890182446678046) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16309215443) (lf 9372081002112122585152) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 140754334449752) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1135007169977540662) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574676) (lf 7379517376979811090472) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123159866687688) (lf 85221278515208) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445881521099733975230) (lf 1153030365653811212) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 237595) (lf 16107044931) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 116559775957036) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 698140415546802196) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 1153040261929697302) (lf 3375405) (lf 3375405))) (node (node (lf 8412526040113556504708) (lf 9298023790048298139676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 109963242962996) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 1044926383417786406) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309941) (lf 140750776483908) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155659) (lf 878288799225069596) (lf 1153055659521900632) (lf 155659)) (node (lf 8486322021408760414342) (lf 9371909845535072895004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557845983430) (lf 138550545711156) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175112365) (lf 134150821412912) (lf 16175112365) (lf 16175112365))) (node (node (lf 900812293645844612) (lf 918841537910636588) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384971407) (lf 109961766567966) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406036) (lf 138552156323916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 7969660047360073564168) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626131) (lf 918844288233209928) (lf 99516339626131) (lf 99516339626131)) (node (lf 450613) (lf 9298077839840896450600) (lf 450613) (lf 450613)) (node (lf 15101305045) (lf 698140415009931276) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 1153012773601722382) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 86871887822876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 747682760361295894) (lf 7852564517) (lf 7852564517)) (node (lf 3178821) (lf 7969885242734605287460) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992627228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 8264898036627138740254) (lf 2751766537) (lf 2751766537)) (node (lf 13758980237) (lf 117659958689846) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574767) (lf 134150821412932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13758472331) (lf 963877534318641198) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446957) (lf 9371954882630858309662) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 9298239994716249522262) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144050111280365750) (lf 1153012773199069192) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5838921751) (lf 1008918479804039244) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 6715398563727063498796) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1071941932861472780) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 7969669061156398088212) (lf 3244301) (lf 3244301))) (node (node (lf 15101075613) (lf 8264916049926136627228) (lf 15101075613) (lf 15101075613)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 140754333909014) (lf 7986798663) (lf 7986798663)) (node (lf 3424597) (lf 7969885243834116915238) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 918821190502998046) (lf 11074183301) (lf 11074183301)) (node (lf 127554691563656) (lf 8264925058224903012382) (lf 127554691563656) (lf 127554691563656)) (node (lf 925793) (lf 9298113881832055013440) (lf 925793) (lf 925793)) (node (lf 1974385) (lf 1107994370387132486) (lf 1974385) (lf 1974385))) (node (node (lf 9961448981879698046982) (lf 13087703092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3557072917) (lf 7895990182247599030312) (lf 3557072917) (lf 3557072917)) (node (lf 5973401673) (lf 698134917183275016) (lf 5973401673) (lf 5973401673)) (node (lf 17249050845) (lf 8781695088973470040072) (lf 17249050845) (lf 17249050845))) (node (node (lf 1543675913) (lf 1080981565829988419) (lf 1543675913) (lf 1543675913)) (node (lf 4362575925) (lf 9297978762848117375020) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 137998239301646) (lf 15101305049) (lf 15101305049)) (node (lf 3522847) (lf 7305649325995941199894) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 9371756723147742019612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 1130534359360454692) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 1044953867785797680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 774711505823563816) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 7084369466302363254814) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1108013062084804712) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9371765736944066543656) (lf 1499191) (lf 1499191)) (node (lf 12765696389844098957338) (lf 972862740790706184) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 141304359002337) (lf 666610813397794830) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269907) (lf 16912449603) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 9298122878036193493036) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 85222083657748) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 7305658340891777351716) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952419553314) (lf 109961632350236) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110232232) (lf 1098969578946330662) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342711) (lf 1071984262045827140) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1138821) (lf 819740898585133084) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 131951865233436) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874296258696) (lf 8265006136212335362102) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980418765) (lf 17181138992) (lf 16980418765) (lf 16980418765))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 9371864810638310735902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 9298122900026426048596) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1080973869248479299) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510377) (lf 9371900844932887904296) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 747682759690207244) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 972855590743736334) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 7084306414808068325404) (lf 14966579351) (lf 14966579351)) (node (lf 17114325175) (lf 9371810776238875213870) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 82467935707158) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1153030367264423972) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 13087506460) (lf 4630585349) (lf 4630585349)) (node (lf 7046832169) (lf 9371702681051725103134) (lf 7046832169) (lf 7046832169)) (node (lf 581647) (lf 9371954895824997842998) (lf 581647) (lf 581647)) (node (lf 132507192090799) (lf 17180426267) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472325) (lf 13087653934) (lf 13758472325) (lf 13758472325)) (node (lf 11216124835161333678120) (lf 138549069316126) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804250415255) (lf 131956428636256) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372058511608756486326) (lf 1044909887320358920) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 1135019267223158860) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 9297942734051098345516) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 140754333827084) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 747678906567671828) (lf 3326231) (lf 3326231))) (node (node (lf 319523) (lf 7084333436405832597532) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9371954891426951331886) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 137999715532836) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 8781623047872106397734) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1543577607) (lf 963857187447791646) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 9371729702649489375262) (lf 11611234443) (lf 11611234443)) (node (lf 7584096329) (lf 9371909865326282195008) (lf 7584096329) (lf 7584096329)) (node (lf 7584161841) (lf 1130531064315183192) (lf 7584161841) (lf 7584161841))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 6715425583125804515368) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565960) (lf 698139315229851656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544902529118) (lf 1152999579327774732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972877321) (lf 1135024762163740739) (lf 5972877321) (lf 5972877321)) (node (lf 4094074925) (lf 9298023798844391161900) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 972859988790083606) (lf 3260709) (lf 3260709))) (node (node (lf 99517145063557) (lf 8264961085922410414108) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035937878814244998) (lf 8265006135112823734324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960214593576) (lf 91269867372582) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211625) (lf 140753058463792) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208417415) (lf 954870334661230632) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 8264961087021922041886) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308436063486623812) (lf 131954818023496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 68727329169461) (lf 1108016360619688046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 1080969474624847936) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 7527172394363048755240) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1071941932593037320) (lf 2056413) (lf 2056413)) (node (lf 141304358772929) (lf 1153003977508569102) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10478020865789331144716) (lf 17047249022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 137998641954836) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1153012775078117412) (lf 3244337) (lf 3244337))) (node (node (lf 100617059377319) (lf 8265060165114212745244) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899512329) (lf 116560312827956) (lf 4899512329) (lf 4899512329)) (node (lf 1925323) (lf 140748629696550) (lf 1925323) (lf 1925323)) (node (lf 3375485) (lf 8781623065464292442182) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 900805692213452828) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 9372080982320913285148) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (node (lf 1135039063198040268) (lf 138001997414468) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 9371900839435329765406) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426781003799) (lf 131955623329876) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 8560027915313891016712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954848892909928580) (lf 13423370312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516157) (lf 123156577386536) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 85221546950668) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 7969885230639977381902) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 8855193845887406506012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 8855355985369596788782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 891803990382477350) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 7527046288075924013086) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449698319) (lf 8265042170506912530496) (lf 7449698319) (lf 7449698319)) (node (lf 140203773485231) (lf 972886381565771846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093893) (lf 864790095440904244) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 7527046293573482151976) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 139653010145376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 972852292208853000) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 963886874261880899) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130485979371716622) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 891794094777991188) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 95667980976156) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047)) (node (lf 3440987) (lf 1153052357631524902) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617368583) (lf 1080971123556745246) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 7527082316872943042590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438002440724053245970) (lf 9298239982621621616704) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 1130538760896692312) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171597) (lf 963877534855512118) (lf 1171597) (lf 1171597)) (node (lf 134702859460757) (lf 7896017203845363302440) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622493385) (lf 1130494775062216712) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953199) (lf 7305649320498383061004) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 729109) (lf 15033720928) (lf 729109) (lf 729109)) (node (lf 8389107757) (lf 8855355984270085161004) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1107970730014720014) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 1044917583901917206) (lf 3211559) (lf 3211559))) (node (node (lf 6641602578041397330052) (lf 7527136358968959959068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 9371810779537410097204) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 891803996086911014) (lf 132506789388489) (lf 132506789388489)) (node (lf 3285391) (lf 972886377069330500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 11274838056) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 7527136360068471586846) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530389) (lf 116561923440716) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576181) (lf 140754334679156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 8855337967672552390696) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1107970729612066824) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 7305649321597894688782) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10537312397) (lf 6346391615862070296604) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 139649520484396) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1044920335634071572) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1044925280483147812) (lf 3506491) (lf 3506491))) (node (node (lf 127005875314855) (lf 7896161312436369653788) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 9298122882434240004148) (lf 7047159881) (lf 7047159881)) (node (lf 16980517099) (lf 108862053597232) (lf 16980517099) (lf 16980517099)) (node (lf 3506557) (lf 9076843028238220197958) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 9003056061838852423768) (lf 155653)) (node (lf 127005875298439) (lf 8265105201110486532124) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502125705) (lf 9371954894725486215220) (lf 119310502125705) (lf 119310502125705)) (node (lf 15772262573) (lf 138004279394352) (lf 15772262573) (lf 15772262573))) (node (node (lf 13490004101) (lf 864785697394393132) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 9298023791147809767454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 9298167931624653324364) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 5534689829625983565832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704687637) (lf 1144019866924638272) (lf 5704687637) (lf 5704687637)) (node (lf 1107989974220062870) (lf 8265060171711282511912) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 1130481581190922252) (lf 2056395) (lf 2056395)) (node (lf 1157563658807279808) (lf 9076536752677232869390) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302559) (lf 7895918118056491204636) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 7896026214343152943150) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 140754333892628) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 891802890871013412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 963856087936163868) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 7084306415907579953182) (lf 3288670245) (lf 3288670245)) (node (lf 5167996941) (lf 9298113876334496874550) (lf 5167996941) (lf 5167996941)) (node (lf 1135039062795190444) (lf 138004279394372) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 9887797121270128132100) (lf 918829992434565166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 8855446048566051340318) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 9372081013107238862932) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 7969741112153366380552) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 954875284275494988) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 138549740404776) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 1130522263121756172) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 1153040261392826382) (lf 3326217) (lf 3326217))) (node (node (lf 15101075615) (lf 7527046286976412385308) (lf 15101075615) (lf 15101075615)) (node (lf 140750441922748) (lf 116559910174766) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 1130534358420930582) (lf 7986864231) (lf 7986864231)) (node (lf 3244369) (lf 891803990382641190) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 878307491057238046) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 9297933719155262193694) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 925773) (lf 9371864829330008408128) (lf 925773) (lf 925773)) (node (lf 1144046262788374702) (lf 1130534361642156102) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 2080497675) (lf 1008905283517022260) (lf 2080497675) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 7084333443002902364200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348821) (lf 137998641618964) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756220) (lf 1153030365385375752) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963870385950048390) (lf 14227767363) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 8264961094718503436332) (lf 2056347) (lf 2056347)) (node (lf 193520556818520) (lf 85221681004558) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408159) (lf 1153040261795479572) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 8264952078723155656732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839069255) (lf 100067638165556) (lf 5839069255) (lf 5839069255)) (node (lf 9076870068535266164902) (lf 1044925283906158628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 972886377069330480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 1135014319085289502) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 98966650126366) (lf 11611234469) (lf 11611234469)) (node (lf 14430134419) (lf 7822338331533634011208) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 7896026211044618059816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671304) (lf 137997836648456) (lf 123159866671304) (lf 123159866671304)) (node (lf 9445881521099197104318) (lf 1153040261258608652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 253979) (lf 16107724912) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 1130493676355878932) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 1153049058022850582) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 9371810766343270563868) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9298059832039456702516) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461608) (lf 1130531060959739942) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162487) (lf 1044953867785797700) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 548883) (lf 756694358065217564) (lf 1153056759033544792) (lf 548883)) (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303624) (lf 139650057355316) (lf 118760746303624) (lf 118760746303624)) (node (lf 16980517069) (lf 138005084799024) (lf 16980517069) (lf 16980517069))) (node (node (lf 1138699) (lf 963864884029186092) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 9371846796239801221150) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070630109332) (lf 139651667968076) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1103514964915290292) (lf 1153002877594271752) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670547) (lf 954873077803057219) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362526761) (lf 8855392010868080934952) (lf 4362526761) (lf 4362526761)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 972855590743572494) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399822) (lf 9297870667660967264284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 7896071250339426730030) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 1080971123422527516) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 8855193846986918133790) (lf 7046766629) (lf 7046766629)) (node (lf 120960038027404) (lf 9371909859828724056118) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210991) (lf 138005084799044) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093899) (lf 1080959579020197934) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446953) (lf 131951999451166) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653084887) (lf 9372026971011221946454) (lf 135804653084887) (lf 135804653084887)) (node (lf 1144050111280234678) (lf 74771354484744) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447049751) (lf 1080976073842098252) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 7527055302971760164908) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130534357749841932) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 1153003977911222292) (lf 3293453) (lf 3293453))) (node (node (lf 1843393) (lf 94568469331996) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9371909855430677545006) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631)) (node (lf 3359063) (lf 8560181054193896308774) (lf 3359063) (lf 3359063)))) (node (node (node (lf 738671712145571973) (lf 918841536971112478) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1400875) (lf 8855220868584682405918) (lf 1400875) (lf 1400875)) (node (lf 6510190665) (lf 9371900858127027437632) (lf 6510190665) (lf 6510190665)) (node (lf 7584211049) (lf 1130538759688732742) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671480971) (lf 1135006073083625524) (lf 10671480971) (lf 10671480971)) (node (lf 7852171301) (lf 95668786282536) (lf 7852171301) (lf 7852171301)) (node (lf 6510288981) (lf 1130480481410842632) (lf 6510288981) (lf 6510288981)) (node (lf 17249050813) (lf 1153049057083326472) (lf 17249050813) (lf 17249050813))) (node (node (lf 188437) (lf 1080981571400237142) (lf 188437) (lf 188437)) (node (lf 4362575917) (lf 9371765739143089799212) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 891797947900542990) (lf 17248821469) (lf 17248821469)) (node (lf 3178789) (lf 1153011674626949142) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 7084369465202851627036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 7527136372163099492404) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807456308923179341512744) (lf 1130537657895387172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539297) (lf 1071975465952673840) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 783718705078321192) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 7379517371482252951582) (lf 12684992653) (lf 12684992653)) (node (lf 64327403610181) (lf 117661166649416) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1130538761970434152) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 3691307031) (lf 7379562412976084877352) (lf 3691307031) (lf 3691307031)) (node (lf 1827037) (lf 1130522262853320712) (lf 1827037) (lf 1827037)) (node (lf 141304359002305) (lf 8781316789903305113614) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269899) (lf 16913031292) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 137998641790996) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 7969741127546529169444) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 9298059818845317169180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 1130537658029604902) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3449251) (lf 1099005860212703300) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9372026939125384740892) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845983368) (lf 105565330604086) (lf 127557845983368) (lf 127557845983368)) (node (lf 16980418733) (lf 17181925424) (lf 16980418733) (lf 16980418733))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8855392005370522796062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 9371909876321398472788) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 1153003977105915912) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136348821) (lf 1080973874818842696) (lf 117110136348821) (lf 117110136348821)) (node (lf 532533) (lf 8855401018067335692328) (lf 532533) (lf 532533)) (node (lf 16980353237) (lf 1130494775330652172) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 1044913185855406094) (lf 3416479) (lf 3416479))) (node (node (lf 12819095695) (lf 7379454319987958022172) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 7527172397661583638574) (lf 12819226783) (lf 12819226783)) (node (lf 2007269) (lf 85222218039318) (lf 2007269) (lf 2007269)) (node (lf 3342661) (lf 8560262117887677497380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 1135014318951071772) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 6420241643651337650206) (lf 57727649128457) (lf 57727649128457)) (node (lf 778255) (lf 131953610063926) (lf 778255) (lf 778255)) (node (lf 140203907735783) (lf 17181139012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11611119757) (lf 1135002774548742190) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 9298240000213807661152) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1071931485487235080) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145171) (lf 1135019264605519939) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 7084360466799689891884) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 698139315632504846) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 972858889278455828) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 7379481341585722294300) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 131953073193006) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 90170355908644) (lf 15638257863) (lf 15638257863)) (node (lf 3277145) (lf 9002983976757023670310) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 963877533244899358) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 6715425577628246376478) (lf 15772000427) (lf 15772000427)) (node (lf 1513271053890715720) (lf 123158187999296) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 16175194345) (lf 1071975468972752984) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745353871) (lf 900819991971561526) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573477) (lf 7379508369780556333096) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509781) (lf 698140414741495816) (lf 123709622509781) (lf 123709622509781)) (node (lf 14093884496544902398014) (lf 1153002877862707212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 729111) (lf 1135024766928781398) (lf 729111) (lf 729111)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130531059349127182) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 1044917583901753366) (lf 3309861) (lf 3309861))) (node (node (lf 125906229469349) (lf 100066027552796) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 8855301945472603127860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 137999849750566) (lf 132506789404873) (lf 132506789404873)) (node (lf 3228009) (lf 140753461166128) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 8855256897381701435422) (lf 61026184060971) (lf 61026184060971)) (node (lf 12544182333624451366932) (lf 138551887888456) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13724936101522781798452) (lf 1130538762373087342) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 1080971125838446656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 7822320299542938452008) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1130534357481406472) (lf 1810587) (lf 1810587)) (node (lf 141304224686305) (lf 6125057700878335901710) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1279038238836817932) (lf 1144052852273938499) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592303) (lf 9298239971626505338924) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 891797948303196180) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 90164517273636) (lf 3359035) (lf 3359035))) (node (node (lf 96218610196615) (lf 112160655638556) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 9298113875234985246772) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925291) (lf 140754334040102) (lf 1925291) (lf 1925291)) (node (lf 3391869) (lf 1153040265150922822) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 900827138327379996) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 6346436652957855711262) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246155) (lf 8265060179407863906358) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063198040236) (lf 118753161936923) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1155085) (lf 864786796906020910) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8855401012569777553438) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 9298239993616737894484) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 8781388844198808289288) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087519248530) (lf 1135017070347386952) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499739) (lf 9298167911833444024360) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 137998105083916) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 8560181040999756775438) (lf 3178761) (lf 3178761))) (node (node (lf 1302685) (lf 92369446043676) (lf 1302685) (lf 1302685)) (node (lf 1581121) (lf 112161863598126) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 1130522263792844822) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 972868784883105830) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 810734798842003486) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 7895981169550786134046) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449665551) (lf 109964048269376) (lf 7449665551) (lf 7449665551)) (node (lf 140203773452463) (lf 1130522267014070342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 900818892459933748) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 9372081019704308629600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1044909887320522760) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145159) (lf 1008922877850550356) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 1044916484390289428) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 9371729701549977747484) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 891802894427799588) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 108856349327408) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 7822230222052832739358) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 9372026958916594040896) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541480) (lf 140751984590875) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171593) (lf 12215148598) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 85221278351368) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358887647) (lf 891789696731480076) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 729097) (lf 15033172035) (lf 729097) (lf 729097)) (node (lf 8389107741) (lf 112161729380396) (lf 8389107741) (lf 8389107741)) (node (lf 942147) (lf 1130538755930636302) (lf 942147) (lf 942147)) (node (lf 3227943) (lf 140747555242006) (lf 3227943) (lf 3227943))) (node (node (lf 8412526040113757855906) (lf 7896071240443822080028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 7527172400960118521908) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388457) (lf 1130512369261789222) (lf 132506789388457) (lf 132506789388457)) (node (lf 3482023) (lf 1044943972181000260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152082650513412) (lf 13087604776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7822284265248361283614) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319253) (lf 8855401037858544992332) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706483601589) (lf 140754334695542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46731190509587) (lf 1135012670153392192) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 109962437656616) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 1157564759124345056) (lf 7969732108252646506510) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12684861589) (lf 6641539521041959993372) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 9372080991117006307372) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1130531059751780372) (lf 1597603) (lf 1597603)) (node (lf 3522875) (lf 1071946878650023972) (lf 3522875) (lf 3522875))) (node (node (lf 127004935774343) (lf 8855392004271011168284) (lf 127004935774343) (lf 127004935774343)) (node (lf 5973286921) (lf 9371909858729212428340) (lf 5973286921) (lf 5973286921)) (node (lf 16175161549) (lf 138001997414448) (lf 16175161549) (lf 16175161549)) (node (lf 3539325) (lf 1153049061244076102) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 1153049062452035672) (lf 548869)) (node (lf 6715398561535624495238) (lf 8855401011470265925660) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 131953475846196) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517093) (lf 130852286480432) (lf 16980517093) (lf 16980517093))) (node (node (lf 110512261111941) (lf 878307491996762156) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218744414351) (lf 9371810767442782191646) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854716114) (lf 9371954907919625748556) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513980628) (lf 666607516205088776) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 29139004465157) (lf 1144021520621748288) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 8855355982071061905448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 698139315498287116) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 1153011674090078222) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850382935736334) (lf 8264852999531353325596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 738675561106538518) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 972867685371641892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 963877533110681628) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 7379454321087469649950) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 130852286480452) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 918841538044854318) (lf 10537246859) (lf 10537246859)) (node (lf 35737416605737) (lf 123155906297886) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415315) (lf 123159664394326) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805189939383) (lf 8560036922513145774088) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3691241495) (lf 963882476215304259) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 139649252048936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1044920335097200652) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 1153049057485979662) (lf 3178765) (lf 3178765))) (node (node (lf 1581213) (lf 7822194192156302082076) (lf 1581213) (lf 1581213)) (node (lf 565315) (lf 9371900848231422787630) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1107970730551590934) (lf 7449927751) (lf 7449927751)) (node (lf 3342675) (lf 972868784883269670) (lf 3342675) (lf 3342675)))) (node (node (node (lf 10000375941) (lf 900806791725080606) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 6641611579735509680158) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 794697) (lf 7896161332227578953792) (lf 794697) (lf 794697)) (node (lf 1144046262788341934) (lf 1098987171132375110) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2080497671) (lf 12080930868) (lf 2080497671) (lf 2080497671)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 10402881584) (lf 5973401685) (lf 5973401685)) (node (lf 208915598884924) (lf 8560262102494514708488) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 963870386419851398) (lf 14228676692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 8855256905078282829868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321433) (lf 137998239137806) (lf 15101321433) (lf 15101321433)) (node (lf 3440927) (lf 1153049057888632852) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044227608610) (lf 8855247889082935050268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 1044943972181000240) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 1144001175226966046) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 9297969747952281223198) (lf 11611234445) (lf 11611234445)) (node (lf 16309182611) (lf 8855355999663247949896) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 1144014369366499382) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 100066832859176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 891797947497889800) (lf 778323) (lf 778323)) (node (lf 9408965512754617893054) (lf 1153049057351761932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 1135039060579942512) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 8855401020266358947884) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 747682760227078164) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 1153052356557783062) (lf 3457325) (lf 3457325))) (node (node (lf 30239724199943) (lf 7527172387765978988572) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528713) (lf 9371846808334429126708) (lf 4899528713) (lf 4899528713)) (node (lf 8855486620552901755048) (lf 1071947981182058534) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3252619) (lf 1071975465952673860) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 1153052362060709992) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 123155772080156) (lf 1384489) (lf 1384489)) (node (lf 127556839325832) (lf 9372080995515052818484) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980517037) (lf 135250333057072) (lf 16980517037) (lf 16980517037))) (node (node (lf 1006739467) (lf 1008913530458210348) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 7896125284738862252062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364884) (lf 8855401042256591503444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 675614714117668872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 963880277192015939) (lf 117110136283283) (lf 117110136283283)) (node (lf 532535) (lf 116559507521576) (lf 532535) (lf 532535)) (node (lf 16980386013) (lf 738675560435449868) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 140747018207246) (lf 3318163) (lf 3318163))) (node (node (lf 10671546511) (lf 9371657643955939688476) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 8855301942174068244526) (lf 12819292335) (lf 12819292335)) (node (lf 1908965) (lf 85222217875478) (lf 1908965) (lf 1908965)) (node (lf 3227973) (lf 8781541981979301953572) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 92369580261406) (lf 57727112224777) (lf 57727112224777)) (node (lf 614415) (lf 123157516910646) (lf 614415) (lf 614415)) (node (lf 8523735087) (lf 135250333057092) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835723) (lf 1080971124630487086) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132681343016) (lf 9298239963929923944478) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804250415303) (lf 138552827412566) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 891787497708060680) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546408279781031942) (lf 13690830915) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548443) (lf 7895990184446622285868) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 1130537656284774412) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 738671705970737172) (lf 3162383) (lf 3162383))) (node (node (lf 123158188507292) (lf 9297933718055750565916) (lf 123158188507292) (lf 123158188507292)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130494776941264932) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 1153030367398641702) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 954849988058832926) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 7583932489) (lf 8855401031261475225664) (lf 7583932489) (lf 7583932489)) (node (lf 62129856913457) (lf 140750777180230) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 1135006070465912884) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 9297942731852075089960) (lf 7852171285) (lf 7852171285)) (node (lf 5973385289) (lf 698136016694919176) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 1153052355618258952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972877333) (lf 14362001475) (lf 5972877333) (lf 5972877333)) (node (lf 4362575901) (lf 7896071249239915102252) (lf 4362575901) (lf 4362575901)) (node (lf 17248821465) (lf 1130512367651176462) (lf 17248821465) (lf 17248821465)) (node (lf 3195173) (lf 747680006079299606) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 7379517370382741323804) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 7822284277342989189172) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 1107975678689460260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162467) (lf 1098997064119550000) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 918826693899681832) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 7527091324072197799966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 8855446071655795523656) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 140754334580840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 963877535526600768) (lf 14161191059) (lf 14161191059)) (node (lf 7986405415) (lf 105564391079976) (lf 7986405415) (lf 7986405415)) (node (lf 1810643) (lf 1044920334828765192) (lf 1810643) (lf 1810643)) (node (lf 141304358904033) (lf 1153002877996924942) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9298167914032467279916) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 81368424079380) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 8560036937906308562980) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 9371846795140289593372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 112162266251316) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 1107976778201088038) (lf 1925227) (lf 1925227)) (node (lf 3187075) (lf 140753058463812) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 864776894858919964) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 138548935098396) (lf 57727112241189) (lf 57727112241189)) (node (lf 630859) (lf 109963377180726) (lf 630859) (lf 630859)) (node (lf 15369609389) (lf 108856349327387) (lf 15369609389) (lf 15369609389))) (node (node (lf 11476787339) (lf 1135014320024813612) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 116558836432926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 123159530176596) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975031351) (lf 6125057697579801018376) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283269) (lf 13423108168) (lf 117110136283269) (lf 117110136283269)) (node (lf 434217) (lf 117659019165736) (lf 434217) (lf 434217)) (node (lf 14832803997) (lf 85221546786828) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 1071934784022282254) (lf 3449251) (lf 3449251))) (node (node (lf 14966579343) (lf 7527028272577902870556) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 109962840309806) (lf 17114325167) (lf 17114325167)) (node (lf 1876133) (lf 137998776172566) (lf 1876133) (lf 1876133)) (node (lf 3162439) (lf 8781695104366632828964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 1144000075715338268) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 6641602572536254922782) (lf 7046766601) (lf 7046766601)) (node (lf 909327) (lf 9298239977124063477814) (lf 909327) (lf 909327)) (node (lf 132507192058031) (lf 17180876868) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758603405) (lf 1144021519413788718) (lf 13758603405) (lf 13758603405)) (node (lf 3691421747) (lf 6420241649148895789096) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 9372026976508780085344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 140746615554056) (lf 1024123) (lf 1024123))) (node (node (lf 100615985488007) (lf 1144026463994478659) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7527082324569524437036) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1130484879860072462) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 1071938082557001748) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 7527055294175667142684) (lf 417827) (lf 417827)) (node (lf 55531042086981) (lf 9372026949020989390894) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 137999715696676) (lf 15638257831) (lf 15638257831)) (node (lf 3359067) (lf 1153040263003439142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 1008893184392585246) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 7084360459103108497438) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 1071975466825269336) (lf 17248952559) (lf 17248952559))) (node (node (lf 783713206178758790) (lf 900827140072210486) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573461) (lf 7527082322370501181480) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441764553) (lf 738675560167014408) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544365527102) (lf 1153003977374351372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 172041) (lf 1144031961552699459) (lf 172041) (lf 172041)) (node (lf 8389107765) (lf 7896107278036934131756) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 1071941932995690510) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 140747555078166) (lf 3326245) (lf 3326245))) (node (node (lf 99517413499013) (lf 9297978754052024352796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 91269867536422) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309929) (lf 140753863868464) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13356032135) (lf 1080956280485314600) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623764) (lf 139651399532616) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13724904574675183108148) (lf 140754334629998) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 7896107275837910876200) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1098963530357309448) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 738668407435853838) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1279055281468424212) (lf 1144052856904466556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1130512368053829652) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 891802890870849572) (lf 3391803) (lf 3391803))) (node (node (lf 127005338443943) (lf 9298077833243826683932) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 9371900851529957670964) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 10402431024) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 8781695123058330501190) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 6420223629252828135454) (lf 2751782921) (lf 2751782921)) (node (lf 1053954476615417994) (lf 112162400469046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992568731861164) (lf 118757658394692) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 24740957888523) (lf 878307492130979886) (lf 24740957888523) (lf 24740957888523)) (node (lf 62125695688749) (lf 117658348077086) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 9372026969911710318676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 1153011673687425032) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 954862087049461892) (lf 1144024264971190339) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007677) (lf 9371954888128416448552) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 891797947766325260) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1153030365788028942) (lf 3211529) (lf 3211529))) (node (node (lf 15100797085) (lf 9371702679952213475356) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702576) (lf 9298077843139431333934) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986815079) (lf 1044920335768289302) (lf 7986815079) (lf 7986815079)) (node (lf 3359055) (lf 1044926379994775590) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 819741998096760862) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 8264916051025648255006) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879004368910) (lf 9371846814931498893376) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1144046262788374758) (lf 1044943975603830854) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552966797) (lf 918833285130903604) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 9297933724652820332584) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 138554572243056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 140746615717896) (lf 2056435) (lf 2056435))) (node (node (lf 819742003734659206) (lf 1080980466318344259) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 9297969755648862617644) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1130493675953225742) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 140747421024276) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 7379508363183486566428) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 118753161936944) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 7896017198347805163550) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309199059) (lf 138551351017536) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 140751985139800) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155209) (lf 12214362166) (lf 1155209) (lf 1155209)) (node (lf 846776247694688404) (lf 98967321215016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123159866687700) (lf 137997836484616) (lf 123159866687700) (lf 123159866687700)) (node (lf 9445881521099734106334) (lf 7969885229540465754124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056275651919880) (lf 15033983072) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559221) (lf 9298077842039919706156) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 140747891392526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 8560181045397803286550) (lf 3260711) (lf 3260711))) (node (node (lf 8412490009117514285188) (lf 8855301932278463594524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 7822320306140008218676) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 972868789379727398) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178869) (lf 1071965570347876420) (lf 3178869) (lf 3178869)))) (node (node (node (lf 11342520455) (lf 1134999476013858856) (lf 11342520455) (lf 11342520455)) (node (lf 34637770711055) (lf 7896071241543333707806) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 117661435084876) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461525) (lf 639585918440816648) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946329093) (lf 1135012667535679552) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974220161190) (lf 9298059825442386935848) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 140747891343368) (lf 1728715) (lf 1728715)) (node (lf 1157564759124345024) (lf 8560027918612425900046) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 14832345237) (lf 7084261378811794538524) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 7527082325669036064814) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 1071941933398343700) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1098968476816900132) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 8855446060660679245876) (lf 7047028745) (lf 7047028745)) (node (lf 16175161517) (lf 118757658394672) (lf 16175161517) (lf 16175161517)) (node (lf 3359103) (lf 1153052359779008582) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548871) (lf 711654507528044572) (lf 1153052360986968152) (lf 548871)) (node (lf 8486285992611741450374) (lf 117658213859356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906121) (lf 9372026952319524274228) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175112397) (lf 138004682096688) (lf 16175112397) (lf 16175112397))) (node (node (lf 13490266249) (lf 918828892922937388) (lf 13490266249) (lf 13490266249)) (node (lf 131403384971431) (lf 8855337962174994251806) (lf 131403384971431) (lf 131403384971431)) (node (lf 990910679573217428) (lf 131955086458956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1135041812513980596) (lf 7305577260705321746440) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 918844280247222307) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526773) (lf 112161460944936) (lf 4362526773) (lf 4362526773)) (node (lf 9224371956932425629850) (lf 1130484879725854732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 7969741115451901263886) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 8855148809891132719132) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 8855256906177794457646) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1044925280483311652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 1008892084880957468) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 7527028273677414498334) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167947789) (lf 8855401025763917086774) (lf 5167947789) (lf 5167947789)) (node (lf 8523751535) (lf 138004682096708) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 963865983540813870) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672361) (lf 9298167906335885885470) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 131955757547606) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144050111280365782) (lf 8781397851398063046664) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5838725143) (lf 963882483530252364) (lf 5838725143) (lf 5838725143)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1130531059214909452) (lf 778327) (lf 778327)) (node (lf 3195149) (lf 1153052356020912142) (lf 3195149) (lf 3195149))) (node (node (lf 1843357) (lf 7895981168451274506268) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1130538756467507222) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 1044926379994939430) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580040) (lf 7084333437505344225310) (lf 127554691580040) (lf 127554691580040)) (node (lf 925769) (lf 116561118134336) (lf 925769) (lf 925769)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154370575) (lf 12080144436) (lf 3154370575) (lf 3154370575)) (node (lf 3557187605) (lf 7527055300772736909352) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 138005084799003) (lf 6510288983) (lf 6510288983)) (node (lf 17249050869) (lf 1153040260990173192) (lf 17249050869) (lf 17249050869))) (node (node (lf 7896026205551422750854) (lf 1144030866671910996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 100067101294636) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 85221681168398) (lf 17248821471) (lf 17248821471)) (node (lf 3490079) (lf 738672805482364950) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 98966515908636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023060679) (lf 9371765743541136310324) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129453998121) (lf 1071946881670430756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490145) (lf 140750776483888) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 1144021518340046878) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 9371756724247253647390) (lf 12684992677) (lf 12684992677)) (node (lf 8929188018558074372242) (lf 112163608428616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 900827140743299136) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319459988) (lf 9297978760649094119464) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 680011) (lf 1130512367248523272) (lf 680011) (lf 680011)) (node (lf 141304359002353) (lf 6051198666989325418510) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1302683) (lf 16912769148) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 747687701318516772) (lf 3359023) (lf 3359023))) (node (node (lf 88858040197222780681601030) (lf 7896107269240841109532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745223) (lf 7822338320538517733428) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 1130534359494672422) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277175) (lf 140751984590916) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1106053) (lf 810737553593761820) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 9371954881531346681884) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 7896071254737473241142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16174915757) (lf 138005219033136) (lf 16174915757) (lf 16174915757))) (node (node (lf 9597722763) (lf 1080971124496269356) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 112160789856286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269854716052) (lf 117661971955796) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1135041811574325428) (lf 675614715459846152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 963880284506996808) (lf 99516339626117) (lf 99516339626117)) (node (lf 450601) (lf 9298113868637915480104) (lf 450601) (lf 450601)) (node (lf 15101304989) (lf 1130493675819008012) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 891790796243107854) (lf 3326211) (lf 3326211))) (node (node (lf 12819095703) (lf 6420223628153316507676) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 137998776008726) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 9076689887159191650340) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 10469531676) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 9297915704756752678942) (lf 3288670217) (lf 3288670217)) (node (lf 909383) (lf 9298167919530025418806) (lf 909383) (lf 909383)) (node (lf 140203907735787) (lf 138005219033156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 11678277678) (lf 11610988677) (lf 11610988677)) (node (lf 11216124826914795126824) (lf 9372026940224896368670) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441649815) (lf 139652339056726) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050110474928310) (lf 972852292208689160) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 95669054717996) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 1107970729880502284) (lf 778271) (lf 778271)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 303139) (lf 9371720694350722990108) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 90170355744804) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 8560262118987189125158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 9297942726354516951070) (lf 11745468587) (lf 11745468587)) (node (lf 7584096333) (lf 117660629778496) (lf 7584096333) (lf 7584096333)) (node (lf 7584210993) (lf 140754334302278) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671480967) (lf 1144013269854871604) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 9371729708147047514152) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 1130481580922486792) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 6051171644292049518604) (lf 2089087) (lf 2089087))) (node (node (lf 188425) (lf 14362894422) (lf 188425) (lf 188425)) (node (lf 8389140541) (lf 105564659515436) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 972862741193359374) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 1153012774138593302) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 7527091322972686172188) (lf 95119098552453) (lf 95119098552453)) (node (lf 963880284776317062) (lf 7896071253637961613364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960348811304) (lf 140754334023716) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3178857) (lf 140751984590896) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 918841537642201128) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 7822239229252087496734) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 123158724870216) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1099009161364930670) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 7986405399) (lf 9371810772940340330536) (lf 7986405399) (lf 7986405399)) (node (lf 1810635) (lf 1130531058946473992) (lf 1810635) (lf 1810635)) (node (lf 141304358904001) (lf 6051207674188580175886) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 33537050976269) (lf 17046683715) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 9371954890327439704108) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 85222083821588) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 8781397866791225835556) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 7822338307344378200092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 7896161325630509187124) (lf 7047028805) (lf 7047028805)) (node (lf 1958123) (lf 1130538757541249062) (lf 1958123) (lf 1958123)) (node (lf 3219847) (lf 8560262136579375169606) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 878307490923020316) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 139648446742556) (lf 3288670247) (lf 3288670247)) (node (lf 15772262603) (lf 9371846809433940754486) (lf 15772262603) (lf 15772262603)) (node (lf 16980222125) (lf 108862053597252) (lf 16980222125) (lf 16980222125))) (node (node (lf 13624270987) (lf 1144021519279570988) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9298113863140357341214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 9371954912317672259668) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 738665108900970504) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532521) (lf 9298122875837170237480) (lf 532521) (lf 532521)) (node (lf 16980353229) (lf 137998104920076) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 140747018371086) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 8264898035527627112476) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 9371846805035894243374) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 891797948437413910) (lf 16443547813) (lf 16443547813)) (node (lf 3211591) (lf 1153049058962374692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 1144021518205829148) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 7084324430306089467934) (lf 92919941079177) (lf 92919941079177)) (node (lf 5033746447) (lf 138550679928886) (lf 5033746447) (lf 5033746447)) (node (lf 140203907735727) (lf 17181925444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758734477) (lf 819754099167117364) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 7379472340983537303592) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 138553498501216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 891787497708224520) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532423) (lf 1144026468625399884) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 8264952087519248678956) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 698140415144149006) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 140747420860436) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 8264925057125391384604) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 138550143057966) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 891802890870751259) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 1153049059096592422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 1080950779504255006) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 7379508364282998194206) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 131954281152576) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 1130537661385048152) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9597722761) (lf 963870381587324982) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 7822230227550390878248) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 747682759421771784) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457101795695841518534718) (lf 738667307924226060) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972860937) (lf 1144031966183538774) (lf 5972860937) (lf 5972860937)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 1130534357884059662) (lf 827427) (lf 827427)) (node (lf 3162407) (lf 891795194289618966) (lf 3162407) (lf 3162407))) (node (node (lf 125906229436549) (lf 9371765730346996776988) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 137999849914406) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342697) (lf 140753998102576) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 9297978755151535980574) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771155) (lf 8265096220299510841420) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 140753864188020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946329107) (lf 12885450816) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418967) (lf 8265042157312772997160) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 738668408778031118) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1279055281468424204) (lf 6198817663272125448220) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523358271) (lf 138550008840236) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 972862741596012564) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 972867685371478052) (lf 3473723) (lf 3473723))) (node (node (lf 100616656707719) (lf 9371864809538799108124) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 16844881968) (lf 16040943787) (lf 16040943787)) (node (lf 3441021) (lf 9003056051943247773766) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 954852741669879836) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 6641584558137745408030) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9298077847537477845046) (lf 1679437) (lf 1679437)) (node (lf 1135039063197843628) (lf 138003205521476) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 42334217805837) (lf 900815587818102830) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 9298122870339612098590) (lf 35737416622121) (lf 35737416622121)) (node (lf 103366625961301253300994070) (lf 138552693194836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310323415) (lf 747672308155727880) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822230220957683957892) (lf 1144024269602144328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516139) (lf 131952670539816) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 1130512367516958732) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 8560262105793049591822) (lf 3227913) (lf 3227913))) (node (node (lf 1581215) (lf 6641602571436743295004) (lf 1581215) (lf 1581215)) (node (lf 17248559295) (lf 9371864819434403758126) (lf 17248559295) (lf 17248559295)) (node (lf 7047274567) (lf 1130531059885998102) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 1071947978161651750) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 864780749256523806) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 8855211861385427648542) (lf 92919873962120) (lf 92919873962120)) (node (lf 630857) (lf 7896125303430559924288) (lf 630857) (lf 630857)) (node (lf 9372026984762366017710) (lf 1130531063107223622) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046286980775231620) (lf 954862087988478004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 9371720700947792756776) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 139654083887216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 7969885227341442498568) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 1080980471888609364) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 9371756731943835041836) (lf 1400987) (lf 1400987)) (node (lf 1144037465621446814) (lf 747682759824424974) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522845) (lf 8560181044298291658772) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 7527082315773431414812) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7527091336166825705524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 972867689868099620) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 127550328700976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 11068316686594672508964) (lf 8264952079822667284510) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 140751984877656) (lf 7986896979) (lf 7986896979))) (node (node (lf 9530605704) (lf 13087719478) (lf 9530605704) (lf 9530605704)) (node (lf 1098981675319574692) (lf 9371756729744811786280) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311374647496) (lf 74771354312712) (lf 119311374647496) (lf 119311374647496)) (node (lf 9445881521099734106302) (lf 8560181039900245147660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 1135030262339436640) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 7896161321232462676012) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 140754333843470) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1153030366324899862) (lf 3309863) (lf 3309863))) (node (node (lf 8412526037914533249156) (lf 105563585773596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 1130522264866586662) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277173) (lf 1098987168514752580) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13490004103) (lf 1144021519011135528) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 8855301933377975222302) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 9371909871923351961676) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 7969633025762309292040) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 1135014321366990912) (lf 3557007381) (lf 3557007381)) (node (lf 1107989974220161174) (lf 9371846801737359360040) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 1157564759124213952) (lf 8781388847497343172622) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 121506572181645) (lf 7526983236581629083676) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 1107975676205858852) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 9298113862040845713436) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 123157382692916) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980467917) (lf 138003205521456) (lf 16980467917) (lf 16980467917)) (node (lf 3383707) (lf 1153056757825585222) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c390877d0f7e1e6c3af83c5025244da8b7c6610d4d458e24a91628e631df4398516d8b1a17bc329861ca2d715c43205163874e08742d6916322d30bac89b5167875a16cc20283d0a0a306e4828448f8902138a245c48b09da123a8abc06122ad45961af826ca2c744ac1e251618ac219028afc5b10bc5457627e84f709691db619c828c8eaf1db43ab515b85de1a5a8acc2eb03d9455e897912b21d306c48745155881617a2885c5b3075a10048855153895e43da8a8c45f0a0d453e2b6856f005145361d382f3223644dc895d12b0f31425e1d685b10802425a332c66506891e463299144841306e4104470d8e1a1e428a5c6970fbb1f743f1c7ed0fc545260d8805321d316ac8745147874a00c41de51458bde19028a1c6530b5e19028a0c6530c8144fe8918618a27b19843638684a2771cdc3a150dd84ae0d123c5d0dd0f1544e62d983ad08020f4289bc1b10b5a07b289ac27503d544ce0bc9131808a42d2897c3a70b52124c1e2512d8a9a13823cbd0530f2d44ae3df875ea25316dc35885710c8d449e13b81eaa24b186c891c5710d0912f61d2858708d60ef20bdc17b0d1112ee25d84f50979448603a9070a23f116c25c511d88da0ef2882c2f32209446e2d4849b078944660c890f6a22f1efc390511580ca0222181c5bd00d20f4a180c30106620c0a889c58f0bcd42ee0d790baa2231a1415d8622a20b06c4882510f836209d40f5910d81921cbe3ad87e50e5d442e25783d2a213004c007813ca20f003c09f51058b4201740f643cd875a0f32173c06f07a10b8e173832905c5414603a9050a20712b41e64b33a2062f5c1ac8b32a2070d3c1a4834b1679051627884eb07221b820a0c14500360502188c3110d1d1f6e1ba852521491a3e18b8bd48d1303a408b46238d1e158c344461f8c46158430f47658fb61d92880c59f0b9943fe1268282a1fb0be412050fb8cc21a1a87cc38d05f543de074813e8faf1df43eb50f581d20472357c5ef0c411aae355856b0d5d43ce0dc820b8b7e082a878c38720c51dee40283250f0e1dea877c6a90d4e0be425b50ed88ba19b2875c1bb04a200a2874c2ed03d9439e00e857ca1cb0e9c03083c48fbf1f643ef50e3856e0d12870c1b90b7615f286fc6450e35129e07884a708cd1d3603d874d21bb1fbc38e50db8fa61dc63f28770a1b3172c86bc1eb21ab19143e7476d8fda1db2869c3fd07c6339a868c24f051935fe1648d7e8fd711c43fb87a98fd61ea2867c57d0d7a199c28347f38b5e178a389c7f30e2643363e18542a1970d3c36143bb874a0eea3cac7ed0f29432627985050855431e1768ae0838f06bc0e350c5851a1902861c5af0bc142f635e90bca1830e942c183ef077542fe394874ea17b198c28350bb8592161401c81c8a173160c1f985cca16f1a0436650b581d20462859c53d072e1b8a852d0a50a8542c6288842aa15f1aec29c86a30dc142b60b1837b024a0622855c16306fe031c0c5509186e64242854c67d0cee15f2853c3590d8942961ce87c70f921e0a385c38b0dc5128625081218e2a1d1208dc6b90d9a19842c9857c8013046c009812080070024001842701411c26006870b0e110f5603983d4a1471ff43e047338fd61cca1eac3ad096616f41ea50a1872a1b9284fc64d0b36173a84ec585038d426e1c886dea133120426e5097895a0f4a83ec007000241f284ac2bf0689424e15b82fca1230d3c1ce47af82ca1eba847c0e902851b9635d86e4a11b116c28347e1849e09b2386c70d0fc135566ab8d550a0d422e84387d0a1131efc3c850878fde1d32842c6610d59420e2d9907aa10303ac1a2507f81d21d5602482db02391c463888754813305ac04c507d8b06173482383bc8f671f643d947af8a0e0cbc0c047418f5e1d021e7c3ad079d41ee1d683d0a0f306e483c5071875a41c283cc2090b6a17042075067a0ce1d0283bc625052541d62f7863ca0e71aec10585bb0b7e1b92838c5c107a141be2df8208a0db06e4105506b81de04f2834c0e90279419e3ff87c0a0cb04440858028a0c7093c14950618a22121a82fc3ad07a941761d685c107a9416e0dc85c10415416622d848c8e531f94394479d8ffe1e7282bc6610d094156285842aa0a71fbc3c550518b820822827c7c10f571ffc3d5504d8e6e1f0a3b1c7f50ec51ebe3ff87f08e2b1c543d7504b8f221efc3a946df8d761b7a824c0070002160c1dd85cd208f1e2c3f787d0a08b17bc30d50438b6e40fc3545041849e0a3a2f5c5b10bc111ee23d85068bd317a42af85eaa07f15ac2b8863ca07b157c2b0863ca0771c5c3fc4a6b870629aa81cc115091d40de1ab86c4a06b1ff43f850338d6e14b431386d0a06306ec0de8344a02b1adc3139014a05f1064283502d86560a3a361c6b50d8540ae3c087378fea1cda814c1cd06ca09b2813c3af0762141a244c0f50cde1222812c2b70f9b093c1b2834482eb05840ba4785a03e1e0238cc74b0c8b1fb43ab46438c8615a432247078e321e122aec7070f9a15723b4c7db0ed11d9e3ff8766a04703a4014502188b6122280fc7f50fe5406635b9018a03b1dfc80dc7ff0e81406629781630c4e0e0c36a818b202f200c3a3c7c90e8d1ff63ff87fca02b0ddc29686d50e7b0e743fe87ff0efd1c5e38b873ca02705841a68174a023058c29283750311403e2248441190d) (ReplayFast.packedGroup 6 0x17462e885510b9d2be63288af89f1b10d42188f8c9f1f01a41e74dbd80d2427a6ddc53d033136de20c80988ef336e46de850680670ce418240038066010400184311dce0564397cefb225a3c12219c4270775000e8e380330026019409f81830286000c84f803f1df205bc2da84351f1a163432985e482df0ba42198ef91db23dd40b78f6888673da410b8f7482df023402c82750e5d039677c83d91ded000e019803f0056004c03291c7231e471409f814305d2000c83780e51dfa3be47678ef70b3e458c073d0531dea1f443288231237503962188f8b1db23e0c7c791630b3a414c85b91350fa2173a001c183008200fc01580031dfa3be47678ef71de6458c3c48645226e086c77a4003886210b42198f8b1b6e36ec76c8f831e5e3da404683a522c606c402c87890f1a0034396872901ce039400180c902de09ec13e8778a3972bdc578844f15f147267c58f6904363dd28e3c0810065471603283cea367411c8dd50d5a1aa46ea8b4d1b322d1470e1fc83ed1f0d47068dd858300761f4482983bca37f016413a85a103d546ee2c185caa37316e41e951b79dfa0fbc77b50fd8ca2193c7ca4033a1fa00ca88ed12b226d43f68968065079e2f442188f0498db15347c04bd189c215347c84033806601941e7808901ba083411d90fd17a246ac21890ef1df63bcc2d785ad236e056488e80e921ee050c0d082e9226e1d7c3cc83c5098e3c1432b8c6ca36f19248dac58d0bc12f461e78bd0a1fb2f441f084311df52f4677c8f691eea3b6402c8275011a2f4407490f70286060c174872f81921cbc0f3403380ca022403291b9236e01941e7918f237243f406e820d08623bd477e8ecf1dce19442cf80330b9e1f448298ef722c7109c86050fd81ba083479790b71db2458c01991bb21fa46d40a051bb9f163e3c2ce85cf0fa2414c8608f82a373463c03283cf048246e487b87ef034246ec2188efb1e0646f62498c6aa3773e2463784c718d546e65e884311df605647734bd19f1205647974bc197a20c345e051b7a1ee46d60d084e0a31f463c8d9c3e307b23e1a8c7c065079e45a67c583ef1f05458e2138f82a29b0e3417e51359eea08c47c5511d88623b9a88dd03f0d4d443e81f9194a1df10c42178efe9edb43bc7bc82171ed943be10f82311ecd43662dd8206a1af435c7c483d91f09435e1f683e11f0542de7ba86511f15429e2e083d2a13f16cc1e940f1a04e03c284ec5bf21dd41ce02c910ea073168486c50378b42427a3ffc06122c51fd60dc90728fdf01c486b47ed809e463a3f3c05322691f96030914c8fb30e9c88d47c980c245a2188c39b06211f1e0d7909c8f7f1ad485347bd8d7242da3ddc511207106160b181848317058c0c541c5835e07120e5c1af0395070e0d781c2839306bc0e4417782c205da0b8c16102e105ce0b0817287730e941dc43bf874a0efa0c4c1630311061e0b1818683df06c40f741e78362079a1e2c3a7078907ae0d881ea83d306c40f446d78d6e1b5a369c6b70da51b4635b86d08f731ad481b46c58d6a1b1236ac6b70da91e1e1f9911c8e931e1c3a4473f8f0e1cfa3bbc7c90eed1df63e487c68e1f1df438747238efa1c8a3ccc7bf0f311cae3df872a8eeb1fd43ba47058fea1c123d2c7ff0f491ede3ec87e68f471f943d147278fde1c9a006c7ed001913a63de84e88f6b1ee427447a58f6a13a23bbc7bb09d11dd63db84e888b31e9422c43258eee0c92382c77506490036382800c8e1f1c3c00651258d8e164c89251b18ae2186a8d7c5b9079944de030913685cf0eb417350ed8d7a43b2253c3b1094d42ae29790aaa17708ac85d470b8d761c2a079c16901e519b635e866c84b306ec12c46dd8d761b72370c6bb0dc11b8e35d86e2840f06e4103441d875e10720c0c165030107860db81e083bf06dc0ef41db836e076a0eec1b703b908160dc82048d9b1ae436643d3875a0f4a161c1bd0585119e1d8846683b306dc0ec419982ce06628d6c35b0d8541be038906ea2f316f48bc50af872242ba859c6bb2165416e03a905aa357016c0308ef2a3530ce419982fc8907116c25a417b85b205ea0bec17d090642d28d3c65d0ce9466e0658028a1730fcc85c41ed8b4206c48cd81ec85ab0b541a2477989d20c943bc87baa34b01a483d511d8076447286cc21b21b1468e03491a18b7241ea181c403075a12b4181519f8bde1862812c38d20491de63e48778a1af03a486b519d858a04728acc21f22b1435e17c8142a13f086c0d8909f04ee435a8cac5b7232943660d882770c9a436285cc03b2172411c88e519ba1aa1732837c1b905f241ba881c5bd220546663e187a78fea1e9a88ec3a50b0644728c8c3a7232103c685e850701e2119a1dec3a50779465e0d881eca2b306c42d09158a32b1b64353420b80e206e417c820aa27b164c89e519382f2045a8c8c4950789449e0d89126a31f168489a518d80de417a8c5c5830b3619342e551898b0244028c3c46909b946162f791838db218f28c0c7d50e431efc390807aa2ff01d482e517da08e44023ebc7230fae172a8bdc7d70e45442e039910a88f311e428343d18b660eb41e85179875a01cc25983d287a30f5c1e85177847602228bac183027d1cb63f6872c8eaf1d5c1575173808202228b8c18d027d1dce3ff8773064944d60d8821922691e6e03d85ad074e)) (q (ReplayFast.packedGroup 6 0x16f48d25221883a141a90fc26d04a6186290ec4810c45486e091869105fd48660f8828ca42f01cc1e752158b16436a909c5912423010c0ee520f8446436a6dec4051b7948162c79204a41b00f48ce904b097905fe022811f02ca05fc283502380d6408a905c5ad03d548263a690da88f301b423c517180d645c23b4c129226d0de6017874d23e90c96028807a856b168402987a1232e0ad41bc82830ed20c92903c5a10b0a19442e552058b5e195c2f152038a6a1b828edc06f2341475e23791da8ec3124417491d684fb1c843af426580da099213dc585005e1684027871d0e36421c32287c703921fb43d09197056a0d4413d827d0ee61d841305201a2f617328b5c56b22d547fe02381dca3fb16443f951fb8592070a8fcc75f07ae1c82773c58b1dcd47de024859705b6077a8fac58521b53c1603d91171e0947ce3b882aea3e3167c1f5802f0953161425451ef8bee09628f6c5710ac21a2a8f5c5850b36193479790da8faf00b4027807a89531f5c03d44a38952128c28351e9883e0eea8eec04502f244cc3448469058a3c0c1de51278b4e449a8cec2cb2339474e2c785e0a39301cc84151b3883e46ae2c583baa2cf169c0169166a33b16240e444338b1610ca8cdc2b705fd46463c9872300f545f60379082a2cf09fc89ac07b2237437c0f551198802179a887c5c1040d43be32883e30b95436e01a825d038d436601d82c9039143562038043047a445285bc05d05d6465a853c4af1f1d422e3d487b4a0db00f41ee81c92116440277bcef70fa1417615b838d05fd3e3615790db0ba13e1627584b89ed3010c0444f4980ce0222797d0870fa2172a782c7d50ba13c0601e858b1e020b24781c7930e220722780c46d07793bf62d791d29df7082410381df204a077277cc06922cd076602181d89def421c0e44eef86020bac5714ee7807a0ef40e4846923393b3e2d08f848f43168411081ea8e5f1b64887447f8076477223dc58322fa41ca23cc28b0b7641b217ac0e9233643da132c28b21b106c68d9907282f70e3c17f40f188fe11e2072c05f2321000e13280e51dde000c0a98efa800709940018ef7080e3bf41eb80dd1d9e41cc77a90530ca208c4073c7d10ba1039613281b11df234f469d80e500ce000c1eb90a720de03747818ecf0b52039c77d84930e5e16d410382091dee0ba41c682f5006e020c3d08f0102b23b9c078817b08f51e8632e84bd0d2e1edc3c7472f84ca0394853906f1e0606c477c800301ce3bec2498ef51dfa08c458a40e7a0de3c0c2d480dd1d9e0f5c2038efd1dee039c83940f180ce06e402080e9223243dc0b3819b05261a24195834104aa0b7c01483af01e1099607287a10476019c8f0872e82df09942f9816e8f4310c43d04eff870a0e8a779c5430eea1f0a76cc2b705b92c4e2df820685630c3415847a181ca019c001872f0b76417c85b9135010e3e4432a8b1e8f3f0afc876447b850e0d120bec2570af903c60be847b01e11cbe82e8f8c8b9f15a430c41b181ca019c82e416f81220962072c0e51de6000c0d88ef90b5a3bd41eb85cf1df6101c77e816f1ded173e0728ef30006429c0d88ef923563bd439785cf1dfa43bc58985ad1dee0f5c06e8ecf006e109c22987a10f3e414c3ca83b9098a0f12589cf050cae085c58945cf87ae1cbc877821b0b5a173c3e78f050b5a19143ca919703d644bc174826f1e061b64894472f8ca2193c77e91e11dfd12562db911a83633bd41eb84051dfa3bdc2d0816f843619448dd87d120a641cc06e8ece81cb10c40728f6900d21252072c00300fe03943978f83080e3e247ba827500b206c41eb80dd02de054c7a44789898e329a0b7ced9084e00dc04683a502de3cbc23683b90f121cb400690d5019105be87b80e9030605bc0a14b13898e2c4a397c3d7239103961eb840501ba01a48f4872f01c947a60348f791ee63b5c2d08f7920e6414c3e885830b92192c8ba8f7aa3cf15040d651e5890a04728f1d03d0fe547862d7858d0ca6178a8efc58d0bc547268e491de8e5f086c39751df9eea1cbc7c551dd88da0ee28ecc3910689475639b9012a31f019487b51758b72417a8acc05d22b144b63d28734a1ab03848ba50a7810e000a7cac509090d3e168df865121a91cbe8df86510c8a463a24ac43520be16e47b740e5886a417c2dc8f948007000c072849500ce1cbc77790a7011201047c250a7841a08ec77e8ef50ca217443e8905301ba3b3c8398ef68e5f000c24a872f00ce429c218912ca387043407951638b021732839c03722c51f2633091948e5f019c85391c2892b0394001907323aa3bd424a8ef31dde085c8db815323b112566de8ef91de616b4777805d041a1f243af8799078a125439751d5886247528edc5870779475600190731b7a3d24896cf91225a4752839c0e5000641cc7778ef31dfa3bd410d8f8f1df2090457a91b7092a47660d084e11df5475e8cb912b078941ce07280031f1e09048e180dd08623e2c7b48f751db247242d0808d15ea049c83951b795ea049c5124bd184ea07aa072cbd1236e36f40724f8582963b9a5e8cf851f1e10c45e851d582a63e228e9c6570bc147462d8916ea39f15441dd4797806e167c8b187970789473624391c789fa10aa8e1c4311e91435e3d1878c9f0b435c034909f23863e141f78f92a38b0aa480a518f8f9e) (ReplayFast.packedGroup 6 0x90401a85850456168443685cd10d21f4404f9053077637d297cc1c11c02051c1fc92f9098205a40b58029075a10246fa81c11c02051c1fc8d150a0a13cc215842712114be602180411bea36bc6b4822b1e0121b60b281b7101608546d745ed8b3a17320a3c1c11c0217b40a3823519b6010c4364147838238040a383ef1be938460b48167095e04fa0a3c1c11c0217b4979802b1a2a14140b284f3028e010c0208df51b5e35a42159073084e1e4c38881c901fe265404289e4828f070470085ed005637f468a8cdb028e384403d52f38b0637d2824c1d504d9384638e905320e637d20a3c16902ce015402980511bf237446c684af028e0be46fa8e0d084e1674824486d845636ba2f6c1c11c020cfc0b4832d02d617b401481b70372159c2ba826d1b5e37442d082151a2a14142798df508560fbc0d886490c3917b668a850509e637d42158427125d070668a850502d213cc0b581c10bda00a41d68df51bf210ac213886d1c22194c2178e049c2334546fa84271c2224ac6fe854d089224a2436cdf50ae6163427985010982384432c86190d8e3824242846b124517b60db832d067e09b42ba81c1064a16342f6886d0bbe453e864861c90db163497c45ed9a2a06dc6d781b91ba20cb419f826d042214140b284f310d2202c04f842b10d90c960b4816b229d0706192820d0382163497985e28abb17b42ae41c183824ba406f5303885e478470252f18c92178a974c33f066a05ac0b385af0b6a0a3c06a41c1864a08349788dfd080e37d40218daf0b1601046b4832d067e09b468a81652192109c97481c1260a37e41ec89e502024c0a982c32d066a0cec88590971b1a0bfc70682dd05de2efa981c58d09e614046318bdb091a1a0488993018ad21882978cdf5008235a468a84f30a02130423684872192109c1f6808318c54afe1df87930e2243628b3c46d160110ce0ad8cda864b0c942198cdb02b637f2219cdf5064a37f40208d6908da140427984871a2a4324213808116010c966fa8d15067e0cd419285af0b6a16cc7028dd1051e37e42198cdb080e432421383d901022bc2219c06102d6059c1ef9167257d0c966fa802b1a2a0cfc19692f10082012466d826d1b5e4bec70283f1085e10cc6fc879322161c8c1928d8ca5ff100497ec42f1bf14bee2c6850509e6194c2f792f788561872978cdf50056163468a81651ad24bc432985ef25ee0f5c20084071bf2432466d804b00aa109c30e807b03aa073c38e8ad5132a414c08383b8a5e335a470292fb0086336c21792f11bf14bee2c6804b080e4be697985e0a5ef163497ac6530bc12b461768ad0a5e7196470852f1a21605246c652ef82aa35a2974cdaf02ca268c01580411ad203fc0b281cb0ea6422497483bea5db4854975c753211210ca974c10113454b9e04680a2966b05944d1804100860cb419d82dd16694b9602a816b02ce03541458d1125c708642d69134a5bf38846ea823325bd4b86157826f2582037a96fc0530b4244d296ec3d707fa476c71e52db82b6397296cc16b02ce4b5e14580d4a5ab01e406f52d381b60a4a968c1551ae54b3e0ad8d76a59b149494952cb82aa35f2964c0d51aa92cd607f8b34a58f16d410352c5a58a09e413a8de4a58b141427d84f30a0234fc961c2771aa94b060b5816701a94afe06a8d42a57b375413a8d46911305a40b58888a577021c2ef840ca26b05ac0b380d504de44d2444c1dd036e1594014488782d205ac443888900514ae695c8227043636aa95ccdc3041e378295bc5c5048d480602a859f0b06480403d52b582b63482959c127030d1ef628983690f794ac60f981f520bd4abe04f8176a55b17ec303857ca557164c24245f58d7e17d428352a9837606e414652a7826204dc01444e785b6139a952c25505254a8e30285f90af94a8633c867f0af94a7e2b5855f0d154a76209840b0b66417a94dd04d0a854a662e99297878e102205cc0b903014a5627e84f709714a4e0c59067a0ce150a1c4c389072e1c02948c1f105214a3e35a9256a51b0dbc366528b88ae131423a528986960a6c94444e78b2e0782210c4e7084211ca14ac5390dc10a4614a833305214a261268260a50f115c3d2528583e20c02941c6ed24df18dc9375257a4ae1b12183cbe1060e3052940c38d03e249fe8d4828ea4df0e5437147f7a4de1fda93ec62924f70e0c29886d4a4f314e438552778b2a077291ec0f5247941de33384668ed7030483b42838ed60a0a0edc59503b51dae3a3876aa4eb07c4147527386560c9c19481f1051e1b6417e52718a6a1b92937c7a908e949b60fe90f8a4d718242fe857ca4d30ddc36952498a5a4922933c3550ce21b0a927c50d06da14d437483910dc21b8c300924ea4bb02bc92e52658a5e0e0c9245263839a0b72930c5b50bc1497e31486d4a4bb029c014525b839a08fa92cc2b705c1495e3bb87f8a4ab1a440918300a4a707dc17d47858f0a1b12928c637072a0a3c0368292a49f16dc08d524d8ffa1b52925c1fd01a20a32924c6270da9491e13681df8b2a077a922c35b0d89490e3639241839a0b7a91fc45b096d48f633782e0a47701b4014523980e641a291bc3830da648d680b818aa46716f41e65231a17a1a2a917c62d0da948b607f8174a457026c0b8522998e2133464c5227870e0a4a23bc4770a0d489634a86d2a447))) (q (q (ReplayFast.packedGroup 6 0x36e42158e1722da0e941dd8e410aae161c8938e451bb2139c11c8d73013b265404e80fa920f051c1bc83d1120e1f9a384c14704ba096c1bc83d10fce1c24483c05500a637646dc8239111201249684709828e00b438447e78a0a05a40b284f302d634946768e3d005a0f941d380550fce2e6412e8dc3036e10ac2068e2113ca241c484809d005201246bc80fb0e3a1c26117807a81f7414c38480fb07712e666928ced1c7a1f9c1f2850502d20594279816b1732370c0db842b081a27945a98909005201240ea8d7901fe2f6a5ccc7e700aa0f94016816b02ce0894217807b2412398c38e85510e4e4b9c6a8913501aa0a2c6f047e7884e38821e8c14706f21f9c67683d11c4205ac0b483ad037200a40158d2516b2370c0248b9382aa35e25acc3f125d631923f3c3d1067e0cb42c687e70bde194c8f0823904da453a3f3d08308021f9c5ac865925b52d663f3908308024ad43f3908308021414279842b07a242fc0a3833f065a109c0ad8e53045e193c582823904da36fc12e8b588fcf1414279842b028e33246788ce10c9e109c643847f8cb233f21e8c7e707a24bb423f8cc90fce16cc2c683ad0a0a05a4279850102d62e4c2f78653173206dc014842b19c20124986861d084e334420081cf19d2121c8b34b998fce2e4c32985ef0b1a141419f832d09e609b497b4b93a5da11fc66b87e7028e0cfc19a828f19e209dc3278cc90a0a13cc2158ce1084e2b1c5c985df17314bb623f8cd7042e051a23fc147045e11fa0abc1571bb911fe0a387e70b1a0eb4282833f02d20cb4279816b08fe34440299317085647d403d871b0c8a449c9768d28a1bf01ec86f9126a62f11fc1f88d1888ff1f9c1e8847ea62b0fc4712530d8b1a0cfc0b4832d02d617bc329861d0bca09b40e781b7005111fe0a387e70b1a0eb4282833f02d20cb4279816b085611fc976c5ef0ca6187413681b70052073c8f0447f805a0eb40b4816b25da06dc0148049261a014c03d871d0e36414c32291271c4a35f4213847f2272394a986d2ed02d605a41d681b7005201246b2814902ae36248858ddca5db00b49868dd525da36aa986c02d00a601ec38e871b210e19148938dc7242a38926a7cdd51b56109c12e8b528fcf0de40a38d2519da37847108053043200b421383f100f61c7438d90530c8a0eec2a887e703d6353c6a8530b9bca3764970c43b1a7d4b7e19285e0a5af0a3c96051f5805a00c468c51f1847e17a285fc15b1c3939c61d181ac9b9b42fc0514d778b6a21b2632c2252429139e02484e698c719143f38d5095f316bc31e486d8472178a1bcc3790faf0ff41f78ce086f3051c986823310da0de46908651262a4c646868585005e4c5c88b87d50b9616642ce930b1b990de60a3930d06f21f5c3288d768faf1414279816b02d20de42158595036e4c340a38c6304660eb40148c650bde187412d81cf15f21f5c38f87710ca24b840a34d4f84de4b0257cc5c508262be2632c50509e610ac0a38c6310da17143288d4f1c3a104c2138c649a9f051c98683790ca239c21bcc147261a21b41bc92d723e2353c32891f4a3e3051c98682330ca247c46e3859b036236ca8f8c14710da36fc986837925ae08cc3eb871d20a641cc6d94379805a08cc0b581670b3e01541bc92de98c7051c986823310da05ac0b38649263600b46318d7725ae167c02a91f125bf10bc2188dc71a7644d406a828b1b554b5e11985c50a0a13ec27985010ef20de48f58053009e39046ec8d4b049209926c2ce1723e236ca6bbc02d0466171428284f302d6059c215840d1aee385c21784311c4a351c96b92de9aef06dc0b4816502d6109c0d8890915e227942cf802903a201245ed80ff1ae5318e986814710da4c6c2e2850502d20594279850102d60eb46c28d4f1b7e06dc0148e1d0856104c0248427090e35dc4f2810118c5353e119837923d6014c0278e531bba4b646a74d85828e21b4986931b0c9247d498e8e11029e361298ec147261a21b498d931d0c9239c61d6816902d606dc01480491ce235bc70881491b254c862b886209ce308cc738931f8fa2414c8394e71a31646ec2cc859d261639c298ec2330caa1f5c38e905320e638ca3ebc02d0fae01ec02980511c22362496c8d36a3eb08cc12e91f506f21d3c02780510ee20abc1378e11258234da98dc6490466348498a93191a1a00bc98b91170faa192411985d0a62f01ec0289316a63308cc98a83ad02d205ac0db8029009234140a493179c22342298acd1d0b3e015468c8031230246ea989cd0d1a3a47c602a91f0a62308c40d8530d828e08c4670886d19d233240a38651261a06c2987c6550b6e4612986c5990b3a167c67c8ce5261712b482f5309844e47d2983c65519f921b6436815b19c14c1632a861a9b9b08cc6978dcd06f247ac029804f1ce237b496c8d5890db21b40a352f980aa0f128c1c16902ca012408c486d8b0605a40b2823110da173485c87d120a6421c0ad8cc919a200dc90a83bd097a33542348cf500920b6c08f486d846216642cd859d25f21f44436815b0ba217bc67c8649230633f297cc5a10b3e08c40b4816b20a6421c3c3815b1992339466b8cd1242a06e466a8049075a00a2436c15b19e110ce2f790e083833924726913d1c89051e0a38433038238040a38d15067e0cb41fc92f9036e06e41368daf1ba2) (ReplayFast.packedGroup 6 0x38846e18e3d084e00dc12e858b038e0f643a7d04b07751c2628284fb09e6140432883d10e1241cc0d887930b3e1c4498487788e13385c6d9859f2612161479743258e9e220419283d187c60fbc70b432591020de4192862503c60f4470b84310e110f460b5816906f206e41e88029028e1d3c3288325023e1414279842b065a059419a8167084e41cc495878d0caa1e8c22985411ce10f4644081470e9e0de404e832523c2099408f833f065a010c13683d120e61e4c38893091a7610c46dc488186f202740dc83250b7605a40b583ad16a600a21e8c04307a222340418ab68e9f0de428284f3013a06e4215832523c209940a3811f067e05a4196816b1c42109c3a783ad0052010c020826d1b8635e412e8b348e9f35442188e3c823f0c9408f874f23c234923a7c14706f20c9408f82651a0202740dc816902d61d3c02188808e9f06e468c83ef1a0205a40b5874f110300a41d684311a391d3e686822700823414686832d06760b74164808315a5047e04e8379037234640a3820d047608dc6928d0d010200f42c183ef02d205940b58029075a34742cf90ef0fa2414c84383bd039242ec23482c5023e3412192c09d06f2051c0b48165114a0c9410682370e9e34346928d291a3200f42c283ef23161f448299087077a072485d8469058a3414020811e8e9f051c04e8379064a08dc3a78887156a2202443c505013a0de427981b908562294192832d067e08dc1368081110d1d3e0dc816902d60eb42e08029010a41ea38fd1f30e9d0c9604e8379067e0cd438f8043064a228a38fc147013a0de44528b050a0a13cc0dc842b067e0cb413688870e3e17045a9c08320f51c7e28284f308561c7a446ce21044e36ca38fc71f01f6109c0418b5307b20fbc71e40fb81f6385a443c16902d600a444385650ae6188430e865b08821bcc4464b0584b62c140218888960b0f4458283ef1a4a09746e14b0583720f440b4816b160a22041d68029005601045ed825d1b8643f46e3859b26212f6e0b28d0d1a4a34a4682858b044e19442cd91c1231611b43e88d21210e100c0e4810713252c161e0871f156b09742178dc6914b02741bc833f066a08ec2da88a3a5a6081a1e8cb051a310de61e883789103141427d84f30a02347412e877886f30cfc4528147066a0a347228379258a1f9c44088a326121d4c84490732579228e6a882751bc122066d582751a751f9e2f7914286f3391419a833f051a0cb4452826d02ca0de4440880d013e43244514379828e391419a833f051a1f9c19688a504da0274282816909e605ac2158d4f06f20f5c0148bdb25722ad412e8db307de370a55ac08115692f6e28284fb09e614045ed90831cdd353e0a38e45066a0cfc14687e7065a2294136809d0a0a05a427d84f30a0205ac21583790052394c95c8d4f080a39be7378dd89a9f4ae428284fb09e614048418d4f1cdf083c3bc4e53810602045624e45866a0cfc14687e7114a02740a38d1d1a223404686820f04ea0eb40b4816b17b60c94014907b010e21aa5edc50509e610ac0418081158a10fc56347e787a22f6c3f34dbf810200a25edc33f07a2141419688a504da02740a384f317b610ac4f284271b7e319412e808316a536fe443825d18cb10c469d4bdb87b227925ccc3d91c412d6619f833525ad2c1612e8db2914b02740a38505067e05a419a84f302d606dc021842b064a00a41bc83d1051a1f9c45292c5228a19243298b05086234fa582c5ad04ea351c1ec8d51043606c2452c8a5084e27962188d468fcf10c468043d181b602721bcc3ad013a051c68e8e17084e036c1d68dd9067e0cd41468d4b04ea2292157c0db051902764f291f5013a051c1bc83d10fce10fc56a84271a3a0abc38f4ad59c2e2ae602a842f086238946a385ef0ca616bc320828b25c6375238fc71f1a39279604e8cc9084e338204ec14706f20f443f3850509e602744f28cd50856241c8b685af0ca617bc0db8ce50b1a05a40b58641086233341458cd7157224ac01481cf042e2c1255cc5ef0c7a186419d8501089233f436391850dd219b4494857c93cb0cb419f81bf04da02740a3837907a21f9c97d890799ca21be2178cf08aaf16342ab409d87a20274393c3e507e2385a2abc653218502761e8809d0aae347238fc42f1a51155e0a391f5085e34a4157c43125ca340204ec14706f20f443f38505067e0cb4279802d013a06fc5ac826d0856385c8b680fb885e389204ec14706f20f443f38505067e0cb427d84f30a0202741368779085e155a04ec09d005a051c1bc83d10fce1414279842b055e1c7c10682391bb2014c03d871d0e361c9c32292e7224e03ea38fc16b02d206dc0b2822f157226544378029009207546b980ff15a91c2671287091a8d0abe02a850509e610ac04e802d028e0de41e887e7045e01ec217871d0e3e1c9c3b892e7055e03ee11c81b702d205ac07d916d039e24bc01442af828e0de41e887e70b1a05ac0b380df25d2035413792f1055d1c261328dd481f7141419f84fb066a13cc280816b02ce0a3c964409d8e121c6c322871d028e097412d802d06f20f443f3822f120e03ec217809d0aaf4bec6e3409d885e0e9c829825b005a14140b284fb09e61404215916d1c4a0eec2a885570b0e39bc21884e71aaa35f489a8de50472027207dd05304ba096c282816509e6)) (q (ReplayFast.packedGroup 6 0x1f4403d91bb009e01442ce8d371ab20be488440e78ca234a40738583077a34a484382b50faa445c03d804f1a76349469942b59a52174213dc5ef0cc2164c870415f8b022d4c3f68047008a34a46d78df525e635a406c8d43009e01ec38e9053210e34941de41578b021fb4022800f16a603ec694815f00f6014c0288d651b1238440ab415f8b021fb40238045002a2d4c07d809b1a52445c3ea8d0104f6014c0af427ba22e1f5438e9053075a34a46e88dd5217e359432885ef0b72475c8dd8de90b3a164c6f686610af9057e2c28d290e3a421c0e487c706a2445c3ea871b0c8a057c90384a90f423314325824d04f60ad2680cdb31b5e36ac2c186510b42172a3f6cb5301f60eb4694816902d63434680841f1a5e35cc03d871d0e36414c3228d11218236cc6ea81b70fda00a40378d469ae705a40b5804d00a600a40db8daa9a5f16045a98d0101f60eb46868d291a5e107c694871d222e414c3ea8d112182481c6ea4d0181f60eb46868b530b0234a40b2816b017e096c68087c70ea6445c697c07b00a6013c06c8d3e9a0305ac0b280bf04d20eb46868d291b5e36ac32880530b4201ec38d91170c8a1f543f687a1237634025a9c0fb075a160403c802b006200bc6868b529a03351c1378bda96a71d3c6d940fb8b0203ec2f78b531a0200c46b94d019a5e34a4680871d00f601546c2c04f01b2352a680cd290a0a059427d84f30a0205ac82990871ae6430420f80bf04b609a43e38d010ef135ce70b89e581b22792697c5ef015e02c402380451a5234bc38e807b00aa4b42697cd29210e34bc6b78d851b6619242c281c90c3a0b3c2c98e289a5f421c8298d290b060ef46808d731b72349608181c89a0334a402a807b222e1f546804b539a5205940b58df900aa167c55b807b0e3a445c82990870faa2d4c68880bf008a4bcc6fa8d690b960ef48eb864908d238248928e449a23107c8608df496a734a412d82690f8e36ba07dc5811a5205945a980fb1a22390470b918b0b061f443ea9053222e0ef403d846900a2365c0aa91311ae53446694805500f6445c3ea842f1a023892684c25b017d34062cf858321dd03ee01880fa96a74bf47024ab7806237d23cdc053001e00ac89a474f848e394a2c0c09d21fa4b5403685810e9e37642178de48e9f34a404e92d500da160487e910f0e9e01ac3cd809d009a34a403d871b0c8a1e8455b827725f92ade04e806b029e36823a7c09d009a38046928de11cc600b486f45818b0217bc04e92d500d601b487e8d2916a634043a78e3d1bc236743f28d4f1cd11d3e96a8b53013a0134694874f0ebe445c8fa807a8e9f34a487e92d50b022d4c68085ef013a01ac0368d4f0e9e37646cb91051c911d3e04e92d500d601b40268d291a123444016807b0e361e543288d8d0fb238322c0c5ef013a4b54035806d21fa0134697874f01a216023a7c649013a4b5403690fd003a007c03c8d2902ca4ab42be85950c12103488782430e9e264c55b809f15e134be3248d290b6e344471e8d1d1bb2365c724802d07fa09f48824d119a5234240168d1107ca37846ce87e51cd134461f58f049a1334946848d111a5e0fac3f24581813a4b5403585810f3700b48a745819a52027402690fd25aa01b403586551c9a16041f28de10f3636722c0c56b0caa19242f7809d009a34a427d833507d6167c03d91170faa191c2e586e10b02198473b518589f60cd419d85010cda1b1c370514f829e34226aecd590b6e453c6ae51678b060eea8a7c5ef0db2195431f514383e61902887c3e507fa38f287ec09d00f23cba861c5a7224e07ac13f8d42a17f37846f2918b1ba93cbe03780de9ce308d41178e009a5308347388e531a521c24797822f029e3632797cd29041a39c47298709013a01c410e822f1ba1394e0238e529ce334a47388cdb04463352738c229045e36ba729c59504d20772694cd2900ca36926eec07f1b4934a6738820d1ca63774203808900c6019c034855701ba34a410b930a9bbb037404e80671bba054c6c482171b1937766fe82171bb939c67978e711c02085c6f04f2f9ce208c410f8dd09ce3019c6d24e6f81ae02725cccb991c79394e007803f0139391619684f30c3e18742c986cc9b7f05a40b585730aea00a26d2c0dd0139228e4518d429a9f16dc3204d29813a018c0348d43086237e268cc041023134360b4816b037201d40144d058b1600f43a6c74d038d12a610983fd0b4212a2680c0d101393326298818a97b701bc9604b5387ca4b72444c04911112cd698f85c8960b04ac34a8da4956b2b140638a24914b1ffc451c435111b10c4720488780ea443a3ffc50509f613cc2808d55085e352a3a7d3131a491c2666d87ff0e12193c67847098e1202741bc874f199922068c2811a8fff1c2404e8379199a01b466b806b19a60cd419d888105f60bac3ff8cd719b60cfc19a8cf1051e09dc23f8b869103335c10b8cda8e9f16bc3a747ff8e12155c1eb87fe8eaf09dc3ab91268fff1c2404e8379199a01ac669806d19ae01bc67287e5085e33e467885b10e9f194c2f780d10c811c2604e8379199a01bc672806d19ae16b46648cdb19da086c32883e3036233821bcc0c101bd0c962c685e4828f0fa43ff411f807a162c3a79214813b02741bc81b9028e05a40b5811f064a083411d82370e120eb46df47098e12) (q (ReplayFast.packedGroup 6 0xf5c2c68d29017633f436381510f261c440e0815704b6334424082b482a300f42c591ab077a107c234913e817733e466a81af065a0cec28082df19ea19b432e82cb233a23243a5855d0af901462c6805124c2155c05d40fb81ba08fa05dc0510b1a00b4694833f09f60cd419d8501051e02ec07d858100c60194962807d064a16c437282fd097e05422c0c02d120d070601e858b038d03ee016809d01f600fc48340fb80a2163496f40bb99b602ec04e803f25bd02ee6fc8e0500c603ea028c02d1a520cfc27d83350676140432c86530dc601442da85b10baa0a3c05d809d0e12018c03284bf060a054496288a282a3059c50e8acf15922c1456040bb8ca61d3a028c653005a014405d40fb8876350a05dc0bb01390146329802d00a202ee06e890680a31634016870900fa179a016c02d0e4e01e40288f2f0139014606c83ad01763434028833f066a0a342d2802d262a0fc421a8d46805b16040a88051005a03ec3908db9017634a470b8d850ead03ee0a88581005a02ec694816502d6376402980fb04d2385c05f8031083e01ec38e871b20a619141dc83bb21d211a42c381c081f716040a88dd900a603ec01680511a5236e4017807b0e3619148938e410bde194c2d780d90ed30cfc19a90c48eaf00bc03d871d20a605940b58d050f4246aa2c0c02d01b20eb405d8d0d0b02014c0278d3e8b030cd41d680bb1a1a0cfc14680fb02d605a43ab8029036e36fc01680510b6634a48a085808eaf00b402883ad0176343407d8d29067e059419a816b009a01cc037828d0b4a4b142c08269017e107c3b4803100f61c7438d90530c8a0ee41dd875708d2154415a81eb1be11da60a78d928eaf00c41dd85510b0e07ac6f445a58b661e422c0c58102ca05ac6e38e25005e341403d825b0e3a02fc82991b28b0305940b5864f0b02096c05f841f0b4a449c3af911700f610d40188d468b4b36ac6ea802f232246aa2c0c7571b5634146ea402d80f202747978d2901f6054404e90c9009a007400f80510b1a01e468e802d00f61c6c32280df00da37648938e410bde194c2d785a482a305442c091f48b4b18f430c85a50af916060a8803113c905462c0815107821d3e06c88a48e4308e4729458182a201442c685ef0ca6160430c80b70c35160602885af0ca617bc0a8805501f602ec2c68d29067e059419a816b0b021c8403d871d20a6190406c828d0e9e02fc6bb841f0ed246ac63247698b1a17bc2d7872115711d3e0a8825b04d203ec0288c6500aa34a41e08d0515a91c8600f90e68b0316bc32985ef0aee15e42c045a58bde0cb427991850db2046a0a8c09d00a205442d2806b00da16bc2f7865300aa34a403d871b0f2a1914320863d04de482c6c487d91bda1b646f845a58b5e17bc329833f066a43148f085af0ca617bc8a1809c82a334a40a8850509f613cc280842f086235520a8c42f00aa01ec38d8795013a01b40a883c500d619146f287691b4105462d285ad1bc903ee028858d01f638142d7815125e903ee07d92fc82a3054407d8df901b210c46a1415180a205446fa803101f637e41f280550b1a34a4282833f065a13cc04e8d150856007c00e807b25fe109c38e871b1c0a414c32285ef0b5e45b41dd857d260609b42c382391c12374433090e91c19054607d8079081503ee07d83f11be903ee07d806f075a02ec6868dd100a6014469481511bfa10042ab8e0521861d7c55b872082a303ec039815081f70eb405d8d0d00a234a40b4816b00522adc6fa83f101f637f43a7815182a236323d0c41f1a111d3e6fe8df5036e36bc2c5809d1e0247746b440fb9ba20cd419d90972216100470683051b1a0bcc46940bb801e027402292ef001e027402280fb01761d3c9688155001e02740228d7d087634ca3a7c00f0953036404e40bb80a212a42da800f013a005c2c685ef0ca602ec87044a9895203ec007809d002a005c028858d0e9e003c6ec8de516b24b823cdc4fb066a1ba437144a981f6003c04e8015002e01442c68d290e4e12a43a7c5ef0ca616bc2be80bb817617bc00a80170b030cb4279863d11024612254c1e30056003c5ac87ff00a601ec38d8645224e223205dc6190176186a07dc15501f50ad632c912482af162c86c40fb80a2003c04e8045259e003c89c405180f201443eb805107e23882028cd2900a23804710803102ae378415a8e3d01f616b4029807b0f36318c38d40fb80a2055c6f080530b0201e407d874f1b850ad602881571bc2014c2c08e011c4200c4694816502d60ad4007806f01f6354403d8dc30e3a1c6c13490530c8a02fc5e8841f239d0ad61d680510b0205a40b582b51b860d460db804700510ad62c0815700a2378469480531c4200c403d871d210e414c2c580fb077a072402281031af1055e0288581056a0eb40ab8d0c856b38f406c815f886235420abc045172503ee710858b006234a40b2816b00f6341438e825b20a647a405f40e780a640e2028c0fb0b0234a45a987ed001e0114023815702be194407392d9056a01448c592ca80a3003c3ea911700f601440aa8d611c224b3a15acdb31ade1614712859b0b9609ee3e890872175039e3288047008a0eb469480e71b6635bc6a38585009e01ec38e9117210e1f540e485cb059e16742cd8e291c5a09ec71240e78ca2011c0228d2901ce059c3c990530e46) (ReplayFast.packedGroup 6 0x1aa2716c4670a0d04ae2958383110204ac6dc4e2985a20d12712c71716b138867b0814f1d8d00fe01f826c9c13093c1469041018218947048cc89c3b0a4c14685bb1c2f019c1044e118492090403390f29c1b00f48ee4e09a02e49ea702c13524a534a61ca8d289c030e4c3e64dfd82720bfa6fcc4cd1929341628a8d049beb14c48564df19d3a08547654ded81ea48aa105c53d072e082a6f4c6a30dc9379618b8b189bc31a444f249a9869a0d2c4d44ddd8d22189436b4d298c7618e46944dd9a5120d2c3b18d969bab409c08d4dd183a20b726e3c6c704be06fc16f44798d8e0b82105c20b08f234226e1c52d245d36fe82884ba9b7727946dcd017031136ce4f2921b031136be0de8d2e9b5718dc8594da583fe41023b5d27b0ed633226d0c6c520762d626cec6bf04a60d126cbc7810739364e3a086c29b1b407c3624d8982d20ae43e64d8586b61d940ba40b9821e02e23b2d03b23591cee3b2873a9afb241c3a14d7980e2081a6bbc68505c135ce084810f005135a629790ac9acb0c346164d5da0560e726acc3750f22354680e839c8feb0d9419c82d104d9082e10587f500da16026a5c55f22c111e623c87f500e206626a3c09b16b1350e19c832b067e05f269fc33906560b7a69dc2bb0cd934de16f82e11a6701240ee4d2f857200a2694c3650f9a40c415d857c850742ac1bf828299f31a8467c4d23851e348c1494d25872a1aec350869b02fb40c40be83449a4701b41044d2185760d1268ec5630abe1ab268ac0210285199e333857c9a23104c204806920bd343604a82589a1314f41cb86e49a0b044c0c04d018c7615f267cc69b0af933d622e848499e30e3c1a24ce98e921c42672c12b0a56062205ec365022602f40c04ce183a609220bdc2b702f5335e0e682488c6318c431a857c99ab08949044769870e1da22abc3dd0aad0d462d6835099a7162c836447b87c611ea668c59f21dd06c61f781b08f2f0f8c3cb4b998702497a1e8c3d11731333629592b2998b14c491b4c6586a648b2631c365248100e601c91fa97b7089c8f54bd180b22f4222cc3ab08b12e4e1ab92ae93cb14c44f2488186fa22025acc35b02ed2d4e01e91aa960b01849054ad58076475a567c21b237d2b261d691028fb3017c3ec41e18b2a078255cc51b25192ade11e9212956b0e0c80d87fd0a6227940c4869114d7048c25c49e587061b4a483c35b0e6e407c0ba923d2359234e08088a386b605d2446c1f121f12206294922490df14d41c886e08fff142c2a747ed8a62406c3fe818905de1b4a3ebc5230a851f56377870a8f8f147c2a147a19a46348428344a1894206223c8c52b024e06223b4d02d07451d5e1be8a6a8e9f150c85186d28e4f0e3490c47218a7a0e5c3704711882a13a2384c28f0526023c91d45a5872a18dc36f4581872e36ea0f0c04704d207822aec5930865155e2cf8583220200c43e887cf20a61e541de84c525f1141682990871dcd14062df820888ff16c42f343f380ca423a1a8c0e5225642da15ac127025229d20f6c16902d60d420afc4ad0d5505462f785b90c7902ee2c9913e80a30bac0f6402d867e0cd4016815f02a2333415a80bb19ca16cc028828d086a1e44678405180a200b40af8ce9056a1c2405d8ce519c20fb41d68d291a1a1c840228cd51e02334205dc15f01750ad60af802d02a2333415a843119c90ad6028802d02be33a467683f919b605446668d29075a0ad46868cd71d9e338215acce919da0fe466d800f19c2104c767907119ad09ee2c183f320710546016815102bf057c0318e6e82bf057c6d2806900a207060e08e3907da385a0e0c3d907c238720afc0511a52369419f84fb066a14040b3806900fe019c032807d051a12dc56291b71b1a362413a8d3680a3057c02880691b4905fe05b861882bf00b4694815f07ae0144670840119da0eb40e08d0d0e120114668804719aa336c0bf8cf104f6462a0bfc02d0e1201441d68d2902be070468680b102d201d40dc925d07ae33842008ced0b0600ac0228cd1008e33540bf8cf50b2617bc983861c838333842008ced19b619441eb8cd70b423b3c8dd8ccd0f9e01bc32281c10b722f6c82f826f095e07ac02e8cd2838301bc5ac415f805a1c2406c802d02be0704676415f8fae00b4384815f19da03640e0cccd0aae10d4678415f805a1c246708cdb00a20eb4694865102be343466b80d91d9e33320afc583001e057c3e8918b0b9633c42ce91b9095a33e2028c051005a02ec672415fa10e414c2c1802b008a011c1de8cd11a4a335205dc02d0e1210c405d40519b4a01440e08d29067e0cd40b3806700c60a3415a8d4b07a2057a15acd2900a20cd4033833f00c60a3427d850500ca13cc28082b51a7e34dc1f1842f0fca35746aa42b59a520704028833500ce0cfc031828d02ce0f8c0afc07d156901460288e3d005a33b40af8da4838337740e0415f80c6057a0e0c051081905fe8eb82cf1e0502ee06c8ccc80a300b4028840708fe00b402884070176241c2f785af0ed200b4203815181b21c2205dc02d00a2101c6708ce50e120f5c694872101760544437866119fa465426a913c82a3335401e858b068614140b4832d09f60cec28082df19ea46743a99089077a475c234817f19a102ee1d38407005a33e42d48407005a3384384872119aa00f42c585b50372))))) (q (q (q (ReplayFast.packedGroup 6 0x4d7e03983d2a6bb17042be535b899e31d29accfbf07be3f129a3d3471f9208d47575351a69e3ae49a88ec49d573ac475583dd1d594d5e1ab8174a49b49343e050ed86620c9c16f4e69857643b2076c0ed0231398e7348e62a6ab0ce415b8d2296a30d6c5a8505ba0b6091a998c013057204348c24d0586ce34128e1c45f23853e7615d93308507059c1414e69845e39a2752cea51f394d4e1a68176a69f4d3c7f183df1fdd4d461ee8ebea69f0fac1fb8fd8a1cf0d3c873534d8b2a1882989c3671ae636bc989534b8b824ab29a4c38325994d1e11782311d89448e2c991230c414d162c7859105bd4d0e80e910ea6830d341a589aa8e9f148c3a7533f85da2b92752c231045e085c752533d82324612716c2b91c594c862b193209c5b0cf415d8e2ca6770d9c6d782e105be06dc6b95319836e4c6299cc1d100954cde0588028a6030adc1c882faa3870ae48e152118b2a4842833c55f26012b36566829b1579061e2929067030d4cd61ba839ca6671a0c16f53318cf643b2997c4c7099e31aa996c48705b6121223ec67b1a6d11de23e8476a1bf19ec86f532b98822d3c5c989dea63306e411f4a3395024c64516429994660a6296dc3910d364b6a4d6c34d06960d3c4d653298a4a419c0c4532799f21b928ecc6bb056e4762992c59b0b953e769928f9d046a3a7a992c21d043e3ac2991c4cb099e31a298fc36702ca34be8188d2f06893ec613c82751f613f2e13f8fcaa63b15ac2af8684a637132c54a42999446291c14c8a36a6330c2c53a53178996311a98ac37f25994c4e0c0802909da03ca519ca33143a0a6c50d4a33853e0a9451952938a4a0dd4949531185c219846bbd1031aed4c3626384cb191d4c2e28f90a4893b147c24e5307898e313a68ac0191a291dae3fe901b049e0e343b5502b972640ac88753038aee15943454f2f872e3cba97fc37706ea2aa297ec37f0f214bee28990a90d9940d681a86c4a5ef163482252f58b2e1a1a979c515090d199e81386670a0d3cbe0b386bb20623cba161c66905854bc629d911ea51b0e3494652ef84fe3e82976c39b25934b245ff52eb809209b2974c34f0d89433e2de90cea5cb0dec1c18c309b770e340f883830a6222346dd82fca5c70db41a2428985121d0a970c4171a9d4b7e13685ef25bb165430c466b8cd6118c1615289870e4a2296dc2bf05f94b660f8838d20814b5e232866ca5ab406c3fe876aa5a319bc36152cfa3a2091a930d2612076499a965c1b703720902964c31318a52be61238af905214b1633086a89bd30e446f452c18b6615f2864c38f21914af60f887270522450619c9140a5730e340f892b90e8e200c4f2927b0d22189493f52b9870614c466481890182048c91dc72706722232144c35b247502561448094a56b07c48d49285031a1c9a959c1fd05194abe15e8344a51b406c3fe8db306721daa944c24f1b1a20043a1876aa4c30d4c08381749b1b0d6c6c6476b87061daa92fc041022d33961bd8ce4a4a7157c343524186fa492291ec73702e948ee39b901f02ea0b348d652378b1e1a1a917c387074548b63fc871718c948ae1d88484808f011c02282dca44b0ddc9244d018c72340290dc5df049148660078118a42b0da48795213a16a4612905c369002e4a84904c2e100920b7a903c041047d47fe0bc9104a3f7092c39a51f58a620e0c0c44cc9870633228f9c11520c147be8c2804305b92d4e1eb8b529bf337e463751eb9aca314a8f4cee7163147762b585e29d53087c75440ab84aa02ac6db51d78b22163c17151cf8c4a470606082908ae315c42b486aca37f135422d9060a377164c30d41d783ae0b8a8a0c6d9228146de0dd81b9051d46ce0fe926d00d60a428d5c5390dc9464693d83830a6248d28c2c2dd220607728b0c5950c35453e0fa8290a1bb1afc86e51438db20d148a0c28705f944fe22d84d5227b14442424e9d8b1a0bc62f185690c35092e3fe8e9d0d6e0dec0b1901b0ffa332417880c10ee6092c1495139826a04bc0145135a22e44c6038828c85e30df429889e505e20622690c6bd1a41445e149828d0b760822846c5112119025604a91ee9e5f145c2ff8f2e817314641b380b89ba30d9c0878dd0a21f0d2c1ce510b8cde03d49455105a20647fc16e4db38a620e0c80d87fd1b65440e16e859705c138161c782fc99e30e3c7024283856e33c212fc24d050506fe16f8345037e092c12f44a18a56131425050fd9b1a1d0a879c2df0b2a34da39dc8030dad098639d8260a1df04e473b50e786ee0e7286fc10d05c1436629d81989bfb0adc6fe50c98a7604e40cc50c58b7a1aa2861c6a323350a0e3158282a17f1c5c40150bb87161bbc1d150a384563e7284bc37f07022aa2847c4ff09e2121a838c53d204d39162d78e44a0db0d3481cc10102e940b6031806705193cbe35c8721216614f42db8dd49bcb37946294f058ada15cc31e403f86ca075401f4f03802e009c08c4ee7861e30b2767c5b50bc536ee34881231b75140603385009d3b189493d4e718b6a09226dcc1251de1128622b84a099db0e0c2988db924f5336e7388ced0462336a704c3831c1139de15b82fa9c4b026c7124e6fa03637d26d0c35b1b411d963b28b589cd3398c1188cee9cc7337411a8e029c931fcc2f18e458b621b9271ec33904d937c66f88ea8817b145405e4e398b62) (ReplayFast.packedGroup 6 0xf8c1f78e18811708f40458e3f01b64eda064c6bf0d7635aa045c23d046e1afc1a083370d76036c1468d6b1aa610d4732405d847a022c064805d1c7d0326045823d041a07ac32282371bc6380c3ca86bb00c216b4582913721ca449c5e8826f05d2032424891291cc90176045823d041a07ac32282371bc6380c02e8d9f0d7a1aec0f28d5304ea01645e881e721d216641748d551cd5079611e82370116380c1d6820d03d619146f186bf0a060d0c27c84f1036e0ac473285a704ee07a42ca82ed219e39aa02ec6bf0d76017485b82eb224e16640f393b11cc9022e0f587950c8a08dc1068337067a173404582fb03ca168456783d3216e1af427c86bb09fe34e403185d11b4e1dc46cc84b700c21ac489385b71b4517466cd84f909fe1a441769157097207a46cc827722ea368a1e9cacf0b420f4c69c85d11b4e0bb489b81e91b3209dc20191db1b45174635d83031b32018458290e5224e09bc24891291b450f4e2d090b683cb08dc19e833701160bec0f587950d7a1aec6c581e5275a376c02f87d9078a37bc24886b10b6e10bc6f341e5811608dc6c5833d066e0bec10681eb0b9a1f8c1a083d30b7a16e46f7828f1bce0bbc0f28403170209e43cc43d38e5a01a41d686bf0d7a06dc2be85971bd617446f782ef0cba1a5c248849707a6100c6ef472d8b3a37bc2e8c30303cb054c6ef408b841a08dc0f585cd0ba21f44829808b0b3216843e993ac8117083411b81eb0b9a191435e86bb03ca022c567919705d2032439685bd1aab12cc358472d8f2a08343229127232e0ba456785030d7a13e427886bb09fe1cb435885b701b63552396c491078a036c6a640c9841a07ac32290e901b6356a045c1e5041a08dc0f585cd0f2a0cdc19e808b1bb60f14248872d055e0bf406442af8d7e0d0419b86bb0b6e0abc323472da7561e62064c23707e6359c6ed820d03d617342e887d120a61e546f7912f1bbe05040438dd70b0600ec1de84690342136a045c23703ca08340f585cd0ba21f44829872d00860cdc19e81b70ee20bf43e9808b1ace375c85c8dff1bbd022e2dc8de7075a01941f99069254e060c04580cb1a8209e406447d3867a0cdc11b877105fa0eb402186bf0d7a13c427f81b70afa375c2cb81d31bd62b546b383f301d212bc8f24771875a1afc281834309f213c40db93b483cb07943b8808722f11dc6106823703d6173432287d301b61dc23e9c2371bb6016c3ccc0db1a810796106823703d6173432281e501b61dc46ed805b1a811dc656780611a99079606d81e48563021c8ed41e58f32083411b81eb0b9a17443e9877106820cdc14681e5041a194415841e583ca1afc35d8d4104f2379c6b5c5b90c8d1e660438237067a0cdc17e8c148b9b19146e985a122b2363c2e687d120a61e6470782ed21d244dc6fd8d6b1bff100c8534d6b9bfe37dc0008043217241f425e8d6b08d2382c16d90f48f3319143ca86bf0a060d0c27c84f1036e1e646fd87e5875a4ed23ccc6bb160a44dc872826f05d212448948e070876036c6a2475f885e381a0f5c237047a08343e781eb1c06374c2e6c5a10b9a160c6fb41eb8f9e08dc11e820d066e0cf42e88de3275e38fc03081eb0d221f9487482fd1b3e1d7c3cc90e5092205040c693b78862354a0f5c23d046e08343e785d11bc64ebc71f85ad00c239ac9db81eb0ebe1e648728491277616dc9dc53bb885e39929dcc6bd0d761a9a9dbc23d1cd608dc6f186bf0d7609bc13b8e650b6e191a9d7c23d0d7e140c1a184f909e206dc1d693af1cd64ed62ca90cea75f08f411b83ad0d7e1af419b833d036e1a4417e93af276716542be53b184de191a9d7cde305da0d0419b85b9051e399413b8b81078e100c5c18e51092e05646cf83f31af54eb62cf85a11bb5174632885d0a75719145678de70876376a9d4ce3f1c460f7c67753a78b060f7488053a58a224e8e8e3848ca74314c41c090ab0c5a1d1c39d425f818e097a694c6bb1a514c9e1c69326a73f0404451904d27210d461088350a73b0d943e68d9d0c811cae03291728aa300d412e92e727361cac2a88753241d4e6e5e892e70eb71ca43ad4f439e863b1c0ac8e8a9e87056c0aa8f42a72f4e5c7f083ed1fe54e660a98e92a72f0f841ec8fe6a72b08447d0539380a6086403d50e58b5a43920e5c03d039535766ae9012a723130c3e3538f8e6e228a277c4fd09de12129c6c509090a4e2e27a854e840f019c1035219803648629c4c1a502314e1e1ae90ed07454e160ba835715794e0e092837b2651408628484d320414e066c687c2a6ff228c89d8188a6fb319489d8790a6f70aa48875359869e0aa43c2910ea5af16cc1e6477b8d6e09343bd8b988fef499c33887f6a36f4d641fb83eb1f752d461a68b509b870e046e142c185824b5a384d1b70e114a3e1a7928ea4870d949214eef82463bba17ac06b05e92ba68568ae8a49b148c9268542a6f312bc9af534b875a06e49a54ec59d720fbc7624fcb898e2d9a783cfb11e0e3c8413b8f0a9f633ec47e58f9aa6ef0d64361537586ae05da368c5430f821f0c3fe87370da205cc4ce4e99846208bc1118e98a6e742fc80953718a4614945184b5186ae2d4205fc019001e02fa9b7d13b20254db629185250a3e2a829b5c73711a54da681d87bea6cf0dd43c8536580e243da9b1c2bb0cf619b29b0d3190bcd)) (q (ReplayFast.packedGroup 6 0x47dc02480a5034e11044394b81809201740ef40a58682140c03f933b014a036c04c4ad595aa2b8e3d1805d160d2b5602e8427159f394c68348a18b2e228246cc691078213e419b833d09fe367c25f82ff09360bbc57148a180ba1af435c91f7211e1a12247c277158911d6247847507ca0f646714475891e11d467383f11c311e8e02e8e530a0613c4215448f891e018c23a801f0d7e1af40db81e50f46353471f85910afa16bc21a8e428f47123c23a81e500ca019c031801f00ba1afc35e81b70f4616442be855f03ca0cdc1a0828d09f20f5c19e84ff05f60f647118d951bee11fc2d784bf114122b6218842f1aad22864568d411142356a456c8ad1bde379c24d82ef04f22e0a456c43b1ce6228610b849b1ddd1f9671f87a387b2388a247c3d7091d124e24983ed07b238ea249ce1907c2387a23ac3d708ea124c02e83f688eb11d413e83fd1c451ace2ce8dd28927338c23ac3ef08e9051e6798cd906820cdc1478cdd0436051a247c05d1ed111d602e827d07e233bc1eb83f780d23da213ec1b70b22359a0a3c277158101760a3827d07ae448413e83f7028e08e402e8ce7092638fa1a1d04715a909f61fb8147036e09f42cb859d1c3206dc0a3827d0b2e16741fb82391c7e37ec32886b300ba1afc35c840d0686107c213862104d2347a1a1c58300620eec3c687a308a615040ad81551c76123c6ba427d8b2a11d41a186b307ee051c10686bf0d7206dc2ce8dfb1c8e38643289163006206c43e88d1f20a6430420f827c8b3b1afc35e83ad26b911d61fb814704721afc35e81b708ea38fa1a1c3f7028e08e435f86bd036e16641a18e3f075a4eca1a1c14704720fdc2cc805d036e0d0c35f86bd0b3616542be83ad081a390c48986551c9d0d0e1fb86bf0a060d0c27c84f1036e2284328859d1bf61f9470748a187ee051c11c86bd1c0638fc32783ad0b2a10cc73246b387ee051c02e86bf0d7a06dc6738475875a17049d943f7828e01741fb842f19e616ec35f86bb0862191c1458cce87ef051c11c83f727761afc35d85bb0c8e0a2c9db43f791420fac2cf820d0d6622b4018855708ea331c0aa83f68fc712c43f14475841a236416d855700620fac2cf86b302aa330c1fbd3a70fa21f3c829879507ee459c97c845708ea1054293908a91b31af435c92f4916b411c1fb48ad914238ac0ad8155029e387c6b88d95090241fa358c6bd0d7616fc17c86b091430fac2cf8147041a22848b187cf0f2a4be424886bf0d7605540a78d711b2a1fbc03880e921ee050c8b892b503f23524323843b1c4d228610683eb00aa00c48c091888fc71af435d85bf0d4d1f4e35e86bb218919761fc8cea87ef160c1fb914684fb09a431041eb8b9645ec9c9414780ba051c12341a38d7a1aec35386a909220ba4450414783d6051c19784f9066e0cf427f81b70b22359c13e85d50b62175c2d782fd0cba068c25a879907461d8660a830d1875068e0d186bb182a31d463586951cf5068e35c86bb0df61bf40d181408cbb0cf419b82fd036e16446b383e50fc6392a13ec1b70b22359c0f5814700ba1afc35e857d0cba386401883f1041a1af435d827d0d4e12c4615427d9bb6014c725827d2291197632e83df11b222b419e833705fa1f4c3b085df12311d8635d876112e213e427f8695116a253a3b0c33d066e1d8245ac4b50f3237ca456c341066e1aec7078def1232177c5c0828f1ce609dc45a86271159236632e83df041a1af435d86a70d52124425882e91aaa228688e90e48cbb083435e86bb1bae16b44508e2f0d4e1aa424884b105d2197489b912b25f122866eb8337067a1a44176876185fa237a0f5cacf028e01740db8cef0b2207ac3b08ce283d7336466e8341066e0cf42d885af05fa33ec14781eb19e51d866b38ce719b21afc35e86bb0afa228467d87610cba235625886a68ec316b4030820d0d7a1aec35387610d51228666e8cd90d7e0cdc35d833d0d220bb417e8d6b11aa22842ef88d89ad70f646734d678d7e1af41d692c09aab056c6ef4c2b82b638ea613c5b3048d2e0635d8f0491430d0419b86bb0c4a09dc14788b51142189c2ef8962959f017495b48d98c7a33ca3ecc14f1b3d124e1fb8e18828f0cf419b82fb00ba13e427f82470ba2124c2ea85af0b6612fc3ec8cfb1bde369c72581471cb21e6473d47d9866e0cf417d87d90fc70d0419b828f1bf6376c0f58e428fb30d0419b828f0d761f646c58de705de126c5c48c2b0c52309a3ecc2ed0fb2368c5c482771b1d1f66176849b18511dc671b83df19fd124e0db833d066e0bec02e82470b22174435f86bd0afa091c24983ad067a0cdc17d87d90ee21f8c3e98cfb1c960f7c71747e399b2376c1ef8dd68fb30cf419b82fb0bbe1e646f98e7b0fa70bb446f47998d721aec2a686fa89270cf419b82fb041a13e427f83ad097e1e646c58ddb1bbe37bc24982ef11b11e661d6865d0f32369c6cd91571b311e6617588de8ee313e427f83ad097e0cf419b82fb0d762354487891f0e5b1a546f782eb1b4d197632e8ceb1c760f7c70f465d8cba338c1f48e188cbb0f6c1fa8ce68ba31af435d8e388b9b0fe41f78e1e8b4f12dc355408b89021a1202ec08b00ba0794045805d046e1afc1a083370d76036c14683ef1ad6352421a8e2687a712bc90b42b196e22ecc14d8c5683d70bb413b8b8883cb) (ReplayFast.packedGroup 6 0xf5c00f801701120d0c66e8cea99f70fb41f08eb699d70f5c2b68565075a33ac1ec83ef0bce3b02675c3d70ada15941d68eb707c6179c75d4cdd86860f5c2b68565075a0fc41f283fd0bce3f6a667c4c10a8526564ca88a299970adc1b29262998f4da45c9493b85464242494c2b7120d22869b587c28e9b0eb495d434392321d341a188a11252257426c894492530d0c450892909820d6c4a7845720720404497c7390f5211ca494c4d712b922862208d8d125d1d3648c8343158e2284494874d2702130457849298686136466389228e9b24ec49485110e9922865638919114224be3e1892f068613044ae8af18a42150a497ccc7125d0d0e5788cc706862b1c4974343875a102c1a186f99fc21ace06d857b88623c5a1a1c3ad08121acc57885df0c921be42bd85730aca15dc1a1831711f12bc6578895c8d672bc43598cc3198f142c3a64cc38d8215cc2b286188d671b042b985650c321acc49d8c2b932a234a5c0c5470a96409a578c52127022bc259ac0870bc52c06263894e95e7132c4a24af1959e25143598ad495c71104224892a95ab11044974acf8996150a563c4271b41265681d924491431cdc80f88a308de46b243dc66f0f4703d46c247a18a921e1e35d8535204d1d969c085428e9b0ebc215871f81363682359c3af07621444242842b0cde026c3b245c987fa160c01883bb0f16013a01dc03b0b16088c95f45a18bde17cc149459b8abe15a430e447585da09dc0f4446d80ce45ca027c04f07fa01ea1dbc055005e1d321dad079071a4b1a13ed1b71d5509ee2c986c721f5047e213811e8467162412e871f21b507ae2c2822719a106c658c8cb10b8e31ba0a3c03d0779039e11887a0814b0bf467d82ed028d017685f8dc280a308842d0865103d500060d8805104fa0eb400087a308ea017435e81b71ca616541db83b524d616742dc80a5084e349c6958d171a26160c07340a5836e01442ca859d04fa000423a8e23014a37dc6eb8053206d06c602887a300ba0d0419b81b7046602942ca86250b3a37dc0d8828f1bae09dc563423380a209f41d680010f4611d435e81b7006208cc2ca83b7076a49ac2ce8e030b3216e46f18e6504ee11b2119c001006201443d184750b06430482987d103620edc13d8649264906c60d8805104fa00040db8e030442165435941b180a209f41d680010f461af40db82330432378c1db83b50b8249aa028c00100f21e8c028847500ba38640d88e3f081a394c68f8dfb084e08cc5784001800206c6028827d0f460edc32c8e4e800300040d844bd886a35320d8c0511c7e014470c87a308ea017472983b7076a347c6fd864904b600dc21390730f1a414c39487d125ce35340d882651c8608c48c541b19bb64eb40d840018f4601740db89950002338c7298595076e09ec665859d19ba19242cd81b119b1000600080a504f70eb43d1805d0d7e1af40db8e530b2a0edc2ce857d0c9216642dc8d2b1c0e379c0d8c21b036102961d686bf0d7a06dc71385950b7215f2000c7a308ea06dc32580010b2a0ed42ce8df704b6375c10d82771f1900062cd864b08ea01742c188a10b921f448299073014a1e1c000887b23ee2b3a052c05d0a0613e427884ff0149000623a859b0c96160c2e487d120a641cc02e81b7097a000472985950b3a345c13d8d12914301a4021805d114126561d687a300ba1afc1a086bd066e06dc7118e530b2a349c2ce857d1c06109c6f185b91cca0a3c13b8217158d22d606e8d1a9143100c04440c984de0322438c15b1cc111b610c805322364e4a1dac6bf0d724d32028c7a308da01442c886bf0d72194c30c40518f460edc1da846d00a201744388e031a4e10c46a982651bc6086406b8cee90e311b41da805110e210c41188d4490e3014402e826510e222846e9823301ae3362450c0510442086c06b8cdc90e3345c10d8d12876b11b402883b510e121ce2dd864690e310c402e8e031a8a09943d0c21f1ba50ed61da864908da014423a805d08621e846a98265042e378a3d0c59f0b062cd2236c051085e11b470387a1046239923d0c6591ce911b63d183b78d7e1ae496e405180a20ed63d186bf0d72165430c83b50caa38da1dac42f1c4d0d0e1da8b1e80bf1af435c868480a3017c4508050814b394c3d0405180a203d402f908f078211d402e80a50b8a1024579846d08de395a052c05101ea017c84787a308ea01741db405f80a21e8c23a805d00be02941a183b7876e21ec2378af310e2017435f86bd0d7206dc72985951a4e15f42e98618876f03d402e832f09e2026c2138181160204044ca434380a2017c052847508f64e9c1a1887a814b1af435c85970d09017e3d1805d160e017423a844115f6136458c40518f4601740288427160d014602e8ad523ee13fc278805f090a1e8c02e91f710f602944398469076e014426c8b0708822c621dbc47500ba394c66583b71a4d21ee02e8e531a5921ce2c185871ccd0ede45a9188876b174c43d857c80bf2b543d18ae3084e017c052c05d1ca6164435f86b90c32194c2178d2a80bf109c02e847500be2bcc1da83b700a2029469392011995029602e8e5280a3017423a872b01ba349c0288d0a80bf109c02e91f700920f0423a840d1702029485a80dd1a5a349c685858700a3017c028842f10e6344c1328d2a90e710c468140a580ba))) (q (q (ReplayFast.packedGroup 6 0x4322431c441088a2422045c08b05b921661ae8efe909740d493d43ff9c9a0eca0f3c16d10c625d493d81e71002225439b937487670ebc1ff84c10766257442588590a2e10ac30b809b016a14841e8834290b30ecc4ae885903ce25aa42cc3b312ba212c6f7834290970ecc571895c87a3150c3e1873702ee0d5c224888e87673c1424983d1076620ac221881c87a3142c016878687674134782849307fe009c00f83b307a2136426b8f03027e15243c384431096248c49381271ac10f461ff8f05209a0ecc22383ff1e0a413469683b39256216448983b30ada15941d685090bc20f443c343b3892624fc7818101076635bc3d0485990b2124c013801f09b2135c781893f027e252c08081271ac21e82826cf05209a0ffa83ec37526f540ee4919012910b205c4428b9311d518762b98565207618724b2c82b03ce259283cc1ab12b906060598180a0e314343c350478a6a1aec00f809d208d41362a48dfea08f15248134e27870e389a717d0d327512cd637583631c5d25d64ba81e7106d0ffe2b68565075a2cd41ff8918966b102c59a8408a077145c30d50378a2a48aa794c1551e513fe61a790a49feb131c8524f8d898e4e0a7b4c2a31ea93bee15b91849ddb0e6c0d64edd898e049c9944e4d9c9a3aae6f78ad49bbf0e546ef4dff82ce37fa726ce4d19d539ce82690389c9b182c56a486390c62022720d04d18c938ce288848c9c5f0e2c1d1486383ce218a715c35d0745389e1af83a29c17000477d4dff8d7641c26f7c3af0a3202d42154deb816a34126efc6370525375e1b183a29b4f1bd43de4ce98a5e058c22b8ce926cd368e28c80b503010ec61d892f29b370dbc0c04d95872a41026c7c35d24b135ae1b482e097031ae40b2851b204d20c641885131701346e15b838505f5344e2188eec92470404491496b889225924a2c73712371f0c578487f87024932412c825024e2022402c1c109b2201229bc3770e9d0d0e224882a8047069c01181ab11f1008e29b80230dda14d46c5854f0a1249bc458896b106225141a790390e6a406c85581a110bd008e01183430a1a33aa1a1c83103ce25ac29b891b075a102c1a185df0ada007c30686f30c1645b443f80db052208241c6829306720cac36693031e0647ba43fc5370de6009c00b8d1a90cf20dc43f81e712ea1834689889710ce0a941ba902b0c1624da011c5370ae615b467586f31a26191c4b8801f0046035442f88b10c5a031c7934ceb90622e060f3896a92372e0429b83ff075a009c00f81a1034e211c40d8d6b03ce246c379854f0a6633ac4874b8187fe2e0229bc3430ada15941d685e10a6e178a689c50d0d720ebc1d88d129a37346c3de81169b17143429a86e90a9d14de043840a89270594287878686870eb420483ff068606ac473434387fe0eb4013801f0926244c6b58b81034e206c1a1891b0de6153c2998537121e211c675c13f024e33ac7af4d718a6612d26b5c3ff0dda14d45c0854e89270ffc249891f0a6a2e043c3854f02ca1ba44024b818a1a143c402c91b03ce206a249c6490ae615b43678627244a18f440287071702124c2858d2d888624225c0c6b91cca246c32890e6892734b41d69027170214dc2498ffc9a5b0eb40b384931c81344e0b38d2c958f089c1078fae8e4b079c47f46b3870e43421ffc3ff07c235ac1ff83d70ada159439285e11ad61acc68983ff0e4a0eb45634d6b87da0ffa68dc3b11f29344e1d693968e4b0eb41f083f91fb50ffe1d68d130e4a4e5c68d8657085e0ffa6aac50d0a66153a392cd130e4a346a696c5370a0d344e1d686b31fb234b46898fa9047635526abc0dd1db9344e1d68fd91aae3e24696820d0d663f0c06e8d13084e3b726adc3912579355e1d68fd91a5a1acc11e8d5587de3fba696c6b307ae007c00b80889a370f8c1ec8fe287ff0f647f243f5a33211ca1f4d34f07d20ffc1fa8fda9a0714e428343e787b60f9c75d4cfb86ba42ea359c6b3075a33ec75c83d91d7d33ee1d683e507e23f62675c5370927247c4238431085e46420e0cceb075a0ebc1d881c10a9a15142a483d91c9a393c28341c1875a124c0e08cfa89270eb42494cfb875a2e049cb4ceb875a0ebc1d88cdd272e152c2a384930382141a66ec54d0a8a152471b8e33204d2b1e32b8fdd086a036c787472587ae15b42b285e08d670fec1d68cfa83cf33741a183d70d8215b42b283ad0d660fc456383d907de079c7618ceb1d81079e1f783d9041a15cc2b283ad01ba036c6818d1b047a08dc78d8edf1ff63eac21a80371fea079c12d930483cf09d402c856d075a15dc9cd92e70b561c947fc86450db2079c17486a89a370f641f78d0301b6037410683ad1aaa00f42c58d1b047634b268dc3d907de35546818d1b1aad340e1d68fc71a063f126abc3ad1f5a340c7d54d55875a3e2c6818f909a370f6468d4d2d9e363b7c046825d1b9a436a68dc0db01ba08341d682411a063c742a88ee09a27037406d8edd0aa23c62359c34306b61b042b98565075a0ebc3598fe11a363f6c1fe8eb701ba036c7dd8651248a1fe438b8d130c3240e42158511127d344e1d68d130caa3f72689c3ad1a25346e35983ad0686340c7f04d13886a3c3a359c34307ca344c3598ebc9a270d0c1f183e51a263aec06d8d1788623c4a689c3431a0715941eb856d19d719642f04cdd8686) (ReplayFast.packedGroup 6 0x37cc1768bc28177032405d82af8002373c35c82c505960b2473c921d1b0502ee73680c9055e0c0c727859f0002373c2c28e1304461ae424b8e37007a0f740e48753210e42243e881470776172c234841f0c9202ea24bce6d01920abc1818e4f00020cbc19e82df07c62f821f9d1211c9d0abe73d80011b9e384c1118337067a0abc6f9824105fa4cfa157c0171cda0cbc19b83a31c261af48908e4f055e19441f18b9518e230ec14d865b16ae182421942af802e39b40008dcf1c26088c197833707461af419e865107c631c457d8c3b0cb607c4183855d05bd03260648df322421af427c86bb09fe0abc84e84b4855f398472783e1055e1ac48de8e7a855f39840a98da8819339840008dcf019236a41578e4f07c20d42157c337067a078c17d87d31b52078c73080011b9e384c11184f909fe39ec25c8497213e090477740c983c600046e78e1304460cdc19e80c90eb21d7484387b7055e45e473d82fd0b560bb41f9824115c90fce0008dcf213e124434b8553241e037469842af9c9e0fcc1578e75087618722d6c0010d7a1aec5608e391c210fce0f18e6109f20cdc19e84ff05fa12d41f981591b050abe0f182ae819300046e782230192393c2d68bd10c3b036c6af40c98002373c11191791cf616ac176847503d2032473a4577866e0cf434882fd218d15ce22d84d3090905ce08081728adb093c1c68565805a0d1225ec02d2049124e1c591aa87ff0ce419582dc8767005c054933687632b741898aec875b005c2ca843283db005c0f6809c8687004c88341e7802e4b6c68041c1941e406450541979b86405c8554195856e36ca0c8d01b26cd008e1bb85231ff1007e8ea87c2802f070400f81a112ba005c011852102ce0d0c35c90270a762c042a187c103221ff44b88dc31161064600f81c102ce0d0c35c9027032e065400b81a1004614ec0c887a112ba14840cd81e70e021ef446441e78f861cdc3e087fd03ce418c2b685770d4e1e843058885102e0a4c934833905fe0eca1a1c905003d070600f8017033620c2013c0d30726418a011c95d0f42079c72690b31bfe144c381401f803e008c24980268047007c00b87a1035a008c30e8804803f007c00b81c109a625743d084d5035a37bc43141c18f42008c0d68023004f3aac4ae401f86860ec400b801f12ba13640e08846803f005c3d083b110a6009c00f813f07590ec600b87a103ce0ec41a184c107fe25740d6853f02ca14548138867066e0d0406080c7052622a21ffc4d90382243a1d8c343002e0ec44ae84d9038224621d8c027003e04fc00b87a1075b15040d6853f02ca14545c090270f4215b41d685770dfe1a9c7278da9093639ea1a1c0170f4215942bb8023035a14fc1d890371702044c3434017802e0d0c44a43af8c5a49321a1c5730aca0ebc01185490a8a0d0c81386b907fe036440e842b0c410ffe0f384bc8687007c25483fe802f079c00b8343004615342a485450f0e0cd43714343802e1e840f3895d15e60d0c38190b3035a23e46f781e72166217c1ba938319864ca44718127215e254a1a1c95d15e60d0a30ec1e70f3641c200bc1e7075a009c00b88f3004606840d3854d0a92151408c890910121874080884f122624fa404c1e7075a20dc41588091227189c80c84311ff924266c18d81204d24160cd8cea91e72574579897112c623cc1bb8627249923ce3d0844911e523fe1a787da8c3b04044a343d18a6a1b721a1cae31bde185c1a1861d013614841e848c98f4223e418988c891db0e4437148978a7248fa3d0c8970f4206ac4ae8ae3034a185c224896491d714f438548e7870a466a46fc523173122b678692ef1fa522961c39040913b02cc136470b8dd61c2a116c3830f21084e6f88213045a3eda449cf7904523ac2421cf6d04460844851477b87021dea419c38b0dbd1e8644987a1075e20cc21585190a2e33aa419c09b108620cc0d5895d075a069444b882b0a424dd439b87c301ba333c205489783562256726895c90cf4d244ab48438f4237bc3d086490c3a20cc0d5895d013619241d680dd081613041a1852106ae4a6c0bb48339066246230ec3af0c3a10aa419c1ab088a2572412c3572071205e41b89371726225a3d0c1ab15aa25723a6c0d905251c9606c842a8e271c4c36246d787c60ff475b44bd915a079c1d684bd1c850ffe0f383ad11490ece46f89710d2a253a0f3c3ff12ba069c1d986d707fe2574307860b0e4a0ebc285842b005a1e1c3d0809b0c4a079a392c72507661b5c1ff895d0c1e142c01687870f42182c3128817106620dc40489ad06ee14c481a86d48daf1b5c392c3ff20f11b5e3a6881707fe25741d986d70c6e22740d0884321561d0c39b88850c1a23fc6a388948daf1d343d08843120a0ecc40b816111d61b5c442860d0e491b5e1c185310d6e0ffc4ae80230c4a1cd439f901b0ffa062436b843f082a239c27484d7093223b240ec0230a92036440e47a187fe06844ae474d8f421d3240ec01f013a409c40dc32f06820004136474d87fe25740d083b3004618940e08cdd1036136426b874d10ce0ddc484880110061cdc3a38825084e40ec40e482586ee217c298818926a62092484d27b0daa14a4429481b923e242440d8847084e0d3493d90bf02ed1e861ff895d004600b43d04895a08e008a210c457020210843d2488f81a6)) (q (ReplayFast.packedGroup 6 0x412080390176039c57d40e18a461c4a05dc0390b8a0004072824901c202ec6bc85bb02561aec7318aff0d722bf456291210c5a370c7218dc919e620042c2901f0f7e0eda05dc0390b8a000407282491cc604ac07084f9066e1aec19e80bb00da066417540e5825600e489080e501ba0d4400081c91c863724695814703d50726000850309f213c427f81c90ef210ec06d8d3c83932f6c2178d1e81cb038407241478fa2421c984412b807244840f240e58d7e1aec43940e18072448407090d30072171400080e10492398c57d40e180c600f43cc8341066e036c32a829281772c4c17f8204811f03a48c9403d8256038401c803d1c3e44840008dc10456161435e86b91c76334c88082c501761f44829814708d20fca01ec12b01c200e4122808f0b0a00f470c822b22021f44843815b19c637dc98488b4807b161435e84f90d7613fc115920d01ca0b2c2ab8e4707d600f42c286bd0d72414c8438147039211a416283f38b261a32165c5850d72339c67b8cd322020b143e89053028e11a431140e58456161435e84f90d7613fc07282cb07d71f442f6909d1c950b2e7808d7507d6054c6cc40e584563c042c2859f22021f3c3ca80e50b0a44043e8847b08620b2c6858d0707d703a402085048597035c69c8e0d1a69023e00b81b90002140c27c84f109fe36d43bc85830b3e36c41188cd108f642e43e78d0f1ac61e5402280e50862361c69e808f2045091689080e0825700e407083f922420f8c71d40e1807203841f9803901ce171400080e1048a2bea070c0010072171412080e7065e0cf4070812b0e560b742e68aeb06262b4a095c039066e0cf417d80010b8a090407384f90d7613fc1f584b905962c945728b150d2a0fe472c40e1800200e42e2824101ce0cbc19e819f02561cac16e80e1059a1734569412b8002171412080e709f20cdc35d833d09fe0bec1f584b9162a2c94516812b15c90fae27c86bb09fe1f4c2d342cb8d762bfc19b833d05f62b8427c84ff09721cb457a40e189e21ae427f84870c4502ee1658e56807300e407080630b1a005c00086bf0d7a0fac2be85b523e2175405d43eb8ade4d82166c00107d6372c1668d6287d70b2c6bf43db8b1a022a070c0e100710d463af8dfa8387019c11d9172834716d411d8e1681c303742c68341065e000413680630d7e1ae4045c6590c3500e60318001065e0cf40d1808b04820d4407082dd01ba35ec0008dc51c06088c1a08503065e13e427886b90d7613fc693826d0f5e097401c8b3d167e267c3a88159029604043ef8e511b3e15343f18b371cd6148c2a187c3203e46b42c491a681c30d440d180010116090403392cb1b8a380c1118017008200046e281af0682140c06d80dd1aa60264693808d005200d412e80e101d2070c6cf874b00ae00341d28e2286a3068c000808b04824b2c6e28e0304460b2c7338e2306a20fac2c9859c86a300046e280dd023e349a045c1a30002371470182231c460f6c0458ad305960b247338d7b00821cac6cf808900ce0d446f1408b87b6068c000832f067a0b74020808900ce01a40458e3e87b70fac0d180011b8a01a424b83db059245cc6bd449780d20004197833d22e60b721edc0011b8a380c11186bd066e1aec19e912107b645e42de82fb0d510f6e6f18337067a39ac17e8ad0834700041248cef1b8a380c11181a3092e44846f183db0aee39aa0d1c0011b8a33bc01782491c06088c71f8e2f00aa022c711858b02aa33546bd8d27034639ac70688d8834741bc3ec408b80023714701822306820cdc6f185771cd6068c2db808b1cc9125e1f88e2287b745e43ec4351808200046e2801b00d2047471f84811ca20f6c1a8448f8002089c10d8dac87e70ff432e43eb83ca1f921eece0307c637ea177c227041e378a157c3e31a9906766f183e31bb5032628184f909e213fc13a92c2817719642f4408b851e123a031c06319fe022c73680c9033a393c8bc80ba833b00046e78585045200bc1f5910102b61f4473090870339032673d808b1cda03240318cff0002373c1578e4f05de092482842ef8002373c67f82291be6091499f42af8b0a08a401783eb220230541848ef68117018c67f88710192022c2e88e7a8117125c064806300020cbc19e808b05be2f845e182ed05de37cc6d485b526f21dc472740c987ba0fcc00b83dd03721afc35e80c91cda16d42c6857c8193018c67f80c90175067615781c88193167c0008dcf0b0a018c67f83eb019208a4017910102b605543e887cf1cc2360c843879501d246740e492f91cf20b142488481027e136c0ce800887bb0ba40008dcf00c633fc114802f066e1aec19e8df305fa0bec8bc8e4f226e1d64843919d02b639e473082af096207248e885851cd90bae57f8ac5032e2892064c0c900d601cc6af84311c9d03260318cff0177053c6d440638002373c1a084f9066e0cf427f8e13044602ec031806700d201946af828d1be6393c6d482fb04ea0bac2d68e7b097e126c5c140bb819202ec24b83dd0002373c7098223065e0cf404582df0aa608ec56e45538d7a0cdc35d833d05fa0bec2d888d48117000435e832f0d720cf404544978002373c35e86b9058a0b2c91b8e7887bb02ec06480011b9e384c111832f0d7a1ae419e83dd0117163c045923687bb174473d8001065e0cf416f8add0476) (q (ReplayFast.packedGroup 6 0x231493089408f330d94415457f8f320684012801d027e0e6c3d0857f06c11e86012801d027e06e498087d08ef31e843bc8d84905706f40db881f85be21ec16e47998ade15e435387990fa1207614481888f3306e43cc8300901b14d440648178a6a4a0a407d01b0ffa2012406c6ed0ffd202e39b8c6490131494856479b82ce1e6a402ccc9239e49ea3fac53309a6153a3f2c0f520411ede0dc81bb07261eda3efc5230da91f4e632880c8f371aec1cb90308ef31de43cd88be8c43188498c80871229188604588912632036c96581b9037606f43e988f50c4206840c7828d0fbe0bf43e847df8ade159c1eb85e1037222bc14d87d912b2133c78586531f611f6625884e08c43048c98c801d01b606e40dd8025037a04fc09e87270c420bf434886a30fb118861c8885b0c420a6c457462192da0dc431047d38fa61f7c47a47e38a36366a3efc1b906021f423e9d31901b606e40dd81bd0d221f4c39382fb0afe1a8c1c787d992da216c9d088ae8fa723d43e8c30d11b518869a191f486c3188445b831311a1022e0db808b064e0d840de82dd01ea0b7c33785670af21f44342811312ce3614416448f8ace4c64965856f091d1f461b081b701160c9c0de82dd05be1a0400a8025271115960dc81b7272a3e02247c0870bc10d86045838511b60c24462432f8c4a22b413c82771e110bbe737873481170d840458025002a069408b85670af21ae434382cd1189022e1778361065e1ae42ba856701160e8a177d2cb06c20bbc19786b9037a06dc43e81a505be0b7443d880a85df06e40db82ef1c0636c410a8dd285df06e40db848f05de37121b0c1bb037a0d841b185648f431e844624361805a0d8481847b781a60a3210dcf6b04363e4a1b0c35d06c20c5446247a18ce225021b0c7a110ee0d841ae882d12ce1edc3e7d22d24891ede4658087033e06ac45d88391186133c3d7c5250ec91e860dc81b7047e21da3cdc0ff103d1e660dc801d004a06f409f8e0502851e1e0dc81bd22991de60808103101d1dc63b883e507e23ce23b8ce8707b23a123b7c2ab20291886184830d117115fe2b781b90af206f417d830107221a9a281c2eb21350fa634f85c4855b18dc372427f8b66463213ec1f1212507160b4816b005212a4954405f805a017c1c3824f06ba34840e2826905c6164c06c806d852609fc146405f80be40941c387cd049e0d74814826d03aa01b423d80cd222d01b61ae824f070e348403680d10b9501b6878806d11490716127805f06ba0e1c0e287f50ac9071602f802d204a09a4022838702f2362412785030abe184c2c680d9051a071413e82091c2e4144038840f0eba06ac0cf811907ce289415688970c410f9e1f4935107da0f9c75b42ad95c2289457b8f8d15e909f6281858d04f90716127838706ba140c30a80d9051a16342af857f00be00b481280451b120abc1d1865504d2096c162826f038a09f606e8cd6838b15341cd8e1720a210343ae827d055a1dbc84381c522d2472a13ec27d23951d7674c8893045608d474b462195fe2bf494489928a070e1c02f802d049e0d7469080451b120abc2f780c901b21aca02fc35d067a000416e838707461ae435d81ab0eba017c08a810d0df61dc435f83410a0613c435c86210caa0abc215477180020d041368655055d017e1ae875d067a000402f82de8ebf4e0c4d0475d867a00042c982de8eb30adc93647538a12415426c84fd090d1d4635a87748e5b0dcc14d902a8e131cdc836459f8b3e1cd2358d01d21551a362c790568cbb0294370463188c604c425c46238d3e1a64031461d898e1f1a2f6c34f0f0a0e722c4d28b0b121e422e5c24f0b95174612785cda0c6172e14683ad04d9171629c86dc8b5b0c8c3c844898e6e407c45184890d85169e37485a386d21b322cfd01b2155167629a850d0dc2029437144a1824e12822c4c7a90e89098e13182670689161610c9126814b16dc2f780a48afb01bc1e745778bde16e4031455d869e0aac99a4557a0160bb47da455388ae147c24f44838a66120a23ac5a3042e11d2282c6ad23b21a9a049c5f10126107200bc0172045125e00b932688f7005c6d7443b802e4c4a219c0171a5d0fce00b931e87d7005c97d43dd802e35ca1dbc01722710d4600b8d00866f005c694417d802e05f217ac0171a850bae00b8cf88597005c69242af802e1c2213fc0170865091600b855c840b005c93541eb802e18c20f2c017254d072600b92a2833b005c956415f802e4a820a3c01720c904ae00b925c8237005c92740e7802e0bd2072c01721d5032600b90e08177005c85440a5802e046a031c0170af900a600b8028807b00f479084311fe100f621784351e3100e619e86bb066e00f405d80a50192018c072803901b6434a064d17905f6057a052c06301ca00e405d80c901b6434c8ed83fd00021714120833d066e0292064c3fd01b63362031c0e5017600f401c85c500c600041a086bd066e0904146812b01ce03246e98d4104f2379c8ca84ad033903262e286bd0192351413f8e07232a12b41ee40c98d7a09d40649195095a0aba073c0390176039c565412b86820cdc14680010b8a0904073833d05fa04ac5658147267e383a0a3c27507de3522095c341066e0a3400085c50482039c26086bb1ba635042a68acb164a2c641c082792499039605d80390b8a) (ReplayFast.packedGroup 6 0x21d40a591f503120dd4481487581ea052c8fa88cf1b1e2392378c6b502c60eac1d488710de20dd429787a50eea1cd43a188a302960622378c6f111ed1eb63d6866690e3069c417483786ea156c2ac88010e8627948ad81888fef200493247b78356240a343c08719ad16b626b8687129a130429586670f621d240b185ad0afd1e6e0d388228d0f135c29787ad09822534333c3ab074e049c24f46658752058c31f852f07561d4231fc7432155188e1ae90e2823b05e4975811c84372b1c10d46218cf6018a048cd0502260adc1b38dd105ba000414180910c4207248e14621856e374467880288ba33b2c10e8fb686230c441d841c7a0361ff40e3459d856e35aa2bfc3a907561dd22bcc5111b0a46b407a87f91c4a47322bbc5ff00c5139626592670fee1fe4272877d159d15d6184830d17a915be037909e8acf43b473b456597fe32543388cb68a07148c2928ab2892f16342f3426b87160d8c28b826a891f0ddc2f6443b81a60a421f5c237106d0f762c985f100c5005600a85d084d700541354279802a09e2163c015058d0b2600a82c8865f005419743b7802a140a1d9c0150aed0e2600a8622814b0054052417f802a05fa1a8c0150765079e00a81e6802f005400b42f3802a125a175c0151acd0b3e00a843a840b005433341eb802a0faa0f2c01507b9072600a83b6837b00541a841bb802a0baa0dcc0150b3906de00a8204833b00540f54193802a07920c7c0150391057e00a819c828f00540af412b802a051a08dc015025503ee00a811a81cf005407340bb802a02ea031c01500c500a600a80288117098c0ee401d8cca1b3200ac56f0ace06e400a81b71086083400e86590bc5007600a81b9036e007410b82231ee1009610b82231d2900762b28015811615fc247801d10ee18842ba856f037615e40de81ad02ce1edc16780150c1a0db4138879b071e063c0c9863f0d520bca00ac01d059e005479b8871036e3e042b385790d0e03ec4624015802a15fc0128871022d0b3e247857f035a0b3c0b3848f10ee18840dd81bd0c1a0e2413842cf891e1c0c43b81b9036e196412040fb859e3f52045c877037206dc07d808a8aff21dc31081bb036e216a247c8770c4215fc306848e90e714cc82f457f835615fc47a487190ee06ec3109029037206dc07d401d90ee188412d801c811706ec0db916501151ac635890908aff069c2bf486b866a13ec3714035811a00d2110c2111f6d084e1098df11ee208847cb48698a1213642a748678ffa406c298818924aa279242fc45b09a612e2429c1d508f5211e7d986c71f6920fe03380430b2e382a08fc223023d13d627b84f5216237b483048398026003c0a1483780863d22416c37526b1204e41c8c648feb1cd43e9c14b02e91f462218a268ba30e34127828d03fa1ae41b685d1025605a495745d186da1ae41c6824f005a42542e847a1869a42923ccc0b31a091e1e0a9815926de404238bc38d06720afc036455387224502227c29b089d130e261855284c70004131470b82ce380212fc29d04bd1ace28487f48b0b014c2c2465d8ca64bda241c4d3090518c629d8630855b0e541564573870a424a047c5090ae50116022808e8387101c0e141cb8b16072a17ac33305e9024e21480928b3b1ae46ea456d86ce47fa227c3731bb10e7e19d8e2c86e30cc49aa4361802a482a1a0c2bb21bd0bd61a082f4865f14e485085ff0c450b2629c86230dc10b1e29c827986c60e2c1354275857e19b2135c6eb0cba1c2a0bfc6e90b39007613c85750ade06e40dd81bd036e0d8400e835f04da00b4135817f0c1a09c431f839f115e0364139c32f1e4e09d47dc417f86be06ec0db826d016605fa135c1bb037a1aec1c5834482ff05fc0dd81b706be09b405b8931088206ac4af417f837606dc1af826d01363684416401d86c209e40dd81b7003a05fc193826d04d6037413982a3053e4c6443a427391560aac98c886a84d706ec0db826d013618340dd81b710b620b46d0896682ff00b40dd81bd04e209ac0bf42718d724b8a0bfc17f06ca211a135c1bb036e183442d882d04d622cc6d0924501361fe4136871706ca1f4c462426b8c1a06dc0dd885b12ce0dcc416834d02c206e40db86b5248a1fc43fc87170f32228c46282c705921dcc13882731ee219547b7401d86c209e42b6809b003a23ec6d080b310250076135802d037606dc30b860d11d223c442d80d9003a20fc0d0844f11dd00760dd81bd0d720d141b8889b003a00940c181ad0d66214c1c886e911a204f46dc46b3818e226a2b6c279037606dc136836d06d60d9447d88130f9e22e21b0c36104f206e40dd81b711ea0d7c42f86b286c309e441b81b70376216c3db839b0ace06e400a801d004a06f498c808700721f441b081170ada1e1c87c836d0f4243ec09f84b109151f460de83650ada1f42431c3950689217e06c826c90b70dac44e42798c4221a404583171105071e664827924f505fe2ba8567037606dc0bf826c806b00d46e681c690a723c441f89010a6248d493e484f869a3572179c1b91f423d547eb88ad05e62262423c313118920e639b87c30c391e863d0882c8aff15fc3108837862e21da3bcc38f21dd15fe4b3857f105a159c00a80250af21de44b38799105920c63768720905714b493447e58cde1f923bcc687022e40843bc47a192ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1600286f083030dac0c0412d8a76064c0cc412184a609449104005800a20ba067c6d901490246277842a800b00144b48091088224b2048c60b1029002e263894c800f132c4a14005800a1d2435a81630a4a15fc3a1849d02a64042002c091105e033c3788005034a001c35b86670f3a0eac1d285230a861f0c3d384710cde1adc1fa80f50ce2199c186819b10761fd441e40078d6e199c3ce83ab07521adc2918ef30636150c3e1901f0d860c843a7855b0ab21554189830d229619d2002c0cf0de21adc04880050f8e199c4284005905e06944b480cf0de2148c4178091074e03d428d800507ea250c1d281210c1644fc22484451221001607a8523000a0fd44908515062622f2002c44b0a461adc26d855b0016001c00285590a8614dc3e2830d062e1ccc34b87e90e461cc403d812d02b9146e06786f10d6e146c41743a7819e1bc429186b7074a0eac1d383a91de6386c70a8d6d095e052c6c8451b8cce1e721fac3a507560fd42a1451588b6145434081130919033e378882f019e1ed44b4896f0a360b1c47b88071286066c42e83750a4a0e941d593290a861f0c3d3814b08e5201e4178807102b11244b048118722430a403c6e7157217e405d87eb8c660fa23f2c53908b60e5c0c98d0903324bc43eec4bf09aa476a3e3c19b105d1ed6048894c819f1bc406787488f630e5c3518dfc8de306a44ad466787560ea40b185251de5033e29286668197033c06580288ccf058c1d483ab0d6a3bca26dc3ab0752058c779443d874a0eac1d48e351c623bca090c4810d8e3f9a048c43d09b60484048819b034a2102048c43d09b60484048819b1099136e09088210de2024440a42798a2609e2090c121105e12760d288f6887b10f40d4866710aa066c413443d887a14a4234849103520e941d3849d1c36385426d840319be150c1d283ab074e1f043e187ab0f4e127c0a484728f3b066c420449d8a521adc1d583a91de510f633381a907560e9c1d48749104e20d4403851f093a1f1c34887c11a121e743d58625093e048c2c080c108791d260cd885c893b0eac1d3849d209e1f1a333c3ab0752058c29581270cce1ec438a874903120c8c3da41a9835206ac47b47b7a4f610d466447ad829a3a123cdd12d11451bc60cf88068ccb407c39b88a30fca46b22d6c6f30f7914b6299885e89f30adc6dd44f585460e720d4c1a909ea245c49684f912de14b4406866489f313e4296c4c109ea245c0d081a70a9a21742d686b30de113e60d484f5122e068442e81a7105e16b4296853309f2199622389608b5b25343f581208a5b14c40b186b707560ea43d2852d0e6a41b227cc92d12d21bcc3ff44e982b24e3a0d4c66512c206840d384e90a6a1bb493781a90d6610fc27a890b108a227c40c859f20d906a627486ed09ea16b40d087dd03521eb448584c5121906a627c84e91b161b3c3cd81a90f6d1f7627484f90a6a1bb4287854e8f5b133426489388b5b13a429a86ed09f214242a7452d869e0ea41d586b702c61ddc3fc86c306ee1dd43a1855b0aaa1e4418988370fba19d2274c1a109ea16b427a86b706ee1eb439a852d087e211427481a71032052c80947ad8d6e0eac1d487ad0d6e0eac1d4852d034e1e940b088068fd713244a64671874a0eac93386710fd516b621f891c89f316b427c881112aa130409081a110c920462d684c1129a0484408854d09ea0e941d3885d1fc22b24418479b8f36201a408c665098216b44a481a10242215a3dbc951024221822d6c4d3098219942d681a7102116b626984f9128616b43db81a710691ede37690af034e1eda2d6c4c10b59204640888288f5b058c29887a489f313e43d64823a11611ca408c5ad127913e627c84c1034e1bc6378882e8feb0d9c92c44f989a613e2332c1a70f5a060c20f8665105e113426084f50b5a048448584d312190486295866702424d9a3dbc30d102119963db88230fea192433247f592d2362c29787f50d6e25ba3fac34d06ea058c1d583a90f4a1fd4274482382c61edc1d583a9126614bc6c589350d6e1ddc40192648fef0e540bf47b789ea1edc0b183ab075214bc94747b7908a113442444f589ea1eb60d0885c8f3716b4426475182721a8c97846f1928616b61d283ab020224bc83645798af219bc277871f2161024618b830d062621e442e882f118e024446e44f589ea16b46c5896f0b5a13d4378850d0a9e14cc27c46f189ea1bcc29886b702c60eac1d487750fee2582332c443105113e64a6853107061adc09384e889eb21c427a86f10b5a25a40d485090a9e14d44aa81270a3a1ad427483750f6d06a635a816307560ea40d484f91272208c46987350a5e1e9227cc9430a56058c1d583a9098a1d443d641a98d6a143c0d4854f0a3a14d44aa8903024e0dd427444f590e225a435a816307560ea42988875024e13d449c87a50e6a234c3cd44f590e221d4092812711ae14c437885ad12d2058c284854f0cca229c3cd84fb09f21ad41d583a906b61e9439a8c6509ea230449290251726222a43ac531070625a435a84e890e31bc42d685330a9e143c35989690a5e1ad40b183ab07521e943f88871248a2082438c6b507560ea43d2873511a620ba274c16307560ea4274874903111bc64b4852f0de221c435a816307560ea41ad87a50eea1cd43f887431146319436190ad0cde) (ReplayFast.packedGroup 6 0x2e5a47bc4cf151123d62dd8d7891e7037c03b811a83af1a0c08a81d691e3020406f426385be00b413148efa1562632474c4cb193923962e9865a91c7051c69d48e18c4e294200fc14b003d22ae28880908117165404548318dde22aa256c4af09590b5e16b883086230e6c1884623870a188a41fc34b238908de11b883e91bb093c393427d871a09f20e2c335038901461fe80508aa3083c2a848db86e60dd4526468786e60ddc1ba8a5085931104164844518cd0b2622082c9119a403c5478b9b2156406c3bf88bb062e0c4c5f68b5b160e177c34348d7818e4b3246ac6e70bf223440a384ed0c0a063c1c48d3a89d30c345df42c98592110446688d50336235c5cd89f31912322c3168dc3249a13a440048d9869e0d344fa48d585921104466819b13e61484644886718f20e9446542c98882233480782c911a9235e1b98377173d23566458b9b09b618345ad48d186d2051c36648cf88922772466c44118810b2637383970591232e1868c1c91830dcc46048c985462aaa463c25104a61072087c16507221a8c29c8de90d760adc8ec810f02124e7407285bb027620da462d09303f24512461c4cb13f9230614d85ec917f0c345a348bd861a30ca45dc3730536443a45cc7210d321a7c3a842c98bf2181416448b7861a274a45ac7c10ffa370c62f48b383ca1f8a1d2c1390d460e9201fc04300820ffc01f48ad8c5221fa455c62f115509ce13988ac9163133c5ca489d913a178a457c59305c922ae1c582c89153132c63c42958c86353c14a48a7950e2a2c3abc75724911b263648601244101ae035906a914b1aec68148a18996308244fc4cb161922761e385b10975226e75288870821226629c8de891271354449489784a2026244ac041090d224e05d83c70bae103a27fc46109fd224620088908e63448439848918806416a445c8750c311cc6613846e89ff1a7413a446f848e1cc411f421b899627ea10ac21b1eee3e6c10a8fc885870d1427f82c3097108862378fcc843f088410f822b1ee108861108f96910b093c1af924691071d0492245cf8abe173a43eceaf02a63a3243cc169210121de0e68d3f205120ee276883b247212d243ac59504d919ae387882889ff13fc335834490e344f416d906090cf228456748658a7249ba431d10921692186086906090bf1a0c89e485d88b612d4039911e865f06f41974849a27e21ec8df43218a720c82237cf3308de3ef2398c5910bc112b62568848815b1cc4056802890af1aec1278862909334248ed85808aeb21242ba8c1290ab353c37148498aea2122428c13b026600a2426ca8121562e3a424c313178521161868c3690830c345c4483d8caa34223f6c3770fda1f0241dc4ed1f0920de15b83049053185430180628e6320a401445d18e62174241ac3c70bae1022418c0011c5120be1868313178d139608184e4905303946db466d88c219b2413c02108c64882410c6130d15207e2658ca090330af413848158792102a403c41d24611fe636382e28feb073481486c71a7d16960dd85a48fd336cc3e047dd870607e443347d3899632323e3d30d19491ed626c840a8f3b03bc146479b869642920d4c45f03511dde31590fe8ea3184c30080628e974c3426e8fce8e93158c8d846f18de22e9a282c50506724e7239ec6ef24dd1cc611a8ea88e470c4c5fb470f8d7a4252006c00d0e951bc66e18caa800b0014387400d800a003234bc1f10e4e036c12346678a5e199a33ad0ab175119c607f810117dd199e1bd81250beb04049bf45c5881216f4688457f862e0c4c56c41439b1240940a145059a4214122adc1251851156694687c08aab239c9b285728a371ff46f044ef86ca073415b881e87d30ddc151873d173103be07783e889b70ddc24ec34b1b860a6c39e443d8546123a1f4c07102850eae2db86b91a9e4e7415b857087530dd414d934321550cb6483819483731fc492241a9821641820cac743100227948fa86910246239a005c3850329001e28883512399001600581b911ee0014260855503521bc40038751061a2372191c5bd0939002e378800b000b155400286f102c20eac1d485211de60c8c35a89690dce2052191c43d0de106a60d4885c837306a40cf885c83530014378852503720cb41f486670a861ad419187c10f864ca480d8737024606a447e812718ca42b44a888cd11c211c635188e687d3146c0dc83e90d6a25a21f4c1b9000a05841d483ab0de214943bb87f908e20fa433791ad12d111c63788525037203d4238896887d31304245432d83721bc429284db000a05841d583a912e61ad41ad925683731bc429280050372199c2a18323063a1f0c99487370fa506e6277855908b6144c260855b0aaa14e4955832d0d9a19dc2bf85c507d206e22bfc0a5076612d2196c539064e0cb437185f5059106a61cd8183000a05b40d481ac8ab315642adc183000a05b40d48eed11ee1bac2aa45598de2149428d843c8aab136c4b7451b800e1bc2277c4ef00161bc2277c6f10cce0c8c76e894c89b71bc4291800507560ea435b81611de613040038441089224b44b085790c1625a224ed05f07aa01bc2c04471800a05841d583a90f35112e1b186eb0d990fd61c8869b0dc90e9e2308d3a83731aec371886b064e06e42f88506874b342422d853d0b021f7425c43218d460ab218dc0d30b01)) (q (ReplayFast.packedGroup 6 0x23d437244f5849e0e541b6801501b2034425488750e1e1d440de81ff1b2906d61ba84f4836706cc0da87728a4f149c943417f86d205fa24bd067092d115629881630d6e115455a448986b61222490d20901d921ee0e6902910ee21ec1ff41c786ee1cd439b81c71b2d23360dd886e831f19e40c743cd919a0f3245cd17f05210eae2cf8b92866f0e5c859872102ce184c19b88b9075524160dd86e491d7024c06f48d9869a14c41f448cd8afa233240cc24f071a2062466c5b922420a42457c4130b66102a454c00f01a914b690f8339115d0bde091852c85970bdc16546698e4219a4356467d8f860c6491e427984f21104454819f036e110413c8c7d098e30749c18a8e859309e422081b7119a066c0cf867d11b20b245e548d990260c4c4ec48cd84f206dc2208c7d098e2a3c4668309183923369c18bbe8e2f04a40938a6c8b3b1df430e42798b3a066c13c43b78dce17e4468855f076d16762208a8f088206dc2ce8c7d1dba0dd4620467d91b230fa2cec1a504f3108c22081b7124209e446689f318fa18743e187370cfa404c83680f50b3919f633e8c408d2b1a6c0c7467d8d760da414186eb11d61c842fb86a10376051c2ca8d3e8c0b18144df810313dd181607f810117cd09e6490854104f206b421186eb10b109e64908423088209e44df831313b2112e1b186eb1dfd0ede31983b684f311040db8279089618743e087c320361cdc6328694889730fc00f8a8c84f3248421183910d7611040db83630c0a31f430e87c10f86406c39b892318ca3b7439e8ccd06322414060903917ce09e428984fb089619dc33e80150e2e166c0be46059242108c22081b70c0a2a3c63e861d0e7a1f0c39b8904924311044f98441191206dc2208c7d27021872466c1b7088231f430e87c30e6e248234acbcb26ce248a1bec4c706fa1a543a747398d024852211c1b70882108c63f87390c3a1f0480d88cd18864d9c0cd8a90919b069439c44238e72110421188cd03362a3a46cc31317d11ce622089f3036e110439c88d918fa18743e18737202603d4186906d124230742cec59d18f1236663e8c8b11b2131c0708c888e73110439c819f1881208e12a80288e73108c2208c8b119a2a3a211c1b7088231f2210c42102e6109c211882288431cd421087388cd342cc3178dab0e420e5c0b386bb0cd218341a282591a1a25423d4c129024e29a2210c7a902c210824adc31314c918162fc86e70c0a16924acd1030375255e29e80d30c6e0ab42c08291252241ba4a3c36d128d25561cb879d0b01050e1cb81670d76050a4a3c2b71b3a251a4a9c30d1789254668a8580929f353c32085bb0ae525361ae8eff0281250639b89408ce319c44e0810313f1050e12780d3028616024a5c6bb072a362412783651bbe4944066802d023641242194947856e0e444a34949822a04340e480cb0b01251e63181470d4207e484949438e7a2a024a0cc6513bd24fe063931486930d2c1a48b3e927b0adc0e682dd2216318a49cc0b3039a40a41ff825103ca01f40fb925a923b247491d8361039124de597827d157524d635c84bc9267066c4e349318d2209f2497c8e70ae60d0c03890f72309109621284728b3b1a042ce492d834a317a0a1d131028522064408a74925701fc06f48cd87063b72465c3850dea375a3c3c19f18bd1cf61bf8edc89d318b452642c9862613a2125c62719d906de39e819b04961104465900f0e7a110416481b70642322c5ad824b06ee11041648a8f251a1dfc189910f17da0a9427c8b068497092c466401f8a4a0dd43c38543003e4ca2493c30d139d1cf6164844104961cf406990c91153232c620473da3ce092e80781a50882092c164873d1915092e0cf8927059211041258387151e307449593831b4e22a2495c9f312422fb460e835323f5249e49588590882249a495c19f0dea0b24220892b04970e1c547892d16b632241ac89f3183a092c0dc492d93e64a24644492b8dea249c1ae82b713e632241968a8e924f2a3c49089258e6a1ede80d87fd0f6d248e4bf8c6514b124864f98c6517d9027e154809e88ab11543d2491f83a2092218fc08701bd027e1a5902b063e027a48ec635229d24660f887270522095c8d486a50c79245e3fe901b23ea20140918dbe922b0e3487148e58c6a239230cc61906d6093c059887490b7093c42d49138c4a4a020dbc38d02ca0dac12780b310ea1c3c0db819d1b4904461bb8ab2821704440858911819a0344014490f81a207cc148490d921a033406882ce921b0a4495281f3059d00ce0f880330e4d17361c6816506d6093c059870f0b991dae3b587348d1f2e4c5b843b187620c54347490ba4822882484c4cb17e1240e2658c9e920304ec099836100511cf629c873c8f2700143c94261833e262204fcb93013e09823eac73710490b26807844117360b2422089011206322c29c87d5106218146444901888224045cd490596fa31944da49018592067c480835908822a3c87e90aa920311044828901173a18345954901859211044828901191614e43ea86331062158c30281b716b924060cf8900920b11045cd82c9033e240c1648441120a2a4451c85390faa1824418490592060b2422090ab19161d0c29c81a50faa20c480f8609248a268a481c2c9033e1104480c197151d23f62658b6091f7132c5d148f9899e) (ReplayFast.packedGroup 6 0x21242228c74923b0dcc46582a3193a23d629088669197213c0808449193910f63fc886b033609e450a843d0c1e28423fcc19b0ff226ac1b9829b09b617b450c48a988922dd23fcc9ad04f21fe45bc886b86e618b43fa47f991761e0c3be83730536213c080861d09b632bc6608ca10a4221249ad90a48feb49343ef815926e51de63de860b0e011da615187a08deb1bbc31b87688cd31a8434d815e8bf345142af9044870b0e1485844fba12213d66c68780870b105c8dd88aa866f3b14141c3ed07f20fec75d4263802222a20fdc08300fe00a20dfc1bf0c2e07ec0cf8de5037e183427a8263037e07ec19b91eb039a059c1b686b9056e0e3c1418d9d18c6051c0fc8779235247441204263837e07ec27a91eb02ce0e3c4a3860d0e0107ee0df84f5070a07ec27d826323d113ee1b681cd07464e1c1998679205213ec3a841fb837e0e1413184f523d206940e687f50ff202bc92182b903f513ee06e8e7124b507ee08c86810fea318c08d82bb00fa1d440fd925a870b47ac131c4fb09ea06fc1b68935034a21642fc82b7070a098c363866884c70db434082628cd30adc6c79209216a046468d88e700362c4a2fcc2b7248513ee2fc81ac819f13cc27d80cf10d517e627a81bf1272379227ad2c9033e2ffc4b081bf259217e427a8387049e00b41b68cb90e1e1d440ff8e09154917e64b481bf25920db41c285f90dea0e8a2fcd2c9033e19a42fc8bfc8cd34b240d2891d1196319439a87fd0cd22a8c5248aa9212e4922334d2c9034a247446588f5123a19a247acc650e6a1ff493d896711e9045e0078116923b2cd496448cb93e2110c5054711810e091a334ccb508863212140c2a3050117e62218bea85df42ac1518d50837f06fc30582ee893b36dc01442ef96d6232c0df849d1b4e067c37a8859034a17e455282ef185917e646581bf0bf20edc65c45f9919612740df86f5034a21640cf8da7154a28344cf913b12c5127624e8c52828b1b9c0a28668893b47ac4a8891d093a232c1b481bf0d72066c1418c81141a2e4c38890c901a617e468647118e7e232c3de8c9502c21adc652852908ae1c424a8c97523d519a61b490b3076e18cc334491da3d612744d181bf0336059c46583690d720adc1c7828312a22ebc06990dd04aa24746f2495186ee0a6c4a88c80934706fc3738cb8893b314c24e91ea85df0bbc506449d919612744ba8de5154a13e45d7449d92ea06fc465814525fe12724c9c3691b8d25d60df88cb028a32e24aec0cd2549232e465895d12ea2cda177c2ef133d257e89d91f492bb257c0df895d0c16232c60d819f14e20d8c37a899313a22e4c39a922f203642ac5c24993834a25764658bc111960c4c4ae48cb837e232c96440338706406c3fe8cc923ea030409192911bba00ca0dfc1bf196125ae15b93450bc63b3c2d8857289cf139c11f49678c4e18ac5d84923a0de34fc14b444b86d23cbc34086111006034c2254803a61e39a40de444b865e16041b48d0905221fbc4b543e98c2217fc46a80631a1216ec84941bf837e067c1f441bf96d62a9422581bf25ca248c6168df50e8e200c924495f86122ffa0dfc3e912be0adc0df81a512464ae494687390e6a28344128c949247112c65c477390b20adc1b186811b1e482498780e923661dcc14841bf87d2257c4c981a5070a0adc0ca87370ec606fc14e8bae837f0d8c35c896706ae20944918681005a06fa4cfc825172631da4c9c44b1325257e225895f17fe32e495c83151631264e12f8bb088972cd422591ea931b006c007933c92ff235413e497586122d0a4b4cbff12c30c24616444b88960fa61f48c5292bb0c2460843e999620fa45b547eb8e021ef2370c6e108651dde340913e8dc3145c340811527450fa66b287eb0dc232041f489a90eee471465c477787364bb446a827d1bc90fa64b486e112ea0e3c0b382a913521ae44ae837326f61dfc3c087670e6e1d8c3bb80c121920fa44b0906d06d20adc4bf8681037d25fe8e28c9692c325844bac9690a7a1fac640838f25da0adc1fa86110bfe23540318d090b760bf24b4c6e11dd9257e4af8aa48cff0e5433f896887d3283c1f48529140525ce29e85ff0c2223541798721037a1b1c3cf43f5a2d60fd21f4ca0f07d226da197c5ff0c220cbc1c489718cf20e9a4b7c0f520b125a64b490930bfe07fc0a3496d8312406c3bf937a92d718441ca85170d7217fc149829106720cfc0fa817d0176117424649698bfe06ea4b3c25f136d259639b878126f5258e6168ce51949248e12f8ba091ab17fc30881ba8dc32dac37088d50336248c0cd92ff26f61dfc80d834b12c614bc85691c51861258e0cd92ff26f61dfc80d80b50a5e062c0c480c10246097c4ae80ab12c52586189896092c70c4c4b082b724da22ca4b0c34b238a300a4aec34b238a2ec246ac6e10fd620fc64246e19aca23541b7895d0d721b844af8961113242bc1c881652285258644c82bf0c2206f2182c345050e0c124afc25f175d25763f58c8092a340ac5064923907e2aa246ac19b15491fae2218cb08dc30dd49bd877f20361e4465240cf819e1b82019c38d00651db63b683048d2b0cc4036c339057601b21dbc6e70fd623520a2c6e7076e05143508694922f1b1c879451b8a36245a47acaa3032e2eb2314c62905463f4a3b9c0cd00511b961c890932336))) (q (q (ReplayFast.packedGroup 6 0xedc30581a519f62acc55889890a46219c54a884911ee13a443f46e7834a2622343c8ad15650ede2248aaa87531efc51740b384f20ea437380b3076e182c656834f21fa19d21dbcc4f0753002c05986e7076e183c1d48deb2156406c3bf88bb003e26aa1d4c687075223f21dbc6e700160edc3bec19718bd0ede37380b300160edc3be8deb0a22116c49f84c121561d0c62e848913bd1b9e059800b01961b9c540860b0c1e4c6c1b98a410a422ac41ac886a8fcb22ec52047839b1a086a318c4cb193514564bc87bf131502ce065800b23ce145431880b3021f112465340b3816634141b381b71b461e0c224852506ce065c855901b0f82150c40f810f11791e0e0598d050efb0dfc3be46318a2a18c43c1827906fe14946f5930d08922d9414d90a506962d9a3c1cb4d04be3132318c7830a4a06dc6f590ab20361dfc3e088bb0c611e0e1bf81b71bd61df698b88d68d0f031c949463191fa150a28aca9d0a2a18c44648a808c6306dc6f5931b15021a1c8488ab08a2b06dc30b85150bf317e4151829b147d17e653f829d146d145628a931b0c6217e4343c7830efa2bc2318c44914fd17e61b9910f148112b62888488858f193c4254295852a1de20bdd07d165d008e04d80228017002c5bf413982b2054c9bf4023a5a24e92005c0cb004605ec13c81a50c1629344dc8139176e14945dc8867001612745d1400b8a4a4e0c2a18b8900161f0209cc279034a26e425688b111f604e428882c710922eda256c279034a26e4526852506ba15049c18543095a2e243e18929176d12b628b86eb058e1ef44a684dd1ec2049c0928b8311aa239a084c6a503f215ca011c0cb04f22e3c0118108893b13042bc41098bf237ac47d8a4d0a4a1ec45db40238c1609e40118b8f149a127418b884112722b2a011c109004637ac31840238a821c0c47d8b8f149a12b45d98bb9165e2edc1548022895b0dd4292854327063b743e58707095a42bc5d4410984f2185c0844631971e17e6526849d803e26e2084c541035a150428b85f90bfe0da438086cd028e1de46d186310d0e0424526420385521f6a084c525021202e405a8203159e2e8a101c5250f821f2c80d87fd0e0e40449b388090316048c25680c104061a4435289e51755080e8cd83010666080c24e45f98bf21b9e6f591e68bf318c43738ba306ea14945678edd0f961f9438385f88fcb1f043e5901b0e0e202480884ad02462042373c449149518c62248b8c8bf32e9c83e8b2c895b2e1c83e8b28887b44fc94c83f58cf6057a09cc4c71751032e0cf80cb02722e3a1f4c56b24a5032e0cf80cb02722f521cbc155029e3caa0ecc84303b23a92191ce9302963a2a164c32322ea342214ac6e70f79032e164813901961f942a0819f04f2185c381843c819709e429e83970a82032c14a83f507d2067c38185f921650a5614a82788197067c065820b8892315a0a2c44918b1032e105819b04f205140cf883d01964c1c4ef8af10f86064e6c68c5c819714f41cb86bb02ce42343188419082e135425680cb016204549d286070cf60f741c48e450c66170a065c193019520f641e89e118922d4429088b59ce62b3a41ec9df0a42219c62340cb8b02470c065478783a64cca2fbc54109c64c8c7e744c3929e17dc3114437886e130a164c1390592067c0cd89de859304e416482790a4215040cf8779262e22d42a142c982720b221d2c82516f50b2613c819f0f0e0e04316924d18ba13042bc9316827304e45bf8139059204e41d2860b11e90e9645b8139074a20f447ac449180920f61b9852117ee131c3d0829b0c1e2cea1d2c139107a0e9460488f517e10e9609c83a51239190632085b9096924761cd8574907b20f445bc139126521ae14d90a4907b04e44358c0a8a0b133c2a142958cd220f4390413984f2066c14a89b9052a04e428247b18a86232c3e1450582f62ea430e87c3203e182c9748bb682730a5409c817b88922eca09cc29502721ec44204139852a141409c8bb9116e14dc348817a916f23ec45888490c162eda282c295108110f639090b30b6e451214ac43d04f20a5430b8504909f0c5c4cd450584f20a540cd9341028a14141b9844907360ac43c4930b194d141614a819b028a1ec4282859d88922842282c93506e6112428b839b19320ac4340896f109d0a5613c859d06ca24741cb86bb0736059c2a0870321661c842db85052166066c29e83970d76059c3d88295116e0dcc45e82a3109e04044a3c30d18410a568468417052924d61b98101109e0c3414d82a3168924762ce87e58c1e09e22cec2790b3a1f94290819b06e626b44d58a0705363fd23f2c59d06e6066c4d689ab0a420a6c85284c1099618c44fe459d86e61f94290859d261a1e842a1829b0f862ddc9b58b608b3b16741b987a10a860a6c3e18b771197407c974485d825e470a2cec4c11f9622ec2bc87830b3a32b23f2c85d0f6214843f288fd09960a6c1b985ed193d21761d28631098214843f2c3730f420a6c45f46318a7a1aec0b3908d0832105c22d885f07121f9442e86310ed30454003443d887a1da43f5c61704f11da63b487f90fd6066c454c44914251fae1b9839b0a8222a414d87eb11951fe630582788ed321ac0cd84db135510f621e87690336285a3b4c279087a1fe41b98cc10c1e247449a8caf197e14842638768926b) (ReplayFast.packedGroup 6 0x2cc0cf80590922150438085810e060e4c3b186810c22185c90a897301de1c123b1c5410e02160438183690726066c01385550e7b0adc48b41d183a2481c1ff470586720aec0de828e8dcf1aec35c86fa8c3b1cbc9b181bc8b7307d42eb82468b574d147244557889226622aac839242614f619c879c842b4d1c90882148a773a94828840c80b3067c02c43f589aa46fc08983f48987112458543f5821a00a20c5c35d245d05de4cd817702022c320bbc99b02ea0d5c55d405984f20b14059805901a615040cd860f0986182c15686ff0a42281c1598b510a861f0c39b817502ee03d404d80df07ea3c8c14b806903150fd626e84e111ca0fd49d242ad81a614f44ab8ddf0c6e0ab42c0833906560a443f785bf210a0b82261c0d307264364864813702620d440b780df025a0204021804107fe445a21dc0d3072645fc21d838b851a40fc81e85b905e9062e0fb905e804f034c1c98167049e0d9401380b71a42172a087c5a1237501660c58059021d060e27b842b01ba1684206858d0c3501662a08703058a02cc06983930306059c137853b036e4364864813702620d440b7812d0a7e130c08988f1071612cc82880592646227c1e381fb23be174202ccf231dc6402c7da8557011a01642d5910d03dd0e2e2a0870307164c8c14b44c3858a02cc0db83510a7e05bc2a084af11e2130a29fc24f06ca4122261c38b0072138c8468511022a105c8dd9058871707ec74e840c85e711243c442979e4610c47f942759a7e0a3212cc1fb0815062e13c818b06d20b1405980d30a82145c12c87010ef21b343e384dd0bfe3c8c0fb814684b3062c1b482c50166034c1c98f2f0b02050c12c86810c22200c4b98d091072112c93b892284b3062c16280b30336034c2c083691e5e14f41c986c70c2217fc13a863b1a120bcc2df8839052e0ce412c427586d23cbc36386110bfe034c2c0851700c60aec12c80b1107223548e38274859301cc1644259a16a0b820c5c369058a02cc06983930a8206dc86c832f0a2e04dc09887010ef20d4436685ff028e05bc096818b09824c8c04188ae8317034c2a0870103163c8c0fbc4350862401c2dc8ff283170e4c06981b721b204c409b835102de04b42a084e30106037a0b7c2551b6d044e22d91f2817b3ca474840b38166062c00580cb0e7a02f2067c1a5142902f61c582b704f202f430580cf06ba044c30e8ab10f86241c4c4411386ba059468281131db200040b78622817b09e42a080bd071607dc30b825883ef0e2c05e80cf04f212442a081f704b31bec42c41f7856e14441ae86b90d02184490a85ff1b1e482416f810d0aaa07dc68d90f700320964016862283ef07dc0fc802903da106429f8204871702f453a837d156502f6067838b0c3a1f0c13c84c3017a1a1e6c68988898718743e1901f0f7e29021c5c0cf156204a637587bc819f09e41ae80cf0c1618743e184c302520adc1c58ab0898733ec067c0cf098e1a1c555412982522a641be8a6e82534e443e087fd11022aca067c129019d0e2e48386e68253069454a939f1311033e13c812915620e2c35d835d0dd6033c26188d5106504a6248854109ba050455884c70dd63d84094844914e50e963cc81ac8317062c059800b01960e922fcc3671b450e9639e82790c3a1f2c383860f0fca250a0c5c0b30016032c0c583a5128617e439e84c70a3e18743e587070e0a261c9c08aac8e0b0dcc151893b0f42262a2fcc7990e7a0d9430e87c30f961e9c38383170bf22a4c515830d127a30ca2fcc31706ca24ec1868a97145e24f453b43a58fd6062a14eca7f115a2a120c5c0cb0a8206b406580b30016062c059873d0015062e24885f90a3e0a749868a810316290214ecdeb04f1062e1b9879a8167062c065800b01660a7467d936d0ff20e9413c81a50e0a065c50443a5834a1fe454f8983074a09e2382c2b3127d0e961598764853b032c059818b053a11043f58a9d089231ec65481a5140a0acc3d7429d8196002c059818b153a09e41d2829d127e130422487d30af232a2159c54109821f1c2bc8cac853b0a742248b64853b0e941bf829d0f12235a14ec29d0e0a0a741ab824d0a4a058c2a08caf11be22b43bd88010f8e0acc3b189930f791c162a086eb0f7a1d2a1d2c1a5140a097c4d3426b99460e9450c418b801602cc40881b7034a062c67d860b04d624fc2678705032e31d44248a1684d709ac49f418b8316002a320d383248a11466198451139912b629285430f861cdc9c18c23169220944ea418b834a062c320893f098206dc0cb90ab0892284c3a188e908b612b2320c93f0c821c160cb8cc08c8306dc1358777032e4d6a135c197103d062e0d28705018e09ac0db837f259a13040c586030c81062e292837f03161d0c96684490f0509ae0db837f04d6180c32084c111ad190622d853910be0e24320849284d706dc29c826b10951c160db853904d60dfc382845b0a2221ac45880c70a4a062c9668743098212244d548b190d6031c1bf852510ff062c3a1901f0f7d21ae0db853904d621ac2248b7290d706dc29c826b04be32f2382c37f10961c1447e88d68e0b031c1ac824d0d6a0dfc292816306ba062c96687430e0a097c15989070435212e1bf80c710834b342248630907b18b43158aae902302cc00580cb102110f60db84c1263610f447b4811836e)) (q (ReplayFast.packedGroup 6 0x12b2167c3a70ac20b140598109065e0f6c1d382c5016604242a0832f0e0604c40d2802704120ae416791250b2a0b8c07a8119010614ec06f855701820f5429292cd0cfa150a1eac44914550b3e06e835107921032104c5630a821c0c0d2835d004e35dc07a9219041243cc337859710860b3c2ab43a7858a02cc2a08109065e1c0c09883a7026f0e5436c8699026d0e9e16280b3065e411424943978aae03d4167cd85095a28ba098c63b0d3e124a084c5410df6184438082c5016604c416782c9123204240f880db0bc2091a167c2b7070e0b241d4810903e239dc4ae85ff12010b2615b835d122d08161a8809c826308142a086fb0c22145c16280b302620b242f585e11dfa16d42d9829122ba1c92164c2c5016615043808387034a081409882c90df6145c1ae802702860b3c06d807d01ba05bc215847b224a0b7c17083eb10c60a448219294859f150437d8611058a02cc3808143034a0e1c1ae80270e62091c1f381f303ea41d44ae85ff08f600a40a3806305c2118c3368863096e1a4428e85430f821ff445389e52706305a164c027058a02cc2f482c9268e036c9088e1d042a11b41ff42c9a6e22c342a187c10f861ff439b82c90a3626744128abe826308142a086fb0c221c040d282c501660d740138131010e16e41d485ff028e018c1d382bb0d220b7c209823923820f52098c2050a821bec3088701034a0b14059838706ba009c03582cf072e12ec8af9347026214044214397878e41442f18214840b150427186fb0c22145c38081a5058a02cc3738027072e021c2dc85ff028e018c15d866d005a12ac102869d0d2223ac06083d587aa2a54662938318490f561ea8525198a4b342a1837b0f86275c3ea8b4a87ab14842a187c10ffa2acc8198aaa8753021c2dc9074872f150437d86110e020d7439e82c50166150438084e30df60b3c1cb83a9070e257419c82b9051e07ec767853a859f0b1405980270a821c041c386fb26e2150c3e087fd05920b3c19c83a98d8e48521cbc38723c640fc1cb81dd02a2103406d807f222e449469f439781060ecc206406ba212484c19c806b22690e4e0de8492802f0e5415b8d5b23b207c413e8e7704aa005c988438b9d4a484442143238752286a17dc2b502b90b3e80d92d515d10b26518890b1455084e15b891500020b7a0e8c1d1227901de03e81f300ed07de1bb87f483a311740af41c9a47a1f0a0ccc199005104de17a8d2282634844206412d81a60e4c86c8137026204b40ccc35102dd050e040891e826b0e5c191412f834608f413a411fa22e0b3c19c920880b34dd45ac8b62804f09e416280b301a607dc0cc811f056e009c30781431b56192402c84910726131c0978fcf026a0b247b08491201620dc24d917f1fe504d642e80d3026a0d440b78769039104be16280b301a607dc0cc811f0286009c02c851f0922150409784e08333074491d412f8a220e2c22e867b091a03d47ce86910ac62174307819b01a636ac1c98d33025e066427b90b1013603741a881fd00ee0a44200862504261b42097d06f04e9047e02c8491261a050c013854109ba0b1405980d30e9607dc15b860f1b5619241c9811f025e48ec164c26f1c420bec06e81ff1dc648448b780032012088c119412f81a60f5414b411f80b212442a084dd0286009c986874b058a02cc30780d3072609f4164812f026a0d440b780df1dc648440fd8003079a3f9c9cb811e83ef009c0a182c50166034c6d580590922150435581f71f3a0e2c99784e1085b0f3414b41f789221aac28f854109ba4c347918e5b1cbe402c2a187c1052e07dc216905f0f4a01cc24c8f608593124441b917f05910e2e472815e859f208c88b4143828609e2156d117067209542b682ce83070ce4882416786721e1c17a414380b212442a08027058a02cc30582ad033e1bfa013c2c50166034c01340ef84fa07c424a8290804f0b1405980ef02ce01642488393028616040cc843b24761aac16487bd071609e42758393004e060a1c5c4910a821d92164c4910a821374986876282870b1405980ef02ce016424881d105921ef41c590b30e42050c31c84911a3a186a23cc8bd18ad0e2e164805909220b1405981670a8203bc1c584c708f10e2e0e886ab1f3a0e4c2708087087610342d083618bae177403142c980b212442a080ef09ba4c341b082c9052d07460f88727026a04bc12a81d100510d86077805909220b14059930d0a82137423c41678336059a18dd17f07160a420b3c2c50166034c29e858101de1c8416280b3216618e402c8491063618ec35d870b072641bc146832b04aa11f4909836102ce09e223ec47d1292256223ecd1d08fa1ab229ec2c50166034c13c82c501660e4c29e80270c3a0cac3104765a65e13843b1cf611fe6126c805461d8726009c30e83390c430a4c81e90448c3b043c8794555a412075c3104167804e0e4c0b3854109ba4c342aa8e61056e04d4097891506a2095406f81c92422010408782e48a7b03bc02c8491058a02cc2a087bd09ba4c34248847988760a5a077c0ef04f1112e0de845d0c390c6e19c82b712a903be16280b30a82067c380831b031a0b140598541033e1c0c38080ef0896016424882c5016615040cf87030e0203bc4bf83930a7a20e40cd8369216a11e2077c2c50166034c077467f856e19fc90a40ef858a) (q (ReplayFast.packedGroup 6 0x50c0a3856303ae1e1c0978167067607cc21984191149051e09881470bc1050e098838706ba050c21d80db00fa03740e2816f086600a41a08166828f04c41978387227e13548df867b070a044c08681bd05ea0aba09bc2c50166150401380171bd606b41ae838700d604c41978511012a1a0c89f90590bd203d4077838b1c2e1d741688af1004e1f0c0848737026e051c483875e828f4e0c5a44137a6ae4e0c2284109a03e1cdc28a8d8d02ea0d5c52140ef8aae246c39b8d8d2709025609881371f3a0e4a035c6e70df61a042ff802d00b21ce490482e1068a043412a802901a201f40f98af880b300b4308833900da033406880d90dc1005e00b8059056e4c8c98685410dce0b14059806b065e2264351870304fa15cc473835d034a227c4b58287242624540418cda80d7009c98d8541058a02cc38086fb103e4ae41644059804e005c98d852511fa4c8c98685410dce0b140598059010e01ac197870306ba0694098843b0bba22841bd809506720aec0de9227018221fc4204095a61a14e416280b3072a009c98d84c108da025434c846114d50256292837b0892062410d8d7d0c6101ae9918087058a02cc013931b0982150438086fb103e0d740d285b90752051c34892c50d52331415d80c105be0a4411c841280b34c8c98684c10a82227c0358395065e14e4381813100b2025406d91252422385c13a40958b1a14ea02cce490a76385c02c406b8e021bec1ae8387034a1844035889d00b214ec8288e170b7e12ea02ccea51086020c0ee40178212009c16280b301de0e5402c82b7012a25fc0f8827d1cee1cbc1a192732366071400b409580b20adc2a0810909ba0254381835d034a25ac57887c30e6e05dc9a39211224a0b7a0bbc5210986155c43388251579025602c82c5016619fc0774059858a02cc07783950212009c2a0814102ee0254381835d034a2bc43e18737203e01640e9812f03e607d40a18ce101ba449406d816f08f60b7a0fac0270bba475c07a81f5074e14520fac8a3095a124a097c1d3048208fc2c780db025d01662a082c50166009c08480ef028205dc04a8703034a0d741ca84dd0dce08540f981f500b2027415680cd01b60a142198143253a178202cc2c501664ac40fa81f3004e2bc43e1901f0a82137404d80b101520374167847b00b208242f0864107ce27aa104c2c501664ac4208823905be19bc10442ad83ea07cc18f816f013a17840a1843304ae186a10ac02702120b1405980ef0a8205040bb80950e060d741ca8705042a034406d84a9048e43741ed4215858a02cc0778177004e04242a08141012a41141484209895a4e0c9bb89a080b31cdc0b98058812b0e541b486eb0c2206b40b280b9016a24340de8d2104aa0254459831f079a01da0bbc2c5016603bc1ca85410212137401381770e0606941049051055a036c70e8e1724224c7469f4209804e0b1405980ef0a8204240bb8703034a0d7426e82150abe082406d918d055b45549a3841107a9082608480ef0a820b14059802702ee1c0c1ae81a5042a157c1ca8291051a1b6c19c85ab0411085601382c501660e542a084dd0e0a34dc337931d0bc608549a38d1107a9085601391ef042a0e5a0bbc3950dce1bac30881ad017202d40bb82ad019a034414283f2855b02d405c8141055a019c06f417782ca0da41ca8705242a0d1433c8255037a22cc068829081df150437d8701034a0b1405983870212009c0bb846503e209f473b80ef068642d406d92cf1b1d119615b835d242a19e41db86a703fe346c1a19212876f0adc1ae892e85f70d0c8c241778a821bec30882c5016605dc17d83b701b6021c0d18efd05210ede17d8177004e042435585410df6184438081a5058a02cc1c3835d26da051c2f08efd03ea0a4414780c10672449417083b701ea150c96687c306320e0c39b844502ea27b20a3c6110b7217fc03181470576238c49082e085f705dc08486ab0a821bec3088701058a02cc1c3835d0dce009c0a1846500f2036c03e808701ba05bc23d912505be0b841f580f5076e009c9b682c50166150c3e087c5101e1ccc17d8cae88cb050c12381f303ea071483a895d08c905de2a086fb0c220b14059810909ba05dc2f491e31d9e0a4406880db253905de08485410e02069416280b3070e009c9b684dd02ee4d1c06d831b1c3a0854143803c82ef150c3e1873702ed11960a18247005211ec21981f521ba0bd423288e2859f407c39b851516b2124a084c5410dce0b140598109065e1c0c1ae82cf113211c42a981330276081448a42cf858a02cc0848541065e1c0c09886e7004e0b3c24684e3236a04c40d2835d0a720cbc0a1843b01b601f406e91a502de11ec0148463096a12dc4319310891b0b3c16280b3021215041978703034a0e543738027010e10ec2ee848d06720aec8888705037a08e491382e3018203d424d8525259a150c18c837b0f861cdc80f81750d8a275224dc47d132a124e2248aac891b0b3c16280b30a821b9c084832f0e06021c21d85dd02620d741ca874908d911f6224898688db1a140be8d7723060b7a21dc35d072a050c670824703e6071421d82bb08f606f44ae443b82620e540be83450d320a1c24942cf858a02cc0848541065e1c0c09881a5004e0b3c27185e907aa0ffe9a38e1704290f561ea85250a861f0c80f83a78c82) (ReplayFast.packedGroup 6 0x184c34a802d0f9906b610681d883330e3493f419586e60a020c5c35d12d5001e0078006830f4c8c6fc4183815e14fa0bbc169103102ce16280b282df09f4462411d823a00220b3c20d1135051e275883a828705a441340078026001a00ec6bd003904de30888af0bc6104a083c353020d04c641e88e0820f041c097c5250392150a094c36f0bfe07aa08fc6911225043e2228c3c821b42ac5db410985361ac205cca01107e2692055c9c524922722050c2a9091d025629285430ab20d2c29285430fb61fb41548c3280ef0b1c247406da03647d2013c2d905a9007e35d83951b120d9400f802d10ad007e1b2824f016e02a429f887500da00a200bc541058a02cc013801700be0e9400b82c5016609e405b802d06ca093c1368001122a025402f80a1003e02ac9918077118502ae00b82c5016609e405b802d06ca093c1368001122a017c04a80a120524e0c18b8ae481434c5c9c18c12812b09e416280b3004e005c02f8365049e02dc016902904da000448a8a32802f005c13c4077815217e405a81e501a224aa00bc02700ee37ac04a80a1098e005c16280b301564c3418688a10642207c27c8317113d02ae21e8a9c812b028404a80ab1bd64c5a055c0950142131c26584cf002e15044ef8c47189e30ec14a884918b90286050852501721ec405080b9003e005c16280b3021a17e400f810d27064a4c06080ab03ca0dd499481230eb20422086c60b142904263058c36817302842928163012a005c16280b3021a1ad49c185430f82406c3d580b900ee37ac62f8c130642311c6278127199a10dc29340b98142149408685430f861f0480d9383012a0b1405983830e9e47d466486910246030408485f90156079405c8b4106b20382084c69120ba0422086c095002e182c62e41099b1a272a05cc38d03fa20da050c027012a2a0405085210f6101de03b8095834a02e400b8109021a025467d810f093a26ac50b83590d8a407c0ca410f856e0d74461832d103d025608681090172005c305810f012a26ac4e9835921fa202204ac511099e131c26082b308b6212424480951829043e46188a111062022086c1090a4a02e400b82c501660d742a187c10f86407c087811f056e33ec42c928d120e02a44d793770cde363c904810d005207f493691b300ca195c75282471339047e05c81090a4a150c3e193831b1a274a087c5250a861f0c3e0835d021e0adc67d928d120e285a087c5252706043c4338c20821f4e0c4e941098172009c08484c7263623dc4c488491539042605c80270a42150c34387c28173069400b835d2176028400b860b058a02cc05c80a9021e047c26381091959047e15b8525070e0d742a187c10f864a3439b8a1916f64d5c9ba80f50136496476c91030cf600040ce91b3013a05f40ff8d1b0522048c0608186821f14940878acf193d043e3e087c3251a1cdc13540b98142005c30580b9142a047c08784c70565043e305810e823f0b14059860b0152043c084c4c1021201641fa81fb1029043e9c18c368213133c63940b9920612b2050c0170c16009c55840958e86202203bc02723cd005e00b827880b3117c4304017858a02cc00b8541004e01646f5818b0359016600b82c5016602a4013854100b201dc0d6816506ce02e405a8da303ca07f406882b70a8224ac14884e3264600e4216838d21ba02a485788510c7a1a941824077871a38aa02cc2c5016602a42a0802700b206b41b38da303ca02d416280b301a2005c013892b0bee01dc03e80de80ef4c8c2a084e30bd24014519823127062b92035c75b0141016616280b3070e0d741d18017802e37ac2a086e7004e0b1405981ad00b201ac03b82b7070e0d7404a81f104fa39dc6ad8787059603be06884a8812b0adc1c3835d01524cc41db86d90d361a848d98351013a00a40eb817c80ef150416280b3002e009c6f581ad00b20adc1c386fb0e7207c413e87731ced01ae15b838706ba02a4035889908e204c431c855510a101662a08027002e37ac0d682c501660e1c1ae80a900ee130404a932f028201648e1812903f60e14205841301b245fc146829106724d142254095870e0d74373845b00d6217c04a8147028502a612a80cd083202a404c406d81a201b203bc0171bd6009c16280b30a8206b41ae8387026e05048e1805900ee03bc22581d7025e07cc145819881df2574487835100520454040933880ef150401380171bd606b416280b306ba0e1c09b814100b204a403b855f0d06042427085e9091603d41ff80ee8213005c03b86830abe009c09b82c5016615046f581ad06ba0e1c0a080590a4204a48e1811f021e475c07a81092706112461941098212433208fc0db00fe047a087c541004e37ac0d682c501660e1c1ae840d0a7645fc8c680ef01be0a3407a818280ef150401380171bd606b416280b306ba0e1c09b814100b204a48e1844b12ba01dc27085e9021e34dc3dd870506e2080423d410f804e0b1405985411bd606b41c3866f02ce4d1c06d810e82cf14842ab85430f821f0c80d901f064646b458b8ce515cd01de4ae81fb05e2103403b917f0e0a34da03bc413081a42648bf8705051e0b7412b916080b3470c37386fb0d02016439c920905c20b7c01682d704aa00a4068831b00ed04de2a08027002e37ac0d682c501660e1c1ae85110dce116c0358131026e))))) (q (q (q (ReplayFast.packedGroup 6 0x314026801717f206a42228be280ef032c03580c5016a013400b8077146a29840508a6480ef01ac04a80cb00d6031405a804d002e2ce403b8b3c819701ac062805d036e108c0058519033609d4085406b818a01ac0cd811c80d701740db84230a32002c13a80ca80bb013400b8909034a013400b80c500ba2ccc0cd811d01c202d400b804d018a01740cd811d061a148c5328bf300d62f1208ec017009a02d400581b7167e303453388ff06ea4a4c99482a501960304091923b15bd017600b80c5036e108c28c800b033601741c680cb021702d402680170fae1f0c80f92e914ca4e0c5e240cb816a005c0db882e818b06dc211860b036e108c0cd8617016a013400b80c50196025605a834b06ee148c02680170016025485282a914c1032e0db84230c2e013400b8449167103160db8a67180e2cfc1a48202816b06940268017036e108c06580c5019606940268017016a2f5c0db8bd90016042c0d281b7084614640cd827504122952065c1a5009a005c05a8bd7036e2f640058bcd0996032c085cb3301c1032e0d28bcd099606dc21185190336017452a838d0411031626384cf179e06a45e440b5802e069402681b70846182c0e9406b80161564567404d862606940268355018a1394623811d01c1013662e87f9009a005c2ba404d8336032c22081b70846002c2a08701023a317405a80a905d205b4137812915721f8c2cc81ff0cde1204085812b009a01aa08ec1b70846133c98381a9187501ae7f38ee3108e3c8c046803700d607ba065ca81028a03140db85410e02108c00b8ab923da4a7c3088063057e311c005838d0a461fa456740c5836e24b202ec85b00020472005c0c50016032c189805d171d02ce3138b8c80bb002c0cf80b30016032c02e83131b86250440040c5833e002a059c00b033e002c0658313036e317a02ec19b0017002c526800b016609e406281e503d604c402e897b052a2974424829c852b033c26388ad14c10176062805d03d6002c4c44131801602cc53181eb018a002c098805d052904c60f580c50702002c0db81310fbe2004405847c853b111452b41eb8166002c53181a5001607aa0f2c0c50a46002c059829d03ca0abc52d886712f50abe272898100bb017463241e587020b240d284e503c90a760628381001602cc13c829d055e0acc164ca5b09960eba159c52318ca1cd439b87fd0f86237c5678a930c162a5a157c981099622b414a8986853b031400580b304f20a745328a5b099622b43058a60853b069413c81b703ca132c189829d0c162a0a0f2c31314f5031600581b71565002e062800b03ca08e406289b9018a002c0d28313171d08e64928c6483cb03140058279036e0abc5dd835509ca2e940f289bb047203fc5d5812f109223e2157c0c5036e1fe42248bb483cb03140db800b034a0c4c5c840c5832e0312087c7c10a09031615980b304f206dc06280cf021e07943e78bfb055b212415741e585920ab2087c0c5056602cc0db81e5021e2724477835521f9043e06780b304f206dc087831317f606a4157c44517c9043e0d28279036e31440d4810e83cb02cc15981b7055a13940f28a00855b0dfc0db82af17e907960d281b709ca0792062c0b3018a0b2415640c5836e031445442ad836e0ab2159c197056602cc0db82c70ff23034164c59f18c90b1e0db8449197d0ace0cb82b3057706dc50b42b3832e06940598279036e0314159860b06263032159c60b18c10abe26588d6818b069405981b7055e03120d4c0b5035103160db80c4855f0c4c156c449180d0a563fc898a8473002c0db8813137506de00b81b684134e0c5de41b7836e08e40678209061a2fdc5e1828991321954857428190a212e211cc017047106de0db820917a908e610488f483030a8c358411d86d60604127887902390826189820904f2182c0db820a835342c420c81a884130824272823905020c4c29c816504f206dc35d8c47211a106422281a918750a0618981b7189e033c10541a9a37e13540d481fb102a04aa13ac1810216173211cc2090626139413c81b713be311c4098c4f1092111461d4209862631740dbcb350412112400b81b71809082613c81a5036e08e413a8449041109d6409859c84130824508426ba5b207c40f3425f849e0d7c016866a841349846538445041108e60db84491979082664c884918e106de0d280170ff2067c37781b710ca082410dc0cf17ed0826377886504f2033c30385fb0b4a0c2461441b7836e09e406786ef04122fda0dbc0cf04362a7437781b684371bbc067821b036e281a10dc279019e1bbc10d8209841249e210dccad051219d210ac5b5060106de93c81b70413181c418420181b6000a0fbca1104be26aa011cb3b18120d5c9ab882526ea03d40118bf083eb42ac5c4411f8c66196a067c0cf023e131c28f81f50a861f0c80f801714c63b7418c86c483eb09e406780170c16302208fc0cf0196005c08f819f12ae15d208fc19f023e033c00b8bd4823f033c06580170336131c4e38c0b06fa07dc29b8bc3023e0c42067c0cf06aa131c28f871283d70c4c54040cf902607ac3fc80ce83d71fe41898c5c83cb0c4c62541d98626272a098c83d0262292a0e9c44917a503162248c5a81870a8c27d40058872031406187a5000a126432f845880ef0d3c03b41c98d760e540c18d891222) (ReplayFast.packedGroup 6 0x40e602810313f50a56002829484c314342d342578a1a168a126c10718ae1bdc65e41e38342078c1cd80e68417067c07341e3833e082a0cdc1a71365065685f926482cb3d140a58f62817b02f40ad81591d0504ee1f283f11fc104ce72e815b19f9000619e800105b9041600281a5020a095c02f87cf0485039e14e82af04120c4c0f5819504120c4c0f5800505260a7409982af036604ec09780e701f206e43fe816509b6042a0b2c27d0d2220aa073c29d0266082418981eb055e0adc1c881650c6e255c446832124ea0d0c195833f01cd0596157829d04120c4c0f58133036604ec085812f03660014149820909ea22ea09dc209000a0a4c15b81651ba20d9c0cd82390276039c084810a81cf0adc31b81f1111a09f419082cb0522039c881413b800a0a4c10480f909f223040854133820e082418981eb053a0abc00282930e0604cc0ca81b3027620b411c4195800a0a4c15b8c6306ca073449c866f1db21e8c097413b820e0c4c0f582a902760b5c0ac8195021609f475a8fcf010e1f620cac00505260dcc9ac413b871e001414982b7111a39dc08581e312760934315877f0ece0652099c209062607ac00282af056e0a740aa814f02662234164810a82670014149810705ae08e441682d103660984099813b05a90b5e0028293132a066c09742d5800a0a4c08d893910f604ba168c005052614ac1ba882d26fe06cc49c812e859f177c123411d87ce091c752811c859308243818f69020d0b1e1b283450866214c05782bf865238f20c4c52f03110aee1c881bd24e906fe29581270be9001600281be856700142b241c1800a07020d8c00503610abe00291ea855b0014773429d800a379214ac00519650a4e0028cb6850700146414281800a114a13cc00509a109d60028c2c84cf00146174261800a329212bc0051309090e0028a5e84730014552421b800a3152105c005187108260028c528407001459b41ef800a2faa0f5c00517fd07960028c0083b3001460141d3800a2db20dbc005147906ce0028b6a8353001456d4163800a28a20a2c005163504de00289f0826300144e1412f800a2832096c005163904ae002899682530014581411d800a2bda087c0051631042e0028bae820f00146584105800a2a9a07ec005197503e60028cb881ef00145b740d9800a31ba069c41508a9033e1c185310cca20043a189e503121a4417b408581a607c406781cf010a08fa067c38d03e2033c96c80d901960ca417e90f901a6237407b858d03ce0334428849481ef07c438840d3a5b2036406980eb8b5e46d2069c0d303e2091a070c5450a0d03660f8838d005a093c96c8609033a1c3c13386530486034e06d88dc819f036446e40cb849e4b7a062c011001e060c06a40bb8d460a0205ac0e5205102ce08084c508ae14ac0b1842081630bd414940a18e8e14c439d40958b1a467a03bc6bd0d7e018a035c59110d9017623785e880a3164411e85e4809b00c42c18050804714a435b81610372406c3fe91f51992279493d849908721e9200bc375069a0bba005c33705060ff41f88fe2800f18b40594005802e001c0cf8279009a017400580a1012a212414e806b04f2013403b85230016219c1ad860f0c16058402e892502ea03f407b80050fe2008a04ac04d00ee148c005886700ba2fc203bc04d001609e403580cf00ba06dc5338bfb0a4a219c1568bf4801709e4035860f0c16033c026816100ba06dc5328c0d17f22cf42928357116a24945f9817501ea03f407b91bf000a043c5f1400784f2002c026805d016a034c03b835b012a148c43380a1025a02c406f80410106038426084cf000e2f72050c06b019e01745fb4095801602d403580cf00ba06dc5fd8bd9111e20ba03bc06b001609e405a805d0436223c305895317ad01ae02e88f4809b01344e3805d80d609e403b805d098215e40358077012a0c4c632805d24c2249498b819f1529025602e81b7103d01ae03b806b18ca06dc660831318ba067c4928ab080ef01ac03b8355009a0aec36287f106261edc13089de80ef013450a406b80d609e4305800b06c60e1c02e84c100ee025463284cf0e6a1ff4179819f058e028405d80cb018902ee3ab8c70814306dc005819f04f2140c1b186110c16185c1c384c10176028406288f6819744fc04385ff1125031630880a90d7246fc89f81370cee07ec0b480e901d605f444e92968177002c0cf8279257207c447b91bf227e021c2734095836e207c0cf8239263501de03582790c16002c02682bb033e28444c4862719da049418a89d32572266a035c3130ff2082a02ec06b0a46017405d8077012a0c2402681d8817701dc05d80c5270601344e940c58a4a058c1a98107025e150c08280f9000a1f0205dc07701760d4c07f812e817701340db830913ad01de035852300ba01da002c7fd20361adc1c18cc923ea49ec4f281b3000902861c186b9071a406c3fe92d50da6201419c833f04ae1a440ff817d01761e7a03bc0a1033e01ac03b804d00164ae418a899a814302840678313009a233a050c00b016a223c05040b5809a479a050c04d0626276a04ac19f00ef01344c4406b80d62514632406b836e013450b405d9c82150a026c1b70846005c026805d00d6131c2678bf703522f82035c19b00ee069400b804d018a032c599806b01c206dc211805d019e)) (q (ReplayFast.packedGroup 6 0x69c25e89bc81fb1dfc80d9367034e279a07cc37526b20c4c6c687430f024d9c2ae8b5517be13bc57a40f798e636844f440cb872a49c204cc7a70e6e40e408084c508ae0c74212877480e31bcc6aa405f80de45d2023c44313e9007e4a5801f03920e540c186bb1b12244483186390c32093c1b2809901ee011c02f81ab00e2032c49389d88197252c00f81c9072a060c35d8d891222418c31c8619049e0d9404c80f7008e017c0d580710196110c4ee40cb888622f2038c1830d760e546c489110392007c1b2894b20c6032c04d8da100be06ac0c186bb072a3624488824f051a072400f83651296026407b804703e631740388b090616307a038c0710392017c0d58c5d0a5e0e5412781830d763624488801f06ca252c04c80f7008e418c065809b26a61cd480d8443215a30d2038c05f0356060c35d83951b122444127828d0392007c1b2894b013203dc0388581008e07cc07c8c5d14ee0c2c51740f99296007c1b281c9072a060c35d8d891222418c38f80ca80bf060c35d83951b122444127828d0392007c1b2894b013203dc02381f320c6032c04d80f900be368410d82670616051207cc94b020e060c35d83951b1224440e4801f20c618e430c8443026d03de01682c681df2654639409d85ee0fbc1f18f5680ef0bc438b8c18800306ac000405d892a0a3a013c6570df5000600080270093012418a810e804f067c11c8027257203e2013c1f1004e0e1c96d86f50d42017477f8d5b0db2036c1478247047e164417a405d83e24b6c195872705761a5c06d85dd00b9012e2868004804f009c00081ab00964a04024404b809606ac0028027033201dc0779281013a319439f87fb0f7206ca077c1ab000a07fc1c6825f01fe265414140778356009c94081a501dd012e0d580272502069403b80ef00961bbc0d580f9033e06ac013928100ee08e4946873518c9027618a814480ef06ac0008049809206a2025c1ab000a067c013819903fe07f4940838d034a000471386df07460ca41a382ff024602740af80770cde012c0f2824303b2364c8fa404b800a012a077c3150255027607780f700970c540a2812b02c602740964027871a000401383a303560ca417e81f10096043a07bc243026207bc0ec895f172503be0e989ab036e080c07b809d8a5e0e0c40e40778cda0b0409f404b8356012618a81ea804f012c02383a1004d011e1c6924a804f012c0138013008e01240d5800500ed012e14391a88093009c0098351013a011c0248727071a0a3438781ab000a000406f80410106195432e8245274a0acc27181870362400a024c02700260d4402381ab000a069400080db0516012411f865d035a012c0a282af025501260ed865d048d011e0d58005033e18941c681a50002093c016811b0e1e09b443a85cb0caa0eb40f380c1020a46440e0831f01f9009e0d28001004e0ce415e8029122202a4393804702362212023c1ab000a011c0d98005009101de32a861e80930c540a2812b198e0c54094404783ca080c0988cc703dd009e0e281ab033e18941c681a500020bf417f828702461a241a2870f0d76009c12282cc804f090c67681d880030e3402f835d056e069442c81ab000a000407a80470ae6239c13e81fd004e0a1c024866f23ee48141a4875d01ba010404e90b521ba1c3c34180c8804f011c2b981ff004e239a023c04705f20cec023800106ba017c14380490cc20912024c1f103fa0adc16f88890425011e00081ab000a067c42c82b706ba017c1c68e77008e012436c80770f92463c1a182df0df61b6432b86a7048e158c0ee40778db20e3473b8005096612c437d8657023a036c020828d04aa2142024c2b7033e000401380478b6e1a948d990f68003067c1ae805f071a011c00085b70b7e0a4406d85b1009100061ae82b7008e0b843309103000206ac002838d02fa0bd419f80ef2565012615b86a50b7e39dc12382fa808f0d7476c80010ae6239c0fe81ff03da188c14380278356001415b91b306ba017c01380011db20b8419f81ed0ae64a043118237220a0a1406f40278356001415b91b3033e06941ae838d12ba03d487b8851008e045490480490082027433783410ae64a041a4875d268a037c03b8285004d0d260a28d8502550d0617c84b309621a3408ec40f02390cee0d58005056e46cc0d2835d1a36239c0ff833b067e0abc097433f856e0e340008ed905c2440c98881ed0cf605f219ec1271ea50cee0d58337800a0a4a197c38d0ed90cb6213907321ae0a02081cc0501fe040a09dc13b1d7a0f64761401d8d9a007441043238c2215da190c3650a5a09b218fc7cf03b1082610481a713bd0c6e4c8898f12ee0c5c4cd88d916490c66540877d171d05267b18ecb02923d1216bc31718ad0b2e1c49232852b0d3c16b428385060a52063c0c71361001e165800718b50c461888a231586065c57743119596266c58f801714590c3e1778aec837706ec180430987222412182c34322290b5616a83ef0dad0bde7ae83d91eb10bce18b830f18250bc638b812515190bbe18b830d15c90b662e382c885af1e142ae42d585aa0fc41ec8ec085ab3aec1f28fda85a32b248d783d08597001c3158b9085932c1c2218b1e82430cfc090428388860a0a04cc251014e026420d888a84a714d4199824f04a6215490142af81ea265214ec6b719d1) (q (ReplayFast.packedGroup 6 0x142a3802d034e1ae4020811901da008436440d1803a036c00281a10356034400e80db000a06840d58319002a04aa068c005034e183409e40b3800a362c0598176816b06cc4f140b3816a00146c5801d034206ac30680870186111c05940b5800a025c2a38d8b003a03740688105023601040bb807d016905de00e80db000a04b60d081ab034e18340d2812d027b04ac18b8015062104b66278a81025a317a09dca071312285c096c1270495046e08286810915041600e8097000a151c06881a724be1b1c24540d1805a1ae4010845f0d91025e002801d0096153c2998097010e030c7c793968167321c64c8c57197e2aac14e8ca6812f00140d381ab0342362c306801d0c2e012c2a78533012e069406d812b002a034432182c9062e311c6208c4f025a2a040038e550165034618d831704110316628926514f9025e00281ab00bb1ef41d8401d800a012c00e809700ba122c24386c70251024e33b8cf480bb03440628097000a012c00e81a11b16185c30681d301c20174340848508ba1d44457809280bb0ec42ba81870206093c94281f1071a0172081c103020a0a8c5bf410588862f2a081c3130631038643e815b029e3d42062c0c501a3025c066c17d0009031604b8005003a06840d3860d06da43dc1a1814100e61a242058681056e05b416f4097818a007404b800b0c2618342d9827f01be45fc2f18269047d031600e804b0016184c002860d012e16cc2f081d30bc606846c5861706da1ae429983c9018a03343008142819b00b408d813d01be073c48880e5073240a416140c5803a002c04b85b3003a001402585330a9e1d4436384fe812f007420580c3000a183430b81a7012e00243b881030c0a102c0e04097803a102c00586130c1a1784049c1c5012e496a00ec005003a012c1b6854d01be09a405786cd005a151435c809308ee069c28380ed0c2642f4345860100c6129c04b82dd05720e7c25188f2812f17042da80f6803b03140708097003a00b4066824f0c2e012c002836d015e060c43a854d0c02201c36640c5803a0344066802902ee0314070800501f2185c02586b90c02050c0a0854d026903160708097003a00b406680f90c2e00140d3804b0d72002406280ed0a0e17c420e40e18a8a001204bc01d019a001430b860d09a613641e680f70c2617842b4841d0a8a00b4025800506da1ae423b81dc803b001400e84d309b215f40258005003a0db4082802d03421ae406a80970a9a15140704105809603dc3098005003a136430685e10ad2185c1b686b9003210742a68545005a038623b86cc803b0014025836d03ba0474070801d01aa01bc0ed804b003a001430b86b90a9a15140168601083a141c85e846709ae029e09d80c2803b012c002836d02d6029c128826d04e2153436682d30039038608e81db000a1834025836d0d720ccc19a80e1014e025c43a854d0a8a1b3428390bd08ce1a2c26b84a3205217a407b40e1823a076c131800501aa01bc0d58617066a03dc08280e1073104160258613000a1ae429a86e90c021f9c20e86dd0a0e0e2483b40e183aa03dc19a80e10cf20014306804b0c260cd430b81a70d72046466585e90bc6135c2b4810481c3001402586130c2e1ae434591ed0cc6107407041dd8a9a1b320edc021003603520ecc361049102f60cf80bc839f073c3f0826283ab012c1b686cd0a9a00120e9c1ab0009002e00584130185072677484351e6904b60968c4e838b030c2f4800a8383113406141b7942211344f941b38202312a0d8c1150c0a113408141ad96fe2f543148c0a835332640808a10834b0b5c58f419f8296054c0a78e88833708f42f44187980a0c4c62b417f8a9e1b3424084de82fb023c36386b282db07340ea85e9222a03da0b1c4fd08c6225c0144145969e1bdc5bb413789ea1572098c3c3018504b62628c4682570bcc1874109867243e207ec087059d03e60cf81a101cd03de20682d5018503be334886e81b3069407340c3818631d406c812d187503660d580d88187078c09889e901b206ac61d80c301de31ca061c39b01b2030c5ab80fb0ec1030e54480c318ce036407b8c71102e069c5ca83ab13d103de061844318cd030e06c80c3035630ec07c86e91b16137c3de80f681f331cc06c81a713d203be06c80fd01b206ac61d810918e203bc0618c6b01f2220c672410981b206ac40b86ed172a36343a192fd026e31aa07bc31317c103be61d837518ce331c5ab86c102da0a542f680f715f60a8c04d8b9510f6021418340c381b2030c0d58c3a81870e6c06c80c303c62a240778b57025631d40848c730dd204de8578760821304ac63a837501b24d64638881702122e52077cc6901b2069c4f48617020203ba095c375069604ac57d82a5073a1edc3bf412d83c62a2418b812b15f5030e06c80c301fb068454440c381b204c44f4812d18ea04dc35986ed0dd231c463980c301fa0c4c5ca801f17c104de09889e9025a31d41ba80d918d60c341898791182a2f8480d839102fe06e46394131834e0362096c12d18e6185c5ab883f0c1631c2096c1e315120364067802318d504ae1cd83130ec22f8427c8197172904a6276938a823b06840024115822a3cfc1ec8f3a822b0f8c1f78f38820b107423380e081f330540f180f881fb20b45ab40f9951200e407c80fd127641f4189819b16ae) (ReplayFast.packedGroup 6 0x14cc2df85c1097d04be710815b2731042e2a6800481cf163417540d98f6a001606c800501ce0004085812f041605ea0f6c0db1d49001606c812f04160014149823903da09d20eac64b1fa505ee19b82391b1a18fa012c02502f6009a012c22f004905ee10882291d3d02be171918f0acd00fe01f80af01bd047e2ea811e826f1bb409b901b04061dfc49d817a826f20b40ea826f026d075659781d51275080e3a1901b0efe41f42ae8313117e26ac59d8abb056e49cc4834137861a0dd49b38203105a0c4c5a38b3b16ce04dc351893684074d644d541d589ea07520d9c5e708fe08520b9c18302da02cc75b41638b1a17aa0b0c37512d9057628584070a9e037427b9054813323bc4dd4037898a040422b852902c2049c1c1822d26fa12842c487430e8a1a4c39b87a70e661c540b9847302ba127c04c8587006e058c0d9870d0ce507f61c181be83ef163477e40538432014c8fc8584805f00bc112807a83b702744a381da83a7448475141cf839e050c0e9412594fa049460741f38cb6017c07b41f1810e486a08dc681023507be51d8a9b107e2a820a6c16d01663adc74291c9029a3a3a063c0c712f907b629792450e8242b20f5d341202906560ca882481df1bb407741c596761ef45b041b7a5d22dda0d8c34d266906b60a1817d1d79063e1ce87810e6e41b45b09359193d0636193909283173f9c0cd818702863b1c8028ef91fe505568eb8ed90bce0c9c11d909281cb0ddc07241218bb63382087c71f10f5041e1c6824f2059028e32c800a80df063c0904061919a18bc476405ba35e03da027c71902ad012600a85ce804f012474b802702b63dda024cf7300b6013c0138f7701b6037477a8ed7011a00dc21380610c9210c47ba81eb0f1a1e3c39487b31f02028c0d8825b08d211ac0244061809e10c409c8f75080a3de202dc4910401013e0138f7701663dca024d1251ef9009e083805b1eea100c74b802700de05540a78f2d1e8e06348a940279dea041c0138f791ee6160c02d8f7508063a5c0188061009e1c7482981c508d201242e44061820e016c7ba84031d2e009c11a8f7880b7009c1e080f70402009c1e080f7020e021c01383c101ee12447b98f7900c23bd402d879701ba3b5a030c491004e3de406b8ed70f2e01847b3826503dd041e0138f79030e3dca013c0271d2e101c0f68f7502863dca024c4271dae05540a78f2d22663d1a013cf810a9a07c47c0810703da3dd40be8049041a3dcc018805500f610bc38e871b1ef600148298795004e3dfc2d481ad0922110c8c381b6809331b40f88f8100920014381818b055a043a0f8c1ed03e23dd20bcc179243107c632981ef885e3dea0f6cef908023a5c0cd8f7283d73be47b990731ef1030e0618aca83cf05041a190f71df50796729905483c7135c03841dd83e203f203ec07d0d3a0c8a0edc09d188d07560fb89b883a73f147d5820f1f15073e7d38fbf041e3e1a03dc3d700f507261eb8280838b0f5c1de41b787ae0ee20d9c3d7077506c61eb8278835b0f5c1e240c38b8e030a0d0c4470185066e1f880c2830f0fbc061418387f6030a0bfc4c9018505f61f280c282ef0f8c061416d87c2030a0b1c3df0185050e1ec80c2827f0ff4061413d87f2030a05dc5390175009e36c802682730fbc19640938a26024a04ac653012901ae2da806a8097012c468412d8b5a0012090c2570009046e1308004806714c401941178dda0f4208ac317160d04167c792d70015040e6538c4f16ce20fc65740fb96be324c646883f18890396298813881a3006c08b40c98026497a059c3ed018502968908240813b1334061409789fe1a7485e92950832214203ec971064500762e0807510e5004e009801b0111006626c848101863e3c08a40158d720db402580050c1a007406e80970a8a153430b86cd0c02006400a81ab00ee021c0d24077990e008621f80c2803300b420385e90336020403e826d01ca231c0a1847709bd005604b801d06da012c002854d0d9a185c30986010a8a00b40d086b9013a029400a84d309b219dc23b8f8f0186032420e8019004204fc1808076802b027404b801d06da012c002854d0d9a184c06e81ab0c1a005407d87f704a645ac136868b039a04aa00ac09d06da012c00280970a9a1b3400e80db01ba06ac30690750c864a7c1278015205204aa04ec36d0096001404b854d0d9a185c3098545003a037401681a70d72027413682bf118e048423b90bd0d1602cc04180ed05b902ce1b6804b000a025c2a686cd0c26151400e80dd005a1ae430b809d04da231c23b90bd0d161d4409080db09be128c25285c300ce00fc0b1409d812e00741b6804b000a153436686010c2e15140d3860d0d72010c059809d0d66050c3aa80d100d241ec04481cd253d034606181b1039a05b416c8164813b027400e80db000a02cc1f582910186025c1b6804b0a9a185c2a281ab034e18347c784df02fe1ef408a81b701fe06b204ec0b30186001404b854d0c2e184c3008545034203ec36e83890596050403bc09d089a01da059c005003a06ac04380b301f604aa059c005012e135c00e808701b604b204bc617000a025c2a38d8b003a036c06e81a10356069c306804b0d7202cc068808100fa021c0b180c3024240a40be8105030e15d400a864302060724226860481a300146c580d0820b)))) (q (q (ReplayFast.packedGroup 6 0xe406e8429005a03c40a4807900af061c75e402b81ba00860858154801b0944085805b01b6062c129805b0042010c10081af008200ac128810b029a039406e80db04ce11a402e80b3001a061c2c58f1b1dbe3d74213808d00ae038c3c983be801b06bc1208fdb1eae3c3c76d805701c64c24046800c80bb06ac095805b004209441298267035606cc0eb83b08043042c0d5805d00b60944085814d04a6039406d80210c12060c2f385af03163c7421a8ffc8317050c2bd418382f23fec0a18d1682f3061c0bb8fe080430944085814d02f2016c12980e50b1a00840bfc2410286061c7e2402184a6016c128810b029a02240339277040205e42c680e502fa0084583417d844e073a0bcc6af092e196a02dc10b04a2016c053416d959a0a7c1528b3080b709440858253029a4b5c02d415584a2029a072c06901c9016e02d865a829b09440d581a503820454620413d80d20b02082c0ed0602424c1c7830481db070c1f585b502a903966de91b90cb503060bd8008817b194409c40b3816605dc0c38f3881673cfc0a18f3a813b06ac180812a80a303e40d58a80807b0274028803d0166036c77c80e48167027401e80b31e22066c73f40b380a245f40b9409d80a200f40598183013a05cc8be8e7c813b05b40598051007a036c77c8f0e80a300f40058051016604f406d8f1280a3002c01e80db1e3e061c788403d817a00f414a8069020a10d48d09001030e3f9201ec0bd1df2041401e84311fb100f614e80bd013a00f4028810501da050c149820f006a355a01ec105018216cc2d7803c817b030405e809d001605cc2d980df029a0b440bc9082829b002c96b8172817b02f400591c902e5041606081050016037c0598183029a0274005817302fa054c747417d8b664d7c1689132820b0274059816d020a3be421a80eb1fb9041609e80b3052a01a421a91a11fd103b604e80ed020a05f4059813d02da3e9c7d185b31b7a0b440bd817f02b23cc20bfc041216a054c7a6417d8166060c7504105820a448414a4105813a16d48da40ed81da04140c3817d22423eba0bec0ed020a066c77c81d2806b162c12e8034820b03b48908fa481db027414a8173020a03b47d2410582e60a5404e81431f5203b62da823b0649039678881431e31027607280dd01da02740fb818a81d3019c8bb40e5820a03a40b980e525ad041607482bf020a095432c825e813b03a40bd80f9035602cc0b681db057e03b40bf817d013a04a45038c4f05762a7204ec17f013a05cc14381531ead0a1e8c78287191d076e0c180b301ba05cc164807303b61eb474742c9a10603a20edc0e901ba05cc1648178820b03740b992d701d103b607482bf01da037c0728dbc81db03a406d817301ca15ba074c00b052a01a407491a101da196a074c295001601a406d80dd04e2182c12b9121020a488c8d084fd09ee106425c82cb042a418444a80e90051039607682c900e2076c85780e50315076e0d581db03150b262d9817b25ae023c2c785e722423be484182c9047d0b468e9808e859f3fec7fe864d1f8d0b26157808f05b60342161c1431eb506868da85b50b5e0a4413981a1176501e603c813f02910b0613683ce855b0ab40c381431fed0ab67ef81771fd509067df81771f7508d632586511f8103b607682c1058503b616480ed0216002c15686c701da086c11a810b22424694911931d07d2116c157911f265a090439542c981da042c1644035884e00d2166cc5d169e277c6638c40855b03b408582ad048a091c32a82c9011e002c06d912105970a440bd82c71e0e039604e80e485933e3c00542c793722edc6158ba2855b03b4085800b00924692076c21b021616cc2c6865923a60ab477c92d7011e420c8e4800f017a12e40bd80ec8587042c14a41f7821605cc085829501b6042c0fb803c8583196402491b481cb05ec07c81ab152a311c4fe8ca101ca327a15dc245048e32bc0728cac855b19642f5429585760a5214ec2ad05390afe10a842b0cb213dc11b426781f20c120becfd9013a05f4136802118f105f67ec813d1fb63eec0fb8fdd0c9e05f40b18267245105f67ec813d0cb23f6a0b9c17302fa3ae40a18ebe82fb05f40cd8fd882af055c38c8474857704f40b680b31fb505ae10a816b205d0ae64c482b3932a2ac2157c45b050d0ab60b680b31f750a767e181431f790a5614a8fd902ee3f8a14ac143030e3fba149c1431f1104de98e9112800b04dc002415d82ba0012077c0ef000907960f2800480c3018400241e383c60012143cf950009007600e8004828b05140024285919a001208bc1170009006600c8004825304a4002407180e20012141c2d10009033e0678004850321a40024279a406001213ac817000909c6406800484db1acc00242698ea60012133c4830009023e047800484cb362c0024261a71a001212fc7ff0009096e437800484af415400242558a660012129c4d30009094626c8004849f135c00242498a120012123c6f3000909163768004848714d400242398dd2001211bc54f000908d62a58004844b1524002421b8a8e001210cc50f00090856285800480ef068403b40498092166a109c00511da17bc46642118ae21b72105c5450009032e06580048413463445c402f96a61e2c01741ab83560012101c5af20e9069e6b8800482f7069c002415b800a) (ReplayFast.packedGroup 6 0x3dc006802580d608bc114802680370e34752802503320a3c2c885b105e9003e007808b00ce018c117821d00b5003e179800100c6036410680071d9e4b1c00d800f07620adc8eb934506ce0462045c00100c608346a587f301ed019e106800100c6019c8f0840c80cf0b5c033842f0c9e3ab2033ceb3044608c410b8e9b1d9201ac753400d841a3a948fe8024800f000403180f6800303e40068007041a02240d580af00020c5c18c4007841a0034044806300ce1024085808b0d220004106800d00ce037412b84f725c206ac09588ed034a053415582a1000e2e2c5c880a1148d022e000820d00ce042c0d5812b04b6190c0d2814d05560a845c7408982ee00f2033c20d0bd208342c68407042a037412b84f7046e457c7678001001a0274106841709ee1f9c0328141061206ac37e86170d96079c1d8400d841a018c033800d007a01d42c6915f01ba457412b40758ba6176403a400d80ce0834203800d0bd2183c55b80c902f6004c68c81ab05c60ec2033c06300ce093c0104067807a018c204405b9f3210bc7cf40018356000200cc7a902490006106812b041a006403f8169015207ec041838d057a022c058884301ba07fc000838d01520064031820d01621024127841f04ae057c19184fd07ba019c04480cb0dfa08040d2820d0762053416282a7044e016c7f64089a0ea042c13c406783f60af400080f90812093c106800d20de03cc0608d3f00ce0a2c0018317044608ac627833d1501019e1c692d2803308340588013007a00ac0bb801907d6019c1a8917304ae13f40ad83dd1c2e0b8c00083b08033083403180b102fe00640218089242206ac083812a8163163405a80db0522068c2da838d016102d60ce81bd0405018e10680c701de02d403185c11085018e0b98063041a031c07780b50646210c12b841909fa08348bf9051110e093c005816702a2020c05d4167842a00e444c80010df903be2d991de818f018c0b980c708020afa063c0b52696210a031c17300c603740ba806301ba002a03ac15f0bc5018e0b984010b663be405a820d0b1a018c2f985ef018e01d444383b50e99031e77c8024816b083405a85b30b22018c20b81e4816b05cc10681ab02f203e40c1801502f605f430a81670086079430781df09fa13dc41483b301b621c41e385bd041a221c17983010dca048c8c78317000e317407780c7132a02d40808ced1529060e908800a82fb185441483b30b8207b4148417982e6100c0bac24f22fe05f20b9c20d02f20fdc0ba817282fb042c2e8417982ea00f4890810b043d05de00684de82eb16cc77c9121041a00f488c8591004905ce8908ea482d305a4102416d881605ca0aacc8913e631e46458a8f03fa31f20a6c1d51fa105262d991b4828f158c8ee413d8cb646bc010413789be00f2090c01522d904263478c86820b2c3c5938037162d02be05781ab020a177c1d84105820a093c05782450242021c0f881e1021104860d580af07610416122865b0c6602bc0d58d11051215d2057c0f9020a02bc0438121010e177c13a889101ed0486122824302420182086c2450486018499090670d5e1ab408b40af820a093c13a824502f604342af85d90c0e164c2ca8609026e081c09e80af1a3904f68768278826f196c07b8109017f02fc8ba410d848a090c03081ab025504260f980de820b091412181090c1201842fe81ab021a0e2408285c482230ad42ad8a9c821b06ac12282430212182403081170ca6002c043812a82130914121823704ca09c4140912320ce042408b825b04f21c8432986af06620c9c6888595028e0b92084c245048608dc10c827104ca06ac14082750d2203e40848111021a26244ef83750942281c186828913a5043613a8b5102ea1cd480d884d04ea236c0868137151e29343968a40826f09d40df867505120c340fa410d821a2ac2084c271021209d4088c9fd188e2d8463c872d17450426138912304ea04044d5810101ea277c4dc829b02b20882082c5df025503c618989c681df3bac0ac8f2081430e0c050822c81cb0dd408840e3869a0d3c50a40c98c1604da061cffb030e3f82059c19b030e3b2a046cebd027e3fb203cc1871ec501761618f5e8053105c20c8063079600a202dcb532096072a01dc25104c100e612a824f046d00ae1e98021821601e40a181871ff500660be81cf030e05dc7c1400d84a200e402d810b0056003412b84fd0042017403391731c66094c00c83eb040205fc20f8469007601e67f081771fd9017612881ab0072016c095802101b6094c133800d0056095c20b810b00ba01e407781bb0722352c084828c80f3094412981ab021600e401080db00b601740958267001a00ac12b841700f2191c2db830080f3094c010800d0056042c02d825104ce036c0d580390256017403c860f24220804324826f0c6a0cbc8b782ad02fe05f40bc82331dc901e63218495065d0176148865b04e62ecc06182cf02863fb202dc02101b60944129800d0056095c27e8039021603e40d5820b0bd21634329860f0c16179c23f85b50dba0a4402d8e330cde0c640bd80f903564d04139805d053205b436187f120364d9c5d4405d83163f1a02dc02104a21634129847f02f606ac06481050255008601080398056042c12982510afa04f406f402b8056094408582530416003496b82c100e6)) (q (ReplayFast.packedGroup 6 0xae2022c00301f2005408d877703dd0046014802d042a05ec07c800300222a54128807b0112086c0688045153e1ae436380670121011607c80cd12b5004632481ab02f603e4001807704a201ec10d808901a20204066808f08b6164c13d81a709720f1c8348689008a004404180df070a002c06a86fd04d6477a044c07b0006094413490610916037422e86c7246e002a040c00304a205ec068929d0006021c2bf407b8006094410a817b002600e403c80d1253901de0bd8009005219240d5807700f63244338801516be0aa407d82391e6d01ee001824f00f609941898bf280f7000c127807b06262fd203dc34d02f60024001824b0ede0c4c0cf808715ad01de0bd800313f227fc127801504ca02e2014c02900ee01ec1898bf080f705ec00182510af201ec18989c080f7000c128837502f6095404582af011e116c337827b219612e43f881230d12011480d818501060de203bc17b01f2000c54a82510af20c4c4bd40298d8219240168215035605ec07c800300ee2a54128857900b2260c12a808b011e044c22d86fd0b2619ec35d88a5005205ac12c4077800605ec03b82510af20c5c4cd800304a200b40bd80870016036450380e707920954846841907e901de0328375132a49143f8814b20360622035ccad069a40e439f87fb061a1ee458a8c2909de2d9a034c34d01f22aac64c90390e6a406c9b38ca680cb05ec4fe406382f603e44c4406182f601760d589de80b70c4c602834d035632fc0d28479193213e483681c71765015e65e84ef0d4609f41584055976e12f4604400589de0012029c0f9155501262b5800100910136295804c809f0aa4070404d824e058201ec88326cd00d662f8317164900ae085802e8043406c3fe86f125fa08b45da4003807a008401e810b000600d496b802a806b02cc0464003807a042c01584af000500c601080de805700f40858013014d00860858013802600f40108013007a020c0bd80f9006a015406e802b02b200c2015c04d1e6d00862028052802703740108013080e036c015404d9e7a3d1405e8ed2805710c47928f0d1da202f478b40218026100c2038fc71fc23fec05e804c8027000c00980570286030c86a8f91005605dc06d820d01ba0082015c0030026015c0a180c3096200ac02780e91f59013e00184b10056004c02b8143018643547c8826d02f63ffc0278fc700b6194c7fe402b8056000a02dc143000643547c8820f216a055c7a0404f82863f1c0618003236a17a407585990b6a08340408ffd1f5a42d413b82ed03d2013c7a0405780061be4009c065095e004a029c03d01b6020c0bd80f9052e014c02a81591a263d0202ad18f04da42d2029c153005d00d601a84090005013606e8ee0806b000c017840501ba054c018cfe7200a3f3c05e8ee2800700c400191a3006a3be432d40358062000c01e91a303560c0c0a4803507d60c040268fd1201a193c23c404d806200f400183030602061c11a8478806b000c0a4803100d2468c0d5803522e605940c38235034900d600181490149004e1608136800700c400980630112036c106823d01ba000c0108061034100867f08fc71e3a00d47704013806200bc136817b0042030c7e38fe1007a037406d8ee11e3a109c0a58f41038634647d680130aa208f47c84021807a00c401080db00b600c406e803d0042089412a8163097e13f42158076806300c409f8056806300c4765804d0b66029a026c031035a3b0c17380311d9646d43298ecd086a3a02018c14f005f3d6c0268095083e01747aa815d1d2600c4029820d0bbe04bc2008f5f00aa10bc017807b1eca3d2c38d806b0c8a3d3c582826f0fcd014e02680b5009a025402e815d1d2600c47aa808b085e014c0548f5e80bb01340cd805d1df23a4a03cc25102524182026c0b100f20132058cf631daa02f47aa407981623d8a026c0dd00f23d8c749804d0062107c86090d7039102560268f55012a00f406e8ed50176101405e8f628177013406d8ef108623d7a04ac04d012a01e477c805c812b3d5420184071ebe3d8c21886511de204e406b8ed4809b3a4c0cd8f55025e093c04a804c816b47847b2404d9d263d8c07b804d015102562008f5f085e3d940908094816319447aa40a9a2fe3d3a003ca81024e001a050c251001901060d581370082196c08e860d02560ec415b817b00de0da42db85bb131a079c180409d93be304c6238a810cce3172045c255049e097a021c07321ed01062ef85d300de0ec2015c043008206ac040802b02560ec4076818d1db1019e124835108524542031c0210529018603083c100c6029a030c0db00c1018e085803c80c300f41e0802100b7194c0a1842f08623c52013c01b048a003c0578177023e090c1cd802700b6196c08b88ed0dc616343568575066202bc09b812d021a19ec631405b848a02bc329813c804f2a7400d8243048a003c057860700c20504141813102223d7a00dcab3153a14a4007801b004a2ac4123860d14820c4c531860b025a01bc54784df11ca1cb4526402581ca2acc189830d14c629d40dc87fd0daa49a449884e880370c5c516400f83562a0401e8317145a003604385df0015001e9958c5f12be2a02000c007041a00042f481ab00190006106800100c601d432c80a6801b019c179800100c6003c006801b004a03da006c00100c6) (q (ReplayFast.packedGroup 6 0x2c540028cac803b0064005830d108a00f461440198486000407c8003002a099411c82510b3600640a0801d009617bc108401d802605ec0048134803308e40098265002a090c000817b11da048407b805f017e00c2008c2810005003e000801100160c4c602800f0e6a1cdc80d878126ce06c465381ab0006093c65f8479034a099402b400f8016000c367800f04aa093c00c8735156a116c02d40198002004680980f50626301418681ab1866042466581a4801f1b3c0d5800300d20924128800f16e2005437e801302da08dc00e80110e6a404c07a8f4280231b3c005901b0ffa2014010400f8002321c00581ab17261cb439a8bb308f200cc0d2400b8016014403180f90006003c12780268017014c07c80010356002c2218a78801703e40058a9500c641b439f87fb069a1b14031800101f22ac454780150021002e07c817b1312000c128800b01f2003c00a805100022a3c5558011813e2902005c0f9156209240018251035603e4007800b0dfa08dc28e801100a2000418b87d101f20092008c0f9000609440078aaa801703e40018251001e2aac0058003000203e4128800f0c3d002e07c800b01ea0aca005c0f9156203e40018251001e014400092451b4226543fd809b01fe1c1c18b830d1276002c50f8a53010a2912005c00101f20c8400f81cd1439000600c80010356004462e800b132a04046234019800206ac0088c5d0016000c12885788023000c008808b049e0994305803b002a1b040058001035603e41268145188e2a040ca8c5e8023182c01d8015001600040d5801104ca00646268b4d188a209439a87fd000206ac07c80c4803300040d580f91502004401d80010356311c13286c1001600040d58018802300ec360800b000206ac07c8011188e313c5408019806e317a008c10b0bfe184400081ab01f20a140a080190055002e030800180460044305800b02f60004032802900aa00b697487f10322281a000c00b00060044016866f02f601dc043830d1336274c27f8000805b002c008860b004605ec30789ab142a000c0bd90cb0ff61c1c18688bb062e0b1c4e981dd1335008e0018011001605ec18b80a1133500460058011003705ec508400b8022002c00d860b007603e402d8aaa8037182c30881ab048608e41098478801700440bd8003001602bc00d8cbd0352265200dc00b0092042c00180af0022019a005c0f9000600b4011800b00e6006c2ef806d04a2104a036c075132a4914080814b0fe201b46504075995a4d9c3a18709193d01ce016801100d20044001825100cf15e465e400b8022000c005806704a201ca033c31700cd002e011802d035603e400d800b062e00d45868b1503fa0412005c60f0bf6000c128800b115e01d41ed81d10cf601ea011c02d01f2000c0098087021601e400781ab062e00d45918023162901e600180130216021c0088073862e01ca016c02d0006022c0d586fd00ef000c045824f014501ce590857900cd00b6001808b035600b437e4067961630ac590402d8006093c043808304aa00b410a929902be025c1774049842a000c01c8011048602bc12f825100d100a60bd8a148023019c014801101f2039402480b700e6206c02c4073805203e40018067042a06ac32486fd007205ec09d4067861a0c5c014801108d219240bd86bb048601541ba8049016e180c30a805901e2266c4e98877003e0c248b5868480b301541ba804902f6038c1868313020241b44ca8737009e1e040da405582f603e415c8101131101260bd80e3009226ac9ac8a14809311a4080818f132a0aa45bb402980061844014830d0092090c13282390426093c6144049861a0c4c18b8649002200a400a817b268206ac07c810301ca01141ce877f0f021cdc81c80f11336262450b89d30fba01f2022c0f905520a8c5208abb16f22cec5a384f9165d00a6308801102f600543608029008a01344d5803716f101160bd80f9148203944c48965104900a624880f9048608e41098141056a00ba008c0110052005401d80f9152a01345b0403b800609440498323115e004c06e86c7115500a60088029007612440018649008a4d9c02683130e861cdc18b804916ee180c5918c09010e073433d81d8809f015461b40498006094410a817b0916024407a809b016e4d040b889aa808b000c12882150092024406e800b0b1a0112024c00304a203e42c98045010e28bc0008049028e3442022c00304a203e406c88af001609fc06f809b016e290c822844f0412293a01dc00304a205ec07c85791312000c128857902f64d9c02687431356407c05b90cb0cde22aa014c01101f22a549b38743203e327c92280648023011401480110076327c085821b000619240d58059009e19ec37e86bb00ce01fc04180db01ba02b41c24067800600b445783dd211a32b2027c2150122023c06e80b706a205b45b48073009d011601d810b042a000c36380450126024419180dd115d011600a804500ce1dfc83e8b6080cf019c022803b04721b1c085901b0ffa489403b84ff1ad2309203bc00300020c8c41a8b1080cf00ec11c80150c9206ac07d403b802200a40018649042a00e401d87bd191d00ee10a80030072004c6488251007601e406c88af001619ec16d917f105208fc74e4045802200a407c8a9500060944324817b01f2011454f82af01ea) (ReplayFast.packedGroup 5 0x3000209440038005015e002c0d5817b062e0c4c006899b15ba00d40968b23019e00f458a4001801e001c0018005015e002c00081ab062e002412a824f001a045401a8b0d20da034c39a400d800a00340014009800e00041868313062e0024007800b06ea000c00280af02f603e403a8155198e00440df802118410046007800901f205ec0008003000a02bc0aa8007001601d4663830d062e2d9c3918b1509de30a2004c00f000e000c002800b002a078c12380090e6a406c9b3830d0e46010461480fd03f201ba007c00700060014057800b02f6285c186819713a626e40ee884e8013001c000906d16c22e4c63c4007801201840018005015e002c00081ab02f603e462f8c4f045a001c3a18015032500260308003000a02bc0058001035605ec07c824f00e2317462f82cd019e311c18c88d30ed60272002c17b0012001402e4009800a002c0bd8011005a06ac00780110d821bf4002817b0012002c1ba80f9000609541278039025213c4279831325d24d643f8830d1356406c3fe8ab513ae02ac8128098802300140bd800900160004008907d1356005402340118012003c3bf87fd08860024002800b000205ec93289f6801f00140bd800f0032285400888cb0f010046002817b0012002c83e893b002626aa007c00b001200140bd800f20fa26ac0088181002703c400f89b8802305ec0028003049e099450a400f8006093c1328001000a05ec0048781203e4ba402340098036001600281ab0012110c62b4009800a00040d58c40800b00741868313062e000c002824f001e06ac0bd80f90046005400b86fd002609b401c8f43025e04cc27890b5001200fc008902504c5008e000817b008a008c04f81eb1915005e00e830d0626001400781ab0006005400b86fd09e200e2011c17b008a07ac5bc40178016005400b804e803b0c4c18b8003000a093c132801d1646302442286a3072205bc44c401d800a003c008800b06ea4d64001824f04ca1aec1898317132a016407a82af00410046005837526b20c3418981ab178622fc087812a800b0074002800f069a06ac37e801500160c5c189830d002201146ac401d801e03e40018013003a0094097802f04a2008c088402581f2000c0a0802504a2008a012c01301f23d0c021816c803b0c4c002800f00160054008804d26ce1d0c39b906d0389004600a81ab0205001600782430032007400280110047002c1ba8317062601d49ac8021037e01ac3914021961a2fc42778b60800b0074174800f00321aec0058313000a01349b387432036407c3bf81b703620a8c974804e800b0c5c005817b0e46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34022 : (runProg 6 (evenMask 217) (s34022,get4 s34022 0) p34022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h40 h46 h60 h64 h72 h76 h80 h88 h98 h103 h104 h118 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s34022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,Z7819,(R u1 Z3 1)⟩,⟨Z981,Z5177,Z981,Z981⟩,⟨Z1852,Z5645,Z1852,Z1852⟩,⟨(R u118 Z2769 118),(R Z6470 u88 88),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u72 Z179 72),Z4314,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1170,(R (R Z5265 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2178,(R (R Z5808 u60 60) u124 124),Z2178,Z2178⟩,⟨Z2991,(R Z6747 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z472 12),Z4550,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1410 u92 92),Z5383,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z6030,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3315 u124 124),Z7092,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z722,Z5066,Z722,Z722⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6230 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R (R Z7511 u64 64) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z5196,Z999,Z999⟩,⟨(R u40 Z1925 40),(R (R Z5690 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u118 Z2785 118),(R Z6546 u98 98),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R Z269 u8 8),Z4384,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1208,Z5302,Z1208,Z1208⟩,⟨Z2212,(R (R Z5851 u60 60) u124 124),Z2212,Z2212⟩,⟨Z3043,(R Z6808 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z511 u76 76),Z4595,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1475 29),Z5413,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6074,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3357,Z7154,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5090,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1648 80),Z5567,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,(R (R Z7577 u64 64) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4211,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5219 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z2032 39) 40),(R (R Z5722 u60 60) u124 124),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R Z2836 u103 103),Z6586,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z300,Z4447,Z300,Z300⟩,⟨(R u93 Z1299 93),Z5328,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R Z5872 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3158,Z6850,Z3158,Z3158⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4662 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5443,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩,⟨Z3460,(R Z7264 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z894,Z5121,Z894,Z894⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6376,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3758,(R (R Z7648 u88 88) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4247,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u54 54),Z5243,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u109 Z2121 109),Z5752,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z6652 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4507,Z406,Z406⟩,⟨(R Z1356 u92 92),Z5353,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5990 u98 98),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3260,(R Z7008 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4711 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z6170,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R Z7382 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z934,Z5146,Z934,Z934⟩,⟨(R u40 Z1823 40),(R (R Z5614 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2675 u124 124),Z6426,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3848,(R (R Z7740 u64 64) u98 98),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4124,(R Z7831 u64 64),(R u1 Z12 1)⟩,⟨Z986,Z5182,Z986,Z986⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5650 u60 60) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u118 Z2773 118),(R Z6482 u88 88),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z191 u76 76),Z4336,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1190,(R (R Z5274 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2185,(R (R Z5814 u60 60) u124 124),Z2185,Z2185⟩,⟨(R Z2995 u124 124),Z6757,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5388,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2356 109),Z6038,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5070 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z6242,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3632,Z7532,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4175,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1003 28),Z5203,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u118 Z1960 118),(R (R Z5695 u60 60) u124 124),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2796,(R Z6558 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z277 72),Z4400,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1216,Z5306,Z1216,Z1216⟩,⟨Z2220,Z5858,Z2220,Z2220⟩,⟨(R Z3047 u124 124),(R Z6817 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4604,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z5419,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6086,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3375,Z7181,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z819 80),Z5097,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5574 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6292 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3710,Z7598,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5230,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z5736,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨Z2840,Z6594,Z2840,Z2840⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4460 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 Z1321 28),Z5334,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u12 Z2251 12),Z5954,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u118 Z3198 118),Z6870,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨(R u12 Z567 12),Z4679,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),Z5452,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),(R Z6132 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3467,Z7311,Z3467,Z3467⟩⟩,⟨⟨Z907,Z5126,Z907,Z907⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,⟨(R Z2649 u60 60),Z6388,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3763,(R Z7667 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4254,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1140 118),Z5247,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2136,(R (R Z5771 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6666,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5362,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u46 46),Z6002,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3293,(R Z7041 u88 88),Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4723 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5497,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z6186 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3540,Z7492,Z3540,Z3540⟩⟩,⟨⟨Z958,(R (R Z5154 u60 60) u124 124),Z958,Z958⟩,⟨Z1827,Z5619,Z1827,Z1827⟩,⟨(R Z2679 u124 124),Z6438,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3857,(R Z7755 u98 98),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z991 28),(R (R Z5187 u60 60) u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1869 u104 104),Z5658,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u118 Z2777 118),(R (R Z6490 u64 64) u88 88),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4358 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z5284,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,Z5841,Z2189,Z2189⟩,⟨Z2999,Z6772,Z2999,Z2999⟩⟩,⟨⟨Z503,Z4575,Z503,Z503⟩,⟨(R u28 Z1424 28),Z5402,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2360 109),Z6050,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,(R Z7130 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z757 80),Z5077,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1592 93),Z5541,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z6253 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R Z7538 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4180 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1007 28),Z5207,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z5701,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2817,(R (R Z6565 u64 64) u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4412 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1226 u8 8),(R (R Z5310 u60 60) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2225,(R (R Z5863 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3051,(R Z6823 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z551,Z4614,Z551,Z551⟩,⟨(R u93 Z1489 93),Z5429,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6100 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3430,(R Z7217 u98 98),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5104,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6356 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,Z7614,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4231,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5234,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z2047 40),Z5742,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2859 40),Z6632,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u72 Z332 72),Z4470,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨(R Z2263 u60 60),Z5962,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3232 u64 64),(R Z6900 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4687,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1505 29),Z5462,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3493,(R Z7336 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z923,Z5133,Z923,Z923⟩,⟨(R Z1814 u103 103),Z5603,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2654 u60 60),(R Z6402 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3794,(R (R Z7677 u64 64) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4288,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1149,Z5253,Z1149,Z1149⟩,⟨(R Z2157 u46 46),(R (R Z5783 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2965,Z6694,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4538,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5373,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z6014,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3300,(R Z7067 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4728 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R (R Z5503 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2515 113),(R Z6196 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,(R Z7500 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z967,Z5160,Z967,Z967⟩,⟨(R u40 Z1831 40),(R (R Z5635 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6446 u64 64),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3873,Z7778,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4151,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,Z5192,Z995,Z995⟩,⟨(R u109 Z1906 109),Z5674,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u118 Z2781 118),(R Z6536 u98 98),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z244,Z4374,Z244,Z244⟩,⟨Z1202,Z5297,Z1202,Z1202⟩,⟨Z2205,(R (R Z5847 u60 60) u124 124),Z2205,Z2205⟩,⟨Z3037,Z6800,Z3037,Z3037⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4580 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),(R Z6062 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,Z7138,Z3339,Z3339⟩⟩,⟨⟨Z776,Z5084,Z776,Z776⟩,⟨Z1604,Z5555,Z1604,Z1604⟩,⟨Z2575,Z6260,Z2575,Z2575⟩,⟨Z3649,(R Z7569 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,Z5213,Z1019,Z1019⟩,⟨(R u39 Z1993 39),Z5712,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2828,Z6574,Z2828,Z2828⟩⟩,⟨⟨Z291,Z4426,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5318,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R (R Z5867 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6841 u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,Z4651,Z557,Z557⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6108,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R Z7248 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5112 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R (R Z5585 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3737,(R Z7629 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4240,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5238,Z1091,Z1091⟩,⟨Z2107,Z5748,Z2107,Z2107⟩,⟨(R u118 Z2877 118),Z6648,(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4492,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1352,Z5346,Z1352,Z1352⟩,⟨Z2279,Z5980,Z2279,Z2279⟩,⟨Z3242,Z6950,Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4698 u60 60) u124 124),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1509 29),Z5477,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),Z6162,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,(R Z7356 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z930,Z5139,Z930,Z930⟩,⟨(R u40 Z1819 40),Z5607,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2666,Z6414,Z2666,Z2666⟩,⟨Z3823,(R Z7734 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4303 u60 60) u124 124),Z141,Z141⟩,⟨Z1158,Z5259,Z1158,Z1158⟩,⟨Z2166,(R (R Z5799 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2979,(R Z6708 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z465,(R (R Z4544 u60 60) u124 124),Z465,Z465⟩,⟨Z1406,Z5378,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6022,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,Z7086,Z3310,Z3310⟩⟩,⟨⟨(R u80 Z708 80),Z5058,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6210,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7506 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z971,Z5172,Z971,Z971⟩,⟨(R u40 Z1835 40),Z5641,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u118 Z2762 118),(R Z6458 u88 88),(R u118 Z2762 118),(R u118 Z2762 118)⟩,⟨Z3878,Z7785,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,Z7820,(R u1 Z5 1)⟩,⟨Z982,Z5178,Z982,Z982⟩,⟨Z1853,Z5646,Z1853,Z1853⟩,⟨(R u118 Z2770 118),(R Z6472 u88 88),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u72 Z180 72),Z4326,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1172,Z5266,Z1172,Z1172⟩,⟨Z2181,Z5809,Z2181,Z2181⟩,⟨Z2992,Z6748,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z475 12),Z4551,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1411 u92 92),Z5385,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z6032,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3316 u124 124),Z7093,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z724,Z5067,Z724,Z724⟩,⟨(R u29 Z1569 29),Z5526,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z6232 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,(R Z7522 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4167,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1000 28),Z5197,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u40 Z1928 40),Z5691,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 Z2786 118),(R Z6548 u98 98),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R Z270 u8 8),Z4386,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1210,Z5303,Z1210,Z1210⟩,⟨Z2217,Z5852,Z2217,Z2217⟩,⟨Z3044,Z6811,Z3044,Z3044⟩⟩,⟨⟨Z512,Z4596,Z512,Z512⟩,⟨(R u29 Z1476 29),(R (R Z5415 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z6076,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R Z7157 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z813 80),Z5093,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5569 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2586 49),Z6280,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3691,(R Z7588 u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4212,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z5220,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 (R u39 Z2033 39) 40),Z5724,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R Z2837 u103 103),Z6588,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u39 Z315 39),Z4450,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1304,Z5329,Z1304,Z1304⟩,⟨Z2243,Z5886,Z2243,Z2243⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6855 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4663 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z5449,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6122 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3462,(R Z7277 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z904,Z5122,Z904,Z904⟩,⟨(R u39 Z1770 39),(R (R Z5595 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2626,Z6378,Z2626,Z2626⟩,⟨Z3759,(R Z7653 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4248,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1128 118),(R (R Z5244 u60 60) u124 124),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u109 Z2122 109),Z5754,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4508,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1357 u92 92),Z5357,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5992 u98 98),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3261,(R Z7021 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4712 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5492,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z6180,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R Z7387 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z936,Z5147,Z936,Z936⟩,⟨(R u40 Z1824 40),Z5615,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2676 u124 124),Z6428,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3850,(R Z7748 u98 98),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4126,(R Z7832 u64 64),(R u1 Z16 1)⟩,⟨Z988,Z5183,Z988,Z988⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5651 u60 60) u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u118 Z2774 118),(R Z6484 u88 88),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z194,Z4347,Z194,Z194⟩,⟨Z1193,Z5276,Z1193,Z1193⟩,⟨(R Z2186 u98 98),(R (R Z5815 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2996 u124 124),(R Z6763 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z492,Z4563,Z492,Z492⟩,⟨(R u28 Z1418 28),Z5399,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2357 109),Z6040,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z7111 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z748 u16 16),Z5071,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),Z6244,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3633,Z7533,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z4176,Z35,Z35⟩,⟨(R u28 Z1004 28),Z5204,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5697,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u39 Z2797 39),(R Z6560 u98 98),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z282,Z4406,Z282,Z282⟩,⟨Z1219,(R (R Z5307 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2221,Z5859,Z2221,Z2221⟩,⟨(R Z3048 u124 124),(R (R Z6819 u88 88) u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z531,Z4608,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5422,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6088,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3378,(R Z7187 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5099 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5576,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3716,Z7599,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4220,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1042,Z5231,Z1042,Z1042⟩,⟨(R u40 Z2041 40),Z5737,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2846 40),Z6596,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u72 Z328 72),Z4462,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 Z1322 28),(R (R Z5337 u60 60) u124 124),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2255 12),Z5956,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u118 Z3199 118),(R Z6873 u64 64),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4680,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1502 29),Z5453,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2477 80),Z6134,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3488,(R Z7319 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z908,Z5127,Z908,Z908⟩,⟨Z1811,Z5599,Z1811,Z1811⟩,⟨Z2651,Z6392,Z2651,Z2651⟩,⟨Z3764,(R Z7669 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4258,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u118 Z1141 118),Z5248,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2150,(R (R Z5776 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u113 Z2939 113),Z6668,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1368 28),Z5363,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2313 109),Z6004,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3294,Z7049,Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4724 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z6188 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3542,Z7494,Z3542,Z3542⟩⟩,⟨⟨Z959,Z5155,Z959,Z959⟩,⟨Z1828,Z5620,Z1828,Z1828⟩,⟨(R Z2680 u124 124),Z6440,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3861,(R Z7756 u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z5189,Z992,Z992⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z5660 u60 60) u124 124),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u118 Z2778 118),(R (R Z6492 u64 64) u88 88),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4360 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5294,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,Z5842,Z2197,Z2197⟩,⟨Z3011,(R Z6778 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z504,Z4576,Z504,Z504⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5404,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2361 109),Z6052,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3331,(R Z7131 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z758 80),Z5078,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5542,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6254 u98 98),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3641,Z7546,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4184,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5208,Z1008,Z1008⟩,⟨(R u40 (R u39 Z1986 39) 40),(R (R Z5702 u60 60) u124 124),(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,⟨Z2818,(R (R Z6566 u64 64) u98 98),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z287 72),Z4414,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1254,(R (R Z5311 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3105,(R Z6825 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z554,Z4615,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6102,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,(R Z7231 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5105,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R (R Z5581 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z6362 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3729,Z7615,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4232,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5235,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 (R Z2056 u8 8) 40),(R (R Z5744 u60 60) u124 124),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u118 Z2867 118),Z6638,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u72 Z334 72),Z4474,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1342,Z5342,Z1342,Z1342⟩,⟨Z2269,Z5966,Z2269,Z2269⟩,⟨(R Z3234 u64 64),(R Z6916 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4688,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6148,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3495,(R Z7337 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z924,(R (R Z5135 u60 60) u124 124),Z924,Z924⟩,⟨Z1815,Z5604,Z1815,Z1815⟩,⟨Z2660,(R Z6404 u88 88),Z2660,Z2660⟩,⟨Z3795,(R (R Z7684 u64 64) u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4296,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,Z5254,Z1152,Z1152⟩,⟨(R Z2158 u46 46),(R (R Z5786 u60 60) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2968 u60 60),Z6696,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z455,Z4540,Z455,Z455⟩,⟨Z1380,Z5375,Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6016,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3304,Z7082,Z3304,Z3304⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4731,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5504,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6198,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R (R Z7502 u88 88) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z968,(R (R Z5162 u60 60) u124 124),Z968,Z968⟩,⟨Z1832,Z5636,Z1832,Z1832⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6448 u64 64),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3874,(R Z7781 u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,Z5193,Z996,Z996⟩,⟨(R u109 Z1917 109),Z5675,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u118 Z2782 118),(R Z6541 u98 98),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z247,Z4378,Z247,Z247⟩,⟨Z1203,Z5299,Z1203,Z1203⟩,⟨Z2209,Z5848,Z2209,Z2209⟩,⟨Z3038,Z6802,Z3038,Z3038⟩⟩,⟨⟨(R Z508 u76 76),Z4584,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1471 29),Z5410,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R Z6064 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5085 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1606,(R (R Z5556 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6268,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,(R Z7571 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨(R u39 Z1996 39),(R (R Z5714 u60 60) u124 124),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2831,Z6576,Z2831,Z2831⟩⟩,⟨⟨Z292,Z4430,Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z5868,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6842 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z558,Z4656,Z558,Z558⟩,⟨(R u93 Z1494 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R Z7251 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5114,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6367,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3739,(R (R Z7643 u88 88) u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4242 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5240,Z1095,Z1095⟩,⟨(R u109 Z2110 109),Z5749,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6649 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4502 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨(R Z2290 u76 76),(R Z5982 u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3245,(R Z6992 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4699 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1510 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2502 49),Z6164,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3501,(R (R Z7361 u64 64) u98 98),Z3501,Z3501⟩⟩,⟨⟨Z931,Z5142,Z931,Z931⟩,⟨Z1820,Z5608,Z1820,Z1820⟩,⟨Z2667,Z6416,Z2667,Z2667⟩,⟨Z3830,(R Z7735 u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4304 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,Z5261,Z1160,Z1160⟩,⟨Z2172,Z5803,Z2172,Z2172⟩,⟨Z2982,(R Z6712 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z466,Z4546,Z466,Z466⟩,⟨(R Z1407 u92 92),(R (R Z5379 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3311 u124 124),Z7088,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),Z5060,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5508,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),Z6212,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3596,(R Z7508 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z972,Z5174,Z972,Z972⟩,⟨(R u40 Z1836 40),Z5642,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u118 Z2763 118),(R Z6460 u88 88),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3879,(R Z7786 u64 64),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7822 u64 64),(R u1 Z7 1)⟩,⟨Z983,Z5179,Z983,Z983⟩,⟨Z1854,(R (R Z5647 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u118 Z2771 118),(R Z6478 u88 88),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z183,Z4328,Z183,Z183⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨(R Z2183 u98 98),Z5810,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2993 u124 124),(R Z6754 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z476,Z4552,Z476,Z476⟩,⟨Z1412,Z5386,Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z6034,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z7094 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z745 u16 16),Z5068,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7524 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z5198,Z1001,Z1001⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨Z2787,(R Z6554 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z275 72),Z4388,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1212,(R (R Z5304 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2218,(R (R Z5854 u60 60) u124 124),Z2218,Z2218⟩,⟨Z3045,Z6812,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z518 12),Z4599,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6078,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,(R Z7162 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5095,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6286,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3706,(R Z7590 u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),Z5222,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z5732,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R Z2838 u103 103),Z6590,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4458 u60 60) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨(R u12 Z2246 12),(R Z5907 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R (R Z3182 u46 46) u54 54) u64 64),Z6863,(R (R (R Z3182 u46 46) u54 54) u64 64),(R (R (R Z3182 u46 46) u54 54) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4664 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),Z5450,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2468 80),(R Z6124 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3463,(R Z7282 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z905,Z5123,Z905,Z905⟩,⟨Z1789,Z5596,Z1789,Z1789⟩,⟨Z2628,Z6380,Z2628,Z2628⟩,⟨Z3760,(R Z7654 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4251,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1131 118),Z5245,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u109 Z2128 109),Z5757,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4511,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R (R Z5360 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z5994,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3263,(R Z7026 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4716,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5495,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6182,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R Z7394 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z953,Z5148,Z953,Z953⟩,⟨(R u40 Z1825 40),Z5616,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2677,Z6434,Z2677,Z2677⟩,⟨Z3854,(R Z7750 u98 98),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R Z7839 u64 64),(R u1 Z18 1)⟩,⟨Z989,(R (R Z5184 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1867 u98 98) u104 104),Z5652,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u118 Z2775 118),(R Z6486 u88 88),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u1 Z195 1),Z4352,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5279,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2187 u98 98),Z5839,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2997,(R Z6767 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z495,Z4567,Z495,Z495⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5400 u60 60) u124 124),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R (R Z7117 u64 64) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z755 80),Z5072,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6246 u88 88),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3635,Z7535,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4178 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5205 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u40 (R u39 Z1981 39) 40),(R (R Z5699 u60 60) u124 124),(R u40 (R u39 Z1981 39) 40),(R u40 (R u39 Z1981 39) 40)⟩,⟨(R u39 Z2807 39),(R Z6562 u98 98),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z283,Z4408,Z283,Z283⟩,⟨(R Z1222 u8 8),Z5308,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2223,(R (R Z5860 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R Z6820 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z538,(R (R Z4611 u60 60) u124 124),Z538,Z538⟩,⟨(R u93 Z1487 93),Z5425,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6092,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3382,(R Z7203 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5100,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6352,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3718,(R Z7604 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,Z4227,Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2042 40),Z5739,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2847,(R Z6598 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z329 72),Z4463,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1323 28),Z5338,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u12 Z2257 12),Z5958,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3207,(R Z6880 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4683 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1503 29),Z5458,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2480 80),Z6136,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3489,(R Z7322 u98 98),Z3489,Z3489⟩⟩,⟨⟨Z920,Z5128,Z920,Z920⟩,⟨(R Z1812 u103 103),Z5601,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2652 u60 60),Z6394,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3765,(R Z7670 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4278,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z5249,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,Z5779,Z2151,Z2151⟩,⟨Z2942,(R Z6672 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z4532,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1369 28),(R (R Z5370 u60 60) u124 124),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2314 109),Z6006,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3298,(R Z7052 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z671,(R (R Z4726 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1535 93),Z5501,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z6193 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,Z7495,Z3545,Z3545⟩⟩,⟨⟨Z960,Z5156,Z960,Z960⟩,⟨(R u40 Z1829 40),(R (R Z5622 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2681,Z6442,Z2681,Z2681⟩,⟨Z3866,(R (R Z7758 u64 64) u98 98),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,(R (R Z5190 u60 60) u124 124),Z993,Z993⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5669 u60 60) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u118 Z2779 118),(R Z6533 u98 98),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4364,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,(R (R Z5844 u60 60) u124 124),Z2198,Z2198⟩,⟨Z3018,Z6793,Z3018,Z3018⟩⟩,⟨⟨Z505,(R (R Z4578 u60 60) u124 124),Z505,Z505⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5405 u60 60) u124 124),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2362 109),(R Z6054 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,(R Z7133 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z759 80),Z5079,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1594 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6256 u98 98),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3642,Z7553,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4187,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1009 28),Z5209,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u40 (R u39 Z1987 39) 40),Z5703,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2820,(R (R Z6567 u64 64) u98 98),Z2820,Z2820⟩⟩,⟨⟨(R u72 Z288 72),Z4420,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1255 29),Z5313,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6828 u64 64) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6104,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R Z7234 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5106,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1729,Z5583,Z1729,Z1729⟩,⟨(R u113 Z2605 113),(R Z6364 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3733,(R Z7617 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4235,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5236,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨(R u118 Z2868 118),Z6639,(R u118 Z2868 118),(R u118 Z2868 118)⟩⟩,⟨⟨(R Z352 u103 103),Z4476,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1343,Z5343,Z1343,Z1343⟩,⟨Z2270,Z5974,Z2270,Z2270⟩,⟨(R Z3235 u64 64),(R Z6931 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4691,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1507 29),Z5467,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z6154,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,(R (R Z7342 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z926,Z5136,Z926,Z926⟩,⟨(R Z1817 u103 103),(R (R Z5605 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2661,(R Z6410 u98 98),Z2661,Z2661⟩,⟨Z3799,(R (R Z7686 u64 64) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4298,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z5255 u60 60) u124 124),Z1154,Z1154⟩,⟨(R Z2159 u46 46),(R (R Z5787 u60 60) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2970 u60 60),(R Z6700 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,(R (R Z4542 u60 60) u124 124),Z459,Z459⟩,⟨Z1400,Z5376,Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6018,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,(R Z7083 u88 88),Z3305,Z3305⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4732,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5505,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R Z7503 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z969,Z5163,Z969,Z969⟩,⟨Z1833,Z5637,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,Z7783,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z997 28),Z5194,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1920 u103 103),(R (R Z5677 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u118 Z2783 118),(R Z6542 u98 98),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z255,Z4380,Z255,Z255⟩,⟨Z1205,(R (R Z5300 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2210,Z5849,Z2210,Z2210⟩,⟨Z3041,(R Z6805 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z509 u76 76),Z4587,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1472 29),Z5411,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z6066,Z2382,Z2382⟩,⟨Z3352,(R Z7144 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z807 80),Z5087,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5557,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),Z6270,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3680,(R Z7572 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4207,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨(R u39 Z2003 39),Z5716,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2834 u103 103),Z6578,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z293,Z4435,Z293,Z293⟩,⟨(R u93 Z1292 93),Z5325,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R (R Z5869 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6847 u64 64) u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),Z4659,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z5441,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6116,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3456,(R (R Z7256 u64 64) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5117,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3741,(R (R Z7645 u88 88) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4243 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨(R u109 Z2115 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z6650 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4503 u60 60) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1354 u92 92),(R (R Z5349 u60 60) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5984 u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3258,Z7002,Z3258,Z3258⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4700 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1527 93),Z5479,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6166 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨Z932,Z5144,Z932,Z932⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨Z2670,Z6422,Z2670,Z2670⟩,⟨Z3842,(R Z7737 u98 98),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4306,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1165,Z5262,Z1165,Z1165⟩,⟨Z2174,(R (R Z5804 u60 60) u124 124),Z2174,Z2174⟩,⟨Z2989,(R Z6738 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z470 12),Z4547,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1408 u92 92),Z5380,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6026 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3312 u124 124),Z7089,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u80 Z710 80),Z5062,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),Z5512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6218,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7509 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z979,(R (R Z5175 u60 60) u124 124),Z979,Z979⟩,⟨(R u40 Z1837 40),Z5643,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u118 Z2764 118),(R Z6466 u88 88),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3880,(R Z7793 u64 64),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4123,(R Z7829 u64 64),(R u1 Z11 1)⟩,⟨Z985,(R (R Z5180 u60 60) u124 124),Z985,Z985⟩,⟨Z1864,Z5649,Z1864,Z1864⟩,⟨(R u118 Z2772 118),(R Z6480 u88 88),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u72 Z186 72),Z4334,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1187,Z5273,Z1187,Z1187⟩,⟨(R Z2184 u98 98),(R (R Z5811 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2994 u124 124),Z6755,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z478,Z4553,Z478,Z478⟩,⟨(R u28 Z1414 28),(R (R Z5387 u60 60) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2328 109),Z6036,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7100,Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),Z5069,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),Z5528,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7525 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4171,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z5199,Z1002,Z1002⟩,⟨(R u40 Z1937 40),Z5694,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u39 Z2795 39),(R Z6556 u98 98),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u72 Z276 72),Z4399,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1214,Z5305,Z1214,Z1214⟩,⟨Z2219,(R (R Z5857 u60 60) u124 124),Z2219,Z2219⟩,⟨(R Z3046 u124 124),Z6814,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4600,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),Z5417,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6080,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3373,(R Z7169 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5096,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6288,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R Z7591 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5224,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z5735 u60 60) u124 124),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R Z2839 u103 103),Z6592,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4459 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u28 Z1310 28),Z5331,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u12 Z2249 12),Z5942,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u118 Z3195 118),(R Z6868 u64 64),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z564,Z4672,Z564,Z564⟩,⟨Z1500,(R (R Z5451 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u80 Z2471 80),(R Z6130 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3465,(R Z7308 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z906,(R (R Z5124 u60 60) u124 124),Z906,Z906⟩,⟨Z1799,Z5597,Z1799,Z1799⟩,⟨Z2647,Z6386,Z2647,Z2647⟩,⟨Z3762,(R (R Z7659 u64 64) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1139 118),Z5246,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2133,(R (R Z5758 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4516,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1359 u92 92),Z5361,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3292,Z7039,Z3292,Z3292⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4722 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R Z7489 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z957,Z5151,Z957,Z957⟩,⟨Z1826,Z5618,Z1826,Z1826⟩,⟨(R Z2678 u124 124),Z6436,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3855,(R (R Z7753 u64 64) u98 98),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,Z5186,Z990,Z990⟩,⟨(R Z1868 u98 98),Z5657,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u118 Z2776 118),(R Z6488 u88 88),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4356,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5282 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2188 u98 98),(R (R Z5840 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2998 u124 124),(R Z6769 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z502,Z4568,Z502,Z502⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5401,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2359 109),Z6048,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,(R Z7128 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z756 80),Z5074,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1591 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z6248 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3637,Z7537,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4179 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1006 28),Z5206,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z5700,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2815,(R Z6564 u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4410 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1224 u8 8),Z5309,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2224,(R (R Z5861 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z3050 u124 124),(R Z6822 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4612 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1488 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6094,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3385,Z7206,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5101,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6354 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,Z7612,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4228,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5233,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2044 40),(R (R Z5740 u60 60) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2850 40),(R Z6600 u64 64),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u72 Z331 72),Z4467,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1327,Z5339,Z1327,Z1327⟩,⟨(R u12 Z2260 12),Z5960,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4684 u60 60) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1504 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u104 104),Z6142,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3491,(R Z7331 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z921,Z5129,Z921,Z921⟩,⟨(R Z1813 u103 103),Z5602,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2653 u60 60),(R Z6400 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3793,(R (R Z7672 u64 64) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4280,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z5251,Z1148,Z1148⟩,⟨Z2156,(R (R Z5780 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2946,Z6690,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1370 28),Z5372,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3299,Z7054,Z3299,Z3299⟩⟩,⟨⟨Z688,(R (R Z4727 u60 60) u124 124),Z688,Z688⟩,⟨(R u93 Z1536 93),Z5502,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),(R Z6194 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7497,Z3546,Z3546⟩⟩,⟨⟨Z962,Z5158,Z962,Z962⟩,⟨(R u40 Z1830 40),Z5632,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6444,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3868,Z7776,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z994 28),(R (R Z5191 u60 60) u124 124),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z1905 109),Z5671,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u118 Z2780 118),(R Z6534 u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4368,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z5296,Z1200,Z1200⟩,⟨Z2199,Z5846,Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R Z6794 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4579 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5406,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2363 109),(R Z6056 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R (R Z7136 u64 64) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z760 80),Z5083,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1595 93),Z5550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),Z6258,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3644,(R Z7556 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z5211,Z1018,Z1018⟩,⟨(R u39 Z1990 39),(R (R Z5705 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2822,(R (R Z6568 u64 64) u98 98),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z289 72),Z4422,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1281 93),Z5317,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R (R Z5866 u60 60) u124 124),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6839 u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z556,Z4620,Z556,Z556⟩,⟨(R u93 Z1492 93),Z5438,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6106,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R (R Z7237 u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5110,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,(R (R Z5584 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u113 Z2612 113),Z6365,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,(R Z7622 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4239,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5237,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R (R Z5747 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,Z6644,Z2871,Z2871⟩⟩,⟨⟨(R u72 Z380 72),Z4491,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,⟨Z2273,Z5978,Z2273,Z2273⟩,⟨Z3237,(R Z6947 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z580 12),Z4692,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1508 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z6156,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3498,(R Z7353 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z929,Z5137,Z929,Z929⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨Z2664,(R Z6412 u98 98),Z2664,Z2664⟩,⟨Z3800,(R (R Z7687 u64 64) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4302 u60 60) u124 124),Z139,Z139⟩,⟨Z1155,Z5256,Z1155,Z1155⟩,⟨Z2165,Z5797,Z2165,Z2165⟩,⟨Z2978,(R Z6706 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4543 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1402,Z5377,Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,(R Z7085 u98 98),Z3306,Z3306⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5057,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1557 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6206,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,(R Z7505 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z970,Z5164,Z970,Z970⟩,⟨Z1834,(R (R Z5640 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3876,Z7784,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z998 28),Z5195,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1924,Z5678,Z1924,Z1924⟩,⟨(R u118 Z2784 118),(R Z6544 u98 98),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z267,Z4383,Z267,Z267⟩,⟨Z1206,Z5301,Z1206,Z1206⟩,⟨Z2211,(R (R Z5850 u60 60) u124 124),Z2211,Z2211⟩,⟨Z3042,(R Z6806 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z510,Z4588,Z510,Z510⟩,⟨(R u29 Z1474 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z6068,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,Z7152,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5089,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1642 80),Z5558,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2578 49),Z6272,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,(R Z7574 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5218,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u40 (R u39 Z2031 39) 40),Z5719,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2835,Z6580,Z2835,Z2835⟩⟩,⟨⟨Z298,Z4442,Z298,Z298⟩,⟨(R u93 Z1293 93),Z5326,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R (R Z5870 u60 60) u124 124),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),Z4660,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5442,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2433 u103 103),Z6118,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨Z883,Z5118,Z883,Z883⟩,⟨Z1737,Z5589,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z6374,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3756,(R (R Z7646 u88 88) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4244 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1117 u54 54),Z5242,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u109 Z2116 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),(R Z6651 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4504 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1355 u92 92),Z5351,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5989 u98 98),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3259,Z7003,Z3259,Z3259⟩⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R u93 Z1528 93),Z5488,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6168 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7369 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z933,(R (R Z5145 u60 60) u124 124),Z933,Z933⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2673,Z6424,Z2673,Z2673⟩,⟨Z3847,(R Z7738 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4312,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨Z2175,Z5806,Z2175,Z2175⟩,⟨Z2990,Z6741,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z471 12),Z4548,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1409 u92 92),Z5381,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3313 u124 124),Z7091,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z715,Z5064,Z715,Z715⟩,⟨(R u29 Z1567 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6224,Z2522,Z2522⟩,⟨Z3614,(R Z7510 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z980,Z5176,Z980,Z980⟩,⟨Z1838,(R (R Z5644 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u118 Z2768 118),(R Z6468 u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3881,(R Z7796 u64 64),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34022 ok34022)
