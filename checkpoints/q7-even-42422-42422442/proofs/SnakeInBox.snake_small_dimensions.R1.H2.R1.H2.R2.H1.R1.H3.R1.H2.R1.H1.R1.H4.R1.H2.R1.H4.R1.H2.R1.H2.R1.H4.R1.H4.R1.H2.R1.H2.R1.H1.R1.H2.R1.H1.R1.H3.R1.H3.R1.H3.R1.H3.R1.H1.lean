import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s35474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8707908145663846449220) (lf 57349)) (node (lf 6715398561535624495238) (lf 12215189558) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772246187) (lf 9076536752677232869390) (lf 15772246187) (lf 15772246187))) (node (node (lf 1188989885655097348) (lf 12215148598) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1071961176664227982) (lf 138552156323916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 140754333909014) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 8781397859094644441110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 1134993975838007326) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 963853888912998424) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101141145) (lf 138004280164456) (lf 15101141145) (lf 15101141145)) (node (lf 1711436585663037500) (lf 17181491232) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 253979) (lf 1080963977066709046) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3309933) (lf 1108015263993741420) (lf 1597579)) (node (lf 1044936279962468516) (lf 117659287601196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 1130494775330652172) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 9002947934765865107470) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 14362894422) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 7084261376612771282968) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 138001998184484) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731837136) (lf 1044943975268286486) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 30238650327047) (lf 783720904101576748) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558581) (lf 783713201815928862) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 140754334580840) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 140753863868448) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 122056462221454) (lf 1080973874818842696) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592303) (lf 7527136368864564609070) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 140750777024520) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 1062963868517138480) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1153055658985029712) (lf 11074084997)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 1130511268139532302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007367613317292) (lf 891802896105242644) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863536651) (lf 783715955561054232) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973740181) (lf 774702704026288152) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007237) (lf 1130538757541249062) (lf 2007237) (lf 2007237)) (node (lf 16980549875) (lf 90163174998048) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107875993) (lf 783720904437121068) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321431) (lf 6789068426640514777096) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 9076626836764408348708) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 7896125296833490157620) (lf 35738356228145) (lf 35738356228145)) (node (lf 7986798631) (lf 1153003977374351372) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 8560172056890246201400) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 112163071557696) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 1130534358286712852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 1153035863748902932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 92369916772382) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8855247886883911794712) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1130531062167699512) (lf 16577716439) (lf 16577716439)) (node (lf 135805928128694) (lf 135247849455648) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31338296188949) (lf 900818892459933748) (lf 31338296188949) (lf 31338296188949)) (node (lf 417835) (lf 900825489865244736) (lf 417835) (lf 417835)) (node (lf 942181) (lf 936823494652723208) (lf 942181) (lf 942181)) (node (lf 3211543) (lf 1153035864822644772) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 11275583518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441906360) (lf 9298059838636526469184) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789404873) (lf 738668406630514702) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211601) (lf 1153052358839484472) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1376334) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 1130511267736879112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792478797) (lf 936826793187737614) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900803497552822404) (lf 13087801408) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62126769446959) (lf 16912449614) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 138001863180320) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363565) (lf 1071939182068629526) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 95668787241006) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 8855446045267516456984) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 138005219688566) (lf 761931) (lf 761931)) (node (lf 141304224653501) (lf 1107999865461932064) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12617678988) (lf 918841539252813888) (lf 12617678988) (lf 12617678988)) (node (lf 12953559221) (lf 8855337969871575646252) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 9076626821371245559816) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 9076897053841562697766) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3285391) (lf 140753864540276) (lf 1089541)) (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 138001997987852) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823917) (lf 9076861011850404134926) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1206988890263601156) (lf 15033983072) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16308920467) (lf 8855148807692109463576) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430984) (lf 1130537657895387172) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577896691) (lf 8781587010278994346006) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517438318590189256710) (lf 878301994438541356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 7527091324072197799966) (lf 4362543159) (lf 4362543159)) (node (lf 8389369933) (lf 1130538762238869612) (lf 8389369933) (lf 8389369933)) (node (lf 141303352131776) (lf 7674593222366639472676) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 35736342749209) (lf 1135019267223158860) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309023) (lf 900815588220796974) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 9076734907762302648328) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 1062977062656868400) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 1153051262549065832) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 1130533258372415502) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856897071) (lf 891813891221684244) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961448981879698046982) (lf 878307490654584856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 7084333434206809341976) (lf 103916265447573) (lf 103916265447573)) (node (lf 134154513055892) (lf 16845946928) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549813) (lf 1098968476816801824) (lf 16980549813) (lf 16980549813))) (node (node (lf 7895918115861830975622) (lf 864786790262095907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288604825) (lf 918828893258481708) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332555735073) (lf 675614713043927048) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227913) (lf 936857585150722084) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 94568200896536) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 7527136373262611120182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 891802895568371724) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1044943977549987896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 131954281152576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1130493676490096662) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1153052356423565332) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 7896026202248525037592) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1107986671322202139) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913385) (lf 1107986671322202144) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330428900450345582600) (lf 963869287243235380) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548459) (lf 963880282695057480) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 140746615422984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1107976775717486630) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 918844280381472840) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 936826793187606542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342675) (lf 936857587298205764) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1098992671576195152) (lf 1335429)) (node (lf 101716168335497) (lf 16912810108) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575395639430) (lf 1130533257969762312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722466349) (lf 7674674275065304383502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 900812294652502148) (lf 13690830915) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1369155863667154990) (lf 131956428636256) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62127843418185) (lf 138004547862560) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 8781478923887937257494) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1482901) (lf 109962437656611) (lf 1482901) (lf 1482901)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1130534362313244752) (lf 778267) (lf 778267)) (node (lf 210014640652382) (lf 140753058463776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12617678988) (lf 963877535526600768) (lf 12617678988) (lf 12617678988)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 8707745983091911983112) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 140749836845104) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 9076843033735778336848) (lf 4630585349)) (node (lf 11611234443) (lf 112161863598126) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1130534357749841932) (lf 14027399365) (lf 14027399365)) (node (lf 139104127590605) (lf 8707538824106122330132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 16107724912) (lf 13758472331) (lf 13758472331)) (node (lf 64324987412517) (lf 819747501359153176) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 1130504672680280102) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 9076843001849941131286) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 900827139401121836) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 864777995108745246) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 1130538762373087342) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 936838887815643172) (lf 3195139) (lf 3195139))) (node (node (lf 1297071879269629976) (lf 131954482479182) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 516127) (lf 1008901980485697582) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 1153049057083326472) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 1108015258624950320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3359103) (lf 9076897092324469669996) (lf 1105927)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130493676355878932) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 7674728321559367811092) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938911371) (lf 83568118751256) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 138004682096688) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 936839987327189024) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 1008901984982138926) (lf 1253401) (lf 1253401)) (node (lf 864792845495894168) (lf 900815594260594734) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457250336) (lf 7674521149379438624776) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195149) (lf 1098987171736354852) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208974138999439392) (lf 7896107283534492270646) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577781959) (lf 9076861010750892507148) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 8707800052675719594040) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 117661166649416) (lf 131403384971407) (lf 131403384971407)) (node (lf 936861435992506508) (lf 1130511268676403222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856946225) (lf 1107967979624333334) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 878307491057238046) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 864774696573861912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761481) (lf 1130517868833275972) (lf 1761481) (lf 1761481)) (node (lf 206716105818168) (lf 1071964470836232224) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094462601) (lf 1080962877555081268) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 1135019267558703180) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1153011673687425032) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 1062958374851543078) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912192639614982) (lf 10603839518) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 9298167929425630068808) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 6125057700878335901710) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473751) (lf 1107994373138595908) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1099005865715728488) (lf 1335431)) (node (lf 128105521160357) (lf 105564659515436) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 140754333794312) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 1044943974731415566) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722763) (lf 1597518) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 6346391613663047041048) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078755400) (lf 1130494776941264932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419314385) (lf 7674728322658879438870) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 30238650343447) (lf 117659019165763) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 774706002561171486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 1720439936224313406) (lf 140753326932000) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 86441664369572614550798350) (lf 1135014321366990912) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 819750794927980590) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 1044943974328762376) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 114362497499184) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 9076861048134287851600) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 131953073193006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077641) (lf 1130485979371716622) (lf 15638077641) (lf 15638077641)) (node (lf 9298240007368016167084) (lf 1062930883167911956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891447050372) (lf 734173610880778264) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 1080956279747117080) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 1130531060959739942) (lf 16309182611) (lf 16309182611)) (node (lf 7852679221) (lf 9076870023447705403414) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974313) (lf 963857187447881758) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 140754334695542) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 1107975676205858852) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 9076870015751124008968) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 1108019656671526960) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1153056760912593012) (lf 1543626759)) (node (lf 1062952877763674252) (lf 123157516910646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 1130504671472320532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110620845065368920025317422) (lf 1062958373643583508) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95667109314694) (lf 1080947480969371672) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 6715425574329711493144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 17181925424) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 101158828245024) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143619768329) (lf 819754099167117364) (lf 18143619768329) (lf 18143619768329)) (node (lf 499755) (lf 864790095776448564) (lf 499755) (lf 499755)) (node (lf 17248821457) (lf 9076473698983914684424) (lf 17248821457) (lf 17248821457)) (node (lf 3293455) (lf 8707800041680603316260) (lf 3293455) (lf 3293455))) (node (node (lf 125906229469349) (lf 117657945423896) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1080963973643878454) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 7674521152677973508110) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 1153035866164822072) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143286557491204) (lf 13087653934) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780147877691534) (lf 13690847308) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806735) (lf 1130533258909286422) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 7674584207470803320854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268876947) (lf 963857187447791646) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 918817892102406168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430052505) (lf 1130537660042870852) (lf 14430052505) (lf 14430052505)) (node (lf 2056435) (lf 127556637229088) (lf 2056435) (lf 2056435))) (node (node (lf 10268876937) (lf 900827140072210486) (lf 10268876937) (lf 10268876937)) (node (lf 1126004373065187498) (lf 7379481350381815316524) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892547) (lf 936823494652854280) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8781587019075087368230) (lf 3178789) (lf 3178789))) (node (node (lf 127005338443943) (lf 138549069316126) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 1080987063388209230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 891802895702589454) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 8781587035567761784900) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3490145) (lf 9076843027138708570180) (lf 90119)) (node (lf 8486322024707362447522) (lf 12886278208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758931077) (lf 1130494775062216712) (lf 13758931077) (lf 13758931077)) (node (lf 9224444023324234301610) (lf 7674593210272011567118) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261111941) (lf 13087719478) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 14362001486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 137999715434528) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312605488510795824) (lf 9076545764274534137878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 1135014319085289502) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 1080947480969461784) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159665246360) (lf 138004548599916) (lf 123159665246360) (lf 123159665246360)) (node (lf 1711436585662906428) (lf 1044949469739221024) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 221203) (lf 1135007172595253302) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 1153049059096592422) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3162479) (lf 140753327669356) (lf 1335443)) (node (lf 1044928033423917192) (lf 123156845821996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 137998104920076) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 1153035863346249742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 909820592747806859) (lf 15033172003) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308936883) (lf 7379409281792660979736) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 1130531060825522212) (lf 123159329734856) (lf 123159329734856)) (node (lf 1153054011731804368) (lf 1107994370051588118) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 47830836371463) (lf 783720897659125804) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813337) (lf 8264925058224903012382) (lf 31339772813337) (lf 31339772813337)) (node (lf 137453853360330) (lf 1130534364192292972) (lf 137453853360330) (lf 137453853360330)) (node (lf 141304157569248) (lf 140753998102560) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 122058542669974) (lf 112163272900684) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592287) (lf 864786791201767470) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (node (lf 3326257) (lf 1071971067906097200) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 1153056758496673872) (lf 13221568645)) (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 138001998004238) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750407) (lf 810737553325326360) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702591025331) (lf 8855211858086892765208) (lf 134702591025331) (lf 134702591025331)) (node (lf 1613973) (lf 140754334040102) (lf 1613973) (lf 1613973)) (node (lf 139104664576181) (lf 108862657298464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 7674512142180183867400) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 1153022670682914852) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 35738221944865) (lf 9298077846437966217268) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040927463) (lf 1107962482066194444) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 9076680890955053170744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 12885540928) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1130537656821645332) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 8707908119275567382548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 774708756708950046) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 7084369463003828371480) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650887) (lf 1130533261190987832) (lf 16577650887) (lf 16577650887)) (node (lf 1112522164304265398) (lf 17180262432) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 900827139937992756) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 918839888374759488) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827427) (lf 1062924286098145288) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 9076861023945032040484) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 94568603549726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 918839882334961728) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 747675606019473422) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244369) (lf 9076897063737167347768) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1044949476047650896) (lf 1106053)) (node (lf 101716168335525) (lf 14362673238) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 138001997955080) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478765) (lf 1071934784022118414) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 13422362691) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446957) (lf 123159664394326) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 16845946912) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 1107967979624464406) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12147957909) (lf 98967322124340) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 17181925574) (lf 761883) (lf 761883)) (node (lf 1153060609606975676) (lf 140751447654432) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1212556) (lf 105564055650368) (lf 1212556) (lf 1212556)) (node (lf 12953559213) (lf 9298059827641410191404) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1153022668803866632) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 108863999639600) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3375473) (lf 140753998758006) (lf 872488965)) (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1130517865075179532) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091597) (lf 1153052356020912142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1207006482449645572) (lf 16107044899) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8929043885775664726162) (lf 9297870665461944008728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080987069898653896) (lf 1130538757407031332) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 9076734915458884042774) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 878307491996762156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 819741998834958366) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 140754334613612) (lf 1826911) (lf 1826911)) (node (lf 1157563658807279808) (lf 828752495148138532) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 53328528793625) (lf 1135019269370642508) (lf 53328528793625) (lf 53328528793625)) (node (lf 516151) (lf 8855337970971087274030) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 1153035862943596552) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 1071984262045827120) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 1153052362060709992) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 131953475846196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1130534357884059662) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 8707691946493453205524) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863866925062) (lf 900827138058944536) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859493557) (lf 7379481339386699038744) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 138002668585008) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1107975676205760544) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026205551489900690) (lf 864786796906020910) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7084382990303170461848) (lf 1080958479844114476) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401457348688) (lf 6789077433839769534472) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 1044943976207810596) (lf 3293449) (lf 3293449))) (node (node (lf 10773132750418740527108) (lf 95667712540696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568160) (lf 8265006136212335362102) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577847527) (lf 9002749775282748817420) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1107994372333289528) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 138551351017536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1130494776001740822) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 828744798566613014) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 819744752982736926) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 9297978751853001097240) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 140749836845088) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 963869282075697204) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 1080973873006903368) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 738665108900970504) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 140748628820006) (lf 3359007) (lf 3359007))) (node (node (lf 10846928735012479320070) (lf 105563719991326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 8855355999663247949896) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461640) (lf 1071934784021987342) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359063) (lf 1044943978355294276) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1107999870830952528) (lf 1597573)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 68726792233005) (lf 8781478919489890746382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154988) (lf 138553498501216) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192781) (lf 138004682096672) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 9076626829067826954262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 109962438402120) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 6641602572536254922782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130537660848177232) (lf 680011) (lf 680011)) (node (lf 210014640652350) (lf 1071986461069115424) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 7527082325669036064814) (lf 1548469) (lf 1548469)) (node (lf 7852630117) (lf 9076680864566774104072) (lf 7852630117) (lf 7852630117)) (node (lf 3391789) (lf 108864805044272) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 1153049061915164752) (lf 2483134469)) (node (lf 15772000427) (lf 11677581358) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 1130537656284774412) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590573) (lf 1153003977911222292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 16912769148) (lf 11610988677) (lf 11610988677)) (node (lf 31339638464533) (lf 864783497632940056) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1130511269750145062) (lf 1728659) (lf 1728659)) (node (lf 16309182643) (lf 1153049058022850582) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301511) (lf 918828892922937388) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 900806792127774750) (lf 4362543129) (lf 4362543129)) (node (lf 6510338079) (lf 140754334629998) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 1044925280483147812) (lf 3219847) (lf 3219847))) (node (node (lf 1297089471455674392) (lf 138549404860494) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12953575607) (lf 1135002771931119662) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 9003074032256896827400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227961) (lf 140753326932016) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1153056760375722092) (lf 1006706695)) (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 1153029266679037972) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 963853888912908312) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 8264925054926368129048) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540295949585891350) (lf 138005084799024) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 974935) (lf 1071947978161569824) (lf 974935) (lf 974935))) (node (node (lf 18143619768341) (lf 1008901980485607470) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845361676440) (lf 918829992770109486) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401323032608) (lf 8559964864919107715080) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244301) (lf 1107994370991112228) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 109961363914776) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 918834384776822838) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 6051207674188580175886) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 8781587028970692018232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 123158724870216) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697804) (lf 138001998069782) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856913489) (lf 140747554947094) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29138736029701) (lf 900827138461597726) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407855654) (lf 8855301930079440338968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761433) (lf 1130531062973005892) (lf 1761433) (lf 1761433)) (node (lf 206716105719864) (lf 1107993268392067104) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10268893321) (lf 1080962874132160564) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 138549740404814) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 891803994811580424) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1071965574106300454) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150469) (lf 1080976068271784012) (lf 55530505150469) (lf 55530505150469)) (node (lf 1080992019110232232) (lf 738668407435853838) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490135) (lf 140750777516100) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1108013064970485864) (lf 1597575)) (node (lf 128104447385737) (lf 109962706092076) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1130484879725854732) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091627) (lf 140750777073678) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 14362001443) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 6420178589958019465240) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556937) (lf 137999715532836) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107210014928) (lf 9076680872263355498518) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47830836387863) (lf 123156577935456) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 6641611579735509680158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 141304224686305) (lf 1108016358136594464) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 86441664369572064459407374) (lf 918844286085726280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2072765) (lf 7896026214343152943150) (lf 2072765) (lf 2072765)) (node (lf 7852564517) (lf 1062958372838277128) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 127556637229104) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 1153051260938453072) (lf 4630814725)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 1130493675953225742) (lf 14027399305) (lf 14027399305)) (node (lf 8855504637150434525356) (lf 1107966880112705556) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 711652308504789016) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 6420241640352802766872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728709) (lf 1130533259983028262) (lf 1728709) (lf 1728709)) (node (lf 8389566565) (lf 1153052356557783062) (lf 8389566565) (lf 8389566565))) (node (node (lf 118208171532435) (lf 1080958479508570156) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1080950779504345118) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 5534689829625983565832) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 140748494602276) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 1080987063388209219) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 1153052355618258952) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 140753863868464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 131953610063926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 138001998053396) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 1107994369917370388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95668115988618) (lf 1134996726496591896) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002839869819446395028) (lf 7084360455804573614104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650899) (lf 1130511270958104632) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 114354578391072) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188951) (lf 864790095440904244) (lf 31338296188951) (lf 31338296188951)) (node (lf 516147) (lf 900818892795478068) (lf 516147) (lf 516147)) (node (lf 140752589668560) (lf 1153003977105915912) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 123155503644696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1135007169977630774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161895) (lf 8781325797102559870990) (lf 7584161895) (lf 7584161895)) (node (lf 3359055) (lf 1153049060304551992) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989884648439812) (lf 12080930868) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 117661435084876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407095882) (lf 1130534358420930582) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 62129722695729) (lf 1153011674626949142) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 963877533244899358) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 7896125281440327368728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843401) (lf 1130538759554515012) (lf 1843401) (lf 1843401)) (node (lf 2056427) (lf 129755660517408) (lf 2056427) (lf 2056427))) (node (node (lf 12416393365) (lf 963870381587324982) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 140746615554056) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9002947947960004640806) (lf 3195173) (lf 3195173))) (node (node (lf 100616656707719) (lf 11544100908) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 1130480481410842632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091)) (node (lf 3375457) (lf 9002947964452679057476) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 1153049061109858372) (lf 155659)) (node (lf 8486285992611741450374) (lf 13423149128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 137997836484616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 1153012773601722382) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622125) (lf 15033172046) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 137999849668640) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 1153012774138593302) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147957909) (lf 94569275613228) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 1134990677303214104) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 138004682817646) (lf 778333) (lf 778333)) (node (lf 1711436585126035516) (lf 1071971067906097184) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 221195) (lf 1135014320695902262) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 9076861025044543668262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3211631) (lf 1099009164250611822) (lf 1597587)) (node (lf 1044936279962468488) (lf 131952938975276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027399367) (lf 1130504670935449612) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091621) (lf 8707908115977032499214) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7526983234382605828120) (lf 12282388627) (lf 12282388627)) (node (lf 131955422757064) (lf 1130533259848810532) (lf 131955422757064) (lf 131955422757064)) (node (lf 1153054011597586640) (lf 140750777139222) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1130537662727225452) (lf 6510321741) (lf 6510321741)) (node (lf 141304157569216) (lf 747687701318516772) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 122058542669966) (lf 1080976071694614604) (lf 122058542669966) (lf 122058542669966)) (node (lf 532543) (lf 9298023799943902789678) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 1098992666072973360) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 8781713156148537688168) (lf 10000375941)) (node (lf 59926403915789) (lf 12080234548) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1130517865209397262) (lf 15772262603) (lf 15772262603)) (node (lf 7584211051) (lf 828743699055116308) (lf 7584211051) (lf 7584211051))) (node (node (lf 43432789794823) (lf 819744752580083736) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322573477) (lf 6641611576436974796824) (lf 134702322573477) (lf 134702322573477)) (node (lf 2007189) (lf 138001057775664) (lf 2007189) (lf 2007189)) (node (lf 16980549861) (lf 936838887815544864) (lf 16980549861) (lf 16980549861))) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 819749701456150572) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 8707529810309797806088) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 891820489365291044) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 1135006070466002996) (lf 35737953509409) (lf 35737953509409)) (node (lf 16577798375) (lf 140746883858444) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 1153029269094957112) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 117660629778496) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 140754333892628) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268718) (lf 1153049057888632852) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10134659219) (lf 783715955963707422) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 1130534360702631992) (lf 14430036119) (lf 14430036119)) (node (lf 135805122822326) (lf 936849882931986464) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338296188937) (lf 918833290969448500) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564861) (lf 918844286421270600) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 1071931485487104008) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 1153052357497307172) (lf 3424537) (lf 3424537))) (node (node (lf 8412526037914533249156) (lf 95668115193886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 7896125303430559924288) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 78068547059726) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342673) (lf 1153055657374416952) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1062963874557165648) (lf 1138821)) (node (lf 92919941079177) (lf 15033761888) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035937878814244998) (lf 1130517864806744072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930637) (lf 1107963581577953294) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7379454317793297612932) (lf 13423370312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430828) (lf 131955757547606) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 62128917192783) (lf 138002668584992) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363561) (lf 140747555078166) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925125) (lf 107214464679988) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 9298239960631389061144) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 1130531063778312272) (lf 778323) (lf 778323)) (node (lf 1153060609606910140) (lf 1071984262045827104) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1540244) (lf 105558351306816) (lf 1540244) (lf 1540244)) (node (lf 1581245) (lf 7896125292435443646508) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 891820487486242824) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1098979471933243440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 105564793733166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 1130531059214909452) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091565) (lf 675621310113693716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887797121270128132100) (lf 16107462768) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 783718704340123672) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 140754334023716) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 1153035863883120662) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279848181766) (lf 900814494413422636) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 9297978755151535980574) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338135) (lf 1130537662861443182) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 882795691481890852) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 117660831105102) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 7896125293534955274286) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1071986461069115440) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1153056760107286632) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 138550545711156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 140754333843470) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584210991) (lf 1153022669609173012) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105864873598986) (lf 918817891968114712) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101716973625493) (lf 7527055291976643887128) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540295950055694418) (lf 138004279394352) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2023543) (lf 140748494503968) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 918829992434565166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495992472) (lf 819750800967778350) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348640) (lf 7231799291609604079624) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326217) (lf 1062958374717325348) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 98966247473176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779502624) (lf 9298023804341949300790) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911047) (lf 1098955282677366796) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 140750777417784) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 1376419) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 112163608428616) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 137998776008726) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 936831191234117654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 864780749256523806) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 7379562404179991855128) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 140754334187576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815033) (lf 108864805044256) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1008905283517022260) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1135017068535447624) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 891802895299936264) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 7674674288259443916838) (lf 3408159) (lf 3408159))) (node (node (lf 10847144912193109418018) (lf 109961766567966) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 1080973869248528456) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461608) (lf 1107963581577822222) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408215) (lf 1062958376864809028) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 140751448621136) (lf 1138823)) (node (lf 128104447402121) (lf 98967589650476) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 1130537656016338952) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623630630988) (lf 891820487888896014) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2885804043) (lf 639011) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 138005219033120) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 1153022669743390742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044108140563) (lf 112163273637964) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651925158) (lf 6715389548831227346974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 1130538760359821392) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640521278) (lf 1099008059235991584) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18144022421519) (lf 1080969471201927232) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1153029265873731592) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 936856480001851440) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 8781713142954398154832) (lf 4630618117)) (node (lf 11745452171) (lf 117659421818926) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 1130538755796418572) (lf 13490495625) (lf 13490495625)) (node (lf 139104127393965) (lf 828743699054985236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472325) (lf 16912449603) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864357) (lf 900812294651969560) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 138001998200870) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 9076861016248450646038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985504407) (lf 918841537910636588) (lf 100615985504407) (lf 100615985504407)) (node (lf 11511056563710617616408) (lf 7896125284738862252062) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6376054863) (lf 1130538762775740532) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 1062939679261065252) (lf 3260675) (lf 3260675))) (node (node (lf 1297089473536073752) (lf 138551552344142) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 12953575599) (lf 8855446057362144362542) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 9076861008551869251592) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 1108016358136594480) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 9076897093423981297774) (lf 1543577607)) (node (lf 1062952877763674276) (lf 12214452278) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 81367081902100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61029808201775) (lf 936857584076980244) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 783713206178758790) (lf 963877532842246168) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 8855220865286147522584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540295950055694358) (lf 135247849455643) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 974903) (lf 1107976775717404704) (lf 974903) (lf 974903))) (node (node (lf 13745439023113) (lf 1080959579020197934) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 1080959579355742254) (lf 516157) (lf 516157)) (node (lf 15101321425) (lf 8707538817509052563464) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 140750777253924) (lf 3162383) (lf 3162383))) (node (node (lf 95119098552453) (lf 112160387203096) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 7896125297933001785398) (lf 141300197728441) (lf 141300197728441)) (node (lf 15503777959) (lf 6124994650483552600078) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 9002947957855609290808) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852209159) (lf 11677319203) (lf 40133852209159) (lf 40133852209159)) (node (lf 131404458746023) (lf 131954818023496) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062962225558880396) (lf 1130517865746268182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 738672805482364950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182836929063844724740) (lf 918823944785068062) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255881) (lf 1130533261996294212) (lf 15101255881) (lf 15101255881)) (node (lf 206715971502136) (lf 140750642249760) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416393367) (lf 1135006073083625524) (lf 12416393367) (lf 12416393367)) (node (lf 2056371) (lf 6641611587432091074604) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 828737101985349640) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 140750777270310) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 123155906297886) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512800755778) (lf 9298122895628379537484) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1080992018976014504) (lf 6789140487533087719438) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539287) (lf 8560226106682844512324) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 140753059233896) (lf 1204363)) (node (lf 128105521160329) (lf 112161729380396) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 137998104789004) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 8707800029585975410702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 6641539518842936737816) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178579145) (lf 1130504672546062372) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837160) (lf 1153029266813255702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447000599) (lf 138549740724348) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (node (lf 141304224686273) (lf 140753461166112) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 105014031999119) (lf 918844288233209928) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 8855256906177794457646) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1098987169857306632) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 17181491248) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9076870055333542608976) (lf 9463472261)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 1130494775464869902) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368015970476) (lf 140747420729364) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750411) (lf 92369916723224) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 7084324427007554584600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2007251) (lf 1130534359494672422) (lf 2007251) (lf 2007251)) (node (lf 8389566517) (lf 1153055655092715542) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 1080971124496269356) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719529) (lf 1134993975838097438) (lf 106115288719529) (lf 106115288719529)) (node (lf 6375989279) (lf 666607513789169672) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 891813892295426084) (lf 3416479) (lf 3416479))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7527172400960118521908) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 1153055654153191432) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 891820490707468344) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 1130531059751780372) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192058031) (lf 140750777122836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95668115988614) (lf 1134990677303123992) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 7379508360984463310872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 138001998348344) (lf 14430134423) (lf 14430134423)) (node (lf 135805928259798) (lf 130849266073632) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 864790088998453300) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 864791195288076342) (lf 516139) (lf 516139)) (node (lf 843877) (lf 828737101985218568) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 8265105215404137693238) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161865) (lf 9076473702282449567758) (lf 7584161865) (lf 7584161865)) (node (lf 3457359) (lf 9076861034940148318264) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205143286557491204) (lf 12080144436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 123158993305676) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423588720623630) (lf 1130537656955863062) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 62129722499121) (lf 747680004737122326) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147925139) (lf 1008895937332641822) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957911) (lf 8265060162915189489688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843353) (lf 140754334285892) (lf 1843353) (lf 1843353)) (node (lf 2072701) (lf 130855172161568) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 963877534855512118) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 9297942734051098345516) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 9076734924254977064998) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 11678318638) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 1130481580922486792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 8560027918612425900046) (lf 15906726059) (lf 15906726059)) (node (lf 3408225) (lf 9076734940747651481668) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286731) (lf 3539297) (lf 9076861041537218084932) (lf 286731)) (node (lf 8486322021408760414342) (lf 13691584588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 1130504670667014152) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712109) (lf 828740400520232974) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 756688309476966532) (lf 12885450816) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688749) (lf 16107044942) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 16844718112) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107241) (lf 936831191234248726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253525) (lf 107213927809068) (lf 1253525) (lf 1253525)) (node (lf 135802102669463) (lf 8855401009271242670104) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 138005085470836) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 1098992666072973344) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684796045) (lf 918839882200670272) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 7527172396562072010796) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 8781478916191355863048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 1153052357631524902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 140753461887086) (lf 7158066364012550996100)) (node (lf 1044936279962452104) (lf 138550008840236) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107132035271) (lf 1130511268005314572) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823949) (lf 1153049057485979662) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217674757) (lf 15033172035) (lf 42334217674757) (lf 42334217674757)) (node (lf 16308953267) (lf 711652309242986520) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430988) (lf 1130534359360454692) (lf 131956429430988) (lf 131956429430988)) (node (lf 7986913395) (lf 8707800033984021921814) (lf 7986913395) (lf 7986913395))) (node (node (lf 84022336846697872777953286) (lf 819749701120606252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 7527082316872943042590) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1108015258624950299) (lf 8389402717) (lf 8389402717)) (node (lf 141304157438144) (lf 891803996690628644) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552427150) (lf 1080976073842098252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228309039) (lf 7527172397661583638574) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 1107999865461932080) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 9076861061328427384936) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 117659824472116) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 1130531059349127182) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 140747420860436) (lf 7584211047) (lf 7584211047))) (node (node (lf 43433863667727) (lf 864774695835664408) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 6715398552731947221016) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443285653) (lf 138001863180336) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 1071946878649925664) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6715326495144419672198) (lf 819750794189783086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973658265) (lf 900814494748966956) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843297) (lf 1153002877594271752) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338053) (lf 11275534360) (lf 29140078338053) (lf 29140078338053)) (node (lf 96716463925156082222497824) (lf 9298167918430513791028) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257863) (lf 738667307924226060) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 936857586492899384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 137998775877654) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436235950) (lf 9076861015148939018260) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013707411) (lf 810737553727979550) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 819738700300075032) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 1130537659237564472) (lf 16577650839) (lf 16577650839)) (node (lf 1112522164304265398) (lf 1062950674377408544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330428900450345598996) (lf 98966985883700) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548467) (lf 109962437705800) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1107960283042938888) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 936839987327270950) (lf 3490073) (lf 3490073))) (node (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1080969471202017344) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 108861180870670) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277139) (lf 1153056756886061112) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1071971073811923024) (lf 1204357)) (node (lf 128104447402149) (lf 16107503728) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 1130531058946473992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 140747018207246) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812294652502150) (lf 13691543628) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369155862660497452) (lf 138552827412566) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 53331750395977) (lf 138004279394336) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 7674674279463350894614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220741) (lf 100066833752118) (lf 1220741) (lf 1220741)) (node (lf 135802505322663) (lf 92369580572702) (lf 135802505322663) (lf 135802505322663)) (node (lf 778315) (lf 1130533262801600592) (lf 778315) (lf 778315)) (node (lf 1139548161054703804) (lf 1108013059601661984) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1540236) (lf 963875884313002048) (lf 1540236) (lf 1540236)) (node (lf 16980123837) (lf 8855355984270085161004) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1107986671322202160) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1130533258238197772) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 6789077440436839301140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 16107044931) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579237) (lf 810740302104395800) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761491) (lf 137999849750566) (lf 1761491) (lf 1761491)) (node (lf 16577880275) (lf 8707908120375079010326) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279781031942) (lf 900814488306475052) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 7527136360068471586846) (lf 4362543157) (lf 4362543157)) (node (lf 6510338127) (lf 1108016358136594459) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 108862657396772) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 123151745400899) (lf 53330676293657) (lf 53330676293657)) (node (lf 516143) (lf 9298077843139431333934) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 9076842994153359736840) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 1099008059235991600) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 9076870070726705397868) (lf 13221798021)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1130485979774369812) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 891820488291549204) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873598982) (lf 918841536568459288) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 783709903281045528) (lf 134702591025317) (lf 134702591025317)) (node (lf 1540282755446358038) (lf 138004547862576) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 974963) (lf 91262686642208) (lf 974963) (lf 974963))) (node (node (lf 7896026205551489900678) (lf 107214061289518) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 833265998702641304) (lf 864786797241565230) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738600452128) (lf 891795198718427144) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391755) (lf 1071965573972082724) (lf 3391755) (lf 3391755))) (node (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238511067168) (lf 7527172402059630149686) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040911015) (lf 140750777057292) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 8560226100085774745656) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 1597608) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 13422411848) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062963875027697860) (lf 1130504671606538262) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856946257) (lf 1062931982679539734) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 945853788350218387) (lf 864777994370547742) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633159703) (lf 7527136356769936703512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843415) (lf 138001998446660) (lf 1843415) (lf 1843415)) (node (lf 7852597305) (lf 936856480001851424) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893333) (lf 1008905279020490804) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 1080976072030158924) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 7674584199774221926408) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 936857585284939814) (lf 3440927) (lf 3440927))) (node (node (lf 10847144907794593103878) (lf 112160789856286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 9298122893429356281928) (lf 1728707) (lf 1728707)) (node (lf 8855486620552901755048) (lf 140747018076174) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424599) (lf 1098987173883838532) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1062977068696698984) (lf 1204359)) (node (lf 101716168319113) (lf 100067101294636) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016824881924623630630956) (lf 936857583674327054) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80396297311661228071944203) (lf 639043) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3691421747) (lf 756691609017630744) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540220488) (lf 17181925408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419347153) (lf 891820488425766934) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 17044108140551) (lf 11275624526) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925142) (lf 7527046288075924013086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 140754334384208) (lf 1827027) (lf 1827027)) (node (lf 210014103650366) (lf 1108015258624950304) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572614550798358) (lf 1135012670153392192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548461) (lf 7379517380278345973806) (lf 1548461) (lf 1548461)) (node (lf 7315693605) (lf 936857583271673864) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 140750642249776) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 9003074071839315427408) (lf 2483200005)) (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 140754333827084) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167116) (lf 936830091722489876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758734477) (lf 16913031292) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864341) (lf 92369177919512) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1153051257046138902) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 107213927071788) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 9298077834343338311710) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 140754334679156) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1098968476816900132) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 1135024764781297750) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 7084369478396991160372) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1153051256106614792) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 140753461166128) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 1153056760509939822) (lf 2617319431)) (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 137998641790996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 1044943975134068756) (lf 7449731119) (lf 7449731119))) (node (node (lf 86871016292486) (lf 1008889885857701912) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424759972) (lf 9297942723055982067736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 138005219033136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 140748628738080) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 1135002774548742190) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 819754099502661684) (lf 499763) (lf 499763)) (node (lf 17248821471) (lf 8781325793804024987656) (lf 17248821471) (lf 17248821471)) (node (lf 3244303) (lf 8560226089090658467876) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 10201186328) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 963870381587415094) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266164902) (lf 675618012652552206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 9076734934150581715000) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1188963496369373188) (lf 11678277678) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 138551887888456) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027648652) (lf 1130531059885998102) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856716849) (lf 891802896239460374) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243022085866012676) (lf 89620801503262) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104703966975552176150) (lf 8855337958876459368472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101255833) (lf 1130534361507938372) (lf 15101255833) (lf 15101255833)) (node (lf 2072827) (lf 114362497499168) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 864791188510081078) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 7084333445201925619756) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 108860778348552) (lf 1990887) (lf 1990887)) (node (lf 3244321) (lf 8707800042780114944038) (lf 3244321) (lf 3244321))) (node (node (lf 96218610196615) (lf 131951999451166) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953832472922519257092) (lf 1135024762163740750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449976939) (lf 7231862345302922264590) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1099008064738984044) (lf 1335435)) (node (lf 828755251310133384) (lf 11543363628) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512069) (lf 1130493675819008012) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873069) (lf 8781587005880947834894) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 6715326495137909162008) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 1130511269615927332) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 936857584211197974) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650327059) (lf 138551552704636) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 7527055295275178770462) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 1108019656671526944) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 104464276177038) (lf 1080973872671359048) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 1107994369112064008) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 1044949469739221040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 1153052360450097232) (lf 10000343173)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 137998239137806) (lf 15638012041) (lf 15638012041)) (node (lf 9298226494919463764140) (lf 738671705970737172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789794827) (lf 774708756306296856) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 7527046284777389129752) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728661) (lf 1130537658029604902) (lf 1728661) (lf 1728661)) (node (lf 7852564533) (lf 1153056754604359702) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488007) (lf 1135001675037114412) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 9298167906335885885470) (lf 106115288719513) (lf 106115288719513)) (node (lf 778271) (lf 666607514862911496) (lf 778271) (lf 778271)) (node (lf 3449251) (lf 7674674287159932289060) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 1135030259721961539) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1153056753664835592) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 7674728341350577111096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 10939990040) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 109964048269376) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1130533258775068692) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 8707800032884510294036) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 783713206178758790) (lf 1135014318682636312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 810731501045317656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038151) (lf 1130517868027969592) (lf 14967038151) (lf 14967038151)) (node (lf 135805928259766) (lf 134148203610144) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 878307492533633076) (lf 18143619751945) (lf 18143619751945)) (node (lf 516123) (lf 900819992307105846) (lf 516123) (lf 516123)) (node (lf 876645) (lf 108860778217480) (lf 876645) (lf 876645)) (node (lf 3162391) (lf 9076734923155465437220) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 138548666662936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922744) (lf 9298167919530025418806) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282160193960349040712) (lf 1153003977508569102) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490127) (lf 9076870042139403075640) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188989885655097350) (lf 13087703092) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1071961176664260750) (lf 131955086458956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644900102929465358) (lf 1130538756467507222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 891803995751104534) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220755) (lf 1134996726899245086) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 8855355973274968883224) (lf 105015777091751) (lf 105015777091751)) (node (lf 1646745) (lf 138002669551696) (lf 1646745) (lf 1646745)) (node (lf 1711436585663037532) (lf 135253218738208) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 1008906383028650038) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 7379508371979579588652) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 891813890416377864) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1153035864956862502) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 12080971828) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 1130485978969063432) (lf 13758963909) (lf 13758963909)) (node (lf 16040943819) (lf 9002749776382260445198) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 1153035866970128452) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p35474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee03890fa829f138c204414b829e005c0a54641837a011c0ef463d8c8215b431e4795905e1e528eac22b04d5474e2d881e6a3a303bc01351cf8d521b2a8e6c3652397150c0d2420987760ef410451c987720c4a8e3c0e5029147162b5856d0cc146ee3dd881a8f2746ec3c941cf836e00cc12281cea387044416c51c1813203628dfc09901a946f604c80b88dcb1bdc39346e18dc215dc3724f9f9f423e8c3368f9ea377211c42a50ada15a148a07fc0ff031946e61da910c8f7321741b187c90f7146de17a88570f6320e43d851b5898e06328d9c56b0cc146c61da8660a35f026406b4231838208c401351ad8b86197a8d5c2e703e146a61da83d6a34f00642c351a587d210140068448a347173432f51a1853e0de28cfc1bf0b9e161a8cec1b902b20bbc03b919b83e246668488744a32f08442e78063040945fe2e7917ea32b01ec3bdc77b232721043a347a190621e828c8c5df03de463e84888128f3b20fc3ce518d802e007406b518b99a646263748cd6a30f344c8c2c6e91a29460e20d8c0aa30308bc13c4c6399ce0acc631517f8d12197a8b4c5870df21abc29142c38b4e1a243838637058611b48b48638a2fb10cc2f5517b8b8617b2422c3a107911cf6422873d0ffa153241bc8490de21cfe39f8836a2f30f8c1fc517785ce2d7a8b9c1b7039d38be0af815902ca38ba8b8c2790cc545be4ec89cf024a2712355c5c30bd50b0e34485a70e0e18e431b87070d121c8c2ab87250716169c16184710a42037486b9081219608bc8b742c38716169c232824f0d561b2c25e852306e20f5c161906d218e0b441bc84fb011e17cc8bb917122e633c46068419140945ce8b98cc7082a28128bbcc8d190e3224647867f22eb105453a51738cfe283a8b8cd0d181e33cc62e815f082e274a8b7c6cb05860de28b6c3e30b1e10541fc516b8ea61df28b4c7250716037486b9081219608bc36582cf04a5459e1598591006e07428b2c22f013e03528b1c6c90e151156221852508a945862a281a6a12b0eec84a47338e6615328afc3ff08e145760c083a90232065a8adc181075a031c0cc51598d8a1b042c351578da61c428aac3870c261c128a9c54f0e670f341f0c803100a1f121efc1bd008216bc167821703c902461f0836507bd023e048800b011d1cc600487330e6145462ff8448a29f027422f80b889d313a4291514780de451a8a6c54f22971c5c8a4d0730ff51d9641c8764a28f0fac27585d1082117be2d2820f0bdd45160df83030426081a8a1c591039d44961f59124a283138c207513f854e0de289ec29f062944ae1f5912aa2770fa40de804f004d44e62578522a26f10848935135845e094a3adc8410eb5208e41f88229897312c29151338b62013c20247d18ff21f42898c8410ef544be35486e2a25b0c84557512b89ca10942055129884e449e2e3911ca24b1394212840ea247039c1bc478389c61b8a39dc73b0f05448605080d6a23f0fac205511d87d6103288cc5cd0baa09ea888c3eb22311dae888876aa11b190c13f47718e821dc23eed08d0fb9446e2fc865ea23317542065117837e082288ac0e5028d444e1cb83d0a223214c3fd510f821e03fc013410981f60424013510d845e09fa885c3eb0821442687a854ea20f0fac2ea8410a20b06fc2ea8208a2070e341ee51018f9e1d4e4188752a1ff0e3c1ee47db90a61f6a3aec8290eb9207e418881e8e1b1bdc38650fd90821f3287dc5d5040d43e640f88310f9d1fae42987ea8e831d043ee50f7908e1e4a87ad07d0ff91fce40287f28fdf1cfc3f750f3871a063a878c7d10ff21e02877c38b217943b611790b2a1d71f344208814a1d30a2451750e78736063a872c6bd070a1c0a871c3890be943861c683d6a1bf17e431c50dd90561a0a355c6f90d56148a86dc22f04f543662e285ea8beb04440c645f38be615ac2fa50d78aee15f432f50d58ad615b432f50d38a76420a868c5cb0dbd2146342882b90a2214c415482d8e8220b2867d0731085433629d864b0e21432e1c583d6a1930d241eb50c7868a41aa862c31d21870dcc14150c1816a063a85fc1c103860de285dd0bb079542f61178258a177418c38b50678c96419a850d0a114e942e62238522a16f1bdc1cc86350e1d425e1cf9096a16b42741e450b383a60e4412950b187020dfc5c550af81a60692856c0ed03451ea642387a8a1570fb41f78522a1530c9414b82bca14f01bc20650a5853e428e117839106f142861458a1aa13f0cbc35e83c90e02427683e87be95bb0ccc1978adca1370e4c082818ca13329bc06389eca12f0a5c17a5095826a068a849c779212320fc3c246678e2a199683183ce81bb19942ba866681b7036c00a80dc8f8f21741e487438e861f1a847c64d0daa1c4a404c64b0a761b54388472f8e5e20242b4508d905e2162845c717211309ac42c879b905e1e6a843c64d210b14fc38b50838c961c5a840c3b50e491e664298798a0ff0394013507d908e211283dc7bd20f3214c3b550778a7a060432583b10e2e066483ac85b0ee720143b9507390a62142838c3d706ce0c52837c50908fd41b61a1906b87120f5a834c39104a9419e1d2853b0e2e41961e6906390a2214c3de5061816e417e1cb818ea0bb1234297854e8aa70e6c1e8c10703190f3e1e88355079d15462a985050aa1416e193839f079d) (ReplayFast.packedGroup 6 0x3d1c20884c31c8600b41fc8f4910360fac762874b1cf201bc205474b87d601dc3a587f90f1a1f3420785b50ba217547af919d1e511f36206807100d63ca49428dfa882335bc206831108323d1c9158f3e86233d241fc8d6f081a497c721802d06223cfc40d84110996138c2728f5f1cf20554071807d0e961d143e687f9107e244c3c6875f23e604ac79482e121f510466b783f91e92497c72183111e7e00b491084109037015c94581bf1e511f363a387cd0e9910467a483f91ade47dc45e8ab5251601f420887470e9a3d7c3e6c8410f761f3440d8f588823104403e51f79e920fe46b781751cf2015403f87470e9a21043dd87cd103610447af8f59140910462e892731e5206fc18290fa862310349418163082239e403f92691ebe1744188927f23ed49a6376840c862317449398f29037e0c4487d4411881a49a40b1802d00aa01f41f585d124e63ca40388410a4bf3d241fc8d6f24be3cfc94384e51cf247d40bd84f115694a1e92f8f3f02f63d246b7840d250e47d473c806f01ca05341838f5f240313143748f5c9eb3103420f8f591e8e112c1f1858f240149ce20685bb0e961fe43c6927f24e54a2e02b80551e5239e4944c30321f54a1e92f8f3f02f60fe44e352858b76482a92fd25f07f235bc7628165138d4a0604e8522a4bf3d241fc8d6f081a05bc73c925f250249fc941c4e324d14a0602a85b50baa466c794527f80d6442a93ec58f0b6e19d42ef5273a41637ea915c40d0dde48aa90ec5d3243949a63768f5ea3771aa47b0c5d30db90fe620685d904460fe473c806d1e920fac2ea84e508210fe66b791f507f13d6e40c87858ff21d2c03d43f99ade015420685d904461e142098f4907d601c42ea841f1e8e0f8c2c7803100fa1d1c3a688410f761f3440d83f908963d647af84e308213d66206841f1e8e163c20985b90bbe1ba4335867b0cea3d847ae8f591eb6169c2fc87070c6d1e1620685d90f0a088a8a2d1bb0e993d5e33d85de8f0b47e47a4440d9eae3d242e383eb228a104c3c2840d1add429e0bb92688f0b3d5c7a485c707d645142098785214d49c68cc80768f0b1e1493882ef24e63d7a93dc78f0ad21eec408520d8b8e4796209911c8f0b3d247ab87851cf2202e03791e48f0b3d5c798880b0b463d1c018927100ae06e47a4920d00d637ec12f81eb0f0a20fc3a291f500ed499625f8522a41b3d5c938805703723d248a08f5f0b8249ec0f850a7a14e39e2405d2710372015c9398f5f0b8207c43c2883f0e8a1e1c420880b228a104c7ab8f490b8e17ac906927d00de39e403b81551c8613142618f5d1e8e1a9c2cc83e324c949f693881b900ae49cc7af85c103e23d5c7a491e51cf249ee8fa920d0f0a20fc3a2927100ae01da93cc3eb00de13ac20752739eae3d242e383eb24e64512938cf571e92171c1f59145082649c479448258bee19642b488251082202a8eec05d23b949de2e3927587d61036032840ca4e7104c0a7527180e21032932c5691ec21a343499264903b210440e4755907e1d52413c831104d49be121859508a648da936c79d051d49160dc9244a4d705e4934c03f0119499e02180888f6b214c3da8362a41f12cc07751459eae45147a4806b1bf601946b7806f1cf201c4794805100363cc421585c7241e1d2c3fc878d241617040a78f5ea43f171c90f52638372097c03f919903d52b2e5519263159549967ad85f71eb1482e0dc920aa4c70ef40cf52618b3e17e4343863aa4bf39e46fd8ec5032a3cc41e289e1140649761db819e836306541e281b0a4b705e492cc03f0111495e1f585c7085e103292ac1bf21f5494e0b5808ca4a3054c762524f8a8a49361db81a4a49700fc01e818aa4930eec8e55247807a022a922c1ef05221e763ce8784a4870da413c52418be215bc36e523f878a297c528923d87660c4c1b383d6a477172410a8437244548e641f875e8ac7158c2ae923185ca07c2164c3e9009248c2160c2c905820de2040c1b9010148de2fb8618a46b038c09551e58b8e0fac21591e4a4670bf41bc523188da1012917c4630a45487e2d1921ea2830fac2e2842b22810c3e356837886170c2c1878378a45b1314721522b89823d72914c841101615a2913c1bf040d48962e384212447168c2f8522182be3b128d5c1b900ae02062e091aa80ff01fc0008080a43f10842f5521d860a081a90dc6870b86198a90cc687223545167ab91451e91485e1f1803107f5485611b8378a327464c3e65213806247ea908c1b90b820bbc0f851458b8e0fac215840c8e9f17248a240978e9e025a906c031005a4832907c07f00f60554018920d9c86130c7a3519b83720574172919b00fd482e12f81eea41305f404752078372056c172812723b607c2902c51908dd480e2e590d10afa1982900c03107f147fe2e586e70afa19a28fec26103dd47ee1f1859907f547e60389110a3ef014c6fd51f582b23b128f9c2ef23bd47c63fc874aa3df05cc030808c86371744032840e86330c641b6831aa3db00f48de51eb80b2065409451e98b4217c28b3c1b722cd477e0dc91dea3cf06e412f81ef01921d5e3c488310ead4796272840ea3c7003c0058146a3c3002c0a451df8b7601740f8440987d610228eec1b901c6055c17281f10256476e3c591d990521d8a8ebc21d087e023a16fc06b08190b6e16f836705b5)) (q (ReplayFast.packedGroup 6 0x56c565431b86364a346fc431ba51a06cc934812b1cee3d2c7938ec31e9a3cbc2dd81951b92024c41441b3836604ac18d928b1bf10c6e6fc8dfd1bee0c6c2608e010dd237fa0d9c761036648c4933c215011d48c60d98063108e1d840959267246148fe1b2831c83671d840d9808ea47b168c2024f439e9e458c7aa41b383664a343b092691e4e39dc10e8f3d1d863cbc172815b078a273c91e89d09be3130c0c547578a32156a0d9d28d02563c9c9348e771e5e3b0c02c825f105e07bc3c48777246206543ab8489098606cc0a98e40905f16ec7a5476182fa20bc6fa92690ec24a2401e8df1250e37f43768e010ba61b7437786a91bfd37c60be8df51bc2374c6f882e5247e37ca417d28d0ec24a2401e9269105e05f49438e771d863cf4793819505ca27b47a18a50a533067c1dd83bd040120be095817902fa20ba84bc38d031920be73b8f4b1c823b0c79e805901c606544178f2700c627b476285cf212d476e01c91fa9e870eec0cf476182a249a40958f4302f205f494692311bf239dc02c8ec3032a3cf48ed821500c6172491391e905c23d147208f5101c600e415b812701ea1d6c3b051dba51a476a920c5c52481476e73b8df91d8606540be817902a2476a94bc3650319476e02c8e411e7a3c9c07182e51e5e049c12f91db03d54a1634685ea9e873d0c6fc806510824a12943c21500c6022a7a1c179251a4a24934812b02fa130427e8ec31cee0b240ca82db250e067c1b283bb076e1c3c37087271e864a542448a5905d23d4a94aca45065e298a949c36507a14a463db87cea0cf0a2c833528f8a8606827a7c4791e9d4a36032911ea5170194420528982f2062a943c9f1091227d2942cdfd02fa13046fa86ef1bfd4a0e22380a2a4f3328429150c587724312939c373063949be2279178a4d3492c8eb40ab8126113c8ce87cf0ea602aa92fd0eb23cd49468c791e6a4633d2c20a8f44a45b43f43af4f4d9e9637e47938f2f10a616ec90390911026177c8f3858b1e8a0b247a6520780b64a12900c5bb03dd479e2c785dea3bf17342074df79bfa10546fb475780b6097c0f78757019d475e03091d382e602228cec44f22d9465e2d48404a2fb0ee418a51638d1a17ca355d0d50d55455e86b9190a29b1c8404851438b86446a857c393031d425e6fc8f4f08f229ba7abc5cf0409390e01c875e90a73cbc33f8f4a908f175420748418b8e103a41fc0bd0e6120e602a919c9063017c88e482f8b76481a414c05b23cd20462dd914c901f162c7ab42c38bf20b0a406c3e91c852016338926e9007015c905456380ba158a3fcc1b722851fde37b91628fd314dc8ab4455890a11523f3c5a322f906660c08198839b06dc0e641cb836e072a0e8c1b703a10fd61f183f487ef0f8c1fb43fd87c60ff23f1c321212d066e0c0819a832f06040cb41f3837207ca0f5c1b903d507be0dc81ee83db06e40f647c9877a42ba3bac7c90ee91da63e487688fbf201440147d9900a1f7a3ddc8050fb11d9e40287668e731eec39c47a38f761e8a3a6c7bb0e991cde3fc87368eb31fe43ac47d7905e1f5a3d5c8390f551456423851486c7211c1b14097908e025a3eac8470fa91eb642987ac8e6b20a439a47b790621f8a3bbc8310eed0a76420829c8ea321043a8472d907e1cb22b4c8110ad11e9640785688f2320342b445158fee1452256c7e909591cd63f384ac86c71edc1b1429d8f4a0a72116c7910459002639a80088e5b1cb400447378e6e002239cc7390011456e2e68408a2a305f48eb431b87d60c6a16fc3eb05bd08260df8208a26706f48e9512b837e465a0e7c597039d44961f69150a20b14f48ad50cb876a432a7afc06f22553d7603791248bdf17242f746b58df21ad211cc1c1047108160df8204840706fc101444987da11220f3c1bd03cd07960de81e483c306f40f041e3837a078a100c1bf0401180e37d86028e171bdc385440f87d6103a155c1c30555077e0de81de8e1f1bdc387440587d210127a4c5d124f11d3e036874e9e5301c48824e7987d244ca721c46908091d8e1b9836f0629102e1a7838906a104ae0958f48862304c4013412b862204ac12dc06107d610b4272840a84af095c1b4825a82570c4409580631e921754216911c881b108c88e412b9cf23ca4188840d1e9247f47af812b0dd23d74928922c82570c4402e8f4923fa3d7c177840d23be1e2c4148763246204ac07192011c8548c6188842d00ca0fac265840aa45710b4910c065243b173488e51fd885a0fac271831aa14b17e431b42c98b520b22137c3b92149081e1088063037e465c2e7826f04ea081a6b7c063042235ba54bc195152d1e3e3dd878ea3ef111c2394207840e47d617d8378a323172c36e514d8372098433a9190a1f7463c2ef4f59808610d48f74f478142036279fc53122993cc600680d89d8b06fc104819e9bf70c141a84d6f837e48720a7c5d1029d2ad615680f487f70f8c2c783fa922701bc883481b80e2441a3e6c1b904ce07ba3afc3e307f507c60dc81f08e9706e42dd923086230c447984411837e4a221fcc1b923f90c467a483f91ade103418884191e8e10443a584cb09c613947af8e7923ea206c2618e43005a038c762840d0b72467403b8f290e8a06fc87d883f05c21d7c095474b9ade103418884191e8e130c72192211ade0c44209840d0832) (q (ReplayFast.packedGroup 6 0x105c76242099f62413c00392ad207201ac1f5843f1b6a01ec3a387450e9243f484887a107f23e140df86471ba202640228209004e349e0728eb48c8f191c025804d1ec649bc80346479a52449c210900724de3d8c126c20f1e990826089904f1f620fe47c281bf000e01ac2e383eb013201141269117040a009c1528213062e082406f43f98b7e0fe2126cfb1209e001c95690390cee34a412e8291077e3c5c1e28fdd049a09cc95b424d830e011404c806b07d642fc01380e701f203f41bc826d063a0d32003cfb1209e10fc6da8e2904c6001c7ee864721221d541268f850e9e3ad46e984792072408403891288c8f001c7ee8561087e36d402987450c8e01da401d2a92041191e810843f1b6a202c9514561887e36d4014802f005a3d8c73382e384321694157c2cd03c9001e21f8db5000e00c401690070986399a14ec071226d001e0039020849b16fc40140cd856a4afa003cfb1209e349c131843f1b6a4ae40298e010e8e1d143a487a1258a1d5406680cb000e001404a824d08564244323920b254a3e12126d131051e0a441bf83c5078214fc38a885510b643dc1b18773049a0abc0cb81d105c6158414e52c5a09e11e4962842720714ae621f8db51f62413c13180530056024c70087450eaa032c23c92c5257240e2700c43f1b6a01dc0ae8e00a58b10fc6da8fb100a6413c96290211d6a449c0ae807100ee3e143a285bf2122200a962d021258701bc89352c18b3a45e2956c5c725594afe2cd81d0a4df16749374603888a180a95ec29f062d4aee20985f2a573109c81052b79f0a16fc0f752b582ca3c5a959c5a3086617c2958d19903dd37de6fb9020a55f057c78b52ad884e0b7a955c5c7085617c2954c43f1b6a0554953c80b1d6937de8949039089e37da952c071224d4a8e7938eb4a53f17541024f2782b23c5a21fcf27007a10fc7ee817d204201942168088a457018c0464f27a53e3c9c21f8fdd04223e147d8922b1d6a017410e90470b76085c7b18dd1006608fc3fc87792122482c714805f03de09740be8f319e620222793c43f1fba05f479390390876023a793c43f1fba05f479392a3253e0232951cdd11f62010c02090071ec6095c11f92a2a4574a7c6e8922b087e48247ee52a38902113c23b8b48a45710fc7ee8fb1042e08741088f63208e3e142c8823f0b764a743be91310f42205488890390cfe177c147841304c2408482784e522b544467af90209c033ad44059020887f10fc8108e011f0a018c823922b207210ec88852a1a2f243ac2ef4e019c023c9e03290209c03411c91590390876496c7339021245640e421d8f271ebe3804946522ba4564a7e2169020a4573ec437790510982401c79384150cfe2ce46e8803d23ce205c3d0922b1ec616bc94f8f85041a078c78b823b078a0a4a94fcfb10dde414426090071e4e105433f8b391ba200f48f38813212206cc94c8e291d6a474e02f91d2a4573c9c7d886ef20a2130480384150cfe479c40a913122ce13147334f27887e411c2db904f2456408221fc43f1e4d374e6e98f16a53b00cc11f9172a5373d4c829529980ba0b940f852898b1a401c2609050a50f16bc0f25285853e0ee418b52678ad6447292fc5a503c549461da906ca4630b340c451bba262467640a85de881b1754206518f807616743af82b30fa61cec0e8510180b6097c2dd92449eaf12144eb4f538b864a127a8c77f0eba03d27a7c59d22e643c43af4f4d8b921694913820503ca09bc0f14f4b8b6207927a2ca7113a6046c4f64f43850a272279ec5b103c53cae02081de9e4f49dc8104ec58986401a73bd13103a1390603292569c03132c8ee8eb49bff0e4c0c64dfd807616442ef881521fa44c48bc9173089608ec8f64df980761d7a0d9c5bb036537de01c83f69beb09dc2e791169bc309dc7ab4b39a4be2b2a57bc0e302ae049a055c0ab15ed17f619f83d6849f093c2fe8df68817153428a87fc819f08dc2c340cd819e000c06643d59e561bb479c431b84c61962165c2631465081e2ba863681570c6c03180ab1bea37846508ec31bf205f41088d6f1ea61ba47a88f550816489c1818e771d8a2ce410382cb07aa0d4a59cc19502563d3c3698b38881702ac6fa8de1063604ac6fc8d6f1ea61ba47a8821102fa3b0c03185cf098a3d3c720840b1cee4a640ca8153154d102e108817d0606102c0c64df99e7a1bb43778f5323763d426fbc09b0471374e02c8dd29beb10b421f8f4a9bc30c6c031910686370c6c57bc0ab085a37e2429c3b707b920be2ca8093006a090c056910122f10c6e0558af7015610fc055841302560c6c2168f4b1e5e214c41791e7231e481a6e9c195019d3726226916c95ef10b4793431b885a0c6a576d0d70dcd2a8e17e814c90530ed41ed47618b9a442a18dc4351e8906ce903867f24a102ae09592690ec206cc18d80ab1ba6023c10a82111bfa37cc33f8df31bea37840ad83c515ee2bb48a6850281570c6c3b092670636018c4238761025620a40468029008600f47a58f4501563722414d2690ec206cc18d882900c6211c1088aa2820304040774aa39e5e2a8c79e4acb806a4672551cec3032a056c1e28aa324ba2bb2414c063108e39da18dc31b251637e43b0812b24d206cc18d882925163d0c18d92690ec206cc5b38829843a4a2c7938f2f1e7a097c73b8ec3032a) (ReplayFast.packedGroup 6 0x411a401ce29087e36d402981b11f0a399c01685611fba058c401483f8e8a48e4848874703724a6417280e30ace07ac41f8af6901b0c641728a50900701dc3a290910f0b482c7d841cb8566072a2b0ce670ac2411c7d881b11f0a10fc6da802d1c52014c00392070f1a47c403b807b02aa106c75a9039204217347ae4561900610fc6da85611ec600b4714805305c6414481085a1000e10ac94d45619f62200c2b045ef88261e122b0ce2903623e1421f8db504321694016805300ee1d1c3a290fd2122482c2ae8567204215840718eb500de449c20984211bed15863ad843f1b6a00b40d88f85037238a40298731012637440238ab503c906c621f8db51c52014c003880d1a4e411c2f78fdd0ac21d3c109922d1d6a41440d88e6702aa0b8c8d28f6285c7166c15c80770ef607420d8cd27208e17bc7ee827503623d8a13ac04b05c506c669390470bde3f741098561101a10fc6da8e2900a606c43c091f1257601ea0d8c007101a349c82385ef1fba48b4828859b0e9e3ad42b0843f1b6a45cc7938d27208e17bc7ee8213036220347d8800715720a1c55682751a4e411c2f78fdd0e9e3ad410981b11c523c5c0cf8a968bdf10fc6da92b51a4e411c21f8db50bde3d8c0178e2900a638043a39131019a41442d090fd101a001c2e7913b0566399c2f58413098e401c323c59d1bf117be6939047101a444400341b19a4e411c4068e29000e173c0a881b1200e441c7ee86471ec610cc2f746478c8e44ea883c5a3241a001a0d8c1511a4e411c406843f1b6a38a40298007006206c4828859922523f748f28f6300ee1d1c89881d10572441a8f2c213234b16948bd5129887e36d401880071c021d1c89880cd23c906c621f8db5006238a40298fb102a2001c2e7880d1a4e411c8d28079225248b47ee87490eee3ad40d88f16a45b1684906c21322f546962d084130bd51ab635682aaa27710fc6da802f00a601dc3a39131019a41442d0913b03a144a6693904702a2203471480070b9e44a48d291e59ec644462d29110a34b10fc6da8053005e01dc3a3913103a2162489dc59d200e17ac2109020a253349c823874f1fba2034003816f1cce0adc15990511ec61684888c20f22f5191e15a82b30c8d441e0bd8e66a0a701b418192269bef1d7c8034d279a4e401c2c780070b9e408403891e5087e36d40188e2900a637da827cb03090a2c22693c0070b9e349c8104ec58ab212a2406c43f1b6a38a4029880d20423b1400385cf1a4f01c46934f518b224a72762c43f1b6a401c20c80310b1e37de03d8913a45a1d1a406c007208e1a34829455f89ca442a26cc03100f910462c885b70cea46ec94e40e180a601ea003d04f000e411c6fb80e123e220642af431b84161042070c4d91d6a0c6c0708dd1209e001c82385b7087e36d4406805100ae3e148108913207219cc59c90071a53139420f8846922717547ae480d863610fc6da80e110191ede015807a89b30c6c21f8db501c23744015805509b247c440c8007208e413c6fb855f8636413c00390470b6e177c8f3928889b33c9c03e431b89b20c6c75a44d9800e411c21f8db50836444481c431b81c2374421f8db50056015418d84979e4e01da18dc43f1b6a001c8238419200e408420d9039082634a43a290910636125c169845b223a15ac2ba91a48637001c823904f00e201ac18d4497a042104c88f431b9f0a44ec71442d389be136429140e1800e411c21f8db501c2104c20d84192072408480384690f6e39e42c4856b0b5a3d8c2618f5d20a200bc7338eb50572055407181299ea20742070c007208e03847b18591209e16dc169812923e2206476242d3a04210fc6da805500ae3ad47c2812f89ca244a094c497087e01ec6da40e1892e10fc6da80e11c52014c03d80e11c5240848278007208e16dc3a291f1104620647d8867523ce177c803855f0b120c6c3db8479207103860978e67008e06f424b902107d6001c823843f1b6a0264035802701c246bc0c982d3220e01f43a29091247244a4265813b02523ad2883c43f1b6a015402b8eb51f0a04ec88342d3887e4abc6da412f887e36d4023902107d606f41698e2900d6026401380e51d6a015424b807b0e8a48e484880e1000e411c8d780d92252064c12e84cb02524804097815d1f0a0b847ee820b24a944a603580d9221609742ea912885a7011c24b8fb1087e36d4029904f000e411c2db867504c601ec3a491f10f42206414791e70bbe08ec803858d22660b4c828513b84ce4802693c41f2239125e8278007208e408421f8db50062401c0178f630b621edc81c8673005a399c2db84c720a2163424b85df08f2206471491f1013201ac03f8f172276056469347b7883a082224bc007208e10fc6da802f1ec600c4803802d1cce131c828858d2042413c2db86730bbe205c3db84970896107c73c5129a4023e127a6c39703193b162ef8df78cea3ec26e9c5b108620822323c64720a1001e0039020901b01ec0158dd0849b013c1264647898e399a104c0491019001e21f8db5000e01549534007800e01ac906904f1f6210fc6da82091cce00b495480770e8a42441fc8f850e8e43f4003806b1a52191c8038df71ba2374c7b180470499374e21f8db5005a16743af464780d644da104c007255a40e4035843f1b6a191c1048031226e401a323c43f1b6a)))) (q (q (ReplayFast.packedGroup 6 0x9846255357a33201ea9aac3a3079546ee8dd87f88fef0e543fb461d8c3a189c2c353538f621f029a8c6fb0bfe148a9a7c1c1037e09e29a6c0a10132148c9a5c36b031d4d2687380452641050609d8141004d4d1e11a827e8d8f0fa41f6846e8c4b149496d461b8c4a186c2c346c38d861b1c2c353458a624b148a4854ca6870eec2a2814303454d061dd8135033d4cfe2a2813703411fc63a087f0a67b151409b81a2a6770ebc32b908aa6730eec09f819ea66f066498ec76b0a99469620b8d7e95db4c7457691a4a66b07d413e5333a4ca4cc62fd8448a65f0e6c38545f5872617d2576caed13da13f452f81ad14e50a061bf8285265d09f6140836f04f9455629291e522a94cbe115824aa65b18ac23752bb8a724aea995c1f506314ca6013858108914c9e1dc932583ea1d8e3b1827a9ccf121c7335323820a4c861cd818ca63f0e6c873846b0e194c765768a5ea637195c8448718a633149c8725317896e03ba98ac29506f143261da90c8a62712345375311871e1c7c1ee52f98a7e0ec436d92f895db4c14576530f871a17f2100c06904014c3635e86f0a6173d2442383149c4b3abc0ca8e24a10b0ec48425305871a0f42843c3ad210d4bce2d581e29e8b0ed48634aed93da2bb47a289d3035629cc9799304a6131c7c38652f3871a286c30792f30e3e29da982caed13da3d144e981ab14e60e340c68a1b261229dc1c393050e021af42fa8a40a6131c7c983c4c50e154c164219073210629ba981c5290e094c0636a82970f721c5297fc1f703fa0d3a8ffc28723fd4bf636992fb8de2401c38a52f9824a4bd638c907503353d164f692f5071a29d43908f8514de28bc29e80c7075a195c38b885b0ee6066c2778f44a5ef1b5475f52f594e606ac4e9508d81764232979c6050c1e1c3453b41e18b560782978c64325d14bbe1d990e0a5db115c287854aa5d70d8415d52e983ea09ea973c71d01214b962d785ab0e1d4b8e115828704954b861cd870ca5bf14a48aa52dd86b60af296dc44308ad4b66083818aa5af15042ad4e67874a192c29d8e66a5ab044c268461f8c52187c2c352d3874a4a6e29b929aa5a31b4c967c3a50e2917f61d985fca4c71af49314aed95da27b2966c7f309a14b2e19e83d6a593152c3ef883aa58f41cc962c5311d694afe29c907325770ec494d51eb873247aa95cd073210714f41d89082a56f074c16a52b58c9a1c5a957c6d70fc542d685a8702a55314fc75a52a7a13a1c12952c4430c9611fa931c29724c54a8e0f482f2a4c70e149314aed95da297c88991a4907b1d0c41e51eb8e3647aa94dc6d30e294a2e42190e4a51314f4063819aa4df094c2d581e4a4c70af43d588490e0548e61c58f8497a31b4c36a8bd0a45b110c23f4aed95da0e2c1e8520d80d2009a8ffc64d1ccd2bb657689d2a3d718b438651e5909a1f7c2a550dd8daa408475a4e01842e3802733d0dd0e2d2bb60d58a7320be05441cb80a520c229b40d48a5f15da0ec429f8e6714ea29b453784a50886192c243855b0e3e1c5c53b88550a5218343ea84569ccf14fc1d887210ab60f745378481076a0ecc2218a2f14a2426432b81191ccd37763b8847e95db15047a28a7114de4794528814b0db62bb439083dd076a036c51790990cae376c8ff8ddc95db29c452886db14de29b453a84a50c96121c7558ea90b962bb28f2c3b30aae0f728d2c9ed0352274a84ac54321293ec636d82971f61466e1c78f84a2770ec438a9075033144a62e88408a22314ec22187dca20f195c38b4e679cce11fa83fc5750bd541ae42a9057a0fa43923eec7170fba11fa828c37304a9411e36a9056a073433c38150218de2401e39f88569fbb1eec42d4fb18f721c627c2c3b507b912f625e85229ec703c484b4f278db61c5278bc53b1d6b0eac36a87149cff07a413d4e678ee2066a714c73f10913806020808c8fe71fcc42d4df78766440a6fac4490a45013602691969bc3169c365857d0c6d37461d9833720d5077e02581de9b6b044c36683169ae707d413c4d4f8b4a0782693c06f223d2bde57b8d7300ba353a57bc05500ae39fa556c59d25392a5e4eb89cb018e2712489c04103c520fe217928a9007014c03b478580ce41fa003d19525390016002902100d6001c2e6910b09e209d23a5c0e70555191e0348df48ac300bc8ca8f50892f15140d1443f808a02e213ac06b243906c6018891300f905be0348de0825b1e9c15e4005800a10fc6da8e2900a6200c803803100f61d1484881b11f0a1e140968005087e36d471480531006401c018807b0e8e43f42b081b11f0a16ec82382750c8e3d8a096cfdd000a10fc6da8e2900a606c47c28f1702ca04b475a82e502dd04b6810812d092e1584072806f09ca053224bc43f1b6a3f7478b8165000a38a402981b11f0a0b840b7d2631f6104b67ee8005087e36d471480531006401c018807b0e8a48e484881b11f0a05bc75a82e523361d2c81085b5208e3c5c0a88195025a10ac265840882df05bc2b04005800e10fc6da8803200e106482385c32042104c20484cb10163ad40d88f851c52014c24b87450eaa48e478b8159032a47ac00280c904be3ec224bc803200e10fc6da90210832411c4058eb5006238a402984969007130c2b0c1b11f0a10fc6da8e2900a6399c01685611fba058c03b883f1d6a200c2dd90211016) (ReplayFast.packedGroup 6 0x520e2e886de85a30b4499054818e521fdaa3fd32105a21c3aa3ec5e10d3d1f7629d87dca4073b849018edca11f0e9c84741db8722076ca23547b8af215fc32f5479876e0f6a9ebc6cd02264f5aa3bc71d0c5a4b82a3ac519015e028aa39c6d31e9d51c61108693012142361d8853f211a42125eec6d317b951261d89448a8df0a7c189546d8346019c0d2546b810e519c01f8188a8d3210c8398f269d9f3b3c6f282671db9519e01e8086a8cb178c2c35463807a0222a30c8551e4d517e2e286dea8bb003406a545b80be4702a2cc5dd0d09377e08d8ddea8af1dcc42d93daa8ab14e41d88f27024a4232a29c3af25352fe632b8bf8a8a301840a6544f8f620bdaa24c22f04f2436c05d864328924e4aa26c1ff04f5512e0319226a89341d484250a3877a428a0eec62903b9511e0598252a88b046417a54438226068aa20c6cd02260c72a1fc53f22b950f61cf8327079550ee1c08702a87302ec99a54378a221c52a1ac0dd1db90d861b087128f871b34321871885031f0c14053bf83ea4efaa19c62b0e19441e29d9106a8631c9c771537780ba4dda0bac175034550be9fd885ca7af4f6c846d075032d36d69ed8db5032d0bae842908d272508ce37d823306f109a6175826886234f5c9fd413382660c42a16c05f0115483e098920ea0a3074c30286b720a10d861b0826505e550ae83e8704a83f034ca0f50f9834a0264a05410da1f2186207ec0fd021a009aa14c3a306664e2c9e553fd8bd24ff2a13c3ff08ed470e1c991c296470e841d18b22a84b05040d15423888e502aa10c37306d2033aa0fc0d1004d50760d190ad02991d9e3b387c4a8370e44088819104a20b6aa0cc2a1004d4f4e03193d2a82f4e6416e541584f6505413f4239888a111c11c443f831a10fc0c740cfa17e033c1bc541580d2489aa09c18f031a01148de541183a6088aa07c2a306f10afe1c882bea81b4e2c8ae540b83460694a04c06701b1501e0438440a80b00740a654039e1611ac0c7540188d6129a9ffc3ff08dd0afe12a82bf06f14ff60fa808504494fee3a183caa7f314e40cc53f7872e02dc12c53f5872e02dc85e53f386660f2a9f8c12527df14e40cb53ed872204449f5c0b703214c0e3069302a7d30764113469da71e1a7224bc3bd092d07761c881dd275b08bc12a538f8cb619742c351ff875e47fa171c03705c5465602b9194a6cb16ec9c7532987da4ca20d9c41503654ad61d792b4a417166c9d64625890a189289dc02d26c93d3e29f913a839700dc0e54aa380763d3a39ac0eb154512b602d920a845b0f9c39a418587ce12b204bc185012d06ee0dd822ca7b714fc9ed4f2787563c9a9dbc065276d4b0601d92c09a5301bc694414f87d6053a9dcc3b72395427e1c0909e8d5b16ac9dc42c7858e1ab279ec04f1e794c261c79308908f01c44235133809e44ca9f3c3b726794f9629284930a9d4bae9758246a7c739e41648252a7c3063c9a480b8a7bf06340c78099221d4f760878190a7b70ec438a53d983ea4722793c5371e4d4f5e29f907920e6065c1748714a7ab14c42a653d380be09f29e8c1f90cba436a9e7c333079d0bae83987170e26144417587b4a79b0dbc1b28254a79714e408d8196a7930a2442250ff8e3a43fa9e3c5430e42156a9e2c54d2787452438a4d73877235ca9e0c5070a0a0e9436992cd0e294efe09a83bb06254ef60d28aeca41b09ec13f8099241941461c8905105ad4eee31a870ca773011c12881e688c3118429142f98b4e4dc217bc2f906b60bda356c0e70d59480602b9200a76f10a49234437886e49da9dac06101ca05ac0a653b389c61b829d8c707275f156439153ad8572074287dd0fb03dd4e9e2ce93a6a7570224045817d0441426684c8a2ea74f00ec9d353a9807616748b951a78036469a9d3d17921e245ca213c5c70b3e1a5421385eaa557084c95553a580ae20429bac5cf26e94e8e22593a18b1e45e2233c41d08cd4e7e2fc85cd273b1a2c3315109a2121c12233c4671cf14e660239398a6ff167c9bf539b82d6021a9ccc5ab04a2078a094c59b057204a241cc5c110714e5e10c92aaa32b097c0ae82e5100646640f54b39a12645ca3aac59d007646548b9472d82ba01fa2b3c5bf0ce6047e20a8b38819306e43aa909103de07ac0648567023e1cb29cac50109ee10229c9c53f03314e469489178a71f162c2ef538da20a4e2e83d83caa53f01c494f43c78f7e0f1a3e1c7950f854e2629f92a920ea45729c3cf51270b1e7c147538384be2d02936c26124da0fe29c0c03b0b3a4e04556443d887a17ca9c0d0f122f14dfe34985eca43717e490d537d856a2d0a90cc5c324310fde8c983f6a6f7094c31e527180ae49c41fc516ba2d64dec50c828714d14dee1428289144945ae509916b14714ae682e92b90ff545ae1458a2ca0ff167c83f863a815b45ac0565379a1260fe29bbd09303dd4dd6345865e851b09743d0828ca6e70c0c11353718bf2467a9b7c3050dbd10c62d4843108ce10129b6c5750c7d1cee39d8568a6d7167c34a8439887217aa5abc2e716ad4da63bd8076a6cf109490e536580aa055403b5363812602b29b0d093039d4d7e8bc935da32601ea417c453105d208641087d122f11e7e898879ea66f14cc99b523580aa055491a535b84c60a3a3cec2610b7e015c147879d03dd4d6627183169897)) (q (ReplayFast.packedGroup 6 0x1322adac3950e1d55c6ab8885aa7874f0c2a755b386da0d9416b55b18aa20f841e755af803a003c05c559f837a567aad6c8632b5706bc44455a9874a3cfa04fc09f06f1569e9a289e88967106c208410189660402acbd597268a2942ad2c62d297d568e07e818cab230984ac855a187de160c2bc86df09d9567e0e08254a91f0e04a47559d8b5618faacdc5d50c39559eab389e2ab33439c04c93e0ab2f123cacad34514a5564e2989154ab2316fc922558fa1ea1c0aac6c5252689562e1ca86c30e1d4f1629893c4ab13271c0d589e0aaff06f4abf55879cf20b6aac2c877050a21c2080c2a10201560e2b985810c7d244e2d58912a6db15ac9b655818a4e1494540557f837e087aabec31f079547460bb817123a155ee032804101151dae3b58196a63b14cc98e8196a85b0104a16557995620ca455955778b6e177aabad56d13d555ce518828514392cde2938525166d4fc69f88a4eaab7556c5015419872642fca0c83789da7098c12f8ed2aae31f7c2a7548987025224a1d556fa0fa4b7aab6c9e3050a2792ab5c533074606662a7876b033155a69c58198aacf4b7c4fc5565aaca06ac0d789eaaacb27140d689d0aac70c9c500555baab627f2ab0c329139d557e1bf8381144d55761958a4ea80b0054a02555b850a27eaaacc539024a066a3e3c3a50f8e4a6a3c9d2e30f264ad2a5dc1a92975555ea5b90e4aaab456438555538236526c9e55551a56a433c981554f852e548a0efc64103be0622aa6c37905f609e2aa5c5dd15d944be2d786ca8d531aa4365856b225d552619e83430555517602f945d011154fe0338148a91b16ac0f35447aa7e52320eac1d5288d040e05981030311551e011814ca93f0034a4f5545801a002c06b554383ca005c2b782aaaa830104043553f803a005c06a553d8442087c04285eaa92f4c8407c9497268154ee83987e8aa4f02ec9a0528baa4e4a2aa98c1032a61401e80386f29f6308ac7d854258a8a50929f5c39727d54f761cb80b327b936d61dc8db4aa3f183ca8f553984ce3daaa9bc37d057954d6307909eaa67012c1295531816a062aa4bd349283d49ee0dc927b03d950dea4b82bc86c341cca1b8360aa5f0e04382459b8b3645caa96c39b077a54ae873934927c246f49a35529809246f2a93c38529fb41cca7e85111d6912d625a8522aa4b5314a3151698ba245a2a11c5192845548e115838306c5548629490e4aa3f1af438054918c5e4fdaa22c297064651129ecc43b24b54f5e1d8949125350ac61dc81f5076214fc9ec93d70629092687b83630562092281dd0df0bf246ca6f0d03b1bc24102a8ec38d10a54eee1cc93baaa37082c1295353852e0e7ca6c935305e552b600f8019295954661cc837884af075c12b54658bca5192a8bc2530bf254562d586368c93007c00c80d48bb719242ed8684aa27007400b80d8aa23118c2644bcb8bb201cc11146b38d6612dc1554bb997962ee45dd4bcb865e0c945e554bb876252eaa87c1f507725122a86c1f52a170ee486d50bb874a42eaa84c4290111529e1d594a70db604748db5507a0661bbc82055058df20aa41bc42eba0f241cc17555038e4648e2a80c37d29c54b2e1d992caa94f14dca5354fd852e53f25fcc38526052ed60de81bf04412ec65fc8bb50c962ec25fcc64d17f153fe08e94e0a9fb1b541b054fba9b61ef2a71c3a529c553e617793daa9ef1ef4a7ad07325354a8e36a92a2a9e341e48399393210a02eca7854f386d2531aa78c64305054a8e1d58325052e060429f93db1e9e4c0442b80bb04521ec495182788d7f0ed496543d987660cf41ec46b98d721afc2b454ef8b8e161a62acc5506c52ee61948bb8a9db02eca42c3bb290953ae1db90fea9d307d48624763877207d419e94e90ee6216c9ed90850d9a190c3b154e9867a0ec429f9393032e539e05d811329cb35cc1b993d8a9c70cbc1e54fb1874e193429b8fb0a0e307d41db9070a9c30eac36d91b71e4d537e1848278a9bb16940f254dba0f24e4a6dad07920e636d41b982eaa84f1274a1354d9873e0f2a175c3b105d54fc61d493f09e97013c7a554d78b421b2aa6ac25904aa011c94354d3a9261ca21edc39505a20f6a5eec6d517b953461da90fea99f0e9486954cd86fe0922a65c6d5204153261bf824a8ccf0e7c36a853b0ccd4efe1a393bea98f09fc13d8069235d531600a800b0171530e3708fe6a98314fc1d88196a97f0e54364870ea7270ec49c954bda22a0632a5dc3cb20f650faa5cc389235152de28384d0a50708d40589282a96b11ac31e54b38c8602ec13e54b18b4e18e2371c5d30dc552be0e081bf04f552b606b934ea95716ac31c54a983f209f2a53c6db0e31485637d9214a94b09b48e442eda0e60bb4321908485db0ea40c0907920e64e4c17680bb0f6a08a413f54a3827e04e401353bf853e4efa176c3ab0a7e4f6c1768196a81f1be4a0754a184fe09e42e79226a93f002c06c42d185a24cba140c28129391fce3f984cca93b0dfc1e651c38d92470aa4dc76f0eca059a6dac53f076241e48398db4a93301bc0a6549781e24c8298dc53b2635525642d8718847308e41bc54938c561c3aa48c85b0ee64f2a134c3af0f3209a2a47c3a507995236033814686c30e9c83987ad06c21ed2a45c05f010d522684e83cca90f0ebc135c64d04d552162a28143034d) (q (ReplayFast.packedGroup 6 0x892673c6fb2345136620c84d88f070fac37d86f9037a161c2d7945f0f06339aa2fc6f90f06347a8eec41919dd44061ba83710626000428d851f044a021488085e30b86171c27691dd07f634e28eec37106ea0c4c66e837706e209ec6648cb51a0a0b9c1308b9b8da62e6a8a3c3fb1a1544060de837506e20c4c00082250b4a021437d86f90b0e146c28f83eb09da0dd41b88313196a34244be82e705de31ba4bec6d312f90fee1b583710dee0f5c39240858df2517a000c20d042e02141fd800123fa440262bcc5719b94406b12837506e20c4c66e8cb518e61b8426591dd18b61bbc2628d068003021410b80012c7131fe63f8ceb19cf1bbc69a4c7f8dda339a62bc6ef1a0d30e668a8b9f8dda337a5cbc6ed19b50006000806506d6104c92d818c972b33b43768d388ebf139469343fb87f60002275ccff082a33ba1fdc4130082475a1fac3c5220107b627386dc810b086c680821b199a083465c80010826085c12d808504c2097c68d8275188d021665c8ce118ee0b941ba83710626104c1bb81ed04ea09ec04241ed9972338463b82e506ea0dc4189837704f202166668ce106d60dc41eb8c8f078a2e52000c217041a086c1b883750ebe42440008ce1197233340428c771a0247f42168d1f062a2e5cae540858df6017494c82e507f216d40f5961b1a3500063af9091042e315c0008085240e16ec1fa8c6f18720fec63f82e703da31cc130842d04ea31ea1fdd1fd18e50fd62dd86fb00ba4a648f981ef07f23394675825d2c6102161068cb50002083428d8371085a58046424001841a085c62b9619102a43f400085b50b760fd4b124001842e1d7c62b90910df2000404281f105c20fec5cf85d109d61b9a5cfd09107f207bc12e86fb2c790fee10b83fb04b633721fdc75f2122020412d8d08810b083465a820d042e32c462b9619102a43f4042961e87eb0dd41b8820d042e021418a83eb0df61be40de962f0b0e32cc2d78cbf23b6314c27293b4810b0fac37d85210a3606f42e88f4922d258bc21485ab0b5e32cc65b8cbb07ea32fa000d63b228e58ec000820d042e1d7c62b9619102a43f484886fb173e0fec04282612c7b58c4682408599ba0dac1b881ed05c20f5c64583c5010a058462d84e727690fee1bb837104f6172cb1783fb19dd2e7e1068cb4810b2e7c0428ac8ac77085c12d9639ac463372b16c5cd0cd1315e66286ed19ae47f4664475f842e086c3e5962d199a33143778cd30982331c2c7875f098a00e462b563799a219cc66556358ce633242e68cd0ac5b204c10b820d04365864b168d00ac6715ac36e56318b9619a2b17c6fb0df206f41f485b10b0d0fd62c9844d07e958b610d962d23fa347ab16c21b041a085c1f58ce10df61be41b88375037a1b3418a8b970b0e16bc3758d1cac3709743344b9799720b9c1bb83710b9a09ec68d8261085a2e5ab0cc6fb0a42146c0de961907d6589c2d891692c35589e37d96271962336c2dd927d23ce339433591a2ac4f0fac37d85210df2146c0de962722d2161c2e6962d0dda33eab16d27d2c571bb469856299a4649f467a56278b5616bc40785bb0dde32fa407c80f2c431bbc6925619ac325884b128cdd0dde203c6818cef1a0e479c33f8d0b276233fab12c5bb1969588e3768d08ac431bec37c81bd07d216c42c385cb2c35587e3768cc0ac37586c675961d8982339e3748ce6ac371bbc26086ed1a69586666e8d0524fa1bbc67784c11a0d585e6219091240e32d2b0ac58f0b1a33e29c8c44d0b2a4e4424c55e9871e57a2b09c0630422022ab08c24122e5583e00a8448ac1b016c12f90faac17018c020820d01151e7e120879f275158268b9879f8f3e0a4ab03d607152a184c53f56078c22183c54056058b86173c11150fb8b7643eaa4ac53f075e441432b87732929537e1b994deabcb0e9429395e4ac07193479f5153874614cc8a95109870e183c884560183462bb2a6cc32929b157fe2a183b70345526e08c915d0646526aafec0310b2a1d7aafdc43b248d494e030803f24a557e633b926cabef017c04455f5805e01eaaf9c05700f52086229803510422012ab8d571259d57c653a848f14fd57be3e883fca78714c49e155ed892a29b2af5c12b20820ad47ec50f1a1e20ff2a12c3b7284957a638f870aa9ff0a5ca7f54fba9f60f3aaf3c28b293957961c093d5278a1ff4403907d0e8650ec37583caabc720dca1d55e1871617f282ec3810516183c953949c8d071234325905d0d0620b440055df85160f22aeec3cb07c21542a19c38f0e3a50caaedc5c7081157662a883e129c51b168a485508c430cbc3e346038c42180a318c6310d8a1c3a9ddc72927751ee611587b92569575e296854c83370ec40cd55d58da61352ae9c3af278957467cd84191f2557063a183cea0e30cf483853fd86824ff29d8c697276155660d495c0a8f30ea4aac520f871a51e207dc0fb241d441e1d79106a41700dc90555cf805e04aa906d4af24194bae1c192ea81930164064530187564c02884c52722114c2e037930aab9b0b346ff4b4f874a0ebc5a7514b8a62452c2a655cb89ca56f2acdc3eb037e566aae4c2d7098e0b52ae3c3870e0557161b28316a8570e04a1555c389820b62ae0c3a3279556fe96f8a18ab7b01bc207476b8ed6153aaddc5d50b0d56e6a62818eab6f13942815587ab0e) (ReplayFast.packedGroup 6 0x47c403f8165191533ae30a855d2c7607641058ceb0b56338c67a8ccf101e0b3440a4ceb8c2a076410581bd18af315c4d0c6fb0df20facadd461583b2083c37d86f9037a340468c83eb0baa26822aed63b03b2082c10780010df61be40de85b52c5e157430a8d011a320fac4d0c5ab0b0d18560ec820f041658ec2da962f000206f42ae861509021bec37c85b7177a16ac2c383eb088234144d086891a152ef6b108ce28c2b1bec290851b037a185433f85b91992335c66783eb0b5645a230ac1d9041e1be46668d011a3219dc1f585ab26e2346a2aec55d0cfa19e4666455d8a421204302846f0b6a1bec37c8565089a15749f4858707d611044ce456599b633cc2afc6ef19f1157629084810c0a11bc2da855d0aca00c422691790f9e1f4c40f874d0c2a157c2dc8bbd1a0e34d42718b98977b1af45de455f99c23404038807f02ba157c63b4bbd977a1b442788b991a3e1bbc675563b83b2082c10780010df61be40de8c0f180e302c1f585d50b0e16bcb1d564583b2082c1b583752c89570e26195c2ac8b130426182d92c8959261b583712c6b1564b0ac3d70dc9520e3488d20a20319fc3398cd09eb700c47ad4f618e8e0b3687e82cc97331be47b041d9a2022e640ec8cb52767175c65f92310dd23302918c6f91ba5485e28d83e9037a16c437d852122d233042eb91898dd232fa233c6f92905076600081d91732119c60a86f90dd2305c6058dd38ba2138c36e44678bae4402166c58f0832485a0ecc1d92122204c3c691f1173216ec880836b037a175c16683e90b6258bc23391852c8a374c91847b78dd20012233c0570b1616342338d071a4a106c3db841f059230ca8c2d1850836177c33f9634a30b1bec290851b19fe344c8b49184859b44042eb81d92122204c3c691f11732585416691890836106467851898b76177cb248cc70cfe33c2166d1010bae07643c691f100ae2e641668031083201ea166c6f719de33e43748cfd19f615649d9833d0e4d076602b8b9922020b34209841b0832175cb2681d92312331c67783f92c955946665920707f2517a8c4c3e90b76015c0f882e10df206f48c483f92ca2590486896539a0e1ba468456518df6148428d8d2d1a0a45a4b27c6e91a61462637d85210a363324669916923115936b268cc72c8a332ab26d20707f2517cb228cef2c97590467b5645a25e44caa2fcd1119fe09d4622512f809e0ddc1b5945e88cf162c2c68d251a26119c68342cda2021be437b912f22022e6416696432c8a20648f8964900ae44045cc82cd2c860fe4900825d19ee33bcb23c6fb2c595916b0a805707f216ec0f882e1240209742ef866b2c8a1ba4b23803118c357cc6308746ac8f1be467d90d119ed591606e8d2cac8716ec02b81f105c2175c66986e919ae4ecc6645409902a318687e92168baf1be437b912e859b2e6488086fb0a421be428d86f7037a0fa42d882cd199245a466b86e9225e334a166c057173216ec88083f90bae5024688867f2c860b3c1668d2d18c2163401691458bbe4514af9564380ae0fe42d883e90df6148428d81bd2c8634c48b48d04ac87015c1fc86f90dee1ba4b21540997324404b1785cb0b9a1be437b8d090dd2341c897c2cf225d175e02b83f91732481cb17920104ba175c40c91f10f6e59142e685cb1886342461491f30132502463956459ba630c22ebc05707f258bc0278b9922020864b2285d70b9610c46915643a25e34b22ebd64500ae0fe4b1785d70b9a590a2ebd62f0bae119c69156458cf64d92b21d62f240209742eb80dd0cd61a4434593651a552e6688082192c8a2e64b0c962e9733440410c8001181e33cc0189645173232e4b21878d23e257cab21c0570df6591c68f85c103de0974b2156478df61be42e590d10cd20b8412e81eaac8b59145cc9101043200046078cb900ae333468d83f90f1a47c4b238cf32c9300c4af956479972015c6668d1b07f21e348f887b71ba630b2b22cb99220208640008c0f1972015c6668d0d2c8a346c1fc86770f1a49b48f8823b00f600c40168cf318ba0b348995645a20208640008c0f19725914b23806b0b9a442cb1784e319e6139468f803118ee20e4647564784323402b22c6fb06ee0dc413c96438cd258662e68d009733440410c8001181e32e4666837706e2104cb0c8cf31a02105c686964104f6346c1308cb90b7e0f8c1b883751ebe053c63b831d1a3e0bbc5cc86cf0ca2192c690927b173a165434b8d18ac831bec1bb83710b9a09d413c8668ac33440410c8d012c5e440410c8cb90002303c66691470b9a44cc68d82cd18ba00b4938815f191d517e6e9843104b1451e11d962f00ae33342e68d1b228e30b41288d1926af19c49365147ac5e173468d823b00ae33341bb836b014a096493684670cee3432880d10100020892880d1010bc606f42d294ef228d44060de85a529de517cb0c91012c5e33bc01893570826105c67f85eb0d32342a9abc6f903da32d402b8d0926ae46aaa2fd45f000206f460785a5181653be37d86f907d653bab1fc6fb0a42146c67d8cef07d645a2644d3bd1911306e015802d183558f63778d12ac771bbc60a5639ac5e16c41f486fb0a42146c0de91690b9a1bb4698866d0009586e2e38224a75f1bdc9d75619ac3233725d5c64b1755586637d86f9037a0faca2f8ce10b4a53baa2fc0010bb2))))) (q (q (q (ReplayFast.packedGroup 6 0xe00080031816244c11d9399185200d421e8d0103b21bdc345951508964e843e7875326c6310ca16849b0e46342a001c001273230a401a843d1a0233240ec86fb000649f4682868b2a2a4dd42258cb5274200a68c995f2800700049cc8c29006a076440a881921fa1d448f8802900f608ec00180a8887b33242d581d90df61be40de8695087a302ca558cb50b92161ca3d88991162192c68254ab8df6015caf9874521220fe48d68d04887b000421e4dc983b2000437d86f9037a0fac4078dc919e634649cc85ab185a26842c38ccd006a32e42da85cd1a36098495890eb181d4ac602b92b12be537261f586fb0df206f46e485cd0b0e197c2d586911a554e8e8fc9640a5e734943749231000947ee9de8c86a1d710a4abd4dc9ac7e37248fd8ccf2cca43ac01451fb83b2000437d86f723f6348ca55959d093a28128fdc1d9000249f440a90fd005247ec018803518224edc61751fb8052076400092f303c616bc8fd8d24a5e70dac0258047032100a60ec800125e6567401493a2ac7f06f4b14ccf50b56499e933963e9b930fac0ec86fb0a42146c0de96612cca58a493e85ab134245a4b138d310bae3722b32c1d919a216dc8f3866b275e3362b30c1d90002205487e9661199e4e6461180352742112ca8a869719b15986409909107d61bec290851b037a598469185ab134245a465e8d3123e63d7c63d566183b2000433a9661084a2daab30c81321225984b31c42523f15986000837706d60dc413d96610d2e096465d93b704c24804608566183b20004661826124022d442148c18987333fc4078d0d2cc233fc4078d0d07d61bec290851b037a16bc8b485d71871567637d86f72b395986689965f8dd259769188d14acb71bec37b86870c6d596637d837706e2197c06e85cf04f155062e7866897e7017c0008bf2aa2b1bec37b951497e7426caa04be997e62fa44d185e10b0d595e9338cfaac2b0dac1b89614acab147c264564dac02325ab25d601190d4dbe37c85d326dd5916020843b23dd0abe02582aeac7b1ba469b5623916e18344494dd3800207645024bed8cae19345f641df84c22d420eccdd30826588c73c81d903be302c677841719fe58ee9f48d0aac47077c6e981d908260004b118f3d2c5e08ec2e485c30be618bcb108cb4ac47077c0ec836b06e256ecb1183dd27d315649f456238dee342c34c8724ac43302c6828cc91a06587602b9356a7d31bdc9f455bb80021484238939908dd4fa634c872283bf077c0ec8d0083bf07646e991dd0826077c73c51dda3ba302a0efd06103bd4d9e34b83dc83bf00041b5818d0222077a9acd56513b6299c0d489f4a307460c67f4dd383b2104c0008dd3011e018c0308c7326b232d29afc001225e3cf29acc37106ea4d640be8cdca6b30c7c17283131401374e02084130002022a675c2e5078a2d7263ec36b0319076620981d919d631f20ecc1d9101e374c6799147901e06f42d889a1197200048a38f3c9ba7076420d80011ba63cf49ac86ed0dd258742eb912f1a254d6628d83eb037a1bec29085b122d2000479e912f1a29374e37c92671ba633ea933c6ed0dd2336c2eb8cf89eb70fac37d85210a3606f467b85b122d213046988dc98dd234b230cc5f70cda186263ec1bd03b230242d8851b07d61bec2909169182e203c60784c10dd230520ecc1d9083206f463e89a1082610546758c030df21bec1f585870b9a146c2909169182e3034000837106ea3d7c5ff831d05de157e6098c0306ee0dc413d855f180933ae000957a98fb076420c84130b5e16ac2b5858f07c60b7c933805100de01c40328bff1806304460a8bfd0b76590460985f704ce07cc637d231182d07ce0dc86a705de15a43c781f283b3000440781d9181e104cabd480f837a1694a7741d9882e104c000837706e234349188d1f1ebe31dc0ec925519720bbcb208d1b199a185613d855f84c22d320ecd23106e20dd48fc831c825f49549ac884680030764097841323f204bc0ec820f0002302c680841b083233fcb228cee825f157c0ec820f0c2a34040978cff1992082c66e963b101e34149f4927c901f1bec2e7865f0e5b1a4468544d980aa057426c4615837a07644d085af0416083c30a8ccd198a1bbc6694615837a07644d085af0baa157c097963b0416083c40786150e5a0764107820b025e06f44d085af0baa203c30a851b06e210944ced601191d1cb6038872d18de01547ad927d26ce3392396c6ef18fa1cb48f8881924fa4d9c696480f9eba1856686963d19bd157e30a81d90416083c0de8cef19b633cc4d085af0abd18560ec820b041e06f42d8962f134215762e98cdd2c463402097c1d90416083c0de812f0b5e268466e8d010aba33bcb1785d32c4515760de81d9025e16bc4d0855d1a06083c680963b0416337437d86f70c2a112c227863f04a230a230ac58f006245e43e9874d00fe058c2628c5a8abb076410781bd025e16bc4d08d01199219fc24080010df6148437c86050aba11bc2208cef089a26745f5919f0d3d1576260812fac760764105820f037a157430a880f0baa2684b178589025e33ac33c85df102a206487e91f118ae336c3968c7099d733cc63b8031089a01549af480f8c2a18142ae963b03b2082c1078cdd1a0233249f4880e98af00c46e4461583b2082c0de861519d616c462b53e99032) (ReplayFast.packedGroup 6 0xa6014917889b304bc4078087000607643a98cf51a3200c42c784d91976333c3a4c5bb0cfe451226cc753037a1be437d812f07d6136469185cd0b0e16bc692808719ea00c44078d1900060764000929f02de09746678c490cfe014c03d87470e9243f43d091db05221ba462f83bf000a2ef40bd8dfa89b31d4c097880f1a3206f441184d91975208e3a98cf5025e203c68c858f010e076402b8811199d1d4e3a9812f101e0fac0438003090256ec0ec80010df206f49cc85ab2a2a567430f89a10b9a208c2278c2d1862308c610858f2749208e0de812f0b56203c9338cf28ea704bc00184812b7600041bb8371037a1d4c67a89110b56190c4d08cc704f632cc1308b528ea704bc40783eb010e000c24095bb03b21be40de80310ea634642d595152b3a187c4d08ccd0b6a173465c8d1b104309849584753810e00c40978003090256ec0ec858f22da1f2c87e9091102a1d4ca8a89130cd655da3a9c12f010e1d4c65d85bb00ae07c417086d508ce00123a9c12f037a13664d085af25e50f7e8fc8cba825f021c0398003090256ec0ec800119de04bc22083df1a064e64614844f16c90f7e677812f000612040438073088256ec0ec800104b311345b2412f810e33bc0188003090256ec0ec8001037a169412c8d030b2a11348bc87cf103e04bc11d84d91a0a0f7c335917a89b319bc91b412f99de000c12c8d03089a021c01881d90b2a45e43e590910b4a0f8c00086fb0df206f46a7925f0026161c2e285c909b2342465a8d0723560b3c66e408780061204add81d900021bec37c81bd010e16944078cef18160104a6e812f04b2340c22683df1a0a2fa45f9878287bf1bec37c85c30b0e269c3468d0a84b3203c00184812b7654543498d0a825f021c4078cc900061204add866b0cfa54546814087825e302c0018cef1a021d4c681844d00821204add81d900020dac0de8cc904b230a41ef8cb503662454621805f010d1e0e23c8c4287bf00040018cef1a021d4c6818cc9089a1204add836b06e20f7c66e88231915096633c858f104220bc12c8d0502de310a3a9ccef00061204add81d900024e64a8a959d18523324335823b006a113c56587cf21fa1d4c40a9363188609640b7927d1a090966b12811e825f000c24095bb000204bc12c8783182230249cc951512262fec33585b7023d244e1f58003090256ec00086fb0df206f49cc85ab2a2a161c33585b50b9a047c618491187d61bec37c81bd19ea33dc2d585cd0b0d1e0e0de96290082000c24095bb03b2000428d837106ea10b48fe89110f0647bcb009255089e319c5e78c8505de32523c1c04103b2000428d8371085a47bcb008c912732307212cc12f07d6000c24095bb03b2000437d83770df20dc40de8d1919e6303c9cc85ab185a26842c38ccd089e32e42e68d1b04f609842168ba6825f0764097878304b2346c28d8371085a09d49de8c8e84b3076428d837104b233dc216827519112446032842d23fa02348f7817d062d208e1eb83c516c50966001844d0cf218141f584812b76000437d86f9037a09642e685870b5e019428f842d102749ac2644783825e0fac37d86f9037a303c60985cd0b0e16bc36ccc150baf1ba4637412f800604bc604844d0cde190c30284812b76000412cc69f16dd04be001866f0c86181424095bb03b200040de80410bae1b6434f812f0b160194337864307d60ddc1b5837104b2021c13f8c41253e583465940878132021c013872d81f2063212cc60506ee0dac12c8c2708a2090c5c746d983b2000c24095bb0cde190c3028481198e1a7c097c44d025d175e001866f0c0a33cc226864300061204add81d90d3e04be2168bea8007000c61c812f2c76340226cc5b50b8617142e48d051a1232d42fb86a703721cba097cc390006203c666812f1a360764000837706e2598c65c827b04c210945a8412f8006203c61c86fb0b9a520c32f4003987213640018cef19ee339c3488cfc8007136461c8003025d10ee030939a825f1bec09789131826173432f8691183104be60581d90002146c1b8964508765804645400389b230e40018d050e5a4ebc685400389b230e4001858b03b2000409785d70db234b43c1866b275e34ca3c1c783197a4d9440a90fd2bf91e0e92a83052c9d1b6637d85cd0cd2197c12e866b2cc607649d982e980ae43ea097c4d9187210949d184250bb20764000837106ea339436c8f5d025e0c4c63d8b5f05d21e0a36cc5d12c55136661c80030b16076400085f70cda16dc4118dc91992204c6638c05198a0f8c87585df103247c426c8c6d084a13944888f4916d248a436c8cd6a1d716dc336858b03b24672409ccc91b92000c33690eb1026424460296632c8632ba875c00303b2598c9b28cae9b933324489c00121d5208e61c8001122643ac61c89130b6e000c336858b03b2208c60485df102642446b79663196535be13092009047076493e88131046205487e8c39122616dc001866d0bee00041bb83712bfa372432c84251add372612e8261253e300a5b3cb671adf190c32b91f904f62d42489c0030b1607646778821185249f440a881321fa244cafe8c0a92270004afd805f00c6585a001cdc919de000c68143df9ade0f7cb29443d8dd2341a001c001273230a401a843d1a0233240018d0503b249f440a90fd2742112ca8a86971a15)) (q (ReplayFast.packedGroup 6 0x45148a395ab119f233c4645147871a51ec348857f0af23e143345145a8f61a2c34892e10ae2160c36583ef87d20fbc08384c8a25f06bc24089030c86258cad448cf919e149429889aa938710cc3344903920651ec1f583ed07d2270c23786892029270ea3d89030c8615fc2bc86910d1619a49708433116e226444485270a5e26ae1d28941930a1c5a495c58f00764a82481c3ed07d21204237892b28f618bc3028481120622dc4a0885520fa149c382838710e52506321908510d524ae240947b1206181431786892a3a250445b852712561c124a0d47b0d12547442190730c8614c438b83a5111124ae1c08387125524d649a89c3128218444d550eba65e42d626293208bdb15e42b883eb0036004c1f485ec92fb1b544be509d800209522f6c5ed280d41ee8ee8d00825f3744097505780020ddc1b582549eb7556483d93549e9722c424688989bf7149c1c091529ba721ac0d588629b9357c424995ec9aef0fac1f48d4f9fd2245480543e187c20f2a696c4850a9d341e82b87fc99cf1fec2a849798c564b824b1c5270a4a26aa479d1e521c9232e4bc896311e6526c4654ce38e3a4b84316943319c5339636a8004826f0fac2a2813726865682671c39b00424f825f4c3ed07d218bc5f44cdd890e4b6a658c62d275904be1da857100260cf40fa83d721960da40f3827b04421a340974c89850e3ed2639d09d26a931be1cd86ca98b70e9462d4c618736064216cc38905b1317e1f483ef0d92132262dc37d29ee538a624c381216930e637b90aa85b30a7c19b82d8986b0e04a1e4c25853e0cdc1d98312983b12148aa4c1ba1562fce1f58d0a97d302dc23a4bcfa0e643324c2d1490a95240e1f683e92659237e48188df0ec64e244c249a7a0c218e249ac935134e184c49e49358c1a183c49a4bbd8dee1c925d3c3b523012dc622583fc96df578488b4b6984824ea25b1c3bd267923ee1228b6291ab23544c881a911f502a6049823f01512d962df929896c7114c49a476b8a660ea43b54b5f8dfa1c8a086c5f702192d4e3698004901f203c1f58c8a901f203c565c3eb1e0126b62bc85710bd5245620c8d9692270a7c1c892b6922341cc883482f905a1a02411c3bd0345205e2bc85830db9203e2ab90aa8f9f0e941e547538a5e14b44d6463ba34e036230bc58f0832318217fc2ff23e9175e2b585750c751596029841b00f5157e2c885de8abb165c40e91310c2e073437e82ad0d9510ce1c68f8485d357446bb42cf870e183c293870484030e349ef41df889e4e020ecc5972c2104be04883d7071e1c8a001c5f9236618da000c12f0002000c7a5836b06ea570a097c12f000658bc0008f4b059e07642e981df230e4d7c00141df800658bc0ec85c9025e000479e912f1a19076609780032c5e000479e81d906ee0dc48978ccb196e080468685c30866344413d81de84030804097800100063cf48978d151e960b3c3748d128403000cb1785d1025e000479e912f19fd04be00180011e960dac1ba812f086a1304261920905b104be00185b100020ba4157855d025e451c001962f0b6a07646808c5b0b8617240168cc91a0a208465a412f8aba000400185b105d20abc7a582cf090258bc2da8f3d04760fa40ec86fb0df206f40978d0718b616340168cc90cfe1d248c28cb5102e20648cf87a123e23414147935b227609746218c7306060802097c1bd000616c44d082e9242e000cb1785cd220200047a5855d037a16c428d83e90df614848b482e9059e04bc2da8f3d04760fc40ec80570aca01ec8f888190bbe16347ad926d19a5157600080031e960ba41678c0b182a203c2eb8c0e85d3000cb1785b107d2000437d85210a360dc41ba81bd05d2302c60389a122d217346018315182e0b9c2af42e9800658bc17485c90baa1572174c00100063cf411d962f05d2451c6808cc9196a170c02b95f91a090ba609780032c5e16d40ec80010ea64e641748c291992337465a802b25621bb41308d090b963412174c5d9000658bc2da80011e7a08ec2d883e903b21bec290851b037a45a42e6910105d21f3c6628ce5104232c23e7d61f00ae1bb466b926d1a611d4e00080031e7a08ecb178d03199e338c65d85cd2c72015c9368d228acb176400185b1000200b41749399000a317c37682af19c50ba600185b1000200ac60d82af05d113665ca8d2085d330b461a86ed184904be26c8679025e0ba226cc003025e374c21984d9199904be6e984fb0cd6000cb17812f0b9e374c20f84330c0a120437b86a50e4e0efc6808cb50002000c79e823b03b24d9440b87a105263322097c0031ba6120421986050d3e04bc26cc67d05d30004507412f8006374c20f8cc8810f1c84281407980ce46ba001c1bd025e0ba44d0858900e2175426c880f010e000c0ec856519e600c422691790fa61d3488584e518ee015403c8159191d15960de812f05d226842d78001253e097426c808700061204add81d90dee15943a98cd30dd248c466b475398ae1f4c3a687cf0f421134018867905222dc403f9391035e57922b2c1bd025e0ba44d085af101e159409782e900024954182965685d31364097880f010e000c0ec87530cf2162c4118cc71966015c174881104ba591c67b4823800613640ec8087025e203c3a9867918ae43f440a9365195e4eccb13475399e632e40188595089a) (q (ReplayFast.packedGroup 6 0x15e601295ac88731fdcad2872887d7044462f43e986fa0cb41e5433f87d60fa443742bf8bea0d4a09bc5430ab5043605d87b8804b0afc09b88a91252224c29284390ea622c408680250a62153c3fd90730fb64ad443c91b901764a9444c42bf857e30e401288f1125210e43a988b1026e2264253864b0bda15e419f88df20790afe47889290ea615fc2b88637057e21e44589623087204dc012864d094e40d215fc10d07160afa494d061021923c63a988b1021a04dc4548025003600847a5889901ae46e443c88f10c9e387c253891f816e43ca15fc2bf219524365e787fa83c70ecc0f149078a624ad219fc6cd27ce0cfc4be48fb875e580a2bcc10d071600942bc88fb076a08bc8648991282923ee086857900362dba46fc5790b064f9c36e48d59c1e54e47db48cb876a436a441c8171c1921ce82a8f8904c23ee240bcf6904ce3ed23dcced31d9d1d4e9828ce3026e22a421c85310ea61ee40868dd117d2258c40b854e8ea71ee40868dd1026e22a46718dd326862fa43a989630872152c40bc7fd20fa22dc872887e8f73338c09b88a9087214c40868be912c6220c31dc985258910e60868137115241844af42e98c961fa20f1c337257904be1d893ca821b23ec08690ab260a04bc09b88a90ae2160c2fa82e90872338c24e86cb0a0615146e981e3121a1af448f443988720e340c6812f21e611ac1f6863a88734c1409b843911510ba6982813711520ba421cd51d1ba62b2a174c38d031a04bc879846b026e0ba424e872307db131438742e9821a42ac2fa812f21e611ac21c838d031a03c4262870f260a004c00d80890ae2079c295812f090204dc454857907d60fa428185451ba6088c1138551067a1fec3fe9117119641cc83e88df05d20fb429383870e0a09047614439825e15e42b8869908710cfe19f81350631078e009857103c6241c7908ec90d2e3b7c1208f148f070ebc3dc43eda58a24a2097c78309fe21cc47d810d025e0fb485585ed826e22a46e985451e96009445888991142192c40b893687db218c09b88a92866374c29883ed07d222dc1c6846f2156063429383870c0a151407887051142210c42485f50da641cc3d5887f0e2a0cc435e92dc825f04bc4588137115223eca1983ed07d211bc302810d215614ac498412f8cd604dc4548f4b11f619ac3c180250afe15c41f683e908de18e42f68f0511aa4c844cc81370af2160c09786df1e1213c44be4999898a4cba49ed0fd25811e0e3c1888c926f1b4c81e47838f0624f44d689371aed24f600d925b212d24de09b88a9091212544d8478391f61e0c446493190e622dc1c385270e7b1cf4382478387da0fa4237838d026e22a400d818d24b61e0c24488988f070fac6bb869320291b1e19e92ee8cdb18448ff463b826e1c8a086c51b0c7604349f48c1a821b18ec1b583710dee15fc2b886c711f618ec000836b06e20fac00d801307d224dc08684130f0504362258001004a0fa40868cf7198e327c679866d048224f424e8930821b000401283eb021a3414650866d0b6e24aa086c5950002346c6518ccd0ce24b04120810c926f0fac68148fba1e6004c01080b88f0741ec9d5961307ad1b1e9b386388c770fac67f86f70afe15c41f483ed0d8e11bc31c802507d60ddc1b5851b06e204dc45485790036160c010889909121e0c44680d70c76068c7c2827b07ae1a4c829821108811b1e1f586f7026e22a42bf85710c7e340c00980210172000437b83e90d8e24dc0958cf111f630aa49bc485112524d6000812b0482332a363c9b51346184c49b41378afe15c41f581370e421c7c2ab8559133218e436389351a0642aa4ccc38b026e155c38f87210afe15c44cc90610c6d2666855898986ee42724a7c41b1b19240e01283eb1dee379c23c8efc8f0700941f58d050f0633fa437ccff1816105c67741378afe15c41c6818d026e21bc48189a70c6d240e26295e890df43cc009802110de04dc458801b004203649dc88d51132240c478c8f110f1240e0128e2a91e3031c43548d58c9a192c4a7486fa47202e44c486c6826f240c85585430aaa15041c680250af20fac2c183e90d4602441ee915107661b7443785e912fa3fc477f90131b3e105c57640258afe15e4a3d81371152009439089c29193433c96f4025804a42ac60d836b031e00041bb947b00260084348868904aa1b1c05c40259332218c09b88a91332155c2a18541004a006c0a488d50af2160c36e88c9228a203a464c8f11192046c3698ebea28b04dc4548543035221aa46ac1371152150c2a0899911aa203a897c3bb034526ae1cd871b260e06324ccc13709fa22a24c4c5551835240e1b8836b07b904de4818643131204dc2988893111214944d54137a60a15fc2bc866928f604dc1db890300420e34a8e90e10d1210fc15fc3b70ae20094009858320ae08bc12a8379057e55240f24137931204dc1f58dd31ded264619f90ca9313240c4afc893090a2262467c4c505a904de2fa86431206120409b947b0d22451434589891e7e0e748814137a28a240ca3d86910d162624240864312be233c4cc85311e7e153c1d887fb11e241cc3f4813713212666321947b12061204348868b228a56a44c4d2e112c5257e8a2947b0d161a4424089030aa21ff483e895f25c244ba4afc98912be149487292e11331451624089030c86) (ReplayFast.packedGroup 6 0x172c3748caa8e9f004c000837706d6095437d86f919463434120844d0cfa2e3c499869f2c32161a397c0130a4211bc000837706d6095437d86f90b6a161c3978ca31a1a090422689328e5f06fc2dc85bb0e9e32dc226899a8b2b021c18b852108de00041bb836b04aa1cbc2ca85b90b761d3c409844d170e0904655936f1931204e68a936f196d1d3e20a965d09d51cbe35b800106ee0dac12a8087063e146c1b88ca31a1a0904226867d171e1a7c37a8d010c8609d441981a520e6421458b45958b2a1484237800106ee0dac12a867b0e5e10542758419025624d4606803b0ff201940be87790efa424440f874f08a630ac8f6803d188a02342568211196d1d3e49a8b49246e0844a2f84ad196d1cbe00085f10256113453645f18cf6165401d824123750c5e0008d0f194a346433f859d082a0c5c2dc85bb000a4dbc65d455d8b3a0c5e8f38203862e2052043c013010a000437d83770df20dac28d83710aba06fc2e482130e9e4dbc2c385f326fe47a42c485a30d1a1a6412a8087040617c4b008c910002320c1208b468be317c42fed1f919dd17c6009852108de1be437d81bf0b0e16249b785f11a1e344c68a86a71a22000409581b707c617dc2de872f0ef22da22f8c41700d217c48fc8c0a8be30dac85391ed032110461218c1e840700046658c9b19a2333c6638cd319ae06dc01d85f7089a0f8c2de8878810f15748fc8cc90aba172410980850be60ddc346837104fe080c8fc841100020dac9bf82552ab617f4043455d810a1bec1bb8371102617c49f4855c8be3171c13a868d22e11576000837706e248c440585f1043a09ec2ae8caf1936335c6438c6d111230122aec37506e2202c18e86f90a36218c43f8cb7197a32146358c030cee580402a802f02b2105c03b8cb30e8e168c90f84c322621a4c6298cbb241617dc120855d197d21fe446887f192a34c460b802f02b249c2446c80b0a360dc463d8c6718ea2ffcb00802f082e49c4638815f0986313a43fc1b710fe304c6498889805e20e243fc5c100ba0bbc0f8878f04c2251c4a294ef0d9e16242f285690c8a2e72431c37506e20c740008ca7025632646558c6904c219dc1778945173a1794a7745f1a4620dd41b8880b063a171c000837706d648949bf91e90be2505412a858910fe218c6538c99194a32ac6348c9f195209842df85f700ba0f8c0f948638a4211bc1ba8371063a218c65b8cc1197632cc120844d0daa2e12431c8630ea6017417780051a6209049ab475398f61d4c63c4863969a2d14130886290ff00046578ccb199e326c6688cd7198e334c0dc85bf0bee113401d83e310f31a9caf787a490df0904b0e481390260212435cbed17562ea2431c001194e09046914813996a1bec37b93e919fe1ee410e8c0b1992015c409859f0d263d4c31c8d05047657e2409ccc90002328437d8d030482588434691ac8f7332d40008ca106ee0dac1b885f319921a34349827b1a0a0954681875384c209045a044d989de1b92208c51b0a3e1d3c9b784ec862f43f46fc40859a16004c9188d39010a1bec37c837106ea0c5c2088d210b8e202c2d184c32566320495591a70b0e319410e8cc3063a210460c82ef02aa13cc4624411862e48c469c84c12c790c5e26c831708223d7c64044118a360dc4089964c862f0c5c60c84d9000232b467e859d007633642088d211016320402a807b0eaa1d1c12090fd1a5645e422580850b8e1bec37b859f0bd64aacb2d863f0cd6330c699823b24d9104618b8c191a2e336426c8001195a33f42ce803b246234e42dc87490cfe479c6618819108e47c4272807b00aa320218bc4d9010a05f418b8d2100ca0004656922128c634cc61b841119b1136667e8085000232b426c8d2108323064032817d244234cca318c3724ea17546618cd90cea1716130857e89b300046568cfd0076171c4058c81062e306420b8d17255a4dac6268d2b19b22da43c091f11006056464b43178b8e021428f8065043a49ac8f484c8810b0c5c67684d9010a34e4375880f1a6d136667680010df20dac37b83751a421bbc5ca8d370dbe15ac3a943178b8a342c42383171a42138c5ca43178b8a342c2ea84d906e20dd48a095cb062d17161b88375062a0c4c7a48d0a89b30dc41ba84d90f72171418944d989b21ee60388d0a89b3136469c84671a15136626c85c580de342a26ccced000232b426c8c19005e330c02880810f1a47c4640815d00ed136626c80651a15136626c87b90a3e203c0f6923b042a204a0f6c6f906e20dd418a83130b8a07b2407c0010df20dac37b8375101d1ee626c800106d61be437b83750f72203e46794d68f73021469c8ced0dd634da3a9c8cf239d136626c91fd1a1517b601f806102d602222d5c37106ea1b3418a917681d303a494b90ac8b070cb47ad457f847e4e1a2bcc5791cd635740aa8e348af338bc6a081531a9515c61fb8ab3065e2aba1fbc33106662d621f7c0130b564dc21f5c03107ee01ea19fc00f23c10cee08292b6804b441c83a910480430df4aec401b86764a12009c5f5002615c42c183d118de0fba009c0211152203c01088a9004a006c009888910c606a44358543215613ec044888d067e15645f94021804a22242bc801b0042579445b8c390afe22842a2889901ae0fac43f837d2bb21204481457fabca22dc62d83eb10fd)))) (q (q (ReplayFast.packedGroup 6 0x3402101d1f91991047e08f820305924d2a147c263059630f2101c087023e080c147817706ee0dc4228806300ca017c65a82791886097c50982411a051146043811f0406010c000845104224eaa228c04301150b2e290851b0a3e097c625428f8002148428d851f194649e491884c119561ba46544203823e05dc043800104060a3c65080011a02460c5a382230596205489887f9005e302a165ccff0cfe157c368936f1a110a3e000828f0592328411f8c28851f340c00082411941080e08f8087010a0004101828f07be0b2c65182411a310f7e0008c0104823042165c085010e047c101828f0526000420d82cb194a1644017874907bd0b2e149841b0cfe00042c5824123f2088c64c8b6b2c1a1a7c13a8c3a852724d4687428f80020a3c149812b181a00bc16587f885270a3c0008177040619fc14982750d3e2d2c8fc822285270a3c0bb859523f22ff4000837706e2088c13c938318050a3e228820300021bec6518d0d1a32303c33e8597005e45cc3be881f0f420a4c14783bf04ba11cc22592372c5a346a239c01300920dac202857308e6311c03593de88e7097c65c84d9108d114610181770a4211cc20884b31a1a34646168451143912ce10184110a4211cc0bb8001096616546088bfb08a215745a489330b5a268411145958836286a2aec4111436106c36c4411800215742088ca48abb090411f8c2e896700040958c0d18563d44165c77921220b2c65b81bf134216b430442cb80ae5942101c17700021bec37c86f70b520b2431c863f0cd61a24acd822304060b2c0958c2b1a22171465b42cb86ee0dc413d82cb0002300c64c8cbd09663082165c0010b760b2c2ae8c01194e307c20d826100564ac22aec591047e16cc5fd42cb968e2d0420d82611825080e0008ca3181e30b468d8cb9047e1e720bbc00106ee0dac12982c91311047e0438001023e328c6868cf302ee08ec1018c0f082e1d5402b8d0123f232e2101c37706d600041298d0102fa00f40e6c065011105de043811f19e634340e680850a360dc437b8203082e3404607806502fa05dc2ae82cb0b2a572c0d1945c8b2b148437b857b26da16e423842cb9a363434623847905951576344903a82ef0ddc1b8831704fe4d3c344855d02ed0c5e1bb837104ea09ec2ea88308407021c08f8cf31a1a073437d851b06e21bdc6478aed02ea080c33586770c72435468d420386e2146c64796010002328c1018317089624f43f043178406112c24c85472b6e3402101c6f726da572c680411f839a0214000811f025633c42ce83171a22080c000812b062e34442ca8cf109d61064606806502fa17f47a89463185517f6000812b0b3a00ec37d86f70f021f44b2f8d130b4e2dc431f45958cea00040958cf100760ddc1b5823b04a61fe43be91310f42205493e8419181a165465b8261051d0c5e678800102561bec37b8689062e303420c872f047618f481d94b10896097468992c10f96424490085fc8e5f10643448001025600ec37d86f7274e1fe42258779000618dc848825d0b4e4804304cd130bfb1ba4409431782ee1bec1b886f701ba15742b9934f21be18dc13a823b089613ac9d3417780020ddc290836b0dee17f208fc1cd010e021400083770a420dac37b867f02ee105418b811f0d12267c2ae85fd88e24dea2aec55d2cb216e6009803d06ea147c04c91d10111157602f9658823f105408f85b9007a146c1b885fd1925047e2ae85b7082a19fc000811f183e00f4000851b06e2320c2fed3bd23a658022aec5b7082a19fc2ae45b98002329c0ef8c30862f021404381cd02ee105437d83170b7217f48bf8c128bfb0004600858f040516e60428087039a05dc20a858f0cfe00042dc91750d12329ca04927c8b7302140438317082a19fc53a84150b1e1a242dc8203840649f22dcd1f91a090c5e20a867f00020ddc1b88223062e2dac3448cb516ce32f218bc4150b1e19fc000837706e22dac344827b16a209846538c1300761d220bbc67f0002327c2c88317047e309c2fe8cb302ee30242d9c41b005e1d220bbccb30002327c2c8836b007a16ccb068c4100be02240bb818c8b6700f400085b309d50c5e0008c9f0b220c5c604841b005e1d242fe8cb2862f0ddc1b58001062e094c01e859519de16ce03293aa8b2b00f4b0943178cfe1bec1bb8371062e30242ca84eb0b66173434482751696198410882788b6747e467b837706e232cc13d8261142516561bb837117122d1c344821119ee32cc13d826116f10c5e0008c9f083600bc5c487f90d1244c467b88150b6e157a0e6c087010a00041bb852106d61bdc12a846f062e33c464f8cf319ea19fc0db8597048207345c58b87125e2d1c3048451184e16541118c0926de00bc67d87f90b721b3c39d4595842216ca0e6c1cd0ad633cc678841b09d649d460441cd99e6000464f8cf50482165c678867f0df21bdc397841b09d616546048cf900ca1b2c15681cd0efa1e8414983bf0dca1c9427791df0d3d1cbe0098cf30002327c67a82410b2e33c433f852108de0ddc1b582550df61be45c38b89125a2d1c228869f0b0e5814613919f0b6747b4659960d1881165627592310dd233ea18bc52108de021c00083170b2a16cc397874f10c604ac68985f12cbe13aa431c0130e9e19ec00086fb0df2113420a8beb0be2266c34f8ca90b0e) (ReplayFast.packedGroup 6 0x105467d4317862e10545cf431789822e5a173c2cb06e20dd4189846718fd0b2e000837506d6460c2ec82cb09820dc411083d71eb21b941898c7f052713bc370428f8a4e14c49e2854d06aa563a12cc5270a621cf2101c1ed010217640438001044228120f6d1f909b20214043808106d60dc40f696350bb247e4165836b06e20f5c372804300c613f404441ed810247e48c180850ab2021cb0a411f805e015403e40818102021c04280010df60ddc29086f906d61bdc08f81ed29ae4fa41fd869304aa0f7c14782e70526080c261846f04b204ac66f82b51a25096612c8317082e336c15a8cf8862f1bdc5b68b470d7a090469242598002327c652841704b10a4e000837706d609545ad8b430526105c18b8241193e4894650431799ea4894681428f851e301418b8cca87bf004cabf9464862f2d6c20b8cc7244a3322173c001180e30041ef937d182907b6000836b06ea07b208fc081010e00041b58375023e07b640782d6823f004c042808701020b9c1b8836b07ae1bec29086f90dee047c03093e9177a1c9c34981ed08de0c5c23985870bca10f2239c36b00c2178c21ed26b031907b6009817300c21bec37c85a31eb248ec2f184ef03da551c2c3411f8026146c1b881a30dee1be4042808705ce0dac1eb86fb177a1c9c08f85a3247613bc27e81ed087a178c2c38959118625a4473895b0352515221ec83f0f71047e0428087023e1bdc37c94d72ca9104619394ba823f0dc41b583d7177a0b9c261811f24ee004c34993e90a4211bc37c86fb062e10442c385e30f7110462f287b8862f00041bb836b04aa25844b2892512ce120c14942e786e20dac1eb800106ee148437c86f7055a535c10184c327d22ef4349825508de56e492d8202851f00046628c9b056a334a101c0010406327465482b718a1080e63182b505723162054c59f015105de00084111936308c1228cce823f018c10a926a81531a4c31c4081810e021463e8081000202a41108179007e018c04440a9810200046518ce10a360dc408f8cf30152080c5ad82b302ee3172101c11f19e602a4040800106d6146c1b8837505aa05de929899c823f0004670836b06ea05dcae4811e82ef000465182b5056634742638c5c815302a41b5837107e258d416540a9810200046518ce1199a0dac1b8837502ee02a41598c5d24a631dc8fc8c8f07ae32e41898cea82ef01940008ce1199a0dac1b8837505aa00fc929808d18ee431c8fc8c8f197251bc67540a98df20dc41ba91f9015232e4670837106ea347c18a8b56810300046518ce106d60dd46078227005e080c16b8d1d056a03345ad87792122020408f91f920f5047e6668001194605dc5a18241047e10f2040cc0f19c232e402b80811a3e047c68042038002089c6078ce105ce0a3c686820323f232e408f85ab1a3d0b9e000822719c233341b58371062e323c1eb83c516c10a3e1b88375051e47e408f8314851f00041138ce124aa047c65c8d1f05ce0a3a18bc4c120f50a3e0008227199a0ddc1b881e9275e1a4430a8d1a8407105c2608cf2823f1be41b8837501533d242e883130dbd021e04382031a02080c043811f010a11cc6078317188e4e8c68d837706e233348fc827b051e32e405485671456119c36a8d1e815333342df84ad0f0e1d440008ca3185a00cc054431782fa0c5c2ca4473999a0004651802f275e156433586970dca34641df82410b2e582221ecc2d05923462101c11f010e02140008203087a11cc0398223140a01cc000837706d610649d785590cd61a4434b86e504aa0efc2598cb50aba5882259c37706e209ec91885b3096633022d9c00106ee0dac12a85bb0b6609846988ca719263d7c01788390ea516ce02b924489d7015cafa447389d60214043811f040610f49d1847306ee0dc413d800106d6300c1118c130cea09845aa869704aa0f7c5a0447382fa01941b584728b2b0194798456780ca4edc1a0946289d7021408f820309d610f42b38c0b1a12165434893ae8b2b15746458cb506ee0dc413d8d0504c22d042ca86e10b6605f455d45b39916146c1b8855909ce2dec0d181ab1621165628d8371060e0cf41a081a316ee2aec0d48b108acf021408f820309d610f4b12800106ee0dc465a8ca10b2215749d786910d2e09ec6828d030bee098449186d50d9e49ea2aec00119421bdc120823f1a0630a434b94b489d70dac4c48697275d12ce65984c1231110f68fc84b326de10f426cc01319160dc428d960100da4ef40df836b27bd10f68ee8d09098210f2259c2112411080e08f80850966080c65744b382e212cc602802f06d61564664923109b205ec0c644d999ae321c28184e5107231b2259c1710dee15643918697199e05f42818cc902fa019491884e528c6335c6368c2326c247ca239d463031d05c60008c9a823f000408f84eb02e2164464d417182e2047c2398087096613642758caf0aba20648f88057000257d464d455d8b7658dc2ef417182e2047c602417189d61364043811f08e612cc0b88001195e332c64d8cd1187e44042c8826700b643ea0b8c3710a36592c02f8171011232bc6658cd1008600f46638567184513ae043811f19991366043811f199a047c26c8cca8967333466584b309b3332420a8cc7246213048c544b39992146c1b8827523f511ce08f820288a355bc3df42cb89d6)) (q (ReplayFast.packedGroup 6 0x3a0c12f826125e9144647088bd0daa0464745423d837a05dc1b280d5038608f2179c0d502ee0ecc1b281c3037a243c1a1823d82220b5206ac177076608f448780d502ee08f41da83b712122384482890b030214fc1c388b6847b05dc1d9888101aa1bf411e8177076a0ecc2bd85730b0a1b7c36582f312860c9436a8fe307a64162179c5730b0a035437e82f30d9608f40bb8585076615ec36f81bf0daa416443983d30d1a2ed2179c0d50dfa08f40bb83b5076616042bd85730b0a198436f86cb0b0215cc37e863905e624844aa860f19c90bce0df86d510e504b629395c681ab08f40bb83b507660edc1ce80190046035447188ff11ce23ac472822b052e0e0c47087af028e22e4191812d0daa0bcc3d3943685e741cc3d687b505e61444467412d876e0ecc4758323052e0e742bd85850dbe1b5466a8ee11d161ed40a9812c8f5f0d242bd8573037e06f447840d582ee0ecc440858502ee0ecc2bd86df030214fc47e83b50032007c1db80d5073a0efc0df887b10e21b5419282972a4621543d7908f0e320bd417986430242564444148fd82ee0ed443b48f1a5ce54f246ac657018e4be240bc1ab22b91e0e32188d504c60984702426b852e1e0a11ec6b702ee0ecc1db839d06ca15ec2b981bf037a251caf4823d124a238c49389390daa4b1442b89050f621c2ca22871d07a654f445f423d8d6e251c0bb83650e1e251c2c28177076615ec36f86050d6e4cbc1db83b3076a1adcaf488f1073a16042bd871d07a646c4298823d130225644758945050e4ad41c181810456092442a423d8a6206f436a92c510b21e6c135832519d208f2135c1bf128625c41158287102e09aa11ec6d507060c949808f8f047a3d02478c8fd12fe2544478896c923712ec91749038d7a2592478c383030214fc45bc22b260105de008801f116e1bdc1b58521120624ec1ee8723010223c40bb8961017123c62fa88b70dee246c4ba85730b0a1b2c481836b07ba24ec391866b125602041eb831f0a42147cac1869722be11b426488f102f613c419e88db136e53fc4c1491b916e17d42b985850dee1b2c481836b07ba24ec391866b12561af41eb891b0a4e0e1c0408531127e1af41c380810a42256c309896512c312749ff495b8d7a1bdc382884320e623c475a833d12b124fe0df81c10c0a1a24382827b1086250c83984f128a625a2495c08108261bdc2c081bf037a32a465f8cd3047e09046198d252b0602a4225846d1a3a33e42dd892a923715cc2c286f70d9615ec4ad891b067a1b7c4bf86d51a6924ee45b836b07ba240c2fa8573116e1bdc29085810e42020431c893b12c215649ff493b8ae6161437b86cb128e3492481c5f50ae6161445b86f70d9616044818cd31a6e24fc39086391276349433e85591a2524fe2fa85730b0a22dc37b86cb1206241449f8d370102249449c87230a4e14c42f490e5176a210c19e90731d6a249a4b3c343176924ce4b0893f1276183449949638e2e19bc2a7496192c2270430889a892c3184c30789a48487258412282431e6d25866e582411b99257e0e081c307160de24adc96d0d7a26f24a3c8b30d7a21ea49ec3b7071e42fa49bc1611a7524d68839063108924c62a18019003e4a3c0d183bd01b124be1cb80b8925b16042b99061072e18dcacf4929837e070c8be42bd8d6e0af21e3c363078d248e47f83bd12ad233e13087188eff1bdc467475d8dd63baa07bc0e30efe1d7407b4903924a1af449f48f192161af448e48df837e07045da868704f5233e1cd90be918b0d9418948c3876622de1c690be87df0ee4117827f072e0de415282a707de02bc05980269163121c91648a991424c4c53a48a1892a1224543489983ea44f2449c6d514b12236b038a1d144a1834513488993ba12344eb487f8a8e21fc8278afe90ff12342498af890f327c424289ee90c72a442428a86906309fca5784d8902700041bb898904a61a24256480f876e4c42401d38b032d1f86106944a8c6b18d49fb47cb877a472a301c2370c051ee6364941b297d1e7608d931c8f0b184c39d4767877a1a72310c37d0c411d4e14288448ea30e1c30982588e7b0e340c7873d03190626059953303111d3e0d2946d09651cf6aff861527711cee1c092a707991cbe1cd90c08dcb18d49fa43ef845e09e485e83ef04a51b660b4876707951b0e2a187c88d3b150c8e5801303451a4619983810c7f06a47ad461f874a4f1230ec6bd065e578a30dc02f00ae2ce40f8407780a6059403b40298062105c0144615813201140094609834a0d940c745fd8a860e6c0c6818f2692472c0d1809900250be617c85f90d8218fa08fc155023d17ee035911e8bc7481c8cc88028b0706a42c145c58bf60274224401380261e12100c013040116e600994248b67004cad145ab8026562a2cac0132831161e009955481fb004c07e45678026528a099c01302651576009949689b3004ca0f40cf8026033a263c013284112ce00993de895b004c906447380264dc217cc01305f1119e009861e887b004c9c743fb80261a720a0c01302810426009810887bf004c30d431780261872173c0130d850b2e009910e8463004c11842038026467a0f6c01322b1021e0098586804f004c0134085a23a15d42244081810a021c04081ed04065924165875f05960dc41ba831308ce0b9c26083171a2a) (q (ReplayFast.packedGroup 6 0x104c20b8f09127e0b4c20440c98076097c556809301921de24a2c02f0e8a01ea406c80d00c2022c044821d02d62514774480da2a239c40f4880d1dd125168c78e3a89d713ac8cc88e492871bbc774493f813a117c892493d8a4e1af441b90e492630e6c387492d880a24ae22d84bb0a4524a6007800b02992496020922a87df0ee49a7822f04f207f41f783b9045e09e488686f90df6415c101862921a9248e2468550923b14dcaea48b986fa22e2140c2850501160e1be8582922f14c4968491580720ff230cc58b0c31240e20a891491eb0db4a6f48f1864653fa126c0010499239602b83f8887700fc21d45fd8efe17f20cdc53f0335131e1b784c68b8b11942e248df88524882124c3830491236e1929020918751b4a0e48bd8772553245cc32126a522b61c18fb085030e8414045b3872616ca44ec1ad2ad5223e1c1951e91030a2ca9a46678652199a019c3af2635001e019800687530ea4a2244c786ee131a43bc3b321fd21266da87bc8f070e6ca0192e08dff1544324d2bf0ff518de08393ea87c3149c50843c3845e524216bc3e10a99033e43880cf038718dc33040cf85ae033c4388649072e004401181c30dfe21da0e1c8772226063407881c3110a15cc2c286cb2b3e1814459887b128e0f0c3c183b91101070e3d5959f037e00440e080230386221442f81a910ce0ef42a190a304f6204c345855a8f5722f444243c387861c0442487ab12611e0e0088023217e204c69b46ff9f0a0ed440989248c9324b443842d785ae21c231bc39912550b5e16b825d0b0215ec0df8019003e0364334863685af0b5c32486ff10da06fc0088019037a0e5c830959f1256223c3028693116614a4a978223108641cc39393ab28a613d444e46ff85ae2212324c8ad11090b5e1c5959f021618b4317860504ba06fc16b88b3111e220429488b92a3a192443386370f061a1c842885510da41f44b389470dfd22e639088a5258a215483e85f521ca21ea16bc3b307ae0cf4436410b8cc224b2067c871019e042c1c5959f05ae18b433046378f0638ac12f8f8685af0e2cacf81c1037a094c05b85f510ee0b5c1d985810ae622e431b42d78b0215cc31b8605037e0b5c4ab8943129a25141c285290e0a210c83c907311863b5ca8e88e529f25302461c721258a254216bc1bf11720edc32482d70d12043446142d79dae097c6f7410b90e20b5c0678871110a237c1b2839d11e21814316862f037e004400c81bd1166223c43683810a521c1446d884f0e860f2c18f821f01120cbc085887a91bf1814478862f11be0e5c45c48df83860704475894d11be0e5c1bc48f190ee22b614488ac91d71bdca8c48df81020e9446dc8b310da0e0429485e90e0a2ed4427831f27f522e685f81bf190a325c130868911e10b5e1cb959e819f21c42c0857b037e070400c81bd019e232c492838b174e415c129865f235e1a24a8e40cf910a21c416b80cf0666217a067c5810af615cc0df81c10b0a070c0de8903072e567c12980b70c6e22e413d80cf0d12325a45cc903072e567c0e081bd04a602dc30283b9077a22e446f838111b64e244c148b9917223fc47a88eb186a14a4a1587be920706f41cc8cb10cc10b5e16b887091ef21b41a0888085af07040de83972b3e094c05b82d707020df447b8927123a25d447ec347021523de2c0857311ed0b5e0e081bd072e094c05b959f0b0215cc16b88f78cc218da16bc1c1037a0e5c12980b72b3e249c16b8193295a0ee446f831f021623f246fc1bf11c50b5e30282d7074a237c1e585050a761efc83e952f1365237e12e81bf03820e941e587bd0f7e41cc83e87170c8609ec1de892311ea0f06294952e85af181412e831f078223dc481885520fa0b5c48e892311bd23de29d88f7077a237c48b4903863e06fc0e08717259e190c366827b12520ef419488ea85af070c0de87012a5e1adc29482d71205238e4719354921f4e4c131908486c31b541b040ad806602b48b9490b821a243a461cdeb04c2378a40bc05d07f23c6c8f98f0c8cc322b437b85810af616143bf893d11860ed444088770cc2193440b88a50e3e1b7c82348179216219c3bf853f076a21dc37b88c31102241c42d87730aa6205c42f493d910a22b449e88670efe0e6c49f83d110bd24fe0d48333271222041dc88770ccb0a243329086927b22143bf88ad0b0215ec2c283bd077621dc44086610512193436f86d51f6924eea3f83d1069924e639492e092630c8414b9536925718b4acf4927873232c2492c3b512bd243e6f18deb04c237920b6c16d1261242e37b893c9213219c45281ad110924160df8011003206f425080890d1e088a47ec32f06522562478c1c10386324c1bc489986722262085c1c3037a042a476c8312815239e0d4942891c71ef483c907310e5042e08582d491c30e041978c7321c9233e87a95d6917b217c0d788a48db30f2c3e0873f037e06f436c8bcb0de922de476894b004a262a441c53322b921ce9c994b3210920f683e93188f5f14cc293854c8f5b1a4c11147a784ce098c7b345118a621c5a179c6f1107a0f3a121c57b0ae606fc0088019037a02242f58222847b090c7d74177879620f43794147910a21c414588ac81ab16140bb83b30af61b7c17980d5076a0edc1ce81bf0032008c11e8343068a051c28888e10a7e242445e86d50232) (ReplayFast.packedGroup 6 0x19ac08f82770cc5047e03e8f0f009e3bcc04f8d67006237b47b080e080f705bc00280c91daa01f4787804f1de649f478d85cf1dfe01c403e8f0f009e3bcc01484251e12027c6b38031023e01ec3a390fd22da442c27a88630d123c8a0b7c0c91daa01f4787804f1de649f478d85cf013e359c01880291dfe10940388f0918ae1f4c3a6816b80f6047e02a910b09ca39c2064c07d1e1e027c6b3804f1de600c430b409f805210b477f40298052359c0278ef300fa3c3c166809e815b01f478785bb00a5027e77088150e8e013c77980291ace00c403e8f0f24fa038478d8ded04ea3bfa014ceff0052014a045c2a5262d00a677f8ee10052022c6f64029809e3bcc03e8f0f0b1e06cc02d8f09102200a2045c06503be3b2c770804100fa3c3c0278ef30b1e09d478d881124fa017440a8e7121fa390c064808880fb01f46b38e411dfd01f60458ed500fa3ba477f8ee1000e3b2c2d2939680fb022c76a8057009e3bcc018809f015a1e1c3c690fd23e201f40b18e3b098a484c78f409f809e3bcc018808b1daa105c77f8f0910164ab404f8e70815b022c76a8057009e3bcc018935d1dfe02b44058e70815b3bfc0458ed500ae013c779803105ca4a642b181eb0b7e45e412e8f1b243600142268f09255a027e77091951bd9024e033809f288d022e14e842b1dfd013e261804f1dc101fe265923480a747e476a404f81263b2c03f843500a637b402f804f0116096c787807f09823c7c0498ecb042e250a04fc0d9033a027a03fc0931d96014c6f6825b1e1e38ec64a8d67005a01fc77f80ad0826106c73c8f0908b60b4c2fd40ad9daa359c787811f02d602b42e68f1a823f359c76a80571e1e3c243a4858b00f600143a290911ade480478d825d0b9a0812056c5bb104101fe77f825b1e1e05bc78d85b7023e001433d858b01263b2c0298ded1c761754056816b0bbe3c2440c91f100fd05be0298ded1dfe107c13a416b883a0b7a08fc0931d96014c6f6825b1e1e047c78d816f04ee173c2fc820b1dd24e743778f2305863c7a08fc25b1e1e024c76585b70cea047c8f8881902d63c2420d85df0b1a109a0b5c04f0861047e12d8f0f01263b2c0278e3b00fe10c4784407f883644ec03f8eff1ce2058c18d8ee88127014c6f6825b1e1e38ec01b8093023e00140b5881522623d443fc8dc30476012423691bc82d73bfc0038ed51e1e1754056816b0baa09dc102c5f90cd1047e6b380071daa3c3c01b81c50cf607643c0913123e2205477f85d5015a157c08f85b71ce23c6c0b793730c8d02b620982de8127001c76a8eff00d21032029c09300a6359c2118efe80a7024c20983f91d96001c76a825b1e1e38ec01b805301c21584056874723e2370c0029131103216a423687f9241608ec78f82f902d73c6c2db86750abd024e1fc8ecb000e3b5412d8f0f1c7600dc214825d04c63c6c049800502d602b46b3416b84b63c3c895816b1dd102b61fc8ecb1c7600dc0ec878123e2001c76a913b1ce234a477f409387f23b2c0038ed504b63c3c71d80370852098c78d85cf04ba16442d482c91b86024c7a8823f015a1e0422591f1080a002c0218205222e359c113913b060639c2214c429000a0b246e1857f085e19d40058f1b243a3bfa217c591012615fc11f80ad0cf6112c8cb8004885319ec210c1d904824e121fcce3b07f200b421043f987f210866b38eff08461084774825b02d63c3a213c4c11e3d108610b957a87f316c4027825b1e1e38ec64a83f902c605547748e7108423b54903878d23e21594af98f09082624b477f84df1a4d108618d8efe87f30fe420f8efe87f3178c76a829da3f23bfa12dce3b04b637b47708eff086e359c016829d1daa001c765804f226e01bc738815501c6465489d8ee90e8e08643ad8ab529b9096e12d806b1dfd096e89b8efe8253038c09441df800e3b820b5c4c10dde3c7a064c16b1c75001e0038d671dfe032477984370086108c03281c503d24eaa064c0c904b63c22064c0c91bda001c6b38eff07f23c6c13a8413085e077c7878dc30b7619fc6fe43f9819237b40038d671dfe16fc33b83f903be370c01e8dfd1e1e10bc40643f99dfe001c6b38065082610548938f0e84b703246f6803b000e359c77f92ad11be3c3c1fc87f90ef2424440b825b1ce10fe611d8241047e00146e1846b23d903260038d671dfe01940648f090366495c78740c9800e359c0648dc31dfe0194214946309e64a32064c05b0b3a001c6b38eff047e2ab40498779015a424422783f91e1200a646f8f1a800f3bfc01784211de616d478785c7000e105c7848f5d255a39c46f684270192370a003c5b51e1e1084779859d005e015c77f80071b86109c6f692ad1e1213ac01487551e36112c226823b24c200122dac4211de6167401780571dfe16ec20c85f1129a20443a4800504ba3c6c9cf8f08884300bc02b8eff08423c3c2c885b507f2481c78d8ded04ea104c20e87491e1116d60178787212244c44a28f5103b2104c6e182c90009108677f84210b8e00bc26195cb1c7639c489d81550e8e49c48988f1b243e07643438004884f097c77f859d0b6a07649d48005047624fc4a68f0f24c2109c78d8f09082e13aa4a6c057083248048488944884f109c77f493f889611ac0148f088b6b097c02b8c950ef21e0484891f107f207bc0708f1b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186a206c6b70de90feea5f86c9282d0f1e1d2822b06fe0f1a1fcc22f06ce0a9412a90bd008e009a1f7d07920e6243a1efc5070a0a0f4e36984cc86370e6ca9543178d0a20ac842430f86520cac1928ada861b01ac42043038a8606fc0d142f986fe577a173c52720d64b12166c3b9067a4c92074c0e90a450b2e32b8f3e85870e6cacc429d804e02bc0c7427586da430a03ec7c50fbe1ef483983a50a62149c4b1807c841b083449240118022185212dc0110ecd090e008869c847b00443a7420b80221cf2009c01100250806008820083db00442dc41df802216ca0e1c0110b550706008858681fb004407e41bf8022159a099c011026506f6008855c8373004426c416d802212ca0a3c01108cd0506008843c825300441fd410d80220502084c0110211042e00883de81c3004418b40df80220b9a06ac0110595033e00881ec810f004404340278022009a056c05d2421027e187870a806f06544e24023806e04a200cc5270a5e122447940118032151c08680df10da035400880230f5650c2011c573021a1614436809f0d96008c06f8019002221ec4598947065e149c6248f8d073e23da011c86d01aa221200fc3af2115004606a888501aa033c11d80110382008cac288b303720ef429888310c861c5c42a907d025a17d44a3401982da229406f886d01aa006400f810b028d007e2a180ad0942127c070808124c9006643680df01aa033c11d81470032070c1b2818d02f6077a00cc86d01aa037c067823b037e00440e08019037a007c105934309ea0204044821f069a16541de95851109082e43680d501be150c2ad80cf0476051c0df80110382006401181bd041617642f4868d0112087c2fa831f069a0eec41895851296263c1d78038841721b40df8011003206f412d416d81be21b40df8011003206f4452816d041608f40c681df0486096e11184fb2755090e43680d501be17a40408243217d08f643680df02da082c2a180110382008c00f8365047a2414476423d8ae604342c2886d01be0e4c365839702da082c2a181bf002200640de855b04b6061c27d808904461a4c43889470479096e2b9858507261b2c105818b01c2096c28e951084b7150c2ad836b037e004400c81bd0a4613ec25d80890f5a11ba121c3bb02d5082e94981c283bf06fc00c81bd0442087c2f4925a8387150c0df81bd034605d40b9821e82db21b406f85430af615cc0df81bd038654f40b6818d06ca05d20e1c86d01be043406a810b0a861c942b985810c72156c7d989330936090a086c0df10da03540df8011003206f43bf839b0cc20eec2a9810d12760884105821e821b077c33040df90da037c06a890910da037c27e80d5021905ae2fa834c821b221442f81a910cd037e43680d50b0215cc06f810b0cc218e439281bd1e323b8c7668241019d037e43680d5003204343bf90e70aa617d406f825b176a0d341dc91bf021a070c43685f501aa06e42a980df04b62ed41a6877f0772077c45b932112621adc07885810af619a40b5425b90da154c0088019041717a404440df8bea154c99080f101aa06e41cd877f038606fc00c81bd003e087c111834d0772077c498870d0d6e1a3445b80df02d5077e1cd81c3003e18ac21f416b82d6077c490837f06661b620efc1bf03be3b3a0b5c1bf118222fc1428ece821b17d443680d502d606fc4cb88ff12ea0df419795010a7e238c3de90bb12ae41e4321810d272505ae43685730b0a1b2c4a380d50b0206f476f8f211d92033c120823b070e3c5438080a9109e06e45da87432afa221206ac57301aa070c2c2810b04160d0c365823b019e05ac4a38fba82d715cc2c286cb01aa0f4c0b5894719a5082e06a838b2b3e06fc0de9470840b1b5c00341df850a033a0dcc3a511090676142822b074206720d9c9110f7906768838657211105e6292876a82df08aca43416b872e42fa093c6d3000d047e81c92ba81c3004400f80c9831a24bc0c540ad80220064011801f093e4ca204fc39311f902361978c4880fb149c39d407b877a23aa029c1d72759013e35185f90d4900e63699007253500a611280410441006e186830906f1001e03e8f0f009e3bcc01484191ace10547848eff11be3c6c20980ad00ca0f8c03d8ee9000e3b2c0208ee10cea006c3c387890f16207441391d90dde3c8c78f93b1000a17dc4028dc3248e518c106925b23ae054476a8e3b1ce206e413082e500ba00e40718659024e1cc405f8f4e803701f4787804f1de600a420c8d67082a3c2477f80071d963b8402088df00ca104c02984e51ce2205c76a85d5041a0b7c3f0929f011a006c1f78f2a80a701f4787804f1de600a420c8d671dfe104c946400780f63ba40148413009e3bcc03e8f0f1dfe02b420c8d67000e05cc0bc8e711c76459c3bc90912532014a003c0290826013c779807d1e1e3bfc20c8d6700ca518c6e18ee100fa3c3c0278ef3005210646b384151e123bfc46f8f1b0826163c33a800680f701f4787804f1de600a420c8d67082a3c2477f88df1e360194209858f02fa518c7708dc30cea38047658007a53a001c11f877d1daa1e842ea935b05be37b2014cee101923b5404f8d67009e3bcc018807b103247c40708ded00d200a403e811f088217540b5411f8052109477f407b81923b5403e8f0f009e3bcc93e8f1b0b9e05bc00285f900f6) (ReplayFast.packedGroup 6 0x51a16aca65012a0c840e2ca0b2a1e295a03ec53f076201f452381c514ca0df41e687bd20e61c5c3219079272602ec9548a57266a282a0e2c07d038a10cc38e8a8d05aa1c7c1508a8a85ab291c510838305470ed49518a570ec6282a150c3b50a7e08bc31a82eb14f61fec9f241c5871a01f45238a8f070a071454581e3151a0a84510888f1086282c83987632552295a150c3b5045e51248658c8725460bfc52b41e38e4210ca0e2c07d151e149c52381c385ce439452b907d0b9d040629383b50a7e08bc1e182eb14f61fec6968a8280fb14fc1d8839300fa2a2c84d89d902022a3c37b938914ae0ee414f826f242a0de45108229046a078c53293cf06660dfc3de87bf29f642ec401907321ee02ec32181130e2a1b3486281ff03fa070c06f80fd0c0a0b740e294cc83c71c7c1ed4101a136276429f83b102422994a47838108221ef43df8a5720f241cc83e83b9053e530438a871702261b34321831d03fa42bc080845914f64b7c510822f27ba12b203ec07d151e04840f185472901078e03e8a8f0dee0e4c1d880cb14ca078c1e7949d065228841378a5683c70e4c29f83b10f7a41e483993930e2e4b1405d864314ae4cd414f90af02220fea065c71d019501f60f18a8d0242299403e948e83c70ba4293825d0a7e0ec444d866b037629946fd873b2912523c2c987bd20f241cc9c987150e2e1a9c2de84791049076e1c487210197032c41441bb87624d1498e93c503c6295a090d4b901970d1419b80cb13b102561458a21045e282c12e950f14ae025452390b30a7e041405b89d914f610448ae838120f22a3c3fd81bb27ca2a2a082c39703a64eb411781db216604141a382db05aa0db415082a30b4e512423984ac812b14fc1d1818106fa0a5c85d93551006191432587bd024241e43da8095272506ee8f58a8d0cca28d4505950f01974e2452b4095812a032c3ac81ba8b9f291c3df950114ca16e61c683b307ae0cf450541e38d9a044c0f145b1866e52e22a4c3b70a8a152492741a78a8a04340d345ab9092579a22cc0b1016a009a1f2c5a10b3e24c21e9c545095e06840d28609021a0dc4940435f8456007a174c2e906be0f9444f845910c20f4c2c5886888b3227c2d5852708b20fb443445ab8a4e116444f85ab035e17d4477895d26860b9c4bb45ababca221a2c8cd070a990f96174889f0b220d7c2d588b50ac221a42b085b107ca50cc4578897091a16ce362908287cb15842d888910a4a0f922d8c869035621822d5c8b50b220d7c44385ab112e1224278888a8b5716ac2648551100e1d0ca80887c8b5706bc430459185d213cc2a989b88b174a4c99e4581814a43ca2bfc6d507530ea43d88580899312bc27886c9297e044485782c90991158e2e2893087cf37fc1a643e587ce0f940c08533081515862a2924f076e439c99085498022068a267c52f18390f4e1e98527110e0e3422c83d110c111b687c90f288b30f9c1f281810a6606ac20543ed8a8a161a1e9c5330a4e0f4a1afc563114d0ba617483ed116a1164293835e88b3158c982858a889b0ef40dc819e87db0ba498282e902a211b422642e985d2158c46b835f0a4a233429388dd09961584463943311b2234444486d30c9615fa1e9c3e707ca06040d6840a85d30ba41e9846d110d0f8e29388cf21c90f4e1c6818d0226046c1e9925d10d10f4e100806b00be0f8c1f6815907a50fb61f184c31b190f4e2618eec85d30f4c1f3852d099e1fbc3ff8591035e152444383e70a5a133c3f7885707da50cc45782e9112d0fb644890e7014a4c841cd83e70a5a133c3f687d507c60f9429284590c0a0fb22a4c52d0b5615242a545ab8a4e22d22a4c54906bd16461e9859107ce14b426787ef0ffe153429385ab116a21a41cd852d07ce133c3f787ff0a9a14942a887eb10661fd43b485b1130e17d44ae85b3132a524c2dac6b70b0b1b4c2c245b3891a26322d8c5f5264203c40b3831f241e1c742d8848d112d16c619889728b570f4c29683e7099e1fbc3ff93c10a9916461f3852d099e1fd43ba81ab298111ae06a818a87a7158c29b83e708d626fc4d7859110ae1fbc1e945918a6e1b4c2b18715074a0ebc4c9895329a243344dd458b88da264a235c5630bea25bc23588330da61642235c53707ce11aa2c3c38d076e08f2235c7eb07a5109e0df93b486bf109c1af846a8aff0f9c1f2853508f61fc4266456389de158c2bf8587260a17d4469896b066216344dc86bd21ba25ec1d98919067a43822c3c5630b0e15fc98285f50b160f9c369846b099a0ec43f588bb11d220cc2c8c3312619162e2c5858d8e3e43aa2c5c901076211aa2c3c20b0ac5161619886f08b03215c9ed457f89de14dc29f820b11f1109e1f383e50a6e109a2bdc5410e42127c2ad45638ac6221a2b9c0810a45159e204911f0ad6002c2024565872e417c057818d0166096a2b1c4ef08da227a102c2e10409158623688d2839b010c0e6455f8c0a1adc498455d8f7a540217bc2f505ee0d5c12f83c889d712cc0d144d986fe0f22259c39720be00440c6446d874a11aa102c6e1040911ae1f386d3253614dc3f94467890e1f72227c605126111362a988c6887b0e049aa44378c0a4ffa21ac5290c1a1cea218c38128761bac9aa442f88520f7a213c515084d10a63f788572575109e3f683d2883f0e248d0441d85de)) (q (ReplayFast.packedGroup 6 0x5b2239c38d01fe4f7414e81b925fe2e9a1e4d0f3218203fc05881bf08990d86198893c83d337449a28bd4837b0c9ca06408d8d7a023203ec1e90aa611cc53285f5148e0df40f481bd00fa27640d4832d13e617f41ce83bb077a295c51a829713562a3414483c906c21ef22d3c5292bc507a654781e909fa06f20f4c47314ca17d452386bd03d2295c36a859391b63ad4282861c83d306f42398a6513b201f40d489f306660e942a183bb2396068c2598a210a7a0da40f48a35150614ec2c98a7b25be210c8398a0b25e21c5a2c9c07d08e629944ec81a913e606f41dd91cb0a86068c09c833328da12cc51081e9146a034422c846a83d311cc5328381050a07a229ec18f031a011424ac3bb060602648e54473a60a06f42398a8f0e3e4c441d98a57041627cc4ec814b02321b8497b4473837a082c4f9853f0bea291c35e85b914ae3ad416ac6d511b50b3e990801121cd06f6545807d059e28d416a8a65035a06bc4f989d9077a11cc54786f726424d241cd81bd264603e40dc844d026608d49a38379058e1d2c99789310d12435a239c07d035e27641d285310a4e17d452390e505ce210c52b9073259e1c5c50586cd0c860d0499343cf828e0fe216aca8b05aa2a3c2fa8a4705ce16e452b42d595160b3c51a85f5260a291c1da807d26920e34870831f13b206ac4f98a0b0d8e295c1d58297258a1b5442b87b105ea044c07f844c859f2a2c298807d075e0b3c53281ad035e27cc4ec82d5151e149c1c083cf144208ac142909b148e11cc52b82970642211462492d9020e1efc05290f718aa0ae41234473a68202ec99d8a82879f01f40d78592879b195c242911083d321140f487bc85ab01f40d7855313b10b3e545853105aa2a34483885510b641f43ef83cd151e149c1678a2120c20f3c53d43cd95160b54546890710b61f7c29883cd1442418453d8525079f124c2a543cd9516439c052932101e20b54546890710aa1ea41c685310bea291c1c187930c0a1c3c50586b70d8e42a452b42d595160f34510906114f61494a3b8a8f0bea0b5452343cd8a6208ac2fa8a4707060f3454790ff076e0ecc4f98a5703024c021e6c52705ab0b5487242d185a20242184d0cf25890b5642181e9a0e6441c54141678a7a193c06391050ee222c2075c531090a110c88280c70cae3772065c49528b101f603e853b150501f603e89f301962a2c075880f14ca17f41dd83bd14ae28d40b38a8d03b60a2495a837d10ba291c3a1932320b627620b3c07d13e6032c54580eb0bfa0ef451a880f14ca47ac0b38a2083b70e9414490652569059e1518a8281d72a3c03e89f301962a2c1058a650702059c4ec80eb14420e5c82f818d016602bc12d8243146a0eec52b83272176195c54140eb82ce276403e89f301962a2c1058a650a862a0c1518a35077a1f2c3e480d101d5059e03e89f301962a2c1058a6502ce2a3a075c07d13e6032c54581df148e082c53283a5151e0fa43df907d08d64b7c53d80b5060603aa0b3d09501d70f6c52b40cb83d2032c0b381db01d62882162c3332b6103ae5328a8d0a8e2a0c0dd8525277629ea036c30901d601b20edc16714ca032c54681db0f8a1f7c4918a8283b70dfca6c81db14ad059e0658a8d03d201f44f98a83091a425c0789349073617d498280ff148e276419885510ff61ffc8398765220e059c51a82a182261132065c1e907360a8453282d50c5a2a0c065852514f618dc9f680b713b2291c85e833306fa28d4082c6572175032e54181e900fa27cc16a862d12620a8453280cb146a0ef4493822f11d618d41628a7b148e041469642d583d20a845328a2106fe0e6c54182a3146a0b542928a7b0c6218aca4994bf0d82291c0a095d90c06120424480cf28fa29c216ac07d13e607a41508a6514422a0c1518a35077a0e941bf82d514f61214ad4864306350b560f482a114ca01f44f982d5264203e48739349089a02c409942d593b20ac619982d685470e941bf9107050a4192150c07d29d627ca0f4c1e9151d032e0e180ca83d3149c2fa8591148d076e03e89f3051652741e783a106660cbc51a8a0b13b24efc523406d80da05320e1c4850cae56a20ddc48d0c9656a2090c54f020b201c3a195008203123488440cba0c229ea03ec07d146a00945414095863e414203ec07d0202025452380cb14420e0c1518095148e032c510838329a22994505810514ae0c8447181e90daa22e2082c1f5065e238a065c095148e032c54682d5076a0a849888a8a8197291c1cd91eb0c5a249ca3b8a8b126242f402385af03ca2994a80950f0f7a4b1c52b4095812a28840ed809514420e6c29f80cb14ca0dfc50581c5079a295a04ac6f704de048452b8a652b4a2a3404a8327141604144ec410180fa2a3c0808a21070e06ec52381c305472a3414582a314c9070e51081bb148e0e1c29f81c314ca282c19783db11c607d452b41c3948e078c5458527038506ee0dd81db951a0a2c0908a64837714fc0dd8a6514160f6c52b81c5853e0ce415841bb83b62a2c29381ba82032a3c03e81c5148e0e140808a8d05aa08bc1da82eb10864c0c48f8a7a82032a3c0e28a47070a0404532847314ae10442c9d11313b1040608081e31515071629f812114ca0f6c0e24473aa1e282a1edc381079b3ad483194d8871308bc1dc826f2892503c1a2d05703fe) (q (ReplayFast.packedGroup 6 0x24c0518377021a129c40280a1191a148a1bbd49f1091024e2a28145076e068c9f3884906e60e2c1bb809290e336ac75681551cc1020e0418401880211022dbcf510b6e09849bb486d8a5e48b2129d165237e094a434c6e92081218e9628ae6879f07f41e7837883cb0794344825485f746e45d382fb10c50d3e1da822f07160d3c15590d71196531ca8d486785fe151c9a48722840708bc0fb8053039254141014863876a08bc475865f0cba1c8a32fc3b5045e0e2c90a83790cbe1a2482b43cf854e07fc1e748618c962b3a40ac3b727ce4d0c1a783d6827b47e440a408b827a022a40ad61b044b089440a821e801f00740079513034d05760ae8d3c90bf08bc1c5926f21dd21269278144840f15ac10348459f3e1acc816867520691ace338867b205d19a6351804f0cd1028e28f86b306f1009e01381c9014520c62938525175d20ae24988fa8dc7151c3714827891a292a090c531024120964f6848913e120865208489148920769a189ce902f14c4ab848158b4a17aa03dc22f00f520461dc880d869a0c3c7754805900a12342428a7e900b2a1c2498a788ff328b43fad10514c51fce544848515011fc6ab089d08fdb0cccaae47ad80ce44520ccc533033116762e0859d08391d16187834d1dc9143e2ff80a108910c3e3a2830f0a1d1d161878333065e2b62287cae306622eda11ec32b16b905160a284c927ba143c83080e70a8e115c11e85310e8a14945218a7913de54041be8021065e1ef485d847929b51d161d293d522961fb440386430e861fc43a281bb0cae1eb4a869287124e540452547f1aa0229123f6c6d50c3d1d16a808a3c8a1f13cc073839720c2051437b84c9147e151c22b86b70fda27ac1d88a610a4a452c3219345149e2744198850f06a654343a247ed895e298429285310a8a0f4429189d1066215349a287ff149e1cfca4281430de2028436684ed09e201ac0424311874a1fec18888068fc327e451d802515111d767ab89d484670e5c1bc8233045e19a2147c1c920bd051627985470e4e4184ac0839701ce08ec3f085f501fe063482f828f0392131426181451e423bd473985990eba1b4437483531e2207ec10c821d1dae3b3420e8d688fc356049a28a4f2bca2972147c61f14d60a3c51f47d38762187c4f547adaa0228a23d5c3a507d11e9605787a4851f1af414747a5816604320eac22f03a91e8600e84b71be907561cb81d4839302bc0e44791854a23aa3c1c0652a11143e1cb818d1dd61ca439384c507a718b4498423da68615148308397095e03fc9ee83d3047a4d340c6829d00260dc4035852309da11242be85750dbd115e99789310c5a1ca21a2c08923ae017c0d042ff8a8a0ef40d281a3027606e20c4c48d13e1039e0c4839720c2143c11791132aca0ed491c90cb0ee2115c29981ab05fe1dd439b89df0dee4c84873934911d6039c160829d095a4bfc3218ba7210a02ec42c89d70e8222c217fc4570356062488990610ee21494287956521960ed4117839728ee17d44ef876b05ce43944e788430cc241cc842864311960d1417f44578312444c83087710a4a143cab290cb076a08bc1cb87830eea124c22b86f72642439c9a488eb01ce0b0414e8531095a4bfc2a58643174e1fec05d87db116227c222bc4570f1317d44f347838312444c83087710a4a5594a3b85f50a621dac3bf848513e11cde2a38b5e82071c8c4c88f45076a040c117932121ce23ac07c87368ecf435c256474d93ce0b9c4f4450f8bea06243b3878320c21dc43a6850f09261dd64fb81ab13b9143e0c490610ee21494298877513ee261448344578a4a27e44fb877f21ca1834287884b0fae115c052905e8f0727940d589ca8e9b06243b390610ee21d34242877513e11d360c4874d0a6251dc3b3876b20c21dc429287750eff23cc4fc477583561da23b8c9d5035627ba3b5c9cd0356279a3b4c75513ad1d9e982874c8eb3151c249886285ab0b549624755875a031c1e6474fa20e2a1a3a6c39703121d2e1e895648e8b28b41d68a63018e1d121d3c48514c506262a28397074e0ef411781a5034603440c4810c874f0e9c2a283b7034604ec92783b728da0e5c06c800d05391d262a283b708d90e9e2c583a7035e272c1e983a120c2275405d83cd13ad0e9e1e980bb145a4d0c52783a720c21d121e9d3dd07a51d165168a61079a298a39ec06b004d0cee1cb833a8e771b548db92c48e7312245314737895a1cc686b874a8e2f1c6c4bc470183fa431237ac3bd0bf9060e0c18299078d18e6152831c839302cc01341c7838e072431c46ef8e521e0a371c4a70db31ca478546338c66188c04346cb87724ba2360c723220518ee298863a86170c2c35886e28d730ef4117839702061cb422681b9026651d40d2455da0f2157234ed44f10ad191e1b290f882070e5c08146398c72191a346c5270a9e43d496f46858daa2e6a331c53b2175198637c913e85d3074c83441f385d207ca32cc2e90d71002617480088c9f0ba439c464785d21e922b4c2e90ad1191617487908c730ba439b46378daa2f5a31ac0bb02264a3a318c3970a7918762ee86f28c370ed41c5822f2466432a30bc7250ab518562ac8ef48c070e4c29e45f98c5e02dca1345f1854a06e22f1c22f072e0ef40ee940f028209fc06980d103bd173e0dc92828b7302d423545af81a6) (ReplayFast.packedGroup 6 0x387a118c49313b9009e118802687f70eac39d41f3872a0fea02ec05d03e5108e242886c868f19f4359433b868e0cea0b7c28702dd04062978100883f0efc2b843f38766107a181c3bb06050e9e1bf9066840b132c102430983561eba17bc1af0f550b5e049807c839b108c0e642cb845e35ca162c3b9113109962cc891484930e8c40141f38b8207ca0f3c1ab0f39070e33d879e83331adc2278248830b024c50e41698a4e0e0416b411786fe0ac2015c02b022e05a40d789d482d300ac53c8093022e1d4c518402b8056121408b8169035e275a0b4c5250056121408b80931466079c50f83a106fe14c4399416786124b7a0a2ca6b0ea22862090c3ad030250fc08c829706461db43b7908d06c61ec413240cf819e24c208bc103005503ce0b38af080570bdc0e1802b01e60e9c418811702420e8c0a295e50fc22df2090cb1f164a14c434681451621045e56b8a9b0a62205c2a787fd100e41f43a1843081e700ac0e182f701e614942648021172503ce08b802b01e60e8c29981c305ee153c403874307d213243a4837f028a2dd208bc02b03860bdc56685250242132456240f38056070c1d382f7163e2a6c29283a50a62153c403874307d2132458d402b83860bdc2988ba100562e94346814516ed00ae0e18ac9074e2c741d882f70a622e84292854f0ff641e40cb8115022e1ffc3b287fd27863cfc2de81991292132c36784c917220cc45d187d50302149422180bf0ca214540c2822d0c9e191407983f302d200ac22a41c383860e9c17b82cb0fea217c1628b3690bf0b1429284c900422c9a162c2c507de339a3fac2f70596070c298854f100e1d0c3fd87f5074e0bdc049956d05891fd61f793ce85970e9c17b82cb0a4a2cbc0128be285970bdc16585310a9e1fec83c87f483830704067868912610b2e17b83a70a62153c3fd9073220e2cc20e1c2cb074e0bdc0e1885f0a4a009457c485f85ee0b2c1d381c30a66153c40387430e9a227406381451581070e552852503862a9a04ac095079521265e692df1705204e5098813146120565778af50d1a2af2409c5310d191f861bf87488eff4b7c50f4749866657721d3c3a7028a1d2451882f714f21d4e1518a1c8e931d2451982f7074e1d24292852f1a5a201c3a183a513961d4c1bf93f28ea7051450947498a4a05141d382f70e9214c42a788070e86287c3a6c3a1050a52723a4c5250385197e1bf94d8874f4d0c1d342cb95e22b2457782f70a4a0ebc16545b186524b1483183cc879f0e0449a43cd86fe1d4a17bd565079e06bc9a185451396273c4eb89d506520e8436a83cd220e02ec42b885d03421ec43a1811305ed15de3a193c8879f0e9c9a183cf03562cc458e8b2f0a5e1494255c3af0cae25021e7caef15922bc43aa8aa084cb099417843a7949e29841c5c5250c750d3e36a8ae285f72a1c3268a32855719345f3420394aa563453c41e794660a1450f41e583ca06bc5308a6b2b2628620f2c9df1392564c4ea41dd94f2184c50f4103874e298207ec0fd18c1012e0f3804b008e3182073c0430445024e0a2809301ce48e2075c22f079d039e0a280e7261e0514075809301ce4f9c7a283b5045e0e2c081918d2a8a204c1bc82ab0ade15dc864822f03ca5052081c145012603ac0738f45076a08bc1c591b90cba1a2432f90ef04aa011c864810281cf03ac04983c3028a03ac38e809301ce151c0ee8203268616c41da85312a8a0beca24876303fa46bc42f42fbab02279c43c877e84070bec86541dd828a03ac38e958101260ed4117838b01ce080ca5c81dd0686503cae6814104aa232c34b925509e2565c77b420381ce051404980eb04061c7405d834f2b0221243a683b1266d0d3e1c5881503aa0bfa101c3b5045e0e2c8dc8ba70cb61974344865f21de095410195cd2971080e1178255008e080c081d543294103ae0a2809301d6151c08140eb8bea0514049822f0716039c2a380eb26861c8c37b90cb067a22f405d8a0f13c241dc50440eb81d6051404983b5045e0e2c2a387230dee432c1bc80ff069d03ae4338093828a4c140a2809328ee039c3a484ab1ba203ac42485272ba6569c36a802514a91d260a2809328ee039c3a485310fc215343fe907d10fa22140128a89263229123f0c5270fc1221651d9319145121f64f3887ba63227e2424c9f913be4e2452e482b93fa195c504474987da0512171c3ab05c5138e52a8657145512ae3a48144883b27f4504802513c10dde3258a328127024c0739061141e27f450383498a4a20aa171c3af145505e602a815505c503ae4f28a2b2712272a051c0a3069223ec54380eb14fd028e4fb88fb13c9024e830814507164b2c04980db014613c40bc43499472279495c8a3282f33ca407385470956372477b40a38146024c0738547094e20140bc42539cf24f8c12a41799bd23b6c7728ed104be28ac17281788147024c0a2838b0146085c1a4805f04a50d260518211028a0d2404980e70a8e129c4028de91db63b4454b825f13ca28ac08c81788147024c06d84f1014505e651889e502f228aa051c1450692024c073823b0a8e12ac6e48de91ac2028c7369099152e055471b84c509863c1c777859908323c0c77b82130432138c768812b000e170420e40a389ca3bda049d343028a0edc1c583d7109205141db85450716039c2a383430346)))) (q (q (ReplayFast.packedGroup 6 0xd6e47889e90766438418f83558da624f2158c0090a4a14c42a687fd20fa0d5415884850efe1fca125c7fd20fa1fec839824b25be514c5094355801201f41aa85310a4a15343fd90731e4e14541c6835b23521b4c3f480070c860c14a09827c86b7514c2cc435580120ac218dc9070e9d0ac603e80a30a4a14c42a687fd20fa1fec83983b321c2374436987e928a6001c3218885060a232a125d453147508d6a298884825b0e0c369929b0fd20cc4379835d0cea092a093c4430c9611ea085c6d306c1033e292858081471b84093402b8762079a004c02b13aa033c015812d00120ccc04982b1035e1f3c3de9073258a294a004c547014604b40d78009019e439c49c9401100a1b62067c12d00560d52004c009077204b4049802b06aa0e6c21f82350cc20c6c32e865b0216033a1aac1af2bca2a02158c37f06fa13245c04185835e1d22096c0a30056298207ec0a501f9028e051802b0e75028e051802b13de0ec4015812d100a29fc2a887fb20e6434c53c40a38ac200ac0c29581014508c641e87fc83cb4d14594412d825a10cc004412d87da00ac38e9581030a1dc4051c12d150100ae015854500124d0c04980a3077a069416186128147028c0f2864506fe14940d7823083cb028c0498525056206bc1aa837f046107761bf837d1429028e01585450146161c08140a38056002405182ff0a8a024c9a4858703c9028e1ad802b0c8a12140498103014607721adc525056200ac1ad85610c76293a1adc0930a4a14c42a787fd20fa0fb431d884886ab18ec50b43118a1e1e7422442b1a68600aa118c531074a0ac2015c02b138a08c4188802b012627244ee90e70c22029439989d6846308c4ab28009076a1074188c23100560024049956529a2277c35982c58d8e562215dcac30cbe296a118c02b05760b1411886e2858b0aec0158231001200ac15d85250a66153c3fd907313ba420c4318763156d0aee01582bb058a024c004875d076214cc292854f1e7e4f0c321831b13920d3c1bf8311139d0c6e1dc831a858b024c292875d076214cc2a793c3102a1ff4403907d0e8610c44ef42bb80560024a6880930a6627243ae868d13bd051632e94a8822f0354630402b822e00ac3ba81ab0126278c30884930a6214948aa854b13f21ff487387d5014a18944f8402b80560514400882d0ffa1f543d487fb20e6045c0498525001227dc4f195a713e2184424989e10a4a433486986830c961894366835506b61a0411f82c50dda1ba415d89e68d8356fc53541178126002408b81ab2aca534436041178056024c29281450f4e27ac29889e3074a045a3d3c009028a1ff483e94d10126559a0a2c8070e861fec839907901261494004853322ba1e9c1d894c1272642149ed87af022602ec32186cd077253a418d85470e4e051439b955f250a0c7c3e747af942e045c52747ab846a10fa3d3c38d00120ed43fd82eb046a024c21f40a78cba029a3cfc37f16250a76891829c8f3b08dc13d440d881a24c23b4c1f524e635ca3b2c00101d51d560fe80d4805714c4015473786a615c47754423876a1cdc88141678176108a015c5250a9900260b3800900561cee1f687708e230a1c00f416782ce1c42399d0831fba18920b3c16700561cec399924f0176024c4ee890710b21e6c3a9c16f13911cce298873b02ce002404989c90e661dd239dc02b07da1cea3a8c5250fbe1eec976473b8a6200240d5816701261dd44f18733892619b20b3c1670e23002401589cb03560fb44f241678056059ca7587330056059c38e800903564cbc35b887713d20cac327d4cb2589059e01583ed02cd184e35989de82cf1c44049802b0c26059c3278aaa82cf193c54c8167153d193e3aa864e8e671da44e246138c261d543638ab68e2300ac1f687110012024c0d585250e662cb431d848516791cce0d583af0a621ccc96f884320e6441c38a86d516551cce2928b19162a121431d4711801206ac309802a8d8314c44fc89e310f24552309c6c72686184c58746b3939e059c4e4464f95822c1446488628c2714942978581890a12aa247c531130a1c42227c49314710b662478a7684b30ebcaa74009801228c4015800904b256042b0844f13dd04b6298854d2b2a1ff483e812d26321adc521811105b109662c0800913de0ebc8a58657268609622c0c009089f009453c4259a68a2f4a0eeca8903ba0e1c12c40098b02193c227848500121d445d945818056193c227800907da12142c08751167916062428581160a4e245ed86c716e51606115838725be184c421884b07de1e542c0824a8c9f113c322c4850126287a227c0090126113c2ccc8131475145650b915514b9113e00480930aa21fec83991070a62287c8aa8a88883b151c360440b90c22b52116c44f0f4e38241308e0284072b0c96f8b0c818b1c7499784c5212d029e2f086a280130024242802b071e14940518879100a28cc1d6820322961c741ec882a8147124c242852529d64d0c9a28bd8801300ac1c784cb0126028c97085610c0a029c29285310a9e1fec83c89e5142606040049392814f1494298854f0ff641cc883820307b21072004c5250a62153c3fe87d50ff641cc83c8a331396279443a84430c4a53049ed80bf018a1b3c20580a7022a08b400440a38a4a00ac38e80a30ac200aa22ac64b1641113e7d18f7904be) (ReplayFast.packedGroup 6 0x1bd44e2837f138e09a613487bd2a0253644e681c5139d09a683c907327b621cc36a81f5139d03f64ed800304d2272c4e8828101fa2722140c9ab13bd09a65778abf159a0a8c57c4251a9fa1ef207ec52906b903ce1f787bc813f50bc967400393b6000c04f89dd01e61c7c21940f38e3e466a04fc003013e03cc56180fd15aa2bcc1518b0281fb03cc57983a50dea2aa407e90732536103207ec7bd0576540457081c5157103ce07e8251157a2b24326839b050e03cc550853d069e480a079c0f315dd094607e8251159a2afc145837f07421d343de879920e608ac32682692536421c0b78ae515f653b4552425181fa094455d864d051250d2128c0fd0516184487380a505020d8207ec9d106b6037c37a825113920e9430883a72bce1ef43df907920e643dca609393210a4f6c08980bb0c861b3436a8ae707724314a7481fd05d636d49a3822906a603f4a64425195320e9c55340df8516272204fc9dd013e000c4e88399040609444e589c50a7a273c06f908e84a3272c332831f065e1ee44e6409f938e277404f89d481bf217419495c0813f027c1fc856501be15642fa874481bf543c4e2409f80060cdc1cc870d0e16417c04f91b504a2037c77a8ecd082608ec5514473845e0ee43c8443381ba107478e43f9890e275a06fcee301be3c7433a8f110be654343fb880c81bf170c2528f110cfe3c2a04fc22f07321c34311870b0dee18cc06f8811013d0d865648e67159d0cde771820393960a244e840038006080c391400384062bf45858b090c1a0cdc2198ad30c9a000a101c9d5066e0d841fc8203108641cc1058aa9257610362778b0687f3277c1b0860d21e60e34105843f014a026c1fc89c9070e4b7c425879525c6272a1fcc9c9138a4b7c42183b505d50d864ea840d04162aa41fc836115a90fe610583f915511036206820b1389000e78c80031e39103620689df0a7e272caa88385086317d44e6441d8c9a2182206c3f90aca27121fcc3b5289243cc84b80af076a43842fa92ff01a90d860128b0286bb0a141d08784866f277c4e8833713b90d6e55f83a715f10cde4ea83812606210c83994cf13ad079e29381e683e71b5c49e41218a620eac36d81e50a0e4f12015c12100560d842a3872921d5048609083b70a6200ac00d835b14fe201453c86d30c964334247885710b2142428387ef0e82134423f81130176067a090c35b00361dc400d93d713dd040e2fa8a428057048408181210056006c004807d0bea11cc062cc5b148500ae090802b0012006c03e80c5066e0d740f993d727820474594435da7ae316c5934337a7ae2cba0f4c5d90d2610320f2cf27023a10c2090c02b0a4e006c0048bf50bea0d745e1402b86c200ac081c5f50012006c0d781ab020610740d581af00362cbc59388f121fe0ecc594410387f22cd2015c36102060e6c00d8009024207a4aeb87fb20e63c9c01594eb03e62f22015d5d70ff641cc0158b2f03ca1c7419b945310522c7a090c01b00120484239c01b083b53ac53043f9a9d62f92090c39b024200acaeb8b2f164e1ffc38e873f0b6a1c2a090c39b17ca2f0459a871d28ee53441ee8b8d175a0ecc1c1812117a90fce3a182f686c317d41b041e983d22f921b0c01b06b6290c00d835d82162a021adc00900f90c6e32b94a681d70eec1cb822f01d50ac619c946e83e70a7c08890af23860ce40f94235823a046c4f441c1866228fa093c1f5073635cc13e8145046e070200dc01b035e1494081c00900fa1b4c30f401b824e092c093800900fa14c411a8525005627ac4788a4f07761b4c1b08a6b0dee0e6c87382c3087e067c0818a630136123c067801b0c860a0c51640eb81d61984314814702825132075c22f07760e5c85e9057015e03ac1bc827901a60fe211ac5250012049c03e8531046a092e2fa8a3e846b1b4c2a3833106c229ac22b86b70de2040c964412d8d6e115a093c2350dee1494004807d00560e3429882b10496439c161843f0136031409683b724ba2014a02801b024e152c14187fb0c8654ea096c525001201f401580c521ce0e3421f809b014a1bdc4fb89e3092618443a8885b10761e5c79389e907e604b43b542c18e3a2662125c00900fa1494015823505621bdc1c680c504960edc84b90e7058610fc40294c52b5e497404d8127098a053400d89310506175c88d424b8012149403e802b046a14c42a680c50ff61f6c4fb849304950ac637b800900fa51dc990831b076e2014093822f21960b0423941278a6214942a587fb0fb641cc15880cf024e28e218dc5310a4a27dc249854b0ff61f6c125c12713e108d611a85f504950ac6a298a328497002403e838d0562092c8d4831f063612143f9835514890c6e29885150d8e2844292854b0ffa41f48aa90e514290ac679388f110aa2854ab78a4c8497002403e835d0a621494125854a846b002403e82b106b614c42928547046a0c6c3ac854b2a061072218c6db259910763fd90731e4e374420e431b8562002403e835b046a14c429285470eb2152ca8187fb20e60c6c51d890715290c6e3fe907d0ff641cc18d8a3917f228a220eca5b120e28aa11ac5f50a62002403e8525046a152c1aec4850fe61b4c1b08a44846b1fec8398f27046a178c6e89453145508d61db90e108e61ff483e87fb20e608d21adc525005627e41ad85f50ed5)) (q (ReplayFast.packedGroup 6 0x13fe29282fa89e7418400c44a38db61a72128c32f04a1079629b81e486172e64185445582a218921f0c87f00050f460d58882878f0ab4290401b8896006a015c15100550c2e1b9830a83070a140c14357850a0f1a1a0c3e300f90066982801885f714cc31142e38c8a115216cc5f5142904d629295d6803303ec09a801905b213fc52f87390aa10b664f587fb20f241cca6093db258a044c3668a4f0ff21bb450141f389e601f209ac4f3003204d403e81e18c9214cc217854c82ff316c03e4135803203ec2fa89e709fe04d200cc17f0aa629ac2fa8a3f14c603ec27f801915d905fe07d85f5035a279c2a989f90a4e05fcab6835713c905fe2938531035a4b641e884ff03c220944c2817e83c30d94a79417f8c86196a09ac825004104ce244802081f703ec2c5807c81f7154c07d82fb260a151c39392d9298a041c26584ff0946447c0998135268247b40bf831f202a0d543f94133ab020b6409983a503e61a32099ca610d8251a452740fb87a20d9c07d92d906ca041c9828553099654c407c84ff01621164a1181330066067c2fd805f02fe0c7c0f0825986aa289a0f0c17f063e151c39384cb03c20d04370825909c61b6c81541e18bea556c0f08e471e760ae41f08a0314222d3c62442598a5a0b8c42d87df0a96142c2938a5d04b228ea271ca55091229421fdc113064b0c9414b83fa899f514c41e885485b32a0452e82d90c750b8e1718f2709c6144217dc5f5142a291452184cf149904c617d86570c9628e207cd53101f204c42e7813281f30ef422681a301f21cb428b85148ddb0d0499546e3891a192c24746d9904e2912364d06b220d07ce19281f284b30964a30469d8d3a3c9a359c48d143d1a6e41b95c68d1b285c52e83ef14a50c5e32583168d0b11640c84683a31a54fa051c0a300f9197e22f84650d3519763068cdc8cb70e94288464fa23249fa0aec15702b9028e26580a2846f08dc13f452f9512122453b4359850e08ac1ac89d6895714bc24484aa8c8b195c3268b3a8c8314c4255848d13ed18d650f905d151106260c489f6889f113c5184625a86600aa311c985257516c629285e28ad316c451c45218bea28a2019c5f5006628a221bc22b0e2100ce21b85f500664c1451f45198f1e15a221bc5f5086e2734830802a886f10dc1cd85190bea00cc50a8a3f1496188c298822b050e1484326885700fa291400f87ef0da6123425580bb0a0e4b5492e45198bea00cc21b94eb147d10de2fa8033147e0edc1c6852100fa14b44e68a15149a0ebc015929b070e149c879885521f2291483e851909561c1424084371041188e4838a4a8c3f527cafb4427884e516c92e42ab8cae0aaa308c7df0fb241bc2a545498cae0bea290d0970a92063a11cc5210471161e3708685000d04060808aba872b0ca43274033806628a401983950b0d16c62468a32872b4c8c1ca83bf0a8e272c308802a8b0f00cc51d95e5035e426c4e54033806617d45228553139a0ccc01585870546285416b90b70d6e10f2019c5f50c26161c522858b00fa00cc8898a14806717d411582850b621b4c51e95270065184e2fa95e51499184636494d30fed178eaeb94f50ff516d639394c28b331234544435d86ba0f322c3c1af1399160635e86f1106620d43f5907d2aad15de1d6928883c319040f0456186ce48fa28ac36701dd143e6c28ee702be392a275c06f029103ce1d181a901e60fa2264c6e91e71124e1b388c484a30e0c12883cc890b12140b2815b1aad12166c381591d21120e46d871488eb0a1c76e41bd873e06a40de41e1a266078423a447f832e41e43de95e688fb0ee43b4404b87364b94025443d8da64084a29400393b6000c277843c88cf0c94945443d93aa16344ef85290bea082c03e89c5139a047e35e8385023d0e2632b838887f31c7c2ad43db8da60f6a001c00313a10fbe464929a8007000c4ed89d50bea0e944d589df0a522734872884320e64a6c20f43db8daa2ba21ccc44309060e6423e864328710d6629f83da86af0e84046400393aa274400189db07de27741fc846706b20ef41dd820301ba2b3c21e8ac720be192c05d928f0f4a0d5c03e446787f20a241d082f506b20eec4e743598a8613ac8e5435789961b5c3708fb485eb0ca4847885d0e8621643cd88570f621b549e4835906ae521c31a82f4887b2b3c219c3a5081b110c325846687f327444ea89c513ba275ca6788570f620fe41d1864b08861f740ca8a970176103420fc4ef00f9103636985f5139a1f8c4e782cb138d0fbe4ea89dd13a2037c4e486111cce275a1edc657018e007a1b0d08706fa0cbc1b043998a6a110c241847a8713031c3ee43618aee21721adcae70db62c0207ec52924c5000e07e89db0006078c10589c504d2272c4eb89cf0daa52521a7c33d22990bae3698ad084d31c846fb40fd93b6000c07e835b04d22742140d12d156109a6140834f0a7e09a417583db139d0bae11783b905d61ef41b0843c84d30e041344361883e0e441c4435b93a2276c001835b01f90d763de9073220e275a1adc281069e272c01289d6869f27141cb853d139e0f6c29d89d6850347ac4ef40fd93b603f414089d4866f0da43d542818502274215dd5452bed0a064e48281074a0dfc15d929b00fa277c4e392df04d2213c4e2874329b2207215dc85520fa4b7c4ef42819392) (q (ReplayFast.packedGroup 6 0x27e41f6807d026603ea065c2590012012c22a801b00560f0c5138383076a06041d880cb14ba0c8c14b83d102321db43b7908d06c61ec432182291cfe0bc2065c00904b20e340258455003600ac9eb807d01161fec2a880bf89e214ba045d07320f24e4ca60908527b602ec08986430d9a4a0c38080d501161a12025c0c504b20024015801b00960fb409980a2809703cc2fa8547017e27e44fb89e3031227c402585510c961fec4009073105a1fa403e84f1095227b409585dd0196090434040bf81e6096400485f50036151c0f0807d09e212a445485510ff641e4839939329820f4484293db00b204542de86cf05ae192c05f865111562a5451281c7009604aa16bca550ec62822079c0f3001109660628a6b001200ac0c1824f87361b02118c6d30de220cc41d87eb0fbe0f7caeb41838a8e1ca48758a6a826b4f5c4f54133871a0f22061c6430185040623986f72692186c2264021845e0ee43308141045e0ee433090db03fe1d940a382548013002401085f50862277c18585312632149caf2807d108621344e883ed20f241cc3ef89c5272642142a7847913ad008600493050612006c00c86b909e6560436987d30bc500260048431260a1bdc00d854700320c2435c86e500421fec21c81351485008600d907920e6008413792bb13cd0026099930513ae040403e800907da50cc4e288890b662772080d305030650cca75810083071b4c4eb888913ba24342a8413383060c2403e89d113ae13c409989d283071a341184101938a0ec42d840c38c5a0f4c117950d29a9008648b869c8037060c061810100420fb403e802b071a03fc8798459076e11b4295801b08aa161c99c80bb047315a411c8a330363184442d87e883070084019801b018a28ea080c1830186006c010803300fa04041be83a5146606142788489145d060e010803318b6040600d8a2c8187030c26581830202093c00d8021006653ac2c541018042060c1c684cb003600cc156854701ba093c20588891e0a129c254906121e6430420983ff212e03fc080804b0162109c22c94011de23b1c6b280511e26165c0d8424f80364c3c2c3423986ee28e20c1c0210996006c019868d0a95030e00d8309139502f604584588037006c05e80c308aa00841db802b075e00cc1f69061071a43cc03e846d2846146ca29885510b61f7caeb85510a16149c240852f144e4ffca91824f2629030e00d80bd0a620084019818304720b5c061854d0a4e11d453582a3144d030e0108033017a006c11c807d0a8a0b5c0c1802b0dee0e6ca4984f122721adc2a880c3220e122442e83f314bd030e0108033017a060c298854d0a16154401582ad14c64a5450f839506ae030c2714239830600acaeb85510a4e0664535852f15120cb42fc82a304b10666015839b29261adc2e741838ff6201c8398743220e0bdc531401b8042060c06e80bd02a2006c01583af07da0e3484b90f30a92430407f80b10a221164213885b00a2359426187df1de2154445083ea830702f41d7802100661524288885b10ba1f7c3a182f714c6248c53440fb840a0f8a05ec0bd0306008401983ed068102f60108183017a0fb403e40bd830602f427989df13ae50cc88388890d8902f60108183075e066405e80fb0b6102f6a3b80bc8333151c06e84a7100a152478241838042060c16b819883070084019818309e608c662d89d0833303ec4e489d10546275a0c1c3af0d1a16c2061c3bb0471008601080c313c9031629385310b21030e0108349018a17d44e289e701860b5c4f189f1220e0a8c42a89eb20fa115443d40c380420ebc06189f90a4e18948a540c3804203144e285f513ce0ebc1a480c308aa278caba8198818b00841d7801901870b5c2f1852520c227ba010c021018a030c2908a3b0462272a079d0610055031601080c50bea0b5c00c80251512291411889d6818b031400c85f500424f5c18540c5804241841d680bdab02178a010c349017a030c1e385210a66272c9eb845506620b5c516802103ba28cc28b84792175030e2908019260a0b5c62d8a2c817b0eb41cd83490a66009406285f50dda01f416b865b2866524c4eb8a63148a225450f92952a021adc0ee80f30456060c17985150f7e439c85d86d10d9e030c05e90f7014a194c0e382468ddb0e6c2d886c1a16a524a2d8c02b0b622752062c01909e64c1416b95a50d8214940628a608d830eb400c85e305ad066611583af28a60cc42f18855087a142c0cc4349869214c44fb89e5256a216c3ef81890aa1113e3b9885b25350d262fa8349147228cc2b485b286930d2422744758a4e2a22227c025150e0b5c012864d01ba11d450f43498692009454380250c9a423408d84f313ad0d2632d807d0692113c37f43498d8200ac4ee834913a91b06982865b00fa0ec436085b101891b065348a61069228b234ed3f113d5079e4e681e7149918ce31993ac8d1b444c00c411781a6045a14ac0df13b908e614a82388cb7002404980188c9300644e443e387c62972184c2d7003108c6118830886170c2c4e6410180322b5456b8101159d0c2e1f189de84eb0c2c13a46458b920c62312c65713e1188e030814886cf0d9cae24513a23e349c035819e88f7144c23d45cf866210f22c5cad107c62b5a2a5cad118b62b22296c5f500662a7228bc53307460cbc28ac1ad2ad1) (ReplayFast.packedGroup 6 0x439c265807b045e02bc00d806d037e1cc4141401f8032002434681af035a14b44e5801f099e277a00fc68d001200640d789cb035a14b41df85470c420cbc7a1812d0879006634680190a4e0024019825d003e0e34211866b23520c7c025802b0356418487985f50162425c06789e7142a0fb4522807d0da61a6c35d813301aa28f402883ab023a18ec01c84a3091243ea067c04b019e0fb407d40cf801206ac17382c513d1012e2fa89cd071a46a418f804b07da022e1aa807c8097002417382c5139d007e019801f011600ac08a804b00fa151417f80c18f9216e2025c08b0bea030451f40338d1a006402580cf01e60fb401980fb821601f2079c009019e06ac2fa852713ca03cc03e89f109e212ac57640f3801206ac08589e6819f149c21889cb0d92275a025c01f00661a3400c89d1009603060858018809701f49a182e7149d007e34695650011006e1e980eb058e01ea00cc01b003e012c06083ed00fa033c00c89df005617d452688f102662972067c0c107da01f41c68033260a277c4788a5d25962842060c00913f206ac98289de809729ac00fd32105824c84078839b269214c4025801f05fe01f400c89d100564184a4985f514321adc51f86d306620e0c05fc585106620d483987a925ba1c5200cc6b90031012e1cd801f0066012c03e865b2686524c52786b705a9012e00f80330096293c478808b8d1a2742025ca2d003e00cc53181990cae441c4e8885909e64d043a0816714c1007e004839b0e95006e29880090036060c1c68a95260a277c01581ab21e6430405889f90bea07b4526807d0b322a24478864b14ba06fc92e80bb0361006e9a4839b0036007c1f6807d009617d404580bf0182031652588f114b5030606086db11e2079452285070dc503062988a550da6123432590cd091e215c28380ff0fde0a8426840bf811617d4025930507364d244e789cd01fe0fec226408b8116012c1f6807d260a00cc06e86e1017e23c452d8a17145619343698c88817f03744ee89c9139e1b4c4e5841d1a5e22b2045c04b260a418401583e113aa0e2c4e7404ba60a0e6c02586bf138e04cc015404ba60a012c1f6800900fa0e6c9a4932121ce14c406e80ff011602c422c81bf084e4ce405d82390a92514c42c885b0f3602fc242833d141e14c40b78a1f0d66184205fc75313b9022e298802b07c227544ee89c90cda272a025c53120c2040401589d51396033c4eb401fa60a00243ba804b00fa17d400f808b13ce27144f4832300121b5496288570e7e1bcc278954a81174c140048775009601f4049801f01160e6c9a4932121ce1bdc04985f5001206ac4e686490706273c0c083b50a6202fc980822921c20de489187672a91022e2fa932101e2439c05285310116279c4f289c513d2278c4838323052e0e0c3c988550c0a1ea415e8930811717d42988009030206ac32489cd1396273c1c1826a803f0024982839b0116007a05fd5890011007e0049305009601f404985f521ce196c0588775014a4c8429880d500a202fc43289e713ca278c4f8818905c608ac1d7828723fe241c1c18641003e181c42a88590a16030487b9523105a091c14d82990bb6071a05fc009035619241ac89ca80974c1400484cb0bea012c05f81ab139a273c8b78324817f279c4e288f113d1012e00493050736012c045c6bf2b11012e9828009009641843ba808b111206ac0c4408b8bea14c404589e713ca27144f185cf0abe47fa045c42f05f5012e01583e113aa13fc4e2401b80124d2487385310d1a55944e8802b20c202c450c801b00fa151417f810d034228b48b580bb05560d7a00dc0090d1a274401585f5147e439c058956514d24d2429888f1149e06fc1dd819f0176298c246864b03610026004808b0096184a004c0bf001200ac04583a500360f0c02585f503ba031403e818509e22082062c39b001200ac05f94930d6e022c1998230817f012c2fa80c5017e2852062c04b0bea292c062808a817f012c00485f51496022c015801b0dca293452285270375022e045804b001217d4015801b147e0fb4099807d024228f2045c0bf009617d429889e7011628fcaf280090056012c2fa824f1499022e00485f500960ec400d802b078628540a883b5071a115452681e70a4e0e1c03e808b0ff61532045c08b05da28f205fc009005602fc830804b0bea292c50a80c5874e291205fc04b001217d4015801b147e279c1c693d7271201f451e808b0db2339a025c00900960cb429883a502d2012c00482f70f7a41cc062837d074a245c0c280bf00f9032e1de81bf03fe43142f8831c818b012c00482f70f8a1f7c2a88481018a00ac29887c10e7e0cb41be90bb0c8618ac4bc81e90d3d031607980cb01f6031454a40fb8012012c17b87bd20e60e94a6780fa822b034494140fb812611d431a40cb81e6012c1df80090056006c2a386f70e5e03ec02580090056032c1df854703121bba07dc3bd0a8a44e4394844725c2069c232811681e705fc02540cb81e60024015853300960df419683a30a2a02ec9aa87bd20e6092408983bf21764b3c32186cd049e17d400d85470e4e032a079c00900960cb41be93550f7a41cc29992cf0d9a42ec321801b0746145405d824902260efc2fa85470e520efc065c1510e6e3baca74834c8097031412c801b0096002422a802b0196))))) (q (q (q (ReplayFast.packedGroup 6 0x7c080819885a300640da819f013d040600c81b1073e0c9c0cf8101036a4bec96786b710ba0f4c3a184d90301040600c81010d6e06c41cf8327036a06fe97d819f8a7605ba080c39b265e24c41e994930d1254b40804167830a03140cf871d02cd067e0c2819f02cf02640b3419f830a0e3c4298198830b06140cf801f05a206e20c2c185033f06c40a881bf27110616062871d033e1b541d485f503090b1e08e92ae858b028493242c186e6529215ec21d0be50ac688c911c8557046c08e8b2a854f05646a242a18ade58ca14dcfa90cde3eaa14cc5bf0f990a1e0a98e4c850b057c0ac8e3284ff351c0a98d5a84d715142b9425986fe11441e542578672244a124ceb31b6205547324247885a4a3211ec333047908e616e829f06a108ce2b887371c9a08c60af8d8a83cb07946a78903129d08ae7378d6302aa38e2105c4fb1cf108062d6870e83cb353c7f584171b3106b69a88448813f0e9404f40c5835a08044fb81e5152a13bc03e84fd13ba0e6c2fa853d018907961058a690dfa06b411585f514960cbc35e84fd09de01f40f28a5b069a1b5c7f386a91fc907960d684ef00fa08044fb85f51496082c534832f0a860eec0d1811303c908ae10586fd0e49082e100809913ed08060ff810513b907fe105807d023607fc1008a9504530cc40f2420b89de06b2100c1ad083e080453481a903fe1574aac42018b1a06b20ffc5f5149507ce1d0809683d31b4c31b41e58a6e1b4c2c041638af2058c49b8d4882c7058c7178e2c837f00640d48168837306e498281688373012c0d88099033206d41d4409987da17d404c807d0036082c04dc169036223c40254099871a026c92e85af037201f400d94eb013649748798099041603640348c2502d2012c0d7801f0d7a173a0dcc20b035a0edc04d81a3041606fc00481b920c214ac92e80bb030210dc0d741bf813649741c685ae8373026c92e90f30132425c022807d00360e3400194130d8e522c0df81b9045e07920dfc20b094e037400481ad035605bc2438f05027f36940ac8ea8813701f400d83b7071a04fc0f4924d0a3643cc84b8045037e026c1bc873507ad07b60038db902ca3f7a0f4c13f0401079e28781e71ac605846a241e782c6059471c41e5876e079492681a30026425a0f2c3b7071a146c8919096831306240f0c10502d1062619983310bea06220eec5a30b521a920e3c347108a19dc33f90448213017c04c810928c506ee3f788571e4d00260048bb08007002400141b58012224a0d8c00914b106be0048a36835b002454841ab801229f20d3c0090931067e0048bde833300244fa418980122eea0c2c009178d060e00481b483030024511417f801228320b7c009150905a600489da82cf002459f413580122fc2028c01b00f90086010950d00a20e5c0b34051804254341dc93d100a2050404382a7046503ce6b4807982aa38f2028c62904ad00861658099072e01440b48053004101460ea82cb013201440df807880a31b1c079807d03aa444c165950d03ea0ee4158813500a206e48ab863880a300240018051147e06a44f3405180a206a419689ef13f21af436985a680a327ac535805114c104d600486c701e601f4889800302de159409a8c5b2a1e279a0b7c0090032316c52440f3872e1afc16580bb09de03ca0b4c6290041059e1179517217904ce1d8864b0da604b629a871910ae21643f7874108f61332091c141098e09fa090c59f2149021e37c86fb010d047e03587608117006c03e933f01164cf208cc01b09ee01f208bd0d310ba1d0c17c410b813a02e2083c01b09f201f2082c01b03e504060048a6714460a1451b40fb801229ca079c00914ce29f454284331521033e29d8104803717d400d40938a6e0e9497e401b89fa00245249305003500ce36983b125f5006e0048033019e2ee40498009003603e452c89f50dae14e40928580812700cc0678009070a29f452c86bd0a52024a067c0330d7a033c00c8009003603e44fa832f0a720e8c97e40cf8012033c0198385003629f435e85290e06210c3ed8a850a6a28349fe839914e5033e00c803300361af40678009152203e44fa83a31102418451140cf80121bf43958a9114fa183454284a7090e3782060c3a50b55025e14482f4803713f400d4093a8d21c0a00dc01b0bea012e0048a488037006c025810700d9023694781a301170d94a09406d8a86062c323818c809701b4025407ba0c21292012c02514dd006e27e801a80db002451b8621050a444c511401b801227d4004801b00da2c8c0c08385146e228c35e832f150a031c88992d9144602941158285079a023484f87bd0f7e142430590790f321ed487b87a9012e15dc8ea829b05324bac0918655038d01b627e804a80a314a408f404ba60a0062015c00917b9006e0158553003618841429113144d00ce0048553152500ae2a98a3a803f0024549401ba60a154c535401994ce00263468009003206bc0d689c5003601f432d8545003e272c17f81150181007e0048019035e1a3400d807d0bea27340d689c52686273c190809306ba272200dc68d001200640d785f5139a006c4ef84cb065e022a00dc019001206bc346801b035a271400f83bd073616bc0cf81130c420c9414a89cf024e271a00dc009003206bc0d6868d138a007c1de839b0b5e067c15693492642) (ReplayFast.packedGroup 6 0x9dc138802904420004097830f0da63f2a097c3bd0b29049e07d8025020e046604c816a81f70ef407d800f093e4f1c0b5854302e903ee07c80fb01d603440698119093e4f1c0ef830e823302640c440fb801e150c07d80eb01a6104c1de81a324b605cc0b340fb801e04542a1855b0cd6046408a841301d6034c07d9127013602041de85430346130c0c5922f01da116207dc413077a03ec28985450ebe068a08cc1010dfa02643934115893e003a07dcd7f02323f1a015c02b0b6903ae1de80cba396003a061c23d2af1026e7e391a51f79012e3f687f0803f11040f280248033135428684d2801f17d404d800f003e06e404d800f003e030c02586bd27ba04bc00c943b108641cc0c283a5253606bc17f807c818704bc00c8105009606649ac906111c214a40d5400f825e0064025810502d20cb41be800f018a030c0cc935926aa1ef483981e08187026c097804b018606c422b81b5033e1adc07d40c3813604bc00c804b020a05a4196934300fa0e9422b80bd8d6e027a007c6f70dfa026c0978019009604140b4832d0cd60f4c08086b7074a027c03e816f017a06fc366800e817b026c29d86fd0cd604041cb812f0032012c0828169065a0df49ac81bd2176030c0d7400f895e4f742a280eb0776050ca4284ed0a46003c050873c813f14dc97e409b825e0064025810502d20cb41be818103660e9404f807d0c7e14dc04d819902de045c06286d325f605fc35e801f073616bc093409f825e00641d281b30302012c0828169065a0df405e86fd0dee04542578191033e151485d809f02de148c32186cd022e04040a1948509da13c406980d105be021439780ca832304bc00c804b020a05a4196837d074a06cc05e811507961ef4839907903324f6c8428411272653043668643036202ec08994e902fd04569ac934905fd02f600f812f00320e94025810502d20cb41be80bd022604541e587bd20f253040cc814305a104560978019020a012c9ac934305ea06c205ec1b3025e041405e849726b102f6257801f025e00641d281b30302012c0828169065a0df41e582590f7a06ac839816f299e14ec33180c5259e190c36680bd077a15148b0811509e213b406980d504d6449c8fc8727036a158432f8190817b04bc00c804b020a05a4196837d074a0f2c3de907302de14ec96786cd0cc6190c83c81b3033210449c981b101761c04941846b01aa02f20d9c181035e05bc0978019009604140b4832d03660f320dec12f00320e84025810502d20cb41be819926b24e320dcc52920c206aa019c539006504be0dc92ef03720cf40bf411988363f2207dc3ab090502fe19886d30a6e02fa012c0fb0232274c097802501f6026457682e2825f009404c89ec819f1c7c98f83f8812f044c114402594be033c04b802521620e9417981bd143629bc29d82a30e2a027c517885520fa4b7c536812f13da03e42fa8adc837b06f44f6812f84ae03ec082812f13a506f653782f3004a286c1518a2f077a03ec2a181a30daa1b4c528814300f9033e04b8a76804b0e9417980fb004a444c4e983e90f7a41cc09789ed0aca033a097c583083d033e517910714dd0096520909b1482025c53b838104760bcc4e980cf13da14fc0de8a5104de009451740cf8722025c53b838105e603ec29e856514a228bc19380cf14dd025e04b80fb025e0dfc06291eb143504be0ed81cf077e29b409789ec83b703ec38b809714e9073e1d282f301f61bd48739349092a29440e794d90daa1ef400390730e26076c38b886a83b71bd4173934921ce150c37b82c301724a3c04e84e8812f025c50241c58da601f204bc09720c2286c17982dc812f025c33583a505e629dc5368381260610d442790e921421d0c88980210796000c1938a50812f076c07d8a51074a0bcc0e286f521d2025c3338ba8838b07144f641db81f607140ed83b90bfa27b20edc3a505e603ec87481c5020a000c9e787bd20e6434c1cd853d16650716179853f05ee29440e28a2f0cca076c1b08a4106660dfc14f80030676286a0e2c2f32a1e071217bc2f327120bb60828002838b14fc1d282f3077207140fa82f705da1ef483c907329e2065c9ed837328810bde179831f065e03045bf42f381f62bb42a182f30dee4c848739265098a158a179caed05e629441dd93430bea01f408280fb0a8658040898a7713a608a452042f38bea0bca17ac6d50d7a164a179ca410daa29dc35e88db1e2e29ba178c50521b90bb60c98aed26aa54041bf8b7e85cf47ac43542578bea2902097c0fb0896064c576812f14a24e2427e8002825f064c57680fb025e04d43de82e714362904502811104ad09be1708a1b04de2902173d50114bd04d683992bb083d04be07d82e70eda1efc22583b105da04bc11d813485db0fbc20f4135826a0ec40c98aed0bea2efca808be1071a43cc84b9305087e03c4001809d0662554c5f78541095e15ca097c19315da154c001812f083d0b9e07d907d25be112c0c98aed14ee154c00182e3a7ae107a137ca51010209ba16ec3a714dd058e9f794e727f105762bc816302b6057216bc53902360cc42c042d58a6e1b4c199809e848b0e9412c4237889217fc11b41cf8dc22f440034145839e09143be881f0c31048e0a2812283c3533c0b74185a20e05ba0b3c18b031a518c02f91cc82030784062818502ce)) (q (ReplayFast.packedGroup 6 0xb84173901285df0b8c2d28299043a168c11e812b0012167c2258589201a3fa487881d885cf15bc47290d104e309c47fc42e38bce0b76aed81b789de003a0d2c4df08110026109821d053216942d1859f0b4217942f38589006a00247d28f671af23e644058e871f423e540db80c5029e3e9c35385c10b3a02b43038518801317942f38ec50bca179c16e82e3238a4ab40d280091f6d0b8e95682130d5609f216ec22d0ab23e72116c5e50bce12a20d2c5e5042608742b681a505ba156417141a59016084c14c859f0b4217942f385891f423e94743814f1f4e1aac7b3822d034a3e8a171cd7b10164a3c2b593951c1e3a347718159152d0b768d1827c854f112c109821d053216942cf85e50bce129409582a70476415c9d4877921220b8c16e86ab05a10b762b6856b05b90b8e2b6856b1f320b76aed911d2c1e0b4a168cd9704e223947b742a7889612942cf82a707ca112c44642a7854e4032156c55920450a7e2f3856b09de102214cc5e50532031214dc3b100710a662f3819101a629e400782990dfa12042d1859f0bca481430b85e70322167c00782990b4a16842f290d5053e0a6c153c4ef2bb50a7e35e8a45068656cc836429ba03e19bc81242998bce06441f28a88852b3fb40c48d9a847308e41a9428584fe362c7ec81831f9a48947ed4281850a0a040c481851b050a167df8d81004a3f3a140cd7d03063f0213fcd8b1f8a06247ec42718312403a137c6210f3e1f1a135d04b2bb6409a131d12922b6349c86242619b4206247f9422b8456404212cd02d031236b212bc185004a368a11ec12b2b9e00ec6c7422b9fde06246ce42038456080c0af81531aa9080e1538e3084034034ae58ea683ff3bd478881851e1507c677b8ef9030a3bb20f2c22902a602fa0f0c119001d077e10180c4839f0d9492141c78942003a0e0c29513a1025e04b81a2837f05a45ae832316b105f60be8d5e833f1ac436e417d9df200947764171836e16fc02d85f70f0e1e3c32c8e7680b3067c2f78818806b01fc01a81711ad605f402c8f331e5e47f41ea417180b23ccc0128f2f1e5a130479b80591e661ba40e740359e5e071c01a80590382088c6b589c702b23b0201ac03503823c9201ac1bf006a39d42728f2e806b00d479684c11e6e077c0df8171098638fc0f28f3909c207820f2c0590dd23cca01ac0591e66077c79791fd00ca3ce4a318dc71e7600d42c780e1018a02b434b87871e6a43f422983fc837f077c0df850283c324ac76081530005077e02c8f33025606147968f2f098247f42648f3683b711a46f841c78ebe39d20e0d1f91e5d016602c8f2e837f156479d407f89f6003a02cc42b1c8235ac0df812b031201649128f2c80b3202c73a842b1c82071c1098f2503823ce4056878b23b20bbc2e08d6b031201647968df309860c3403f8e3e839f053c79c41c7a3f2087a0e0c42b029d01664058e7500b210ac0f8878d23e208746b5818922763cb42618e3e837f06fc34c8f3a837f171c4058e7508561f9c796814f23f249d479c8f251ad600c441c8ec0835f3c2c77a8185035e3c420dec105000606a44f741b9826a1ef20dac1591e2106ce0d981b504c6097c74041b59baa09846ed41b39cfa3a241338dd68363103c00f41afabb63c02099c191026506ae007854100fa150c4f584fd13a2046c214891c825b192c09641a781c203120d2c5f700b9067e20985de8333104c0d34025883200920c8c48b0049062620b8024830b1054012407580ea00920c1c41b0049020e88c808283030a1413f4117874a045a0bfc22f066d05d6294865c80b7016c14c41218d0e04820b7c0a1062105a61408ab282874184001412f8936003a092c151024a01f2093ce9b004a105c6ac41258232046c36d809909960b840a586e11e4e3afc42b87210e7e07fc195861d09f6009208cc127023213d401281250916275a092c9d70132000c8308127023213d401289c50a82033c325908310b220b42ee86811392183c4ef4119823201f436d8099138a3c9c09288570fde0062093c119000602644e280c503c615ec4e589d711aa01f208cc00320c2272409382ad0232275c325866b01320efc4e392510686036c54b80dd1c2637ac19a87b30eee060a093c9cd0232275c04c8383138e049c097888f108641cc3639083153d04be3638aea824f275c29d811921e602941c693090e3e18141ec8f850f262b1a08cc0c504d2273a083c69f018a071c422810705350406080800e820f211433986791f5904062ea80710a82442a07dc3330381026e012857106a6023c04d40f980c25144924814881c3177401240d389220092043d19704021012041c81b24fe09e2014c0290057150c00740298056026401484650c4e18ac07d8025093a020c07080870962148a041c3bd01061404053c1a50346230c0088c7c81071c9c053402b8052119407d80250a8a00ac2f08407010500ae31380d301c100a604c802b020e00a407d8025093a1b0c080402b820e03e43358119005504063b0947d221500a608380fb004a00a404c84fb0cd600ae08086fd005500a607c802901320d42015c1890055041e05a82fe810703ec0128083093a100417f4083807a0bfa014c0fb004a12742f4802901060bfa069c087096900a600787cb01f6009424e8127001e4f1c2f4869f020e01f437080d301a2) (q (ReplayFast.packedGroup 6 0x1f200dc00f0036107a049c0090be5006e0498a1900360b62049c2d9017e024c513837d001e03641638a17073614f447389e281b31ec442b92d281a3044c41140938d7a006c50c832f012502fe08289c8803702fc00d89c8817f0cc4068800f017e289c407803313c502fe06883851ec602fa068c00f0d6e1af4af48a26818f003c24f81050006036406881e3018e13bc09240c794aa031c51540d984d2003a068c00f093e041439081e309de064c06d800300fa052c6ef40c38762110c1c440b5873a510a058d16300123d4a054c4fb098612ec2609586814f1f540ba408ba99e192c4284029801e04142fa808b20c200a40c690c1031e02c40688543014e453c93240a780520634261808b005214f404c834b20c20634860818f0162096caad80a7251e036403580c31f15029e072810d09f6526404d4029811607642a1836506d20dac8e6946d034602a405a8459014e1254a89813b01d2118c041801f005213ec2f940a98152003408340a98a860d94a36846a811702a4889808a815317d405440b394f22a041e78a30815302cc054800301320d4c08f8ed8816705340018099001e281c50189ff065a02cc24a8a0102f60e5c2b2818d13fa03c414480c523d603f4508417baab646f43e540b3813202a40a680b3269205ea0dfd563037d05ee00189fb1422281c50189ff065a09120a6c00f0316043c08340d186e20dac121818c815305ec00780990152556c3e586c3077a05fc06884fb0562053423595290ab2026a0c3c29520190536007809902f602a4aad86c302fe0ef40ec87cb09f60ac40688003029a03541a982311c9105361e28a02815305ec007808d029a019c0549413030e0764001809906a607420a6c17b001e02342a191cd0c1214f4a6295af0299047e04c83f6811b150c04640a78a8602d422c845f092a039409d9297014d02a605480f71ebe3e72083c18f06d60d942a1860903160b1412140a9801e062c072818f06d20d942a1860921ce07640bd8099026e130c0a693430152041c27d809a820f4d0c405811f020e4db493f40a988ee11c422280a92846193c00f414d89de05320ecc1d900c210eca33818a83b3150c94781a300be0d94a3541d183a205940b08d3e83a335d40af8e4482f7003c0e890610132444c00183970a7a2804501832720be02bc059818d048615944fe8a07073a05ec03e810d251e02ec504840d079e03148f58a1083a30e5c83080990aca14f45008a07140627f414480c523d62844294846702e105ee47881718bea27fa066c68f094901de2f980090bd5016e7f69017030a403201ac25f0841002600482990b4a168c2cf85a10bca179c01a812b02e2016c10a91f91f3208ac8068fc7056a1aac02e8671149656d4ad9906d0e4901761388da480b7169414c8035025600242d1859f0b4217942f3856b00ba3f447fb90371eee00ec0668779212201dc93a82df1c3a435402d4077853200d42cf900d00bb179486a817b0b4a0a6401a812b0012168c2d085e70ad616240f5927505be4b0c11e805d00ee016c7088e1f16ca376203bcf6d1ef6053c0ec405b80b636947e991ab029e40f202ec787226207443c691f100ee3f547b68fd31c223a3c2fb826700ba053c7eb4077856a369c71080771e0d07ae14c8f9883b31bac7be417b8532002401a85a50ad6179c10f92750bca031433890d5201d05c614c80350bce05c48fc901482e300d400482990bca179c2d2812b0b4616842c48fff1efe57ac01d81d10ef242442b586ab207e016c71182df202900d62d2859f0bca179c2b5817b042a49d40ec80c501ee00d49e686ab21b605c40bcc1311f6d05c63389026806b05ec10a80f70bca07642f380090b4a168c2cf85a10b121aac252844b018a02440f580351f7605e40b88f6a83d719c478e8fe11eca0f141208a1883b3002400781d90ab202420ecc3e50bca1c942f3859f02f615ac93a902282f7003c2f3817b23f200242d285a30b4217942ac81eb03de3fcc8fc8f9d205219c410081d9204e09dc8e242019b1635c46b48dbb078a09045b491c5051a1df20f7c5590b3e47e481141eb8bca03120ecc0311c363f347aa8f01019a1dec03b417b801217942f3856b044905e601a805f1f2e3e4415a803b03a21e049ec87d104ca391a0b8ce0f1f663e5c7dd8fb7007605c20b9c17300eb0cfc8eb4009801e0a7c004402f805e4da40ec4009801201d407bc559001d002600485a31fe5002600482130b3e17942f381791ee203dc3558f7282f305ec03a80090b4a07ac0f781790ab23d54437902683df179c2f286aa83d705e42cf82ad00e905ee004821d0b4a167c2c48d6d1b3600ec0f54179845a01d207bc671018901d62f385a30532087400485a5025601d407b85a1045608f42cf900d03b23fa43c087d11caa05ec13240f780ea169414c812b043a168c2d0880b01ee363c7fd8e5102f23a6207bc80b00ea169414c812b0b3e16842f3856b01ee07bc81b820102f2397a0f7c2990b4a08742d1823d025600242c481ea81ef01d42d28299043a168c11e812b0012167c2d08da31b4e350c6a881d9057203da0f5c1d90f021f441fe817b854e003a03ac17b05c60bbc2d282990256002410e85a3047a167c80681d90ef24244001821d0532365c2f385e50532168c004821300ea3dbc4728271238a09740f781eb0b82) (ReplayFast.packedGroup 6 0x49a400f41b3a8c6062a0d8c75f011902d653580b5147d023604682ec82db40447f781852031043e0c582c508d5023609f808d0d12021c3498083015e03dc040810f03e205b40d881b700fa211c485827d037906c604080f7015e0234349813f021e05b40f8806b0362448416941b1811a1a4c09f80f7021e17ec0f8416d837207c2087c13f011a021c34980af01ee02040b681b1003e06e40468693027e03dc04080af01061a240a8808702da06c400f81b700fa211c08785f50bf606cc0e8815b05020d4c11186ad20be52320e8cd511a9a06146a941b384fa05640d981bd93ca28b43488a3a8363496c00a933282db05440db818b1e9a53149b69525036104fe26182c9031502360de80af01ee0204069813f03a202342cf90d9016241fc03b85f30b9208ec1038af70e0e1c240b6901300ba3dbc11586eb1f8e08647cc937903ab08f42cd812a82db05b48cb82c9226a527a0e8c13f03a20b0c31e41d1827e017c92d8f4c827f034c0de80f71dee0bb406980f703a202c403b85f3295204c409f8ea9057a056c7e941d182a202bc0de80f7010202340df81d120be171493241d18c7a549487341bf9e9a06fa046c01f232e12ec006808c837f4c8431e41bd829e03dc0de807d0ace4a34aed86d3004d06f604081bd002a4cc416941bd815e020488e85750bae1e8414741b981de068c03585fb077a3d1c1694193810643620c8c28913c905ee0c880c4811b4cc4291400f811a003a054c0a9001d05d6318800e819f033c00740f981f2003a09ac135001d059e0b3800e82db082c00741698c06003a0b2c757001d01b6036800e82c30d3c007414d87f2003a0a3c615001d050624a800e827b14f4007413b83c6003a09bc137001d04a6181800e824b4b5c007411fabd2003a07ed3b9001d03c68f5800e81df4a3c00740ed8a82003a057c557001d029e2aa800e813713d400740878e36003a041c721001d01c638f800e80a7156c0074027804e014c6d481851b5d014e01281892061009e8018d9303063ff2009c00f09f60202000c397031a00040298397045e004c1dc9123051d004e00780272226029c1a98565036e014c8e38013244e03f42e9911320c2020c001400180a60e5c1ba8371000202bc06a4053a0c2003c8898f4d014e009c00981fd00e206dc2b28003098613ec078809a800308bc1bc80012269009e00784ef20be003c0098027010e15940fa9113029607dc1cb81c901da07e40a393ad041e014c00781410252156434f40ed89720aa435a84c501dd021e0fa86e0804f003c00981f903ee07d40ea80a722260e5c1178565061e0d340438125023e147428f837904e6009c25b80ed09721b9c041411f801e15940538125002607d40fb81d50526444c1a6830f072e52f400780830a8213b427a80890279021e00981f703aa0e5c117836d06ea0a747a64083810601f2009c00f010e444c83080030026029c2b281b701e3003c0a5807d069a0c3c2ac82351d29021e1cb818d001e13ec8898013014e0d3418780f1072e021c830822f04a609fa043c00f2226004c053834d061e03c41cb822f0aca41840018253050202c413e87ad09de021c03e40f1801e444c07884fb011d03c600780f109ea047c092d1130285047e00785650026444c0a580a700fa04661a6830f010d03c60ea9113072e08bcafb808904fa09e403280f1031904361878fcc81e3003c1b680f10026029c88984ef097e1314187834d0dc21ad4086800902821aaa086c22103ae05048408fcc81fb06fc0b440f1801e444c00980a7069a0c3c37280030aca06dc03e814b010f1b84041c6d3046a3a4a009c02100260b2c167800f03aa0b2ca8686e5072e47ac11783b90cc206dc0419157063203c40b6800f23d60e5c02f808709f61292078c2190b8618ca043c00f003e13ec043401380424d248898013264200861cb80210319034e0698096804300849ee91130027029c1a9800f072e063c057822f0772198413d827900260c642779190814f003c1cb822f212e0ed40f190cb20c24c4405386c701e2542c86a90a5055e0952078c0a721e602bc3aa9096814f003c865831f076a4c4484b80f120c2444c08c8565012e03f40538a5d0afe2932053c00f0aca425c07883b52622432c18f9061012e03f40f180c521e602940868a3d255221540538a44821b003c83080970a52425c07890cb063e078c06290f3014a2fe442587d702ea498c52a40fd93f227a407e89e6820f2104005923c8207089c111834d03ea07ec8e040d9a2ae09d2010d0610041034e06980c481a302f432285ea817b17cc00490d88167098480a40978206025c0598a61037a02cc530809713de036400740b3801e13bc04b89ef001e4c1400183b1066201f408d8229150202f4af44097812e02645304097801e150c2fa8a43016601f404b8a81020e000c84a8a5306420a5c08694e101a228c2083c5f51486047c1dd810714a5047e04b8a810bfa003a04bc0b300fa17d4521800f0a86047c001810714a60eec04b411f80a202ce2fa8a432686294c190811f020e000c88980b2823f4d0c52985f51486003c08686f5146102ce5b195730165043600781f304a203148f58a1c820f003c478841e81d30e8c23f40e582ca05840ad8da11cba17b475240b586621af40d58033013e08a405a89ea81b306e4a8040bf836e)))) (q (q (ReplayFast.packedGroup 6 0x4604c80ef01961d7c1dd8066801f17d400e8099038e041408a8003008e03ec07880f7002600a4039806d001e1d7c0088fcd0162527c1a680cd0d95004600e8115038e041400180130bea03dc04c80fb00da003c01591bd0022062a036c0990056041425981750372019e1a68fcc808f028408281c7003a025404c8029022a03dc033806d1e9a062c6ff817f237a011c08180cd0d960272033c0a1020a071c00e8095002602640158115002206e441181a3001e544c1b783bb20be07240348067069a0c3c6bf4067803a00a408281c7012a0ba434a94108023019c008810e814304140e3801d012a026407580cb00da0eec07b8111013b0d341878d8a812b059c01f85ed2bee03ba00bc02b2bee02240d0801701f1007604a813b013a029c009801d012a041408a800302fe06dc054811101aa499403e91c7014235cc08c409d803a025404e8015022a030c224857d0ada0444000843f01520d9409140c3814e004c932409d814e004c00e9265002a007404a811501ae05bc1b2843f0222000200ec0a70026042c0618095020a04540018f4d0192062c0bf8dff002a007404e91bd0a4605240ae83531ae60d320a4c4dd0291042eaa2800d012a04540e38105014e05ac08591e309ba0ee411b85728217042caa280c3012a041408a800302ba06cc082847d1bfe0d4a0d9c10507cd05ae085954501860254082811500060cfc054815d08fa05aa085d545001a030c04a8115038e029c08582a10dc202a41dc8123046e1abc2b9410b814e041408a8003038e136c273815d0ae61124892857d0aea180436f83b9060a0a0a078c1150026029c08540c381e21a2c08281c7011e025408a80c32a4a05fc17480008187025408281c7011e0aec06181f7039e063a061c105038e030a078c095020a071c15d80c784fa018c061d2590365025608281150006120404b809501e2031c0d48a2d0186298a078c9e5022a025c4f88105000608144f5910710aa217483e874306660f344f180f113f254843c4420593e204141038002812b04540828003040a27944f8809513d6081e04190e3071a02441ee89e7063e0ecc4f48297063602fa04ac20513e2279408a8097020a000c1d091070546215442e89e320fa1d0c07883e913f227844f3852907020f0404a943a840b0454082800302034f5c05f406f8202442c037831c8407020c35141e383c63bda100c6e10b961b743588312826b298c54481a907020ccc9aa81350f7907f6041812483f717d452241f9967a316c1028bc502d22f6a0f9c07f01a507be0bd89d683d7405480e81851fe5079e0be815302e1078e6af81831df107766ca818320090766411861f01dd03960728fcc82f30454830916b02f1075610a82bb04f9074e75681851d6506c6015912e82fb3a7c0be8e96830f010c1a241418342068c1de949e825304a40a091f682fb061475040d780d2035a0b8c1d31ca9053e275814b054a4c2a08fc11b13e102a608289c7030e05f4082807f011e00a40d880a90bea0d4c2b88d89029e35fa054c17d005206c40c381711422047c26280710152041403f808f03aa36fc0588f49030105c601481b700fa061c4f082d702e10756082807f011e06dc2f99241010636fa0d8c1b700fa05644f081a91406425c2fa84c513fe047c1148a1082fb02a4082807f011e06dc0c380072482053c0be4187836e0712054c07f0976130c05480af0102061c054807f010202bc085c4c3097601260c58f4d0a4601240854187a172100c05c40a98152130c84b40a9820a061c15f80a8830f076c0c340a98986041403f808f000602a41194187830e130c260810527d63cf40ea818709864fac79e84c1020a01fc0d841bf837e40520c3c4c30982041403f8e79030e07561a983930471061e082807f011e02a40c341b1811e0b6c0c3c5710509057e7e38fbd030a3f22056c1d5015a06c40c3900d098606dc0828e5900fa3bec0af81e113a2275c0bd85350da64b3c811885510ae021c83e87ef13be0f7ca9741d5815a06c40c384c3182207546db80af1236062a0eac0ad0362061c0ea84c305da48f40db807d02a2080c0f38929060e2d4a0eac1b1015a366c8068183202d06c60d880ad815a0b740ea80f71b6e009407b904883ab0b74056825704b1055609295da815b05540ea81d905ba053c00291f91f021d7c75780ad0f1a47c4261913b1cc507660aa82dd2001075e849920a83ab055416e8dac82ab05546c884c103ae36ca0aac18303aa07640ee8567027e130c72f81550ebe3a9a0eec1d909ca130c10141d983060bb409f84c1206e075e0a787b6827f116c09f41d583063fdc07b900883a7395c0c28e4e83a3406c0e981d1202606147f841d3800e130c72d81d30086054c8eb8ea281733d340c5922f0171074e80d81d11b3e060c80941d181ee40aa042c45d010906fe80e81831b4106f6a72963129ca550418c41b181ee408a09fc0a7097615ca086c5c700ed02c680e8ff3004a3682046c34d021901760ee840480730e9401c404d80e621c40c18248808b02343af8045011a475c09f80d3232e03dc00f80b120fe01dc2f985c90476081c038870704563e6402687872262075410c81d31f8e03ec176404d9ede017416888e51b1d0116925813f011a03dc0d8804d008a1d7c00f905f20fd06c60df813f811a1a4c0d880f7027e) (ReplayFast.packedGroup 6 0x3c047821d0122008c0014009803a04140048003011e087401f80172bee003c07780910045002600e8105011e0874004803f002e1e0c00780911f9a03443f64017802600740068165020a0094001847108de049401e824703d601f400b81af003e57dc90c814321d617d40638f9d019a0702012c01d020a023c009800d005a054c0ad8031043a07ac032925b004900c6726925900ca0392016cf0103fe01948a8925b1dd6055c71e40259ca639840c28e6480270414016801d0086023c0e680892bee018c009821d0982130c7aa8e5d1eea386c814901d1f3a075c903401380260494261801d008657dc0e6802d0026003405584c105b6009472e8fcd05662732016c01d005e130c016402f820a085c047402d80260074b058043001a041404781cd2bee086c01686a3009e39747e68f7502ae0b940de89ce805b041400e808f0436073400984c1005a541c7ec402d801a07bc012ce5d02ae3f32009c01d001e010c08280a7039a061c0ed81b7247a004a00ec01d006215ac01284c30412062a012c01d020a00940538081001a00b405881b9006e01ac8d7810e805b00740828025001e031408686ab204e192c4eb4025803a003c00680250082043478081591b41009600e802f006200342ec802501621744262802d1b7d00c600e800f00ee00c405881b7081100960128159028d01060da8db0806f003c06280e11e2200d601b8e268063007405381050102130c017892b000500be006818101e5007600e802f0bb201040df402f803a17640df85d1005e00940c18fff20861304434402f8bb206fc2e88dab1b7e06146ca84c1005b1ba46de401d803a36c401685c71b4100b600e80411b41007600e903302aa405200ec031003a0554059401d820a003401a81ef0986055472e802d003a00bc81384791c363e74350927105923dd46e785c900d2488c12682131eaa44ec7e6823f0e8e44c40e5402f8986397401680e300aa170c343922320463e74017913b1eaa1d1c10c875b09823f3407a82b7205101060d28052806b0034261818100f100c60c481dd037e0414092884709863e0c02685fb2252456c713904d04d611e4133835b04c60baa00fd30503c1003600f8ead001e00c4097800d1d660434752400d9d4a041400f8ead006204bc2258c81006a237c0328783251a3aeca31800d00820b4c6e08e7b010a051475b403180fe007c0088eac803f3a9400f807f0902055200fc07f003e3a7475981831ab63a9426091fd1d7a1ba475f401f803e012400f81891d4a39046ad401f803e3acc33f8e8c803f12040e9801f085a3a9200fc48103a63acc6ad801f0062112c8b692910331007e6ad803103120fc4240809b03e619ac0248eb3003e163c40d8e850b76015c02c404988563a9201acd5b084a009474e8035027e0bb40c08e72806b109426180251d39008e082808f0d5607540bc4015846a01f2009c013020a020400584c30976005401080af037e05cc80a8e5d1d4a054c0f74021831648bc024401580260204082800b098612ec0f180430112005478080af0171004e040800b014e130c25d892b0091002e00581050152029c07b801300b6008c0fa85f521d60084058924b011257dc00a81cf006a10fa011c0230076002c007807b22d5016e01d800b01ee04142fa808c807702a400580f701220cf4370810503c2028403e4035831e063422f92648047002c07b8f9c8017035401181eb010202bc01a80d3018a19f402d803b08e2111c2358023006a05ec08289d700fa007c0058061002e047c0be403b81a6041400f946308ca01840f7926500cd00d60f58023010202bc082801f006a016c01d94630b8a0184932806703c2050c0e0403b83d6008c01a805b008a00ec00f8471088e11ac03190f320c2063c0e7916a8077041401d801e806b041400f80350077492cafb4035804607c405480351fea19ec062403580be007c805867b007604ac0e18035078a08440af403b820a007c10b820d02be0fd47b74023803e008c082801f012a027201acfe91ede00ec01a409d83d601140828003010202bc00f81732496019c04484bf24ca00540d6869e80bf386470b81851c29008e2fa800f020a023c061946300be018404081eb015e008c02d81f1013a032405b824f012a05f403e801b019a539410b80ab048203567cc8f9b030a3e4a066c01b003a0414066811b02b602d4aba826e804705f423286ad097a4994055816d02e2019c01140c3813a0414007807d08e211dc223862f003a025406181eb08d61a249e9801b019b27444e58a97033903260078105061e0d340af40c3820a0254857800f08ee18ac3178471088e07ac0c7846b0d120dec9e980fb016a18fcab6826e81431b4c0e8409d801e020c0f540738d7a4394714858480cf079c0f8405d8632472424980d8808f003c1014029908e39e402e810701cd007608289d70052003c09b8105003a07f41c683dd0766052c37081e900fa0aac75f401d94c60e941998029001e04dc082812500fa027c35b932f003900a60148047017e019c0fd806d8d7a0e140f24067820a275a023c087151100a60438105005206dc0238b0517ee4f5c0fc404780520e0408280bf05aa316c2fa8ade8053020c531401d93ae04d44f84011894a003e2fa801d002602640e38105022a000c07b80fb002201b400783692825)) (q (ReplayFast.packedGroup 6 0x4c1400180970c1a14a403980ad000a279c3118109004238949eb400b817e0024007801314d6000408280030da6025c06290e7073602942fa8a3f01f623c4527813d13d6046c95d803310aa215c35b87d50fde1c3c3028a6300163372009c00f0002041400180970a5201cc125400f801200040828003018a01fc0db80e100fa0ccc01c400b8a0a52da000c00b077e01fc0408013036e000408285f5002a003c04a83330dc207141a68d891fce3f0c07b81891fad004e00481b700fa01fc082800b13ae07bc00480c50da60e9409640018012000403f80c501c2002c082801303de275c18b906101bd004e00480010a7e01fc06280e100160efc00c8105066600740d4866520c2006c145837f074e03a4a7d817721762954519811301761b3432180c129d20afa000c00900fe0314070800b020a27144f8833302f6045c045801b0322000405b90ed13c1002e03f80090046002c0db807d0da614dc0628a630c964334099885710b227ac3f787410362044c012400b80fe02a419e800b01ee0242005c1b700fa1b4c054833d0102002c00b8013000e014c04080210055005e1d988470626005c18c400b801202a4016802f0016091c08695bd0ba2009a005c00901fa007c982800b017a00a4838861e805f001c20184bb08c204a2016c0a9067a007c1d99305029e01d4014802b801e00ea014c009067a02f435582cd026207b2011c0230132041452789d1017e23c41254023a0c2008a012c00902f611ec26b4023800e002408280c50036008c4f589f113d2033c00688090c9627e404d88590c1e05ec070882e8047001c01180cf13a2293c36a83a90495008e0038009004604bc04d8053001a1c92011c023036e0032011c009018a298c09980be801b071400640218326024c2f280a880330ec41d289ea802b001c1dd946d0362032c09c8459021d003e00384bb09860082004c00f020a005400489cf036e17d403e80a300da28f2004c0a902c20024082801913a206dc2fa80b500f90066082801500320e940db807d2536215442b907d0fde17d41ef90e5139a1a444f34019801202a40b0934300fa041400c89d102d202d200cc00700310056003800f001202a452e816114d600544fc801987764d0c0d1807d02264b4c42b87ef12390056004810513be02a40078a5d02c229ac0d48100801f001c00a8083001e014a00ac0150012041401189df0daa006435e84308047005419482e1036e01f408e86d70dc2041403f85f5069a3f2c6938e92803b06a49c4401986520bc4af14015836e04144e8807d023a1b5c0dd80188013001c007808700a5001e00a8007071a00241d980af07b90056076807c8013001c076802b0029001e076805101da01f42958009005a001c054801d035600a401180030da64b4c42d8773004a065412789df0bea27341978580804b0ec4a2a8163139d008e014802d00460ec400480ed00fa00ac08d803127961dcc42d802502961b8402586d31d2500a6016803700390096054852b266a1f0c017401d805a03b403e92bb10b61dcc0cd81130051001e076801d0dc201f4369803f000d007601680ed00fa00fc9eb801d007e00f40128023005a0ec4004852b27b6216c3b98197022600d40fa89c6807f00b4076807d0062050c0e081ab0c4210c201ec02d006f03b403e802b152e00c49eb401d805a0094a2b8023005a0ec400480ed00fa4fe40cd8031022600740a181c1006a07d42fa85711c0d00d6076805c804703b405d802d00fa51cc004802b01b600dc13b80232a8a46341368273095a03b440d8035005a00c41ed90af061e3f2a01bc03501da00ac34180bb005a002403e8319006e00c41ed93db10b61dcca3c89ce806f03b405d802d076201f42279392806b002407686e10056036c34180230056036c07686e1077209dc1004031835206aa017c0a903ea0ee4076802b26560c5434188f4805b03b403e802b035627141d28333013e1adc01680af265d00b61d28333013e27e435e8788804702a4076802b266a1b2c34182c08013008c076802b015e01fc0b980088047008c014c0af00fe0022012c0ed0389008e01580ed02960c0417e83070046009403e80af0da640aa012c0ed0b8e01ba011c0af014e01fc3af81be803b031401580db01ba107454b81df1c150056369800d801a005400f400d8dc24c140a5800d1d563a2c00e844b004a008c75195db22b6011a011ce8b1d56009405480830cd60efc0cc85e90fca011c3d1802304ba0a42012c0c50cfe19dc33e8eb11d72450c002400da60a052c07b800c803b4c140a586e1003a3a2c7558eb10cfe031402380830276008e33485cd1d450076370930502963aac054801d1d5617a40418ea3005220fc093401da60a052c37080c5001a01c474586770cfa3ae40908004802f17440cf401387660d9c1eb4009820a007400b80090026008c0068f11004a03bcafb802b0281009615d80348047003c0d340138012005c009801d001a05440478023005e08440128151001e00b446f806528c600c47888ed71dc63b3478e85b71b8900c60a98e651c8e39a433a80c4805b3c040a98e5c804b00fc3c181b70015008e0a88017003a0034011803f0f063f340ad8f00804700940064009803a0034004802302a2023c10e8025804a055c0ad8e3c804b0a1c7754023802e007408280a703b2) (q (ReplayFast.packedGroup 1 0x3840db807d0016000498280030132438c0028a4d13f20cc414d40058012000400581b7013200346fb8045071a03fc87190f3212e0314070807d0da6) (ReplayFast.packedGroup 0 0x7f000e0004005800300220532001c009018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35474 : (runProg 6 (evenMask 217) (s35474,get4 s35474 0) p35474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h35 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7754,(R u1 Z3 1)⟩,⟨Z983,(R (R (R Z4787 u8 8) u20 20) u72 72),Z983,Z983⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u113 Z2726 113),Z7093,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4002 u8 8) u72 72),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z4874 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,(R Z6292 u64 64),Z2030,Z2030⟩,⟨(R Z2861 u64 64),Z7328,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4247,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1392,(R Z5030 u103 103),Z1392,Z1392⟩,⟨(R u108 Z2286 108),(R Z6580 u35 35),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7460 u35 35) u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4498,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7618,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7789 u35 35),(R u65 Z30 65)⟩,⟨(R Z1037 u88 88),(R (R Z4807 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1847,Z6052,Z1847,Z1847⟩,⟨Z2768,Z7149,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4028 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z4926,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2073,(R Z6368 u35 35),Z2073,Z2073⟩,⟨(R Z2890 u88 88),(R Z7364 u35 35),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨Z1414,(R Z5227 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z6672 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,(R (R Z7487 u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4576,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z5533,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z6855 u35 35) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,(R Z7662 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7816 u64 64),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4828 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1867,Z6132,Z1867,Z1867⟩,⟨Z2786,(R Z7206 u35 35),Z2786,Z2786⟩⟩,⟨⟨Z316,Z4066,Z316,Z316⟩,⟨Z1336,(R Z4958 u103 103),Z1336,Z1336⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6444,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z2978 106),(R (R Z7399 u80 80) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z556,Z4364,Z556,Z556⟩,⟨Z1447,(R Z5313 u20 20),Z1447,Z1447⟩,⟨(R u109 Z2409 109),Z6753,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,Z7520,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4714,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,Z5619,Z1611,Z1611⟩,⟨(R u49 Z2590 49),(R Z6931 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,Z7691,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3975 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R (R Z4850 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1956,Z6220,Z1956,Z1956⟩,⟨(R Z2835 u127 127),(R Z7271 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z406,(R Z4190 u20 20),Z406,Z406⟩,⟨Z1360,Z4987,Z1360,Z1360⟩,⟨(R u108 Z2221 108),Z6512,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7432 u80 80) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z577,Z4430,Z577,Z577⟩,⟨(R u29 Z1477 29),(R Z5363 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),(R Z6785 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3424,(R Z7545 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z931,(R (R (R Z4768 u8 8) u20 20) u72 72),Z931,Z931⟩,⟨(R (R Z1658 u80 80) u88 88),Z5715,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2660,(R Z7068 u80 80),Z2660,Z2660⟩,⟨Z3690,(R Z7729 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7762 u64 64),(R u1 Z18 1)⟩,⟨Z988,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z988,Z988⟩,⟨(R Z1812 u103 103),Z5992,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2742,(R Z7110 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4008 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1210,Z1210⟩,⟨Z2035,(R Z6312 u80 80),Z2035,Z2035⟩,⟨Z2868,(R Z7339 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z500 106),(R Z4258 u20 20),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z5047,Z1400,Z1400⟩,⟨(R u45 Z2299 45),(R Z6596 u35 35),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3199,(R Z7466 u80 80),Z3199,Z3199⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4520,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1527 93),Z5469,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z6837,Z2522,Z2522⟩,⟨Z3501,Z7630,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7795 u35 35) u64 64),Z35⟩,⟨Z1042,(R (R Z4813 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1851,(R Z6068 u35 35),Z1851,Z1851⟩,⟨Z2773,Z7165,Z2773,Z2773⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4032 u8 8) u72 72),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1299 93),Z4933,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6392,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z7373,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z534,Z4324,Z534,Z534⟩,⟨(R u60 Z1420 60),Z5249,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7493,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z783,Z4614,Z783,Z783⟩,⟨(R u29 Z1565 29),(R Z5543 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),Z6861,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,(R Z7673 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z7836 u64 64),(R u65 Z68 65)⟩,⟨Z1117,(R (R Z4833 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1920 u103 103),Z6152,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2794,(R Z7239 u35 35),Z2794,Z2794⟩⟩,⟨⟨(R Z321 u8 8),Z4080,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1345,Z4968,Z1345,Z1345⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6460 u35 35) u88 88),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u106 Z2991 106),(R Z7408 u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z560,Z4377,Z560,Z560⟩,⟨Z1456,(R Z5318 u20 20),Z1456,Z1456⟩,⟨Z2450,(R Z6764 u80 80),Z2450,Z2450⟩,⟨Z3353,(R Z7531 u35 35),Z3353,Z3353⟩⟩,⟨⟨Z901,(R (R Z4736 u8 8) u72 72),Z901,Z901⟩,⟨(R Z1628 u64 64),Z5654,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2605 113),(R Z6950 u35 35),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z7699 u35 35),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3983 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,(R (R Z4855 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1963,Z6240,Z1963,Z1963⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7289 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z4996,Z1370,Z1370⟩,⟨Z2231,Z6525,Z2231,Z2231⟩,⟨(R u60 Z3054 60),(R Z7442 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z591 u44 44),Z4446,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1486 93),(R Z5376 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3439,(R Z7576 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z936,(R (R Z4772 u8 8) u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2673,(R Z7074 u80 80),Z2673,Z2673⟩,⟨Z3706,(R Z7733 u35 35),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z7773 u35 35),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z6012,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z7120,Z2750,Z2750⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4015 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4894 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2042,(R Z6332 u80 80),Z2042,Z2042⟩,⟨Z2874,Z7349,Z2874,Z2874⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4273 u20 20),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6616,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7478 u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4532,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),Z6843,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3524,(R (R Z7642 u64 64) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7806,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4817 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1855 108),Z6088,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2777,Z7183,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4036 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1316,(R Z4940 u20 20),Z1316,Z1316⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6408,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2934 113),Z7386,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4332,Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5260 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6696,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3319,(R Z7504 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4636 u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5561 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R Z6873 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,(R Z7680 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7846,Z88⟩,⟨Z1140,(R (R Z4839 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1940,Z6180,Z1940,Z1940⟩,⟨(R u63 Z2801 63),Z7249,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z340,(R Z4091 u103 103),Z340,Z340⟩,⟨Z1349,Z4973,Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R Z6480 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7415 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨(R Z1464 u124 124),(R Z5330 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6771,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3373,(R Z7536 u35 35),Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4740 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1632 u64 64),Z5666,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2615 113),Z7029,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z7707,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3990 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R (R Z4862 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1972 u110 110),Z6256,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2844,(R Z7305 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z459,Z4212,Z459,Z459⟩,⟨Z1381,(R Z5004 u103 103),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6540,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7449 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z599,Z4454,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5388 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R Z6805 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R Z7600 u35 35),Z3464,Z3464⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R Z2678 u124 124),Z7082,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3721,(R Z7739 u35 35),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7784 u35 35),(R u65 Z26 65)⟩,⟨Z1030,(R (R Z4802 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1834,(R Z6028 u64 64),Z1834,Z1834⟩,⟨Z2757,(R Z7139 u35 35),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1260 29),Z4922,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2056 u8 8),Z6352,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2883,Z7354,Z2883,Z2883⟩⟩,⟨⟨Z518,(R Z4291 u20 20),Z518,Z518⟩,⟨Z1410,(R Z5214 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7482 u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z748,Z4548,Z748,Z748⟩,⟨(R u93 Z1535 93),(R Z5524 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R Z6850 u35 35),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R (R Z7652 u35 35) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7810,(R u1 Z44 1)⟩,⟨Z1091,(R (R Z4822 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u108 Z1861 108),Z6108,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2782,(R Z7197 u80 80),Z2782,Z2782⟩⟩,⟨⟨(R Z296 u72 72),Z4054,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1327,(R Z4948 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z6428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2950 60),Z7393,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1441,(R Z5286 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2395 45),(R Z6712 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R Z7510 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6879,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,(R Z7685 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R Z7852 u64 64),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R Z4844 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,Z6192,Z1949,Z1949⟩,⟨Z2810,(R Z7260 u35 35),Z2810,Z2810⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4107,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1356,Z4979,Z1356,Z1356⟩,⟨(R u108 Z2217 108),(R (R Z6492 u64 64) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3011 63),(R (R Z7423 u80 80) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z570,Z4422,Z570,Z570⟩,⟨(R u29 Z1470 29),(R Z5341 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2478 108),Z6777,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3388,Z7541,Z3388,Z3388⟩⟩,⟨⟨Z924,(R (R Z4745 u8 8) u72 72),Z924,Z924⟩,⟨(R Z1654 u88 88),(R Z5683 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2628,Z7060,Z2628,Z2628⟩,⟨Z3677,(R Z7711 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z3996 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u88 88),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,Z6276,Z1987,Z1987⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z486 78),Z4231,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R Z5021 u103 103),Z1385,Z1385⟩,⟨(R u108 Z2277 108),Z6560,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7455 u35 35) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z606 108),Z4476,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5421,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2513 113),(R Z6821 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7608,Z3488,Z3488⟩⟩,⟨⟨Z969,(R (R Z4782 u8 8) u72 72),Z969,Z969⟩,⟨Z1735,(R Z5828 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R Z7086 u35 35),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3756,Z7744,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,Z7757,(R u1 Z8 1)⟩,⟨Z984,(R (R (R Z4788 u8 8) u20 20) u72 72),Z984,Z984⟩,⟨(R u106 Z1756 106),Z5980,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2731,Z7099,Z2731,Z2731⟩⟩,⟨⟨Z183,(R (R Z4004 u8 8) u72 72),Z183,Z183⟩,⟨Z1200,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1200,Z1200⟩,⟨Z2031,(R Z6296 u80 80),Z2031,Z2031⟩,⟨(R Z2864 u64 64),Z7330,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4248,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1394,(R Z5032 u103 103),Z1394,Z1394⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6584 u35 35),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7462 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4506,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),Z5443,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R Z7622 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R (R Z7790 u35 35) u64 64),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R (R Z4808 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1848,(R Z6056 u88 88),Z1848,Z1848⟩,⟨Z2769,(R Z7151 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4029 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1287 93),Z4927,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6380,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2891 u88 88),(R Z7368 u35 35),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z530,Z4315,Z530,Z530⟩,⟨Z1416,Z5230,Z1416,Z1416⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6676,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7488 u64 64) u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4592 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R Z5534 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3551,(R Z7663 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7817 u64 64),(R u65 Z65 65)⟩,⟨Z1111,(R (R Z4829 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z6136 u35 35),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2787,Z7207,Z2787,Z2787⟩⟩,⟨⟨Z317,Z4070,Z317,Z317⟩,⟨Z1337,Z4962,Z1337,Z1337⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6448 u64 64),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2979,(R (R Z7402 u35 35) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2412 109),Z6756,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3339,(R Z7521 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4716,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1620,Z5623,Z1620,Z1620⟩,⟨(R u113 Z2602 113),(R Z6944 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,Z7695,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3976 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1158,Z1158⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨(R Z2836 u103 103),Z7278,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4194,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1363,Z4991,Z1363,Z1363⟩,⟨(R u108 Z2223 108),Z6516,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3049 u124 124),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,Z4432,Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5364 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2494 49),(R Z6788 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,Z7559,Z3427,Z3427⟩⟩,⟨⟨Z932,(R (R Z4769 u8 8) u72 72),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2661,(R Z7069 u80 80),Z2661,Z2661⟩,⟨Z3691,Z7730,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7770 u35 35),(R u65 Z19 65)⟩,⟨Z1017,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1017,Z1017⟩,⟨(R Z1813 u103 103),(R Z5996 u35 35),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2743,(R Z7114 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4011 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1216,(R (R Z4889 u8 8) u72 72),Z1216,Z1216⟩,⟨Z2036,(R (R Z6316 u35 35) u80 80),Z2036,Z2036⟩,⟨Z2869,(R Z7341 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u106 Z501 106),(R Z4262 u20 20),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,Z5049,Z1401,Z1401⟩,⟨(R u45 Z2301 45),(R (R Z6600 u35 35) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3207 u110 110),(R (R Z7467 u64 64) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4522 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1528 93),Z5471,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R Z6838 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,(R (R Z7634 u35 35) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R (R Z7796 u35 35) u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1852 108),Z6072,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2774,(R Z7169 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4033 u8 8) u72 72),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1304,Z4935,Z1304,Z1304⟩,⟨(R Z2082 u72 72),Z6396,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2927 113),Z7375,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,Z4328,Z536,Z536⟩,⟨(R u60 Z1423 60),(R Z5250 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,(R Z6688 u64 64),Z2382,Z2382⟩,⟨(R Z3316 u124 124),(R Z7501 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z784,Z4616,Z784,Z784⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5547,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R Z6862 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R Z7674 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R Z7839 u64 64),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z4834 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1924,Z6156,Z1924,Z1924⟩,⟨(R u63 Z2795 63),Z7243,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4084,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1346,Z4969,Z1346,Z1346⟩,⟨Z2189,(R Z6464 u88 88),Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R Z7409 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z561,Z4378,Z561,Z561⟩,⟨Z1460,(R Z5323 u20 20),Z1460,Z1460⟩,⟨(R (R Z2456 u44 44) u64 64),Z6768,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3357,(R Z7533 u35 35),Z3357,Z3357⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4737 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1629 u64 64),Z5658,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2612 113),Z6956,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R Z7703 u35 35),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3984 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,(R (R Z4857 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨Z2840,(R Z7296 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5000,Z1375,Z1375⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨(R u60 Z3056 60),(R (R Z7443 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4447,Z593,Z593⟩,⟨(R u93 Z1488 93),(R Z5378 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6794 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R (R Z7577 u64 64) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4773 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5757,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2675 u124 124),(R Z7078 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3716,(R Z7735 u35 35),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7774 u35 35),(R u65 Z23 65)⟩,⟨Z1024,(R (R Z4799 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨Z2754,Z7124,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4016 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4896 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2044,(R Z6336 u80 80),Z2044,Z2044⟩,⟨Z2877,Z7351,Z2877,Z2877⟩⟩,⟨⟨Z512,(R Z4274 u20 20),Z512,Z512⟩,⟨Z1407,Z5209,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7479 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4535,Z724,Z724⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5512,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2527 49),Z6846,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3528,(R (R Z7643 u35 35) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7807 u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1858 108),Z6092,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2778,(R Z7187 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4042 u8 8) u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1321,(R Z4941 u20 20),Z1321,Z1321⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6412,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2939 113),(R Z7387 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z543,Z4334,Z543,Z543⟩,⟨(R u60 Z1432 60),(R Z5269 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2386 45),(R Z6700 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,(R Z7506 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4642 u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u93 Z1580 93),(R Z5564 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2574,Z6875,Z2574,Z2574⟩,⟨Z3583,(R (R Z7681 u64 64) u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R Z7848 u64 64),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z4840 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R u63 Z2802 63),(R Z7256 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z343,Z4099,Z343,Z343⟩,⟨Z1353,Z4974,Z1353,Z1353⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z6484 u88 88),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7419 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z566,Z4403,Z566,Z566⟩,⟨(R Z1465 u124 124),(R Z5331 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6773,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3375,(R Z7537 u35 35),Z3375,Z3375⟩⟩,⟨⟨Z920,(R (R Z4741 u8 8) u72 72),Z920,Z920⟩,⟨Z1639,(R Z5672 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2616 113),Z7054,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,Z7708,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3992 u8 8) u72 72),Z141,Z141⟩,⟨Z1191,(R (R Z4863 u8 8) u72 72),Z1191,Z1191⟩,⟨(R Z1974 u110 110),(R Z6260 u35 35),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2846,(R (R Z7306 u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z473,Z4216,Z473,Z473⟩,⟨Z1382,Z5008,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6548,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7451 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4455,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1493 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z6809 u35 35),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R Z7601 u35 35),Z3465,Z3465⟩⟩,⟨⟨Z962,(R (R Z4778 u8 8) u72 72),Z962,Z962⟩,⟨Z1731,(R Z5792 u103 103),Z1731,Z1731⟩,⟨(R Z2679 u124 124),(R Z7083 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3722,(R (R Z7740 u35 35) u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7785 u35 35),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z4803 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨Z2762,(R (R Z7144 u35 35) u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4025 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1261 29),Z4923,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2067,(R Z6356 u88 88),Z2067,Z2067⟩,⟨Z2887,Z7360,Z2887,Z2887⟩⟩,⟨⟨Z519,(R Z4294 u20 20),Z519,Z519⟩,⟨Z1411,Z5222,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3304,(R Z7484 u80 80),Z3304,Z3304⟩⟩,⟨⟨Z750,Z4554,Z750,Z750⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5526,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2531 49),(R Z6851 u35 35),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,(R (R Z7654 u35 35) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7811 u64 64),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4824 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z1862 108),Z6116,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2783,(R Z7200 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z300,Z4055,Z300,Z300⟩,⟨Z1329,Z4952,Z1329,Z1329⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6432,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u60 Z2957 60),(R Z7394 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z551,Z4354,Z551,Z551⟩,⟨Z1442,(R Z5288 u103 103),Z1442,Z1442⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6748,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3328,(R (R Z7511 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4695,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z6880 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R (R Z7686 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),(R (R Z4845 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1951,(R Z6200 u35 35),Z1951,Z1951⟩,⟨Z2817,(R Z7263 u35 35),Z2817,Z2817⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4114,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1357,Z4980,Z1357,Z1357⟩,⟨(R u108 Z2218 108),Z6496,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3018 63),(R (R Z7426 u80 80) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z571,Z4426,Z571,Z571⟩,⟨(R u29 Z1473 29),(R Z5342 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6778 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩,⟨⟨Z926,(R (R Z4746 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1655 u80 80),(R Z5685 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2633 60),Z7064,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3680,(R Z7722 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3998 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1196 u88 88),(R (R Z4870 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1998 u35 35),Z6280,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2853,(R Z7319 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u106 Z489 106),Z4232,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1388,Z5023,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6564,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7456 u35 35) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u108 Z607 108),Z4491,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7609,Z3489,Z3489⟩⟩,⟨⟨Z970,(R (R (R Z4784 u8 8) u20 20) u72 72),Z970,Z970⟩,⟨(R Z1736 u42 42),Z5956,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3758,Z7745,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7758 u64 64),(R u1 Z12 1)⟩,⟨Z985,(R (R (R Z4789 u8 8) u20 20) u72 72),Z985,Z985⟩,⟨Z1761,(R Z5984 u88 88),Z1761,Z1761⟩,⟨Z2734,(R Z7106 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z187,(R (R Z4006 u8 8) u72 72),Z187,Z187⟩,⟨Z1203,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨Z2032,(R Z6300 u80 80),Z2032,Z2032⟩,⟨(R Z2865 u64 64),(R Z7331 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4254 u20 20),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1395,(R Z5034 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R Z6588 u35 35),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4508,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),Z5445,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6834,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R Z7791 u35 35),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),(R (R Z4809 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1849 108),Z6060,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2771,Z7158,Z2771,Z2771⟩⟩,⟨⟨Z247,(R (R Z4030 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1292 93),Z4928,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6384,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2892 u88 88),(R (R Z7369 u35 35) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨(R u60 Z1417 60),Z5233,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),Z6680,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7489 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4606,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5540,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),Z6859,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3555,(R Z7664 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7833,(R u65 Z66 65)⟩,⟨Z1114,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6140,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2789 63),(R Z7227 u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z318,Z4074,Z318,Z318⟩,⟨Z1342,Z4966,Z1342,Z1342⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6452 u88 88),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z2989 106),(R Z7403 u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z558,Z4374,Z558,Z558⟩,⟨Z1451,(R Z5315 u20 20),Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6759,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R Z7522 u35 35),Z3351,Z3351⟩⟩,⟨⟨Z883,(R (R Z4734 u8 8) u72 72),Z883,Z883⟩,⟨Z1623,(R Z5630 u103 103),Z1623,Z1623⟩,⟨(R u113 Z2603 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7696 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3981 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4853 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1960,(R Z6232 u64 64),Z1960,Z1960⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7282 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4198,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z4993,Z1368,Z1368⟩,⟨(R u108 Z2224 108),Z6520,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7436 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z582,Z4434,Z582,Z582⟩,⟨(R u93 Z1484 93),(R Z5373 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),(R Z6789 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,(R Z7563 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z933,(R (R Z4770 u8 8) u72 72),Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5719,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2667,(R (R Z7070 u80 80) u88 88),Z2667,Z2667⟩,⟨Z3696,(R Z7731 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R Z7771 u35 35),(R u65 Z20 65)⟩,⟨Z1018,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1018,Z1018⟩,⟨(R Z1814 u103 103),Z6000,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2748,(R Z7116 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z191,(R (R Z4012 u8 8) u72 72),Z191,Z191⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4890 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2038,(R Z6320 u80 80),Z2038,Z2038⟩,⟨Z2871,(R (R Z7342 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z502 78),(R Z4264 u20 20),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1403,Z5052,Z1403,Z1403⟩,⟨(R u45 Z2302 45),Z6608,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3208 u110 110),(R Z7475 u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z4523 u103 103),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5475,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2524 49),(R Z6839 u35 35),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7640 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7803,(R u1 Z37 1)⟩,⟨Z1065,(R (R Z4815 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u108 Z1853 108),Z6080,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2775,(R Z7173 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4034 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R Z4938 u20 20),Z1307,Z1307⟩,⟨(R Z2107 u42 42),(R Z6400 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2928 113),(R Z7376 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z537,Z4330,Z537,Z537⟩,⟨Z1425,Z5256,Z1425,Z1425⟩,⟨(R u45 Z2383 45),Z6692,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,(R Z7502 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z787,(R Z4628 u103 103),Z787,Z787⟩,⟨(R u29 Z1567 29),Z5553,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R Z7678 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7842 u64 64),(R u65 Z70 65)⟩,⟨Z1120,(R (R Z4836 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1936,(R Z6168 u64 64),Z1936,Z1936⟩,⟨(R u63 Z2796 63),(R Z7247 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z324 u8 8),Z4087,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6472 u88 88),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2999,(R (R Z7410 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z562,Z4386,Z562,Z562⟩,⟨(R Z1462 u124 124),(R Z5328 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6769,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3359,(R Z7534 u35 35),Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4738 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1630 u64 64),Z5661,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2613 113),(R Z6979 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R (R Z7704 u35 35) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4859 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1969,(R Z6248 u88 88),Z1969,Z1969⟩,⟨Z2841,(R Z7299 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5002,Z1376,Z1376⟩,⟨Z2241,(R Z6532 u64 64),Z2241,Z2241⟩,⟨(R u60 Z3061 60),(R (R Z7444 u35 35) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4450,Z594,Z594⟩,⟨(R u93 Z1489 93),(R Z5380 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z6797 u35 35),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z7580,Z3462,Z3462⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4774 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2676 u124 124),(R Z7080 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3718,(R Z7736 u35 35),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R (R Z7775 u35 35) u64 64),(R u65 Z24 65)⟩,⟨Z1025,(R (R Z4800 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨Z2755,(R Z7128 u35 35),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R (R Z4899 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2047,(R Z6344 u80 80),Z2047,Z2047⟩,⟨Z2878,(R Z7352 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z513,(R Z4280 u20 20),Z513,Z513⟩,⟨Z1408,Z5210,Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),Z6624,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7480 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z729,Z4539,Z729,Z729⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z6847 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7644 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,Z7808,(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1859 108),Z6096,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2780,(R Z7191 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4043 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1322,(R Z4942 u20 20),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z6416 u35 35),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z7390,Z2942,Z2942⟩⟩,⟨⟨Z544,Z4336,Z544,Z544⟩,⟨(R Z1434 u20 20),Z5279,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2393 45),Z6704,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3323,(R Z7507 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4644 u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u93 Z1581 93),Z5577,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6876,Z2575,Z2575⟩,⟨Z3589,(R Z7683 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,Z7849,(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4841 u8 8) u72 72) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1946,(R Z6185 u88 88),Z1946,Z1946⟩,⟨Z2806,(R Z7257 u35 35),Z2806,Z2806⟩⟩,⟨⟨(R Z347 u72 72),Z4100,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,Z4975,Z1354,Z1354⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z6485 u88 88),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7421 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z567,Z4406,Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5336 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2466 108),Z6774,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3382,(R (R Z7538 u35 35) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z921,(R (R Z4742 u8 8) u72 72),Z921,Z921⟩,⟨Z1645,Z5674,Z1645,Z1645⟩,⟨(R u113 Z2617 113),Z7055,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z7709,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z150,(R (R Z3993 u8 8) u72 72),Z150,Z150⟩,⟨Z1192,(R (R Z4864 u8 8) u72 72),Z1192,Z1192⟩,⟨(R Z1975 u110 110),Z6264,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2847,(R Z7308 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z483 u42 42),Z4218,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1383,Z5010,Z1383,Z1383⟩,⟨(R u108 Z2273 108),Z6552,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4462,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1495 93),Z5418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z6818 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,(R (R Z7604 u35 35) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z967,(R (R Z4779 u8 8) u72 72),Z967,Z967⟩,⟨(R Z1733 u42 42),Z5805,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2680 u124 124),Z7084,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3724,Z7742,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R (R Z7786 u35 35) u64 64),(R u65 Z28 65)⟩,⟨Z1035,(R (R Z4804 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1845,(R Z6044 u80 80),Z1845,Z1845⟩,⟨Z2763,Z7147,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4026 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,Z4924,Z1278,Z1278⟩,⟨Z2068,Z6360,Z2068,Z2068⟩,⟨(R Z2888 u88 88),(R Z7361 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z522,(R Z4306 u20 20),Z522,Z522⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3305,(R (R Z7485 u64 64) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z767,Z4556,Z767,Z767⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z6853 u35 35),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,(R (R (R Z7659 u35 35) u64 64) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,Z7813,(R u65 Z62 65)⟩,⟨Z1096,(R (R Z4826 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨Z2784,(R (R Z7201 u64 64) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z314,(R Z4058 u20 20),Z314,Z314⟩,⟨Z1330,Z4955,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6436,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u60 Z2959 60),(R Z7396 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z554,Z4356,Z554,Z554⟩,⟨Z1444,(R Z5290 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2397 45),(R Z6749 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3331,(R Z7513 u35 35),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4702,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5608,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R Z6882 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,(R Z7688 u35 35),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R Z4847 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1953,Z6212,Z1953,Z1953⟩,⟨Z2820,(R (R Z7264 u35 35) u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4115,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,Z4981,Z1358,Z1358⟩,⟨(R u108 Z2219 108),(R Z6500 u35 35),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7430 u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4427,Z573,Z573⟩,⟨(R u29 Z1474 29),(R Z5352 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R Z6782 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩,⟨⟨Z927,(R (R Z4747 u8 8) u72 72),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),Z5693,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),Z7066,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3684,Z7725,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3999 u8 8) u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z4871 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1999 u35 35),Z6284,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2856,(R Z7320 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z491 78),Z4234,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1389,Z5024,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6568 u64 64),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3158,(R (R Z7457 u35 35) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z611 108),Z4492,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1501 29),Z5429,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7610,Z3491,Z3491⟩⟩,⟨⟨Z979,(R (R (R Z4785 u8 8) u20 20) u72 72),Z979,Z979⟩,⟨(R Z1737 u42 42),Z5960,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2714 113),Z7089,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3759,Z7746,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3764,Z7761,(R u1 Z13 1)⟩,⟨Z986,(R (R (R Z4790 u8 8) u20 20) u72 72),Z986,Z986⟩,⟨Z1799,Z5988,Z1799,Z1799⟩,⟨Z2738,(R Z7107 u88 88),Z2738,Z2738⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4007 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1205,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1205,Z1205⟩,⟨Z2033,(R (R Z6304 u80 80) u88 88),Z2033,Z2033⟩,⟨Z2867,(R Z7335 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4256 u20 20),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1396,Z5043,Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z6592 u35 35),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R Z7465 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u78 Z714 78),Z4519,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1509 29),Z5464,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6835,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,(R Z7629 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R (R Z7793 u35 35) u64 64),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),(R (R Z4811 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1850,Z6064,Z1850,Z1850⟩,⟨Z2772,(R Z7162 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z266,(R (R Z4031 u8 8) u72 72),Z266,Z266⟩,⟨(R u93 Z1293 93),(R Z4929 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6388,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),Z7372,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z533,Z4322,Z533,Z533⟩,⟨Z1419,Z5238,Z1419,Z1419⟩,⟨(R u45 Z2332 45),Z6681,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7492 u35 35),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z776 u77 77),Z4608,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1564 29),Z5542,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z6860,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,(R Z7665 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7835,(R u65 Z67 65)⟩,⟨Z1116,(R (R Z4832 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z6148,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2792 63),(R (R Z7237 u64 64) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z320,Z4079,Z320,Z320⟩,⟨Z1343,Z4967,Z1343,Z1343⟩,⟨(R u106 Z2182 106),(R Z6456 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2990,(R Z7407 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z559,Z4375,Z559,Z559⟩,⟨Z1453,(R Z5317 u20 20),Z1453,Z1453⟩,⟨Z2435,(R Z6763 u64 64),Z2435,Z2435⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩,⟨⟨Z900,(R (R (R Z4735 u8 8) u20 20) u72 72),Z900,Z900⟩,⟨Z1627,Z5645,Z1627,Z1627⟩,⟨(R u113 Z2604 113),(R Z6947 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z7697 u35 35),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3982 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4854 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1962,(R Z6236 u80 80),Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u127 127),Z7285,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4202,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z4994 u103 103),Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z6524,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3051 u127 127),(R Z7439 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4438 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z6791 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3437,(R Z7570 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z934,(R (R Z4771 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5728 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R (R Z7073 u35 35) u80 80),Z2670,Z2670⟩,⟨Z3703,(R Z7732 u64 64),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R Z7772 u35 35),(R u65 Z21 65)⟩,⟨Z1019,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1019,Z1019⟩,⟨Z1815,Z6008,Z1815,Z1815⟩,⟨Z2749,(R (R Z7117 u64 64) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4014 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4892 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2041,(R Z6328 u80 80),Z2041,Z2041⟩,⟨Z2872,Z7345,Z2872,Z2872⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4266 u20 20),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1404,(R (R Z5200 u20 20) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2303 45),Z6612,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3209 u110 110),(R Z7477 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4530,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1530 93),Z5477,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6840,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7641 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7804,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6084,Z1854,Z1854⟩,⟨Z2776,Z7177,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4035 u8 8) u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1309,(R Z4939 u20 20),Z1309,Z1309⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6404 u88 88),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2933 113),Z7383,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z538,Z4331,Z538,Z538⟩,⟨(R u60 Z1426 60),Z5259,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2384 45),Z6693,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3318,(R (R Z7503 u35 35) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z796,(R Z4631 u103 103),Z796,Z796⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5557,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),Z6872,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R Z7679 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7844,(R u65 Z71 65)⟩,⟨Z1131,(R (R Z4838 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,⟨Z2797,(R Z7248 u35 35),Z2797,Z2797⟩⟩,⟨⟨(R Z325 u8 8),Z4088,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1348,(R Z4971 u103 103),Z1348,Z1348⟩,⟨(R (R Z2211 u35 35) u44 44),(R Z6476 u88 88),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7411 u80 80) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z563,(R Z4392 u103 103),Z563,Z563⟩,⟨(R Z1463 u124 124),(R Z5329 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2459 u64 64),(R Z6770 u35 35),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3363,(R Z7535 u35 35),Z3363,Z3363⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4739 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1631 u64 64),Z5663,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7008 u35 35) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z7706,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨(R Z1971 u110 110),Z6252,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2843,(R Z7302 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z455 u77 77),Z4211,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1380,Z5003,Z1380,Z1380⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6536 u35 35),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u60 Z3067 60),(R Z7445 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4451,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R Z5386 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6798,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,(R Z7597 u35 35),Z3463,Z3463⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4775 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5777,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2677,(R (R Z7081 u64 64) u80 80),Z2677,Z2677⟩,⟨Z3719,(R Z7738 u35 35),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R Z7782 u35 35),(R u65 Z25 65)⟩,⟨Z1029,(R (R Z4801 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨Z2756,(R Z7137 u35 35),Z2756,Z2756⟩⟩,⟨⟨Z218,(R (R (R Z4019 u8 8) u72 72) u103 103),Z218,Z218⟩,⟨(R u29 Z1255 29),(R Z4921 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u8 8),(R (R Z6348 u64 64) u80 80),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2880,(R Z7353 u35 35),Z2880,Z2880⟩⟩,⟨⟨Z517,(R (R Z4282 u20 20) u103 103),Z517,Z517⟩,⟨Z1409,Z5213,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R Z6628 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7481 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z747,Z4546,Z747,Z747⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5522,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2529 49),(R Z6848 u35 35),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,(R (R Z7651 u64 64) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7809,(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z6100 u64 64),Z1860,Z1860⟩,⟨Z2781,(R Z7194 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4044 u8 8) u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1323,(R (R Z4944 u20 20) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z7391 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z545,(R Z4340 u103 103),Z545,Z545⟩,⟨Z1440,Z5283,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6708 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3325,(R Z7509 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4686,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5587,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R Z6877 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R (R Z7684 u64 64) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R Z7851 u64 64),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R Z4843 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,(R Z6188 u88 88),Z1948,Z1948⟩,⟨(R u63 Z2807 63),(R Z7259 u35 35),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4103,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1355,Z4977,Z1355,Z1355⟩,⟨(R Z2215 u35 35),(R Z6488 u88 88),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3009 60),(R (R Z7422 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z568,Z4414,Z568,Z568⟩,⟨(R u29 Z1469 29),(R Z5340 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2467 108),Z6775,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3385,Z7540,Z3385,Z3385⟩⟩,⟨⟨Z922,(R (R (R Z4743 u8 8) u72 72) u103 103),Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5681 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2626,(R Z7056 u88 88),Z2626,Z2626⟩,⟨Z3675,Z7710,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z3994 u8 8) u72 72),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,(R (R Z4866 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1976 u110 110),Z6272,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2850,(R Z7311 u35 35),Z2850,Z2850⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4222 u103 103),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1384,Z5017,Z1384,Z1384⟩,⟨(R u108 Z2275 108),Z6556,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7453 u35 35) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,Z4471,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5420,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R Z6820 u35 35) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩,⟨⟨Z968,(R (R Z4780 u8 8) u72 72),Z968,Z968⟩,⟨(R Z1734 u42 42),(R Z5826 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2682 49),Z7085,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,Z7743,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R Z7788 u35 35),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4805 u8 8) u72 72) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z1846 108),Z6048,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2764,Z7148,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4027 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z4925,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2070,Z6364,Z2070,Z2070⟩,⟨(R Z2889 u88 88),(R Z7362 u35 35),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z524,(R Z4308 u20 20),Z524,Z524⟩,⟨Z1413,Z5226,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,(R Z7486 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4574,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5532,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z6854 u35 35),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3546,(R Z7661 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R Z7814 u64 64),(R u65 Z63 65)⟩,⟨Z1107,(R (R Z4827 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u108 Z1864 108),(R Z6124 u88 88),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2785,(R Z7203 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z315,Z4062,Z315,Z315⟩,⟨Z1335,Z4957,Z1335,Z1335⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6440,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u60 Z2961 60),(R Z7397 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨Z1445,Z5305,Z1445,Z1445⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6752 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3333,Z7514,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4703,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z6883 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3974 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z4849 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1954,Z6216,Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u127 127),Z7267,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4116,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R Z4983 u103 103),Z1359,Z1359⟩,⟨(R u108 Z2220 108),Z6504,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7431 u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z576,Z4428,Z576,Z576⟩,⟨(R u29 Z1475 29),(R Z5353 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2491 49),(R (R Z6784 u35 35) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3422,Z7544,Z3422,Z3422⟩⟩,⟨⟨Z930,(R (R Z4749 u8 8) u72 72),Z930,Z930⟩,⟨(R (R Z1657 u80 80) u88 88),Z5700,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2651 u20 20),(R Z7067 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3686,Z7728,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4000 u8 8) u72 72),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z4872 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2001,Z6288,Z2001,Z2001⟩,⟨Z2859,(R Z7323 u35 35),Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4246,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1391,Z5025,Z1391,Z1391⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6572 u35 35),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7459 u35 35) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4494,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5433,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R Z6830 u35 35),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R Z7611 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z980,(R (R (R Z4786 u8 8) u20 20) u72 72),Z980,Z980⟩,⟨(R u106 Z1749 106),Z5968,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2719 113),Z7092,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3760,(R Z7747 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35474 ok35474)
