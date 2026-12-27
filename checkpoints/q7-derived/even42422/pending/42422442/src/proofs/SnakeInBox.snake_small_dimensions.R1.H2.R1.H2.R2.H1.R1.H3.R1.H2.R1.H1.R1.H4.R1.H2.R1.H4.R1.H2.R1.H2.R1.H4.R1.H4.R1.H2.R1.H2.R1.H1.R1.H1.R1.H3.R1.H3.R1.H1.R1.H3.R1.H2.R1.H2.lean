import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s9066 : Store4 := (node (node (node (node (node (lf 1106053) (lf 15906726059) (lf 1106053) (lf 1106053)) (node (lf 100066162565254) (lf 138550679928886) (lf 100066162565254) (lf 100066162565254)) (node (lf 99517816152213) (lf 6789149494732342476814) (lf 99517816152213) (lf 99517816152213)) (lf 12819226783)) (node (node (lf 10134560903) (lf 138554908754100) (lf 10134560903) (lf 10134560903)) (node (lf 999903581552459926) (lf 15570526312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076626847213796245654) (lf 127554489745446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1908933)) (node (node (lf 11610988683) (lf 17249050817) (lf 11610988683) (lf 11610988683)) (node (lf 11745452171) (lf 16509894774) (lf 11745452171) (lf 11745452171)) (lf 1564827) (lf 1827019)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 11745419407) (lf 140753864032372) (lf 11745419407) (lf 11745419407)) (lf 12685058221) (lf 1990891))) (node (node (node (lf 1204359) (lf 15906726061) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 137999716253732) (lf 1286299) (lf 1286299)) (node (lf 103915996881045) (lf 134150351650836) (lf 103915996881045) (lf 103915996881045)) (lf 175926223028280)) (node (node (lf 11208417415) (lf 16577872102) (lf 11208417415) (lf 11208417415)) (node (lf 125355869642884) (lf 9530572814) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362543157) (lf 135255500439656) (lf 4362543157) (lf 4362543157)) (lf 1925323)) (node (node (lf 774704907278172292) (lf 3359007) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234445) (lf 1044925282631090212) (lf 11611234445) (lf 11611234445)) (lf 2056371) (lf 1126021966727823514)) (node (node (lf 99516339626131) (lf 1277980) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 9076626823570268815372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16980091053) (lf 15638241445))) (node (node (node (lf 10000343173) (lf 909359) (lf 10000343173) (lf 10000343173)) (node (lf 10478164998020038606868) (lf 138001997955142) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9002839869819446395028) (lf 8560036930209727168534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17248559289)) (node (node (lf 9597722763) (lf 2072827) (lf 9597722763) (lf 9597722763)) (node (lf 126455515504774) (lf 1107963582786486286) (lf 126455515504774) (lf 126455515504774)) (lf 12416630964) (lf 15839346884)) (node (node (lf 86871016292486) (lf 3375425) (lf 86871016292486) (lf 86871016292486)) (node (lf 12684992653) (lf 1044926382142717990) (lf 12684992653) (lf 12684992653)) (lf 4362575917) (lf 1826975)) (node (node (lf 98966516703364) (lf 1294366) (lf 98966516703364) (lf 98966516703364)) (node (lf 1573036) (lf 6789077437138304417806) (lf 1573036) (lf 1573036)) (lf 4228243487) (lf 16040927463))) (node (node (node (lf 11074183301) (lf 16577896691) (lf 11074183301) (lf 11074183301)) (node (lf 103364630364300) (lf 10403020812) (lf 103364630364300) (lf 103364630364300)) (node (lf 135802505322663) (lf 108862657576996) (lf 135802505322663) (lf 135802505322663)) (lf 15436669062)) (node (node (lf 13624270987) (lf 141304224719085) (lf 13624270987) (lf 13624270987)) (node (lf 7046897701) (lf 11006967844) (lf 7046897701) (lf 7046897701)) (lf 516147) (lf 909383)) (node (node (lf 122893) (lf 3449251) (lf 122893) (lf 122893)) (node (lf 11745452199) (lf 1044936277747367992) (lf 11745452199) (lf 11745452199)) (lf 8389107741) (lf 1925349)) (node (node (lf 100615985488007) (lf 105565196386356) (lf 100615985488007) (lf 100615985488007)) (node (lf 12282388627) (lf 130851414065166) (lf 12282388627) (lf 12282388627)) (lf 12953575599) (lf 16040911015)))) (node (node (node (node (lf 1138821) (lf 15772246187) (lf 1138821) (lf 1138821)) (node (lf 3825393685) (lf 1572928) (lf 3825393685) (lf 3825393685)) (node (lf 103916265447573) (lf 7305739393590442262542) (lf 103916265447573) (lf 103916265447573)) (lf 1441187619047702584)) (node (node (lf 11208302727) (lf 134706416615604) (lf 11208302727) (lf 11208302727)) (node (lf 999903581552459918) (lf 9396355084) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653869361651826838) (lf 135251071254566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1613961)) (node (node (lf 10537246853) (lf 17249042624) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 2097288) (lf 15772016811) (lf 15772016811)) (lf 2056383) (lf 2056415)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 6789077436038792790028) (lf 16040452263) (lf 16040452263)) (lf 12685058205) (lf 133056612319460))) (node (node (node (lf 1204363) (lf 15906676909) (lf 1204363) (lf 1204363)) (node (lf 1302683) (lf 91269868093478) (lf 1302683) (lf 1302683)) (node (lf 6936804533563976614036) (lf 91269531746326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 175926223011896)) (node (node (lf 13356032135) (lf 16577872054) (lf 13356032135) (lf 13356032135)) (node (lf 125356406513796) (lf 738668413341433870) (lf 125356406513796) (lf 125356406513796)) (node (lf 466997) (lf 135255903092846) (lf 466997) (lf 466997)) (lf 1663115)) (node (node (lf 253967) (lf 3408159) (lf 253967) (lf 253967)) (node (lf 15906218155) (lf 1062939681140604964) (lf 15906218155) (lf 15906218155)) (lf 1400987) (lf 1024093)) (node (node (lf 85771907383428) (lf 95668115193886) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953444525) (lf 8560181039900245147660) (lf 12953444525) (lf 12953444525)) (lf 16980091037) (lf 16443613413))) (node (node (node (lf 11074084997) (lf 16040935654) (lf 11074084997) (lf 11074084997)) (node (lf 10478164998020038606860) (lf 127553751810152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9002857885867424645268) (lf 7305739397988488773654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1153027620231151800)) (node (node (lf 11476770955) (lf 2056435) (lf 11476770955) (lf 11476770955)) (node (lf 3825524773) (lf 9933226004) (lf 3825524773) (lf 3825524773)) (lf 12886417590) (lf 13557596300)) (node (node (lf 95667109314694) (lf 3408193) (lf 95667109314694) (lf 95667109314694)) (node (lf 15906349229) (lf 1062940780652232742) (lf 15906349229) (lf 15906349229)) (lf 4362575901) (lf 2105567)) (node (node (lf 253975) (lf 138549069316126) (lf 253975) (lf 253975)) (node (lf 12282405043) (lf 8559964868217642598414) (lf 12282405043) (lf 12282405043)) (lf 516143) (lf 16577798375))) (node (node (node (lf 13221798021) (lf 16577880243) (lf 13221798021) (lf 13221798021)) (node (lf 1288063580369010710) (lf 10403037198) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 7010591510958326464662) (lf 127554355527716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1630405)) (node (node (lf 7453250302387237781643) (lf 1153060609606975676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 11141185574) (lf 11745468587) (lf 11745468587)) (lf 1564861) (lf 581647)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 11745452175) (lf 1062950676256882744) (lf 11745452175) (lf 11745452175)) (lf 12953559221) (lf 1990885)) (node (node (lf 86871553228934) (lf 1474612) (lf 86871553228934) (lf 86871553228934)) (node (lf 1089971177462849682) (lf 135249460641806) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 12953575583) (lf 16577781927)))) (node (node (node (node (lf 1204357) (lf 9224444023324234301610) (lf 1204357) (lf 1204357)) (node (lf 237595) (lf 2064508) (lf 237595) (lf 237595)) (node (lf 101716973625493) (lf 8560117990604973473806) (lf 101716973625493) (lf 101716973625493)) (lf 1441187619047702584)) (node (node (lf 10134610055) (lf 138554908639412) (lf 10134610055) (lf 10134610055)) (node (lf 98967590576260) (lf 828739306377379852) (lf 98967590576260) (lf 98967590576260)) (node (lf 9076653868811560468630) (lf 127555697705016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908873)) (node (node (lf 11610988677) (lf 3547567) (lf 11610988677) (lf 11610988677)) (node (lf 1053937981860438154) (lf 747687707224096804) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1466539) (lf 2056395)) (node (node (lf 237589) (lf 3539327) (lf 237589) (lf 237589)) (node (lf 16040583343) (lf 8559964867118130970636) (lf 16040583343) (lf 16040583343)) (lf 16980091061) (lf 15906709733))) (node (node (node (lf 80273610948740) (lf 16980484269) (lf 80273610948740) (lf 80273610948740)) (node (lf 1269907) (lf 137999850471462) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424759972) (lf 101165136543766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12953559225)) (node (node (lf 7305658333200028598407) (lf 135805928259766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 828740405889007630) (lf 100617059360903) (lf 100617059360903)) (lf 532537) (lf 15906463885)) (node (node (lf 385039) (lf 3490079) (lf 385039) (lf 385039)) (node (lf 11611185293) (lf 140748495323172) (lf 11611185293) (lf 11611185293)) (lf 9224227824150015983770) (lf 761885)) (node (node (lf 98966516703378) (lf 98966650126366) (lf 98966516703378) (lf 98966516703378)) (node (lf 1425580) (lf 9076842996352382992396) (lf 1425580) (lf 1425580)) (lf 4362592287) (lf 15906676901))) (node (node (node (lf 10000375941) (lf 16040935598) (lf 10000375941) (lf 10000375941)) (node (lf 86321998758028) (lf 138004279656552) (lf 86321998758028) (lf 86321998758028)) (node (lf 101717107957911) (lf 91270471270436) (lf 101717107957911) (lf 101717107957911)) (lf 1876165)) (node (node (lf 13624254603) (lf 2056427) (lf 13624254603) (lf 13624254603)) (node (lf 7046750245) (lf 10067443734) (lf 7046750245) (lf 7046750245)) (lf 12886417588) (lf 15839346828)) (node (node (lf 95668115988618) (lf 3522881) (lf 95668115988618) (lf 95668115988618)) (node (lf 15906218125) (lf 140748629540902) (lf 15906218125) (lf 15906218125)) (lf 8389107765) (lf 2097374)) (node (node (lf 450583) (lf 1409068) (lf 450583) (lf 450583)) (node (lf 12148170899) (lf 90169483231246) (lf 12148170899) (lf 12148170899)) (lf 516127) (lf 15638257831))) (node (node (node (lf 7231862348606289805445) (lf 8389566517) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1288063580369010702) (lf 11007123492) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 9076653869361651925158) (lf 135250937036836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908935)) (node (node (lf 3020136461) (lf 1153060609606910140) (lf 3020136461) (lf 3020136461)) (node (lf 11611234443) (lf 12349145144) (lf 11611234443) (lf 11611234443)) (lf 1548467) (lf 16242073746)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1071957875511640120) (lf 16040452267) (lf 16040452267)) (lf 12953559197) (lf 1925351)) (node (node (lf 100066162565266) (lf 105565330604086) (lf 100066162565266) (lf 100066162565266)) (node (lf 93091568025198314593337364) (lf 17181032462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12819292335) (lf 15503777959)))) (node (node (node (node (lf 1138823) (lf 1941613) (lf 1138823) (lf 1138823)) (node (lf 253979) (lf 1269896) (lf 253979) (lf 253979)) (node (lf 134702591025301) (lf 9076626824669780443150) (lf 134702591025301) (lf 134702591025301)) (lf 175926223028284)) (node (node (lf 11208351879) (lf 974903) (lf 11208351879) (lf 11208351879)) (node (lf 125356406571173) (lf 1107962483274858508) (lf 125356406571173) (lf 125356406571173)) (node (lf 466999) (lf 135253218738246) (lf 466999) (lf 466999)) (lf 127556637982856)) (node (node (lf 11611119757) (lf 3391773) (lf 11611119757) (lf 11611119757)) (node (lf 11611234469) (lf 828752500516913188) (lf 11611234469) (lf 11611234469)) (lf 1466523) (lf 1663131)) (node (node (lf 434197) (lf 100066027552796) (lf 434197) (lf 434197)) (node (lf 16040452239) (lf 7305739392490930634764) (lf 16040452239) (lf 16040452239)) (lf 12684992669) (lf 16443580645))) (node (node (node (lf 9463472261) (lf 1135037413930598572) (lf 9463472261) (lf 9463472261)) (node (lf 1269899) (lf 101165472743480) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759956) (lf 127553416003606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17248559293)) (node (node (lf 9195012228) (lf 16577773750) (lf 9195012228) (lf 9195012228)) (node (lf 127005875364007) (lf 1044913188003184654) (lf 127005875364007) (lf 127005875364007)) (lf 106115288719541) (lf 15906414733)) (node (node (lf 3154370575) (lf 3424565) (lf 3154370575) (lf 3154370575)) (node (lf 15906218149) (lf 828753600028540966) (lf 15906218149) (lf 15906218149)) (lf 4362575925) (lf 8389369885)) (node (node (lf 98966046916740) (lf 100066161770526) (lf 98966046916740) (lf 98966046916740)) (node (lf 1573038) (lf 8559955861018387841038) (lf 1573038) (lf 1573038)) (lf 532543) (lf 15369543845))) (node (node (node (lf 11074117765) (lf 16040902830) (lf 11074117765) (lf 11074117765)) (node (lf 103364630364308) (lf 138004682309742) (lf 103364630364308) (lf 103364630364308)) (node (lf 135801968418983) (lf 101166076067876) (lf 135801968418983) (lf 135801968418983)) (lf 1613957)) (node (node (lf 11476787339) (lf 1711436585662906428) (lf 11476787339) (lf 11476787339)) (node (lf 7046897703) (lf 828744803935518742) (lf 7046897703) (lf 7046897703)) (lf 516157) (lf 15839297676)) (node (node (lf 95668115988614) (lf 3514795) (lf 95668115988614) (lf 95668115988614)) (node (lf 130303739076749) (lf 891813890416492600) (lf 130303739076749) (lf 130303739076749)) (lf 4094009373) (lf 1892581)) (node (node (lf 100615985488019) (lf 1425454) (lf 100615985488019) (lf 100615985488019)) (node (lf 16308936883) (lf 108861181181966) (lf 16308936883) (lf 16308936883)) (lf 12953575607) (lf 16577847527))) (node (node (node (lf 9597689991) (lf 138554908754148) (lf 9597689991) (lf 9597689991)) (node (lf 999886538786652302) (lf 11141341222) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653869361651925142) (lf 101166210285606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1630345)) (node (node (lf 10537246859) (lf 25636487230) (lf 10537246859) (lf 10537246859)) (node (lf 15772000427) (lf 15570370664) (lf 15772000427) (lf 15772000427)) (lf 1564851) (lf 7986536471)) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 140753058725992) (lf 12819226791) (lf 12819226791)) (lf 16980123837) (lf 1990887)) (node (node (lf 100065692762246) (lf 1490998) (lf 100065692762246) (lf 100065692762246)) (node (lf 101716973740181) (lf 6789140487533087719438) (lf 101716973740181) (lf 101716973740181)) (lf 12819292319) (lf 15638249700)))))
set_option maxRecDepth 524288 in
private def p9066 : Prog := (q (q (ReplayFast.packedGroup 6 0x136026804b04d501c60e8807700e100ee060803a802704fc12a400581620ca40028323016a0b0418e8013033e024403f8326800b001416040b1834a0b0203fc1bb05f50016058832b033e06e41934001800a000403f415582ee097205fc209017d053e0da8288827708c40b44139816a0a3207ec13b027203f209dc1550316053a08ac13b0235028e0bd81d101460aac145808b0462057c11e82410326032c08a41e5830207e20b9c15d0132025c155828b00620054124416b83b207b40db415783a205ac04b809902ae07e40388031049105260f2820e828708cc0a18149023a059e0f9822882230014088404f82e6059c027414f829e04a40c241c3838607520a6c17702990976097825c829b04bc19e4115822a05320b6c1b905f1010e0b68042830f05b40a98186853304bc0c9429785320af2043c04b010d0a4614881b9052d06d60da82a2857f002403742a3838a035e0d980d7036106d60e281df054606d215dc23303f707ec11442af83ae08a2109c15f04250aae0e8817b00e10a8e06681d8839f03340e742a185960b6c05982d28427090411d409b82b20cbc04d417382e6084a08fc13b023d098e0148262800f001c000804883cf069c0ca81e2821b079c0f4810c83db07b41a1416582ca0c5a147c0590545073614782a1058e02d40e642a1851e02dc0e6428f85920b6405981cc8017001c0054051803e0a3c028400380060004028402f802600ba11fc30105fe02d418242178696064a0e5c34d02ae01ba0b4c1690299060e0b7818281fb08740e5806701f907be07c811e815707a4055406180c203ea00dc01b03dd00260028009005d059610b8324820f05940838192810f05d4043422d83f608b20c1c183047d0a7e0f6820e824708d409141dd83ca07fc03cc1dd041d01de03c8077001903de11980f6853b0afc15d80b505710a3e001802e820f041c1a74069813a003c0038048808705440c3403f82c60224021803f00d20a3a035c01100d5073616782c501720b42083c107069902160e6815300ca021210bc0b5063d05660ac8216814701c401280a281eb03d416a429b85560ab405c82ae85330aec05982b8820304040a64201803e0802149c0b90629042e010807e81eb0b3405a82de80b701fc07a805b021507c60c4810f82da07c200cc10d021e0064054406980d20032061c0c30299073e00b831881ef03dc0a6400b801601fa05fc0bf067d00f60e7803c826f04b409b428f82c6025a01fc003007d06660b48344822b018408a4027804e06620aac1cb02a90a2e0bd81f88087022402141d98036076211ec15f0479095e0e6803c83e301cc04d407580e601d413740d7802e035a0efc01b0691052e149828b016e0a3a074c0e9050d035e0f680d701510506009834881d303a4000800f0532095c14d40e981d200ba047c08d011e0032074c09100460d240a58141053a07c407480ed01aa077a14dc05905350a7614e829f016a0a821a4c0cf0691077e14d80590531055e12780150699024e0ef81d7044500f60ab803d01250d3e0b5823a869b05ac04b434b82f203b21a4c1ed015108f6120823c868f05740c9423782d608f20aac155043a08da07ec15501fa08da1a2c24f01aa08f2109c211047d03f610980fc814b00640524343802602a21a0c05b002a01ba124c02504910cfe0d48204867b03cc08f431983d202a20f7c1ef015507660f780a8818b008c01740c38186078a019c033018902860ec80a083e307c419842f585ea067c18c4115822a01fa19dc1c103a90ce60ae80968163008c058409f83a2027a0d5c1ab007504960be8124863306ec18c41e183c207da19bc17f03f3074405140b181c607e4058421f83d6087a10ac08904290276007802e8123007c0174085810a0242043c0870139024e04280928137021c04d409581120252102c235040908ee118823a813f022c04f4119804e046219ac00b00910cce077816101e109160be8244845706ac0da41f783ee08a2100c02f0006014a0ccc0e1045500ae0158198819708040654239802200ba081c10301fe053208cc0e104c1032e06d80cb006e031208bc1170232053210fc239043d07d60fa833183ca07fa197c2470495048e061814c81a307d40ff40c981a203240a64121838206c2089c121027e048a088c00100f50206089813d022101f6040800900f90cb615f82bd01720ae213cc017014908960968278844308940ed8220807f002c01f821484cb05f408d426380b601ea117c05b00dd08ae0188052837b08ac0ef822e8133022404c417181e60532031c063037902860f881fe809f021c0b8804f013901c604580a080db01b4002807084c307d4058425f83ce07fa12ec0f3023907f602e814c8077023c01d40df81be03640a6419983fa066212cc08904b1096e10c821e847b08c411e424f8112093a12cc15d0131095e045808f00a1093e0b580988427093c12c825e83c3077c0f0821283b3075c0ec8212824b049412ac14501d1010e0218098849b0094028424784ba091a122c0f302c302ec0b0814c842f02140e780908317062c1294215813202540b1806e80af08540ee821680ab01540038056830709940c1824504a9092602d800c8147022c051418b84ba096a0c4c2610491059e13182570499011e044804702ce026204bc089012d04de0c581370311) (ReplayFast.packedGroup 6 0x5cc000806d044209ec033814b06110006145817b0116056c000803701ed000e00382850006011c01c827100e203f413d4007850a04dc1348253048e01940ac400584ae09d2000c009002e00040d380010012003c0018005053a00640ec801b018e04bc03f4005801e000c0bb81950012000400b8171000a038406c80eb015e02b407181d903ce06a4102808f035e00ec00680f901620634147829a800b003c0048001000a009c02a805303a208ac03781df06590016004828b00b9000e0de80048003003c0b381a10026024c1098001032201bc090804303b9000600981a1006a002400081770006044c06881f502ae048401980ab0565000e00980010016024c1098003001204440038331002201e2003c0130002002c088822f0672000c0048157000e004607580288017068401a80030012074404d82ab051601b40318119006201dc0a1801d039206b400882a08003004c0498213034200d4004801f03a2026c155828b02f6002c030805303aa03ac0c78001024605240ab401f8426005400f40138012004c0c882c2802700540ad80bd00060024009801f047a08341208216803f01f403d812700be099c04c82808027056c155828b004a016a001c00903d206840ff81f3039e01cc0078157014e02a403c80a3017a000c09e802a8023081c0908009052e01bc007c00f026604d4079800901de03c40be8011003e0ccc00981c5036603540d8401f80120a1a009c0ef02fa03cc19981a1003100460be80e301c202bc05680bf0082057c0f1803f032a011401a81b1001a0714060400f8022002400b800f0212004c07980ef01c603940fb811c8027042407780f105220a1c122400f8012005c16b800f05ae03bc07381bb0559004608280ef01e2004400480e3002602840e640138012039c066810a80230414004801705ae0414004800f83720b72004c0110012003c1008021013d00460078201002e013402b816d05ed003e00781e5034a007c01780e1005a0592007c0510012047c01681a5001e008c017809d04720bd40fd80170022016400980b905de020c1794013860e0bc40df83028023004405c82e305ce06fc174401185da0b940df82ea801f003c07581a50012047c0168017009205ac17a80110226099408680128023004411f81bb00d1004605980b900ea0c42007c1a3034a00b4008800f018a03c4039816480d301d41894011834606cc19d81a3036607140db8141006a06940168009002203c410f806b02be034c0b28081015e03ec06f402d834600b4075806f038206cc024c01500d100b60d18035026604d401680f0806b071c07481b0805b02ec079817d02c200d40e1402b80920a9a00bc19d033e005c015829c802f066c03980f1033601cc06b81a9038204ac14f81b7002e00540164073819e03340db406f8322075201bc03701b6014a02ec055009a0aa2024c0590561001609e80048087068402480d50085012619d81b2808704840ea403f832a06da01cc04304e900d604a8242805b012401a81b08033053c09c8294802b011c12c8339007200b401f8073003204fc00a822f056900660ae8173012e03cc097801880270784009403f811205cc0ae803904b20ce4016803f025e0644110813f029a0b8201fc177042e074c019809701e60062016c17300fa0ce412c8015011203b40bc802d032201d401f805c80bf049c137405d856a0c3406281a5027e04040b1403f81b20c2c15a830d034a02dc187402d81da05e40b9807d067205740448347014a04c407f803f0386040c06f80db027600b40d28075061602d4187402d80fa00b40ce80f4807f00fc0984033802a01bc094822f00be017408d82bb022e072406f80c9040600ca01cc24100720234048817902e605a402b8055009a0be2048c09102620d1a046c34d02ba08ec127823703d608c40448115011a088c1a080ed028a03740658219024900e61208198806300e401881b2813305d404c409b808e05cc078405380aa014c01282aa8033030c00c40078222001c04d40d783b2035a09dc2f5057100a6014832c812b04ec0784013828e004a008c09500220852085c155055901ee03a82b680430084085833700f5019603282688003002c000804882ab0164152412581be04920a5c27b043a0a1209ec22704fd030e0ed82ae816302c4061412d825a0a0a082c12d024e09f2055c06704f501fe0a5807e805302ac014829680f3075c03c40a5820a029204cc073013101de03b824c816308cc11a81e2802702c4009411f804201ea052c279014a0252068c13d023d02f60ad80d081630aec0584041808202f2058c145016100a601482608087010c0f882508033096c00c411582b605fa05ec0bd0355043609e811481a304bc079810d03fe03440f981548127024c12f412b84820752094c22f03de01ba084c12b044902361a6823102ba02240bb807f011a072a07ec12901f90406084810080ff05dc03f417f82ee0a620b8c197034d05a6108827682cb05940b1c163016e0a4a0b1c31b01660c82046c08d03f905360a6827282bf082c10481e282af06840db4101836a04020a6c21d04d904fe00882be820f06040ab40c181f20322058c117043608b204dc33500f50266032809a80e3058c0384097829a098c0aa40718132025c00a817f00e200c40fc40918482041a03fc15b02e1)) (q (ReplayFast.packedGroup 2 0x4138804b000609a4003828304820bf40438055049603ac1238004800f000c000826904e2043c0c48251030d000e001800104e2011c01c4003802a0a0a000c0010506001c0968002800f05440a98275008e09a2001c0010506000c0b78183030a05a41298107048e021413440038002000c14140018146) (ReplayFast.packedGroup 1 0xe000c000828304d209c40028285010e013c1258277048e03ac01e8274800b)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9066 : (runProg 5 (evenMask 217) (s9066,get4 s9066 0) p9066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u40 (R u39 (R u8 Z2034 8) 39) 40)
  have u36 := (R u40 (R u39 (R u8 Z2037 8) 39) 40)
  have u48 := (R u40 (R u39 (R u8 Z2039 8) 39) 40)
  have u56 := (R u40 (R u39 (R u8 Z2040 8) 39) 40)
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u20 := (R (R (R (R (R Z5412 u56 56) u60 60) u84 84) u120 120) u124 124)
  have u100 := (R (R (R (R (R Z5783 u36 36) u56 56) u60 60) u120 120) u124 124)
  have u102 := (R (R (R (R (R Z5811 u38 38) u56 56) u60 60) u120 120) u124 124)
  have u112 := (R (R (R (R (R Z5863 u48 48) u56 56) u60 60) u120 120) u124 124)
  have u63 := (R (R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124) u127 127)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u12 := (R (R (R (R (R Z5051 u56 56) u60 60) u76 76) u120 120) u124 124)
  have u42 := (R (R (R (R (R Z5847 u56 56) u60 60) u106 106) u120 120) u124 124)
  have u43 := (R (R (R (R (R Z5857 u56 56) u60 60) u107 107) u120 120) u124 124)
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have good : Claims4 f s9066 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2714 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z563 u76 76) u107 107),(R (R Z5705 u60 60) u124 124),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1341,Z7096,Z1341,Z1341⟩,(R u93 Z1593 93)⟩,⟨⟨(R u65 Z116 65),(R (R Z2995 u106 106) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z773 u80 80),(R (R Z6326 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1410,(R (R Z7417 u16 16) u80 80),Z1410,Z1410⟩,(R u108 (R u100 Z1858 100) 108)⟩,⟨⟨(R u102 Z283 102),(R u112 Z3306 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),(R (R (R Z6791 u4 4) u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u93 Z1491 93),(R u109 Z2319 109)⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1180 88),(R (R Z6882 u4 4) u64 64),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u93 Z1531 93),(R u113 Z2515 113)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u102 Z2770 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5976 u4 4),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1350,(R (R Z7199 u16 16) u80 80),Z1350,Z1350⟩,(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨⟨(R u65 Z128 65),(R (R (R Z3046 u107 107) u124 124) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R Z6733 u4 4) u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u12 Z1425 12),(R (R Z7477 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 (R u102 Z1905 102) 109)⟩,⟨⟨(R Z294 u72 72),Z3460,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1124 88),(R Z6800 u4 4),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u93 Z1495 93),(R (R u109 Z2328 109) u110 110)⟩,⟨⟨Z491,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z491,Z491⟩,⟨Z1200,Z6990,Z1200,Z1200⟩,(R u93 Z1535 93),(R u113 Z2552 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u39 Z2807 39) 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z694 u16 16),(R Z5996 u4 4),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1357,Z7326,Z1357,Z1357⟩,(R u88 Z1650 88)⟩,⟨⟨(R u65 Z221 65),(R u109 (R u93 Z3141 93) 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z6746 u4 4),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3614,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u88 Z1135 88),(R Z6812 u4 4),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u29 Z1502 29),(R u112 (R u109 Z2412 109) 112)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z7057,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,(R u29 Z1567 29),(R u113 Z2602 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2921 113),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z6042 u16 16) u80 80),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1404,(R (R Z7402 u16 16) u80 80),Z1404,Z1404⟩,(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,⟨⟨(R u65 Z233 65),Z3195,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z6779 u4 4) u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u29 Z1473 29),(R u40 (R u39 Z1983 39) 40)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3861,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u88 Z1175 88),(R Z6833 u4 4),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u29 Z1510 29),(R u113 Z2507 113)⟩,⟨⟨Z555,(R (R Z5605 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1292 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u93 Z1581 93),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2726 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u12 Z568 12),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1345,Z7119,Z1345,Z1345⟩,(R (R Z1628 u24 24) u64 64)⟩,⟨⟨(R u65 Z117 65),(R (R Z2996 u106 106) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z774 u80 80),(R (R (R Z6716 u4 4) u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1411,(R (R Z7421 u16 16) u80 80),Z1411,Z1411⟩,(R u108 (R u100 Z1859 100) 108)⟩,⟨⟨(R u102 Z291 102),(R (R (R Z3312 u120 120) u124 124) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z6792 u4 4) u16 16) u64 64) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u93 Z1492 93),(R u109 Z2320 109)⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1181 88),Z6921,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u93 Z1532 93),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u102 Z2779 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z5978 u4 4),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1354,(R (R Z7294 u16 16) u80 80),Z1354,Z1354⟩,(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨⟨(R u65 Z130 65),(R (R (R Z3048 u107 107) u124 124) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R Z6734 u4 4),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z7484 u16 16) u80 80),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u109 (R u102 Z1906 102) 109)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3462,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u88 Z1125 88),(R Z6801 u4 4),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u93 Z1496 93),(R u45 (R u42 Z2335 42) 45)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5231 u56 56) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u88 Z1229 88),Z7003,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u93 Z1536 93),(R u113 Z2553 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z2834 u103 103) u120 120) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z695 u16 16),(R Z6006 u4 4),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1359,Z7344,Z1359,Z1359⟩,(R Z1655 u80 80)⟩,⟨⟨(R u65 Z226 65),(R u109 (R u93 Z3150 93) 109),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z991 20),(R (R (R Z6749 u4 4) u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3615,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1136 88),(R Z6813 u4 4),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u29 Z1503 29),(R u112 (R u108 Z2467 108) 112)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5310 u60 60) u124 124),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u93 Z1281 93),Z7062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2603 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2934 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z6110 u16 16) u80 80),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1407,(R (R Z7405 u16 16) u80 80),Z1407,Z1407⟩,(R u108 (R u100 Z1846 100) 108)⟩,⟨⟨Z244,(R Z3207 u110 110),Z244,Z244⟩,⟨(R u93 Z1070 93),(R (R (R Z6780 u4 4) u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u93 Z1484 93),(R u40 (R u39 Z1984 39) 40)⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1177 88),(R Z6834 u4 4),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u93 Z1527 93),(R u113 Z2508 113)⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R Z1304 u81 81),(R (R Z7080 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u93 Z1582 93),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2731,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1347,Z7122,Z1347,Z1347⟩,(R (R Z1629 u16 16) u64 64)⟩,⟨⟨(R u65 Z125 65),(R (R Z2998 u106 106) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R Z6720 u4 4),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1412,(R (R Z7438 u16 16) u80 80),Z1412,Z1412⟩,(R u108 (R u100 Z1864 100) 108)⟩,⟨⟨(R u102 Z292 102),Z3339,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1091 u81 81),(R Z6793 u4 4),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u93 Z1493 93),(R u109 Z2325 109)⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z3886,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u88 Z1183 88),Z6926,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u93 Z1533 93),(R u113 Z2549 113)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u102 Z2780 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z5980 u4 4),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1355,(R (R Z7296 u16 16) u80 80),Z1355,Z1355⟩,(R u88 Z1643 88)⟩,⟨⟨Z139,(R (R Z3049 u107 107) u124 124),Z139,Z139⟩,⟨Z979,(R Z6737 u4 4),Z979,Z979⟩,(R u20 (R u12 Z1430 12) 20),(R u102 Z1960 102)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3465,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u88 Z1133 88),(R (R Z6805 u4 4) u64 64),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u93 Z1499 93),(R u45 (R u42 Z2336 42) 45)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5244 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z7025,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,(R u29 Z1556 29),(R u113 Z2555 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2837 u103 103) u120 120) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R Z6008 u4 4),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1389,(R (R Z7398 u16 16) u80 80),Z1389,Z1389⟩,(R u102 (R u100 Z1750 100) 102)⟩,⟨⟨(R u65 Z227 65),(R u109 (R u93 Z3151 93) 109),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z993 20),(R (R (R Z6764 u4 4) u16 16) u80 80),(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3619,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1137 88),(R (R Z6817 u4 4) u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u29 Z1507 29),(R u112 (R (R (R Z2485 u80 80) u104 104) u110 110) 112)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u93 Z1286 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2605 113)⟩⟩,⟨⟨⟨Z87,(R u42 Z2965 42),Z87,Z87⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z6294 u16 16) u80 80),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1408,(R (R Z7409 u16 16) u80 80),Z1408,Z1408⟩,(R u108 (R u100 Z1852 100) 108)⟩,⟨⟨(R u8 Z261 8),(R Z3208 u110 110),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1076 93),(R (R (R Z6782 u4 4) u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u93 Z1485 93),(R (R (R Z2133 u97 97) u106 106) u107 107)⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1178 88),(R Z6835 u4 4),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R u93 Z1529 93),(R u113 Z2511 113)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R Z5660 u60 60) u124 124),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1330,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1330,Z1330⟩,(R u93 Z1590 93),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2734,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1349,Z7126,Z1349,Z1349⟩,(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨⟨(R u65 Z126 65),(R u63 (R u43 Z3018 43) 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R Z6729 u4 4),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z7459 u16 16) u80 80),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R (R u100 Z1867 100) u104 104)⟩,⟨⟨(R u102 Z293 102),Z3452,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u88 Z1122 88),(R Z6795 u4 4),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u93 Z1494 93),(R u109 Z2326 109)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5135 u60 60) u124 124),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u88 Z1184 88),Z6983,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u93 Z1534 93),(R u113 Z2550 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2782 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z5986 u4 4),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1356,(R (R Z7301 u16 16) u80 80),Z1356,Z1356⟩,(R u88 Z1647 88)⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z980,(R Z6742 u4 4),Z980,Z980⟩,Z1440,(R u102 Z1969 102)⟩,⟨⟨(R u39 Z320 39),Z3566,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u88 Z1134 88),(R Z6807 u4 4),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u29 Z1501 29),(R u45 Z2339 45)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5255 u60 60) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z7047,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,(R u63 (R u29 Z1557 29) 63),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z2838 u103 103) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R Z6016 u4 4),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1401,(R (R Z7400 u16 16) u80 80),Z1401,Z1401⟩,(R u102 (R u100 Z1751 100) 102)⟩,⟨⟨(R u65 Z232 65),(R (R Z3181 u61 61) u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z998 20),(R Z6768 u4 4),(R u20 Z998 20),(R u20 Z998 20)⟩,(R u29 Z1468 29),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3763,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1140,(R Z6830 u4 4),Z1140,Z1140⟩,(R u29 Z1508 29),(R u113 Z2506 113)⟩,⟨⟨Z550,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z550,Z550⟩,⟨(R u93 Z1287 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u93 Z1580 93),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2993 u106 106) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z772 u80 80),(R (R Z6298 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1409,(R (R Z7412 u16 16) u80 80),Z1409,Z1409⟩,(R u108 (R u100 Z1853 100) 108)⟩,⟨⟨(R u102 Z282 102),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1077 93),(R (R (R Z6787 u4 4) u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u93 Z1489 93),(R u43 Z2209 43)⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1179 88),(R (R Z6873 u4 4) u64 64),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u93 Z1530 93),(R u113 Z2512 113)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1336,Z7084,Z1336,Z1336⟩,(R u93 Z1591 93),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9066 ok9066)
