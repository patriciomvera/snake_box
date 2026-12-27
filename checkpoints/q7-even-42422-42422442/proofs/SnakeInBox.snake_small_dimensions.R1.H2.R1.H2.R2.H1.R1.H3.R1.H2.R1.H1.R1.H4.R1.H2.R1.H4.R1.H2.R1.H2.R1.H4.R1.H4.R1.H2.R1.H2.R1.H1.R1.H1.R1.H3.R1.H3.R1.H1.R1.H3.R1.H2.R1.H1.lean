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
private def s33499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 8560036922513145774088) (lf 57349)) (node (lf 99517413499013) (lf 954873077803057219) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 9297969747952281223198) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 963880278936961096) (lf 1925283) (lf 1925283))) (node (node (lf 2751668233) (lf 3178857) (lf 1107999867072856078) (lf 2751668233)) (node (lf 130303739076749) (lf 711652306692849688) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 105560632983592) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1130493675550572552) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 13087473688) (lf 134153707094086) (lf 14161191059)) (node (lf 31339772698647) (lf 112160387203096) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 954857687458938924) (lf 14832803989) (lf 14832803989)) (node (lf 68727329415221) (lf 16845684774) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551489900690) (lf 864785690750451747) (lf 1071984268622545000) (lf 7896026205551489900690)) (node (lf 1564843) (lf 7822239228152575868956) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 112162266251316) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 138002669535300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3293509) (lf 1153055654153191432) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1135019269370642508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 864777998329970718) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 963882478899740748) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3506545) (lf 936849887495389204) (lf 11476787339)) (node (lf 96218744414351) (lf 10200875032) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 117656200593448) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 140754333794312) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 89620667564060) (lf 17181802604) (lf 99516071190675)) (node (lf 135801968320663) (lf 1134990677303492632) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134471) (lf 98967723868206) (lf 14430134471) (lf 14430134471)) (node (lf 1103514964915290292) (lf 16846258284) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893321) (lf 864786796906020910) (lf 10268893321) (lf 10268893321)) (node (lf 8389107765) (lf 7896125283639350624284) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 7379562420672666271798) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 138005085552756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 8707691942095406694412) (lf 11074084997)) (node (lf 31338833158153) (lf 117656200593475) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 123155906297886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 14227996756) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3391869) (lf 9076897045045469675542) (lf 112711552835717)) (node (lf 16308953267) (lf 7527055291976643887128) (lf 16308953267) (lf 16308953267)) (node (lf 1504262754990112838) (lf 7084360466799689891884) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 69826572574827) (lf 1130512367651176462) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822122132367603810436) (lf 864780749256523806) (lf 1153051257985663012) (lf 7822122132367603810436)) (node (lf 31339638497305) (lf 774704900767809564) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101239449) (lf 918829989951537198) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 1044925283906158628) (lf 2056315) (lf 2056315))) (node (node (lf 10478164980977407000588) (lf 954870335466537012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 1008892086894460956) (lf 4362592303) (lf 4362592303)) (node (lf 123160269340830) (lf 1008906380545622070) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440925) (lf 140754334695542) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 108861181181966) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 1597566) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 1008901980485435432) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 15033417824) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783713206178758790) (lf 878287699444989976) (lf 108863999754296) (lf 783713206178758790)) (node (lf 134702322573477) (lf 8264961083723387158552) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 7527136367765052981292) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 1130534358286712852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 94560953106467) (lf 1062963873617641528) (lf 100615582834835)) (node (lf 499739) (lf 9297933718055750565916) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 7084369478396991160372) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 1130534359494672422) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459926) (lf 100066497904694) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 7527046288075924013086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 116561118134336) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 101164197019656) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 8560117987306438590472) (lf 1106053)) (node (lf 810742502000967812) (lf 13423370312) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 8264961087021922041886) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1008916276150272072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 1153052356020912142) (lf 79791760605869319544422404)) (node (lf 11142112669538808283150) (lf 7084261376612771282968) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153092) (lf 13422362664) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722712109) (lf 1130504670667014152) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1220629) (lf 711654507528044572) (lf 15839395948) (lf 1220629)) (node (lf 65424633159703) (lf 116558433779736) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 963864886713696300) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798484) (lf 13154607172) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1099009164921700462) (lf 1253401)) (node (lf 1466523) (lf 819740902544556060) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 954862085505450036) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1130537660042870852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293511) (lf 90169349013516) (lf 872488965)) (node (lf 127005875298439) (lf 1008922871206674499) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 918821192918990878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1008918475173527628) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946263563) (lf 3277173) (lf 91269531746326) (lf 1946263563)) (node (lf 12886327468) (lf 6641602569237720039448) (lf 12886327468) (lf 12886327468)) (node (lf 121509793800333) (lf 123153758814248) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1130512367516958732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 10469531676) (lf 17181868148) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 1134990677437808664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 819750798149206062) (lf 16577650887) (lf 16577650887)) (node (lf 65428660084791) (lf 16375832692) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12416393365) (lf 95668451278894) (lf 12416393365) (lf 12416393365)) (node (lf 12953559221) (lf 918820094346887196) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 864791192469504054) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 1130533264412213352) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 1071971069919608844) (lf 13221601413)) (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 86869875228702) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1135023662786642004) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3506557) (lf 127554355527716) (lf 918828891447050372)) (node (lf 64325255864357) (lf 95667712540696) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 8264952087519248678956) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897071) (lf 1071934784895041550) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957885309060) (lf 918821190502998046) (lf 9002839861568947552294) (lf 7822230220957885309060)) (node (lf 11511056563710483300376) (lf 963856087935942684) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1008923978503880856) (lf 117659421818926) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072827) (lf 1130534359360454692) (lf 2072827) (lf 2072827))) (node (node (lf 990878240020267148) (lf 12080930868) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 138548935098396) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 12214845494) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359007) (lf 78074452492296) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 134149948997646) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 6346382606463792283672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638077641) (lf 1008905279020367912) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960349040680) (lf 138546921832560) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95668115988614) (lf 810731500307120152) (lf 130854232637496) (lf 95668115988614)) (node (lf 101716973625493) (lf 819738703521300504) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 864785693971841068) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1990771) (lf 1130494776001740822) (lf 1990771) (lf 1990771))) (node (node (lf 118208171548823) (lf 112155286634531) (lf 9003056044246666379320) (lf 118208171548823)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 7527136372163099492404) (lf 1827027) (lf 1827027)) (node (lf 69826975227967) (lf 1130511270958104632) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 319523) (lf 918839882200670272) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 774706005782396958) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 117660629778496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 127552476479496) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1153022668803866632) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1008918477656555596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 819742002056183838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 13422805064) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803497552822404) (lf 3260781) (lf 108861583835156) (lf 900803497552822404)) (node (lf 11745452199) (lf 711652311524687896) (lf 11745452199) (lf 11745452199)) (node (lf 12249124504285601103884) (lf 13690830888) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930661) (lf 138002669043720) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 2097360) (lf 46731190542357)) (node (lf 105015777091751) (lf 117657945423896) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 1008900882987483180) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 16845946950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 107213927350316) (lf 9076897090125446414440) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 8265006121918684200988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 123157382692916) (lf 15101305045) (lf 15101305045)) (node (lf 3416479) (lf 1130531063107223622) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 13959790604) (lf 1409392645)) (node (lf 1035927981061849222) (lf 14227767363) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839052807) (lf 116558836432926) (lf 5839052807) (lf 5839052807)) (node (lf 16443547813) (lf 1135019264740130892) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167620109) (lf 3211639) (lf 127553416003606) (lf 5167620109)) (node (lf 1573036) (lf 7822194189957278826520) (lf 1573036) (lf 1573036)) (node (lf 8707800064226900869260) (lf 1032232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1130533258238197772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190661) (lf 85770363232284) (lf 8707610890496253411364) (lf 99516071190661)) (node (lf 35737953558581) (lf 7084261378811794538524) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 105564793733166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390070) (lf 16509788278) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 253979) (lf 1135002771931029550) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 954848891365916700) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 918834387998048310) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 140754334580840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 82472901722126) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 1597552) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 918828887084204072) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 117656200806486) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154239495) (lf 3408255) (lf 17181212708) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 7527082313574408159256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034097864) (lf 810742499382820908) (lf 15034097864) (lf 15034097864)) (node (lf 8523735147) (lf 10403086356) (lf 8523735147) (lf 8523735147))) (node (node (lf 17044108140551) (lf 89620801781790) (lf 8707908129171172032550) (lf 17044108140551)) (node (lf 106115288703129) (lf 6641602571436743295004) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159531028632) (lf 123156980039726) (lf 123159531028632) (lf 123159531028632)) (node (lf 68727329366077) (lf 1130511269750145062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 900819985864613942) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 864777994169024542) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 7896125303430559924288) (lf 15101321425) (lf 15101321425)) (node (lf 3490079) (lf 9002677715489687502856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1153012773601722382) (lf 13355835527)) (node (lf 130303739125925) (lf 7526974227183351070744) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 98964502642728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638249700) (lf 16846028827) (lf 15638249700) (lf 15638249700))) (node (node (lf 149534520999944) (lf 900809545872900120) (lf 108864805060676) (lf 149534520999944)) (node (lf 134702322458773) (lf 864774698855563288) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 109962706092076) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395719213236274) (lf 1130531059885998102) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118208171532435) (lf 1335336) (lf 1044949475913433156) (lf 118208171532435)) (node (lf 1007659) (lf 7084360458003596869660) (lf 1007659) (lf 1007659)) (node (lf 2056403) (lf 864790092018352180) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1130531062167699512) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 105564055928896) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 8264925058224903012382) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1008911878103760960) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 17180983304) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1107999866670202888) (lf 1597575)) (node (lf 56628540203047) (lf 13691543628) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 8265006123018195828766) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 9298113888429124780108) (lf 7315693605) (lf 7315693605))) (node (node (lf 80396297311661228071944203) (lf 3375473) (lf 130851816718356) (lf 80396297311661228071944203)) (node (lf 11745419407) (lf 774702701744554008) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 14227767336) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 1130534357481406472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509573) (lf 918841536836894748) (lf 135255500439656) (lf 46731190509573)) (node (lf 135801968418983) (lf 123155503644696) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 11543756844) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 2056400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261038683667202056) (lf 1135001672419401772) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362575901) (lf 864776898818342940) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1135006070466281524) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 140754334302278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 135249326424076) (lf 4630683653)) (node (lf 57727112241189) (lf 117655261069379) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 117658348077086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 1008922872280514644) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3449251) (lf 936849887629606934) (lf 112710479093899)) (node (lf 12282405043) (lf 94568200896536) (lf 12282405043) (lf 12282405043)) (node (lf 7449698375) (lf 8264925065921484406828) (lf 7449698375) (lf 7449698375)) (node (lf 1135037413930401964) (lf 10403037198) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670533) (lf 783715955963707422) (lf 8707691955289546227748) (lf 117108525670533)) (node (lf 35737953558553) (lf 8264852999531353325596) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255881) (lf 7822338317239982850094) (lf 15101255881) (lf 15101255881)) (node (lf 135805928259766) (lf 2097403) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302683) (lf 878307492533633076) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 963856090620674076) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 117659958689846) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 1130537662861443182) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 90169483231246) (lf 4764803079)) (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 14027399367) (lf 11543085096) (lf 14027399367) (lf 14027399367)) (node (lf 16577781927) (lf 15033303136) (lf 16577781927) (lf 16577781927))) (node (node (lf 385039) (lf 3539327) (lf 130853024677926) (lf 385039)) (node (lf 101716973740197) (lf 9297969744653746339864) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 8264961094718503436332) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 1130512368053829652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 13087522846) (lf 9076897053841562697766) (lf 47832447049751)) (node (lf 105565532897432) (lf 7895981168451274506268) (lf 105565532897432) (lf 105565532897432)) (node (lf 778323) (lf 95665968250926) (lf 778323) (lf 778323)) (node (lf 141304224719085) (lf 1044926383417786406) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 10603528222) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 918839885556187200) (lf 17248821469) (lf 17248821469)) (node (lf 3227941) (lf 9002686722688942260232) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 8781532962685419290638) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 702645112269930520) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 1008906378532012072) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1130485978969063432) (lf 7449976939) (lf 7449976939))) (node (node (lf 18253709320) (lf 918817891968114712) (lf 135253084520516) (lf 18253709320)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 112161729380396) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 140754333909014) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 1071971073811923014) (lf 118209782210711)) (node (lf 1548459) (lf 9297969746852769595420) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 109963242962996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157438144) (lf 1130537659237564472) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29140078370853) (lf 1135012667535679552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 7527082316872943042590) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 138551351017536) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 8707601867903835865096) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 8707610875103090622472) (lf 286725)) (node (lf 125906229502117) (lf 963880282359513160) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 810734802801426462) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 117661166649416) (lf 1990851) (lf 1990851))) (node (node (lf 4899151881) (lf 3211625) (lf 8781695092272004923406) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 6346391613663047041048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 12885426216) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 747682759421771784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 1134990677303123992) (lf 135253218738246) (lf 12013723795)) (node (lf 65424767508519) (lf 9298077831044803428376) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443416773) (lf 8265105209906579554348) (lf 16443416773) (lf 16443416773)) (node (lf 64329148440629) (lf 12349300792) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026202252887867526) (lf 864785697394393132) (lf 1108013065641574504) (lf 7896026202252887867526)) (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 9298077846437966217268) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1130531062973005892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3342661) (lf 78074720927756) (lf 1597587)) (node (lf 100617059360903) (lf 112161125810252) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 109961766567966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1008918474234003532) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3539315) (lf 1044949472692207636) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1134990677302902808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 123152819290152) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 10403020812) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108257235091) (lf 85769423708188) (lf 135255903092846) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 83571340345368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134423) (lf 7896026214343152943150) (lf 14430134423) (lf 14430134423)) (node (lf 1135041811574325428) (lf 15973179502) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416393367) (lf 954858784151855150) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 918820093407363100) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 8265006136212335362102) (lf 16980353181) (lf 16980353181)) (node (lf 3391755) (lf 138005219770486) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 1153022669072302092) (lf 13221568645)) (node (lf 57728185999397) (lf 15033720928) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9298167906335885885470) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 116556689178708) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3416479) (lf 91270471270436) (lf 112711552966797)) (node (lf 8929043885775664726162) (lf 7895990173451506008088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504253957554880526) (lf 7527082324569524437036) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 62129856929839) (lf 114359612325902) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230220957885309074) (lf 864777994370547742) (lf 936849888703348774) (lf 7822230220957885309074)) (node (lf 35737953443865) (lf 900805692213231644) (lf 35737953443865) (lf 35737953443865)) (node (lf 14295834777) (lf 116559910174766) (lf 14295834777) (lf 14295834777)) (node (lf 1024123) (lf 1130531060825522212) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020038606868) (lf 1008905279020490804) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 10469900316) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 12214730806) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 5460866824533992112136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 13959806990) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 138546921832515) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012101) (lf 11677319208) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 1135030259856408672) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86871016292486) (lf 711652308504789016) (lf 13960151096) (lf 86871016292486)) (node (lf 134702322573461) (lf 819738702581776408) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 7822284272944942678060) (lf 1744981) (lf 1744981)) (node (lf 202317723713644) (lf 140754333892628) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 118207768879251) (lf 94568939094056) (lf 1071971072872398904) (lf 118207768879251)) (node (lf 1007677) (lf 774704906270769180) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 100067638165556) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 1130537658029604902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459918) (lf 100064014393398) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 7895981169550786134046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 9298113881832055013440) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 107761266884616) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8707691939896383438856) (lf 1138821)) (node (lf 1026919682631049378) (lf 1135017065582231619) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 819742001116659742) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 13422690376) (lf 1876069) (lf 1876069))) (node (node (lf 83572078723204) (lf 3342697) (lf 82473304375316) (lf 83572078723204)) (node (lf 11142328842320922066958) (lf 7526983234382605828120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12249052438445024641036) (lf 1135017065582231592) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 1130511267736879112) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 29139004465171) (lf 89620666974236) (lf 15973613678) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 9298113859841822457880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1008900882047959084) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781667380) (lf 16845930564) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 140753461969006) (lf 13745439023113)) (node (lf 2056371) (lf 7527136358968959959068) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 963869283820683316) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1130538759554515012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 91268860657676) (lf 1409359877)) (node (lf 819750800901554310) (lf 1008922877850550356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 112160789856286) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 13691125836) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005387) (lf 3309941) (lf 101165136543766) (lf 3020005387)) (node (lf 1425580) (lf 6715389545532692463640) (lf 1425580) (lf 1425580)) (node (lf 130305886822541) (lf 917544) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 114359612309516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657349) (lf 13087506460) (lf 17181884534) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 711654505716105244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 7527136368864564609070) (lf 14430036119) (lf 14430036119)) (node (lf 69826975162455) (lf 16846323828) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12416393353) (lf 11678277678) (lf 12416393353) (lf 12416393353)) (node (lf 12953559213) (lf 8265096193911231774748) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 109963377180726) (lf 8523620447) (lf 8523620447)) (node (lf 3490065) (lf 1130534363923857512) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8781713105571002810380) (lf 11074183301)) (node (lf 3154485291) (lf 917539) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 138549069316126) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 123159664394326) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707914) (lf 3539325) (lf 130852890460196) (lf 918828892453707914)) (node (lf 64325255864341) (lf 9297942723055982067736) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 810742498443296812) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523751535) (lf 1130537656418992142) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 954849988058832926) (lf 1153022670817132582) (lf 1237015)) (node (lf 106115288719541) (lf 1008892084880736284) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159665344664) (lf 9298122879135705120814) (lf 123159665344664) (lf 123159665344664)) (node (lf 2056435) (lf 140754334023716) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 12080144436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 10470015004) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 1135007170112225334) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408159) (lf 1152999579059339272) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 135249460641806) (lf 13355786375)) (node (lf 11611234469) (lf 6420169582758764707864) (lf 11611234469) (lf 11611234469)) (node (lf 14027399305) (lf 98963563118632) (lf 14027399305) (lf 14027399305)) (node (lf 108807456308923179341512744) (lf 16912466044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783713206178758790) (lf 819738699561877528) (lf 134152767569976) (lf 783713206178758790)) (node (lf 134702591025317) (lf 7527136356769936703512) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 105564659515436) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913395) (lf 1130504671606538262) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615582834823) (lf 112163272884264) (lf 1153049060304551992) (lf 100615582834823)) (node (lf 1007679) (lf 783712104586002460) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 7822284277342989189172) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 1130512370469748792) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 7379481342685233922078) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 963875881829974080) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 129751499767816) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 936856483759947784) (lf 1138823)) (node (lf 1368103) (lf 1008918473160097859) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7379562407478526738462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7896161338824648720460) (lf 7047258149) (lf 7047258149))) (node (node (lf 109961364447366) (lf 3162479) (lf 13959856148) (lf 109961364447366)) (node (lf 11745452175) (lf 86871619387416) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 112158642372648) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722662957) (lf 1044920334828765192) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 46730922074117) (lf 864780749122306076) (lf 129757942218856) (lf 46730922074117)) (node (lf 101717107859607) (lf 9298122867041077215256) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 11543642156) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 1703963) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261021641035644936) (lf 11544059948) (lf 1153055660864077932) (lf 1261021641035644936)) (node (lf 1548349) (lf 864776897878818844) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 9298167918430513791028) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 1130534361642156102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 127552744914956) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 14228676692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794631) (lf 9298113863140357341214) (lf 6912794631) (lf 6912794631)) (node (lf 15369543845) (lf 963886876006727764) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3252619) (lf 134150485868566) (lf 5167751181)) (node (lf 1466419) (lf 7895981166252251250712) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 138546921832488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 1130537656284774412) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235077) (lf 89620801191966) (lf 8781397866791225835556) (lf 117108257235077)) (node (lf 31339772813353) (lf 7526983236581629083676) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255893) (lf 9298023799943902789678) (lf 15101255893) (lf 15101255893)) (node (lf 13798700558169410289718) (lf 16846340214) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 221203) (lf 95668451393582) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 8265105201110486532124) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 116560447045686) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 1130534364192292972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3408215) (lf 6789077437138304417806) (lf 1105927)) (node (lf 11611234443) (lf 138551552344176) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 954857684640038952) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 138552827412566) (lf 16040911047) (lf 16040911047))) (node (node (lf 122887) (lf 3441023) (lf 101166210285606) (lf 122887)) (node (lf 93091568025198314593337364) (lf 7896017195049270280216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 7084369473998944649260) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523735087) (lf 1130494775867523092) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650343447) (lf 86868935335966) (lf 8781695105466144456742) (lf 30238650343447)) (node (lf 864792845495992472) (lf 6715389547731715719196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 9298167915131978907694) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 1130512369261789222) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960965571011592206) (lf 954863182198366262) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 918821190502776862) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 8265060184905422045248) (lf 17248821471) (lf 17248821471)) (node (lf 3522847) (lf 82472499068936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 936849887092736014) (lf 11208417415)) (node (lf 12684992677) (lf 7822122132363240767512) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 864791188308672552) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1130480481410842632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 149534520999944) (lf 900803493190197272) (lf 13960249412) (lf 149534520999944)) (node (lf 6936804533563976614036) (lf 105563317338136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509764628) (lf 900814491930394668) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 1130533258909286422) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 548904) (lf 1071971073677705284) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 7527082315773431414812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 105565196386356) (lf 1728667) (lf 1728667)) (node (lf 141304224555201) (lf 1130533261190987832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1400995) (lf 12886237248) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 783713204097630238) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 12885819456) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 6125057697579801018376) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 140751448113160) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 13690830915) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 112713432342661) (lf 864777997390446622) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 954875279644983372) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3408241) (lf 134150351650836) (lf 9597722763)) (node (lf 16040452263) (lf 900803493189976088) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1135023662652096552) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 1130537656016338952) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801187861) (lf 954848888547205148) (lf 17181769832) (lf 46732801187861)) (node (lf 135801968418967) (lf 9298167903037351002136) (lf 135801968418967) (lf 135801968418967)) (node (lf 12617996332616565440534) (lf 1135001672554086444) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135041812513980628) (lf 15570526312) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84122774184073) (lf 1135014320024813612) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 109961632350236) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 138550545711156) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 138004280246376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 17181016076) (lf 4630814725)) (node (lf 31338833174537) (lf 14362001475) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 9298122870339612098590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 123159530176596) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3187075) (lf 9076626829067826954262) (lf 112711552835723)) (node (lf 12148170899) (lf 9297933715856727310360) (lf 12148170899) (lf 12148170899)) (node (lf 5033746447) (lf 95669054717996) (lf 5033746447) (lf 5033746447)) (node (lf 9298226494919463764140) (lf 16845488142) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 810734798842003486) (lf 9002839860469435924516) (lf 117110136348821)) (node (lf 31339772715033) (lf 86871887822876) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101255833) (lf 7896125293534955274286) (lf 15101255833) (lf 15101255833)) (node (lf 135805928128694) (lf 747687708499165220) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269907) (lf 900818892459933748) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 1008892085954936860) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 963870384271835190) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 1130538762373087342) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 91268994875406) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 16913031292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1135001672419213352) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1135030259722092640) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 116561319460899) (lf 135251071254566) (lf 3154370575)) (node (lf 101716973740181) (lf 810731504266543128) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 100067101294636) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 138002669142036) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984199) (lf 1134993975838007326) (lf 936856486981173304) (lf 47832446984199)) (node (lf 105565532881048) (lf 8264916049926136627228) (lf 105565532881048) (lf 105565532881048)) (node (lf 778315) (lf 138550143057966) (lf 778315) (lf 778315)) (node (lf 141304224719037) (lf 1130531060959739942) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014031999119) (lf 12214362166) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 86869874638878) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 7896161332227578953792) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309861) (lf 9076473698983914684424) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3195235) (lf 936857583674245134) (lf 1122313)) (node (lf 15906349229) (lf 85772107743256) (lf 15906349229) (lf 15906349229)) (node (lf 1053954476615417994) (lf 100063074762792) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 10402988040) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 17181474884) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7896125281440327368728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 7896161321232462676012) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 11007123492) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 810742495423397932) (lf 1107999870830952518) (lf 118209782145159)) (node (lf 1548443) (lf 810733703289798684) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 900818889976905780) (lf 1810525) (lf 1810525)) (node (lf 141304157438144) (lf 1130538758749208632) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 7896017198347805163550) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 12885934144) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 1153011673687425032) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548883) (lf 3359035) (lf 1153012773199069192) (lf 548883)) (node (lf 125905692565637) (lf 13422362659) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 7084369466302363254814) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 963880279876485192) (lf 1990819) (lf 1990819))) (node (node (lf 4899282953) (lf 3228009) (lf 1153049057485979662) (lf 4899282953)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 1135012667535654952) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 1130494775062216712) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 83571339976728) (lf 17181491270) (lf 14161207443)) (node (lf 65424767508503) (lf 918817895323631640) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295802005) (lf 963864885774172204) (lf 14295802005) (lf 14295802005)) (node (lf 68727329300565) (lf 16845832248) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7896026205551489900678) (lf 864785690951942188) (lf 140753059315816) (lf 7896026205551489900678)) (node (lf 2056383) (lf 100066027552796) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 918833288486420532) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 1130533261996294212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 6789068428839538032652) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 112163273293900) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 7822338308443889827870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 123158993305676) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 140751448211476) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 83571339755544) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323533) (lf 15033172008) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 16845471756) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 107212853608476) (lf 17181818990) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 138548666662936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038151) (lf 8264961095818015064110) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 16846274670) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 954870335063883822) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 112160655638556) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 105565330604086) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 17181573275) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1044949472155336716) (lf 10000375941)) (node (lf 57727112224777) (lf 15033172035) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1008893186406088734) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 138552693194836) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 3441021) (lf 101166076067876) (lf 774704907278172292)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 1504262754990112782) (lf 7822230229749414133804) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 69826572574823) (lf 1130531059349127182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 900806791725080606) (lf 8560118003799113007142) (lf 7822230218758660702340)) (node (lf 94298575369917379513745432) (lf 918820090991149084) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101141145) (lf 954858786970566702) (lf 15101141145) (lf 15101141145)) (node (lf 1040507) (lf 1130533259848810532) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 1134992876326748188) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818524) (lf 100064014762038) (lf 193520556818524) (lf 193520556818524)) (node (lf 3490077) (lf 76974940848136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 127552879132686) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 5829873772398985314328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490495625) (lf 819754091852234792) (lf 13490495625) (lf 13490495625)) (node (lf 62129453998121) (lf 16912449648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95667109314694) (lf 774708756306296856) (lf 127555697705016) (lf 95667109314694)) (node (lf 103916265447589) (lf 100065759117336) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 7896071249239915102252) (lf 46734814781461) (lf 46734814781461)) (node (lf 202317723713640) (lf 10066550806) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 87421443301511) (lf 109955995164712) (lf 140751448506424) (lf 87421443301511)) (node (lf 516147) (lf 6715398554930970476572) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 819754096684089396) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 1130538757541249062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 900825489529700416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 8264916051025648255006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 954868682575216704) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 108860778528776) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9002839845076273135624) (lf 1204357)) (node (lf 1026915284114751620) (lf 109959619084355) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 100066161770526) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 109959619412040) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3195245) (lf 936831195797438484) (lf 900803497552822404)) (node (lf 11142328850567594852366) (lf 7895918115857467949080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124496039062568972) (lf 109959619084328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792478765) (lf 1130512367248523272) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190509587) (lf 774708756574732316) (lf 16376266868) (lf 46731190509587)) (node (lf 101717107957927) (lf 954846692342661144) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 123156845821996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 13288128539) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 954857684640227372) (lf 140753864622196) (lf 31337759301653)) (node (lf 2056363) (lf 7822284264148849655836) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 117659824472116) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 140754334285892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 101164465455116) (lf 2483101701)) (node (lf 1035927981531652258) (lf 116555749425219) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839069255) (lf 9298077834343338311710) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 138552156323916) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946263557) (lf 3342709) (lf 108861718052886) (lf 1946263557)) (node (lf 12886327468) (lf 7084324427007554584600) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132676) (lf 8456634408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 138002669076492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 1134992876326379548) (lf 6789149506826970382372) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 7822284274044454305838) (lf 16577650839) (lf 16577650839)) (node (lf 69826975031351) (lf 16509747227) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828746454143238280) (lf 11677491246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 116558702215196) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 8265060179407863906358) (lf 6510338079) (lf 6510338079)) (node (lf 3522833) (lf 1130537662458789992) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 1153051256375050252) (lf 13221666949)) (node (lf 3020251147) (lf 1335408) (lf 3020251147) (lf 3020251147)) (node (lf 1477220814650114056) (lf 10604232734) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257863) (lf 14362214486) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707908) (lf 3359103) (lf 134151425392676) (lf 918828892453707908)) (node (lf 64324987297813) (lf 783709906502271000) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 98967589650476) (lf 14027423944) (lf 14027423944)) (node (lf 69826572574767) (lf 1130538755930636302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 17044108140563) (lf 963857187447791646) (lf 1044949473900167206) (lf 17044108140563)) (node (lf 101717107974297) (lf 10469310492) (lf 101717107974297) (lf 101717107974297)) (node (lf 117661972889752) (lf 963865986225324078) (lf 117661972889752) (lf 117661972889752)) (node (lf 2056427) (lf 828753601303609382) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 13087703092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 1134992876461064220) (lf 4228243487) (lf 4228243487)) (node (lf 23623114846) (lf 109964048269376) (lf 23623114846) (lf 23623114846)) (node (lf 3440927) (lf 81372987424776) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 17181032462) (lf 10134610055)) (node (lf 11611234445) (lf 6715317487938654404632) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035209) (lf 12080021544) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 137998775836694) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739465) (lf 864774695835664408) (lf 135252279214136) (lf 1006739465)) (node (lf 134702591025301) (lf 7822284261949826400280) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 9298023798844391161900) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679251) (lf 1130511268676403222) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782161559) (lf 116561319460904) (lf 9076897063737167347768) (lf 118209782161559)) (node (lf 417835) (lf 95667980976156) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 7896071253637961613364) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 138002669436984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 954868679756505152) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 7527055295275178770462) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 1008911877164236864) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 130851011411976) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 936857583271591944) (lf 1204359)) (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7527136360068471586846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 8265096220299510841420) (lf 7852630117) (lf 7852630117))) (node (node (lf 109961364447364) (lf 3244399) (lf 127553281785876) (lf 109961364447364)) (node (lf 16040452267) (lf 9297870665461944008728) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1008922871206674472) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 1130531058946473992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 918823944650850332) (lf 130857453863016) (lf 46732801155093)) (node (lf 135802102669479) (lf 963853891597418520) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 94566456623148) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 1704091) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261038683667218452) (lf 11543273516) (lf 1153055660998295662) (lf 1261038683667218452)) (node (lf 4362575925) (lf 105563585773596) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1008905281033994292) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 1130537660177088582) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 129751768203276) (lf 4630618117)) (node (lf 31338833174565) (lf 1135023662652096579) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 954849990877544478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 117661971955796) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3277175) (lf 135249997512726) (lf 42334217805837)) (node (lf 3691421747) (lf 8264916047727113371672) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7822203208151649861676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930598572) (lf 1130538755796418572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 86865915215902) (lf 1153012775078117412) (lf 117110136316053)) (node (lf 31339772813337) (lf 7822131141761518780444) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430150857) (lf 864786794422992942) (lf 14430150857) (lf 14430150857)) (node (lf 135805189939383) (lf 2097179) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 221195) (lf 864790088797028387) (lf 221195) (lf 221195)) (node (lf 16980091061) (lf 963856089681149980) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 8265105215404137693238) (lf 1040479) (lf 1040479)) (node (lf 3211543) (lf 1130537662727225452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 936831195394785294) (lf 1543577607)) (node (lf 15772000427) (lf 8456634403) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 963864884028997672) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 14362329174) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154370575) (lf 3473791) (lf 13960003622) (lf 3154370575)) (node (lf 93091568025196665124454420) (lf 810731503327019032) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 7527091331768779194412) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 1130504671472320532) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836387863) (lf 10940039198) (lf 1153049059096592422) (lf 47830836387863)) (node (lf 864792845495992472) (lf 7084324429206577840156) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 1008901982499110958) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 114360350629926) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399830) (lf 954870335600754742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 1008893184392364062) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 918839884616663104) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178789) (lf 6789077433839769534472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 8781478919489890746382) (lf 13355901063)) (node (lf 11611185293) (lf 7895909108658213191704) (lf 11611185293) (lf 11611185293)) (node (lf 630859) (lf 900819985864507432) (lf 630859) (lf 630859)) (node (lf 15638249672) (lf 1130481580922486792) (lf 15638249672) (lf 15638249672))) (node (node (lf 18253725708) (lf 900827138058944536) (lf 127556503011396) (lf 18253725708)) (node (lf 9002857885867424759972) (lf 9298023787849274884120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 7896125292435443646508) (lf 14295916741) (lf 14295916741)) (node (lf 16443662547) (lf 1130534358420930582) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 1597480) (lf 140751448604740) (lf 100615985488007)) (node (lf 1564861) (lf 810733702350274588) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 9298023803242437673012) (lf 2056395) (lf 2056395)) (node (lf 17249042656) (lf 1071957876786708536) (lf 17249042656) (lf 17249042656))) (node (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 95668115193886) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 1135012667536048192) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 6789140484234552836104) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 8707908112678497615880) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 13691805772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 105563719991326) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 963882477960216652) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3457393) (lf 135249863294996) (lf 11476770955)) (node (lf 16040583343) (lf 963853888912687128) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 117655261069352) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 954870333855924252) (lf 130857722298476) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 1008889887871205400) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 7527082325669036064814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 16846225512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893333) (lf 94568939765804) (lf 10268893333) (lf 10268893333)) (node (lf 4094074925) (lf 900805695837372444) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 12080627764) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 138004548681836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 8707610877302113878028) (lf 9463472261)) (node (lf 57728185999399) (lf 14362894422) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 963857190132301854) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 9298167936022699835476) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3219847) (lf 1044949472826425366) (lf 95118293049477)) (node (lf 16308936883) (lf 774702707247513624) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 783720901618548780) (lf 7449698319) (lf 7449698319)) (node (lf 1135037413527748780) (lf 1130494775464869902) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283269) (lf 819744752982736926) (lf 1153049058962374692) (lf 117110136283269)) (node (lf 35737953542185) (lf 9297870667660967264284) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430052505) (lf 8265060175009817395246) (lf 14430052505) (lf 14430052505)) (node (lf 1112522164304265398) (lf 1130494776941264932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 900818886352986164) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 123155772080156) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1008906379606097974) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 140754334629998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 101164599672846) (lf 2617368583)) (node (lf 1417261) (lf 1335422) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 94566456066088) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 123153758945376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 734172511369134104) (lf 17181229094) (lf 96217938911371)) (node (lf 134702591025331) (lf 7084369463003828371480) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 9297978762848117375020) (lf 16309215443) (lf 16309215443)) (node (lf 16040935598) (lf 1130531059751780372) (lf 16040935598) (lf 16040935598))) (node (node (lf 84023517546404981246148614) (lf 89620801896478) (lf 936857586492817464) (lf 84023517546404981246148614)) (node (lf 516157) (lf 774704905331245084) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 11677974574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 1130533259983028262) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771350710796430) (lf 13087719478) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 6715389548831227346974) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 8265096213702441074752) (lf 17248821457) (lf 17248821457)) (node (lf 3326245) (lf 90169080578056) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677795335) (lf 3309923) (lf 1044949472289554446) (lf 1677795335)) (node (lf 15906218125) (lf 9297861658262689251352) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 12214255656) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 16845438984) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 10939990040) (lf 13960265798) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8265060162915189489688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832804037) (lf 8265096202707324796972) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 16845668388) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 878300894926897196) (lf 140751448621126) (lf 6715326495144419672198)) (node (lf 2056381) (lf 7084369465202851627036) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 7822338320538517733428) (lf 6510321749) (lf 6510321749)) (node (lf 17248813248) (lf 140754334187576) (lf 17248813248) (lf 17248813248))) (node (node (lf 88255274414891845003001860) (lf 105561572507683) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 810734801861902366) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1135012667670364224) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 6789149491433807593480) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 936849886690082824) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 13422362691) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 7527091324072197799966) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603))) (node (node (lf 40134926082057) (lf 3260777) (lf 9003074035555431710734) (lf 40134926082057)) (node (lf 61026049777679) (lf 6715326495137909162008) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 109958679560232) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 828747552714588168) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7748434236364146507923) (lf 734173611149213724) (lf 15570960488) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 954846691403137048) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416725) (lf 117659287601196) (lf 16443416725) (lf 16443416725)) (node (lf 68727329169461) (lf 13153894427) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 878307491996762156) (lf 1071986467645800556) (lf 7896026205551422750854)) (node (lf 1466539) (lf 9297978754052024352796) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 116560312827956) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 1130534361507938372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8559955859918876213260) (lf 1089541)) (node (lf 127005338427527) (lf 963886874261880899) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670170696942895236) (lf 7896125284738862252062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 9298167931624653324364) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3195253) (lf 9003056024455457079316) (lf 1155085)) (node (lf 12886327468) (lf 6420241640352802766872) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 1135030259721961512) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1130494775330652172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 10940022812) (lf 135256305746036) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 10201579544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038103) (lf 100067235512366) (lf 14967038103) (lf 14967038103)) (node (lf 69826975260759) (lf 16375513115) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10268876937) (lf 1008901984982138926) (lf 10268876937) (lf 10268876937)) (node (lf 8389107741) (lf 9298077833243826683932) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 9298023804341949300790) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 17181925584) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 1062963870664851468) (lf 11074117765)) (node (lf 57728185999369) (lf 15033983072) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 10604118046) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 14228111444) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 3473789) (lf 13959987236) (lf 918820095354028164)) (node (lf 31339638464533) (lf 783709905562746904) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754990080014) (lf 7896017206044386557996) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7584211047) (lf 1130533258372415502) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957683957892) (lf 918823944785068062) (lf 8707691956389057855526) (lf 7822230220957683957892)) (node (lf 11511025036863824265240) (lf 954848888546983964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123159665344712) (lf 963865985285799982) (lf 123159665344712) (lf 123159665344712)) (node (lf 1007731) (lf 1071946881670430756) (lf 1007731) (lf 1007731))) (node (node (lf 846763051944411276) (lf 98963563241524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 85770363600924) (lf 4228309039) (lf 4228309039)) (node (lf 193520556818524) (lf 138550679928886) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522845) (lf 5534662808028219293704) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 130851414065166) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 702645107438092312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 864790088797028392) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1032304) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95668115988618) (lf 878296495538143256) (lf 129754720993336) (lf 95668115988618)) (node (lf 103916265447573) (lf 9297978751853001097240) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 8265006130714777223212) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317723697256) (lf 10403102742) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 100615985504407) (lf 109964249595944) (lf 8707908139066776682552) (lf 100615985504407)) (node (lf 516139) (lf 7084333436405832597532) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 7379562419573154644020) (lf 1810587) (lf 1810587)) (node (lf 69826975227999) (lf 140754334040102) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 303139) (lf 918839888039215168) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 94568603549726) (lf 175926223028284) (lf 175926223028284)) (node (lf 942147) (lf 963875880890449984) (lf 942147) (lf 942147)) (node (lf 3162411) (lf 13959757832) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 9076626821371245559816) (lf 1335429)) (node (lf 1026919682161262724) (lf 954875276826345539) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 9297978755151535980574) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 138551887888456) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960357789828) (lf 3244397) (lf 101165002326036) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 8264852997332330070040) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601153036) (lf 1008918473160097832) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 59930564993069) (lf 114359612276744) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 16510484598) (lf 29139004497941)) (node (lf 101717107957911) (lf 963853890657894424) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 13724936101521842143284) (lf 13288824902) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 31337759301641) (lf 954870334929666092) (lf 140753998839926) (lf 31337759301641)) (node (lf 2056347) (lf 7896071240443822080028) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 963869284760207412) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 138002669551686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 108861046964236) (lf 4630585349)) (node (lf 1035923583015338118) (lf 116561319690324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6912925767) (lf 918821193858514974) (lf 6912925767) (lf 6912925767)) (node (lf 16443547845) (lf 13691240524) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020136461) (lf 3162487) (lf 13959872534) (lf 3020136461)) (node (lf 1573038) (lf 7527046284777389129752) (lf 1573038) (lf 1573038)) (node (lf 8117504253868195217548) (lf 16912449576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1130531059214909452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525703317) (lf 89620667678748) (lf 8560036937906308562980) (lf 117108525703317)) (node (lf 1515577) (lf 6715326497336932417564) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 864786793483468846) (lf 135804116066455) (lf 135804116066455)) (node (lf 65427854778423) (lf 16510050422) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 9298113862040845713436) (lf 16980123837) (lf 16980123837)) (node (lf 778327) (lf 112162400469046) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 1130538761970434152) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 8781316789903305113614) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 917571) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477237857281671176) (lf 1134993975972691998) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638257831) (lf 1135024762163953750) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3383707) (lf 135250937036836) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7084360455804573614104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15034097868) (lf 9297969755648862617644) (lf 15034097868) (lf 15034097868)) (node (lf 7584210991) (lf 9932333076) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830433718291) (lf 1008895937332641822) (lf 140751448358950) (lf 47830433718291)) (node (lf 106115288719513) (lf 1134992876326158364) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159665246360) (lf 1008901981559586862) (lf 123159665246360) (lf 123159665246360)) (node (lf 2072701) (lf 1130504672680280102) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 1135006070465912884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 819741997224230942) (lf 8523341871) (lf 8523341871)) (node (lf 23623114844) (lf 7822338327135587500096) (lf 23623114844) (lf 23623114844)) (node (lf 3473695) (lf 936830095480487944) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8781388847497343172622) (lf 11208351879)) (node (lf 15906218155) (lf 7084252369413516525592) (lf 15906218155) (lf 15906218155)) (node (lf 15638012041) (lf 1135006070465789992) (lf 15638012041) (lf 15638012041)) (node (lf 128108541542600) (lf 137999849668635) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 149534520999944) (lf 878307490654584856) (lf 17181376568) (lf 149534520999944)) (node (lf 103915996881045) (lf 8265006119719660945432) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 864785694911365164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852679219) (lf 1130512368188047382) (lf 7852679219) (lf 7852679219))) (node (node (lf 100615985488019) (lf 117658683621416) (lf 936857587298123844) (lf 100615985488019)) (node (lf 352283) (lf 783712105525526556) (lf 352283) (lf 352283)) (node (lf 1728715) (lf 8265006135112823734324) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 1044936279022436408) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 7895990176750040891422) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 123158187999296) (lf 1990885) (lf 1990885)) (node (lf 3522861) (lf 135249057988616) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1044949471886901256) (lf 1335431)) (node (lf 30239724199943) (lf 112163273179212) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 7822284265248361283614) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 116561923440716) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3285391) (lf 129752305074196) (lf 1006739467)) (node (lf 12819226791) (lf 711652312464211992) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 116555749425192) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 1130533257969762312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465157) (lf 918820090991370268) (lf 134155988795496) (lf 29139004465157)) (node (lf 100617327796375) (lf 1008889886931681304) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 138550008840236) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1704059) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261038683667218440) (lf 13087637548) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362575917) (lf 9298023790048298139676) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 12080513076) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 1130538759688732742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 130851279847436) (lf 2483200005)) (node (lf 22542605918217) (lf 116556688949315) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044231) (lf 963857189192777758) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 963886876946251860) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3342711) (lf 17181098006) (lf 95118293049483)) (node (lf 7717953587) (lf 774702706307989528) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 7895990184446622285868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 140754333827084) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 774708756708950046) (lf 8560118002699601379364) (lf 99516339626117)) (node (lf 35737953558569) (lf 7895918118056491204636) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430150809) (lf 109962840309806) (lf 14430150809) (lf 14430150809)) (node (lf 135805928259798) (lf 2097307) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1286299) (lf 864790088998453300) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 117658213859356) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 963870383332311094) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 140754334613612) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 8559964868217642598414) (lf 2617319431)) (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1008900880973791272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1135024762298269782) (lf 16577781959) (lf 16577781959))) (node (node (lf 253967) (lf 3506559) (lf 127554489745446) (lf 253967)) (node (lf 93091568025198314593222676) (lf 98966247473176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 7822239236948668891180) (lf 7718215763) (lf 7718215763)) (node (lf 16040935654) (lf 1130511268542185492) (lf 16040935654) (lf 16040935654))) (node (node (lf 47832447000599) (lf 10603749406) (lf 1153052357631524902) (lf 47832447000599)) (node (lf 101717040857240) (lf 7822194192156302082076) (lf 101717040857240) (lf 101717040857240)) (node (lf 761931) (lf 11677859886) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 138002669289510) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399822) (lf 100066497790006) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575583) (lf 86868935114782) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 112163071557696) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 936831194992132104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 1153022669206519822) (lf 13356032135)) (node (lf 15906218149) (lf 8264843990133075312664) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 963870381587218472) (lf 15772262603) (lf 15772262603)) (node (lf 15638233288) (lf 1130484879457419272) (lf 15638233288) (lf 15638233288))) (node (node (lf 18253725704) (lf 918823944382414872) (lf 130855037943876) (lf 18253725704)) (node (lf 9002857885867424759956) (lf 864774699795087384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416787) (lf 8265060173910305767468) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 1130537656955863062) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 10939777064) (lf 1044949476047650886) (lf 118208171532423)) (node (lf 1548467) (lf 98966515908636) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 864790092957876276) (lf 1663131) (lf 1663131)) (node (lf 17249042624) (lf 1130534360702631992) (lf 17249042624) (lf 17249042624))) (node (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 783713205037154334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 105561572900928) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 8560027915313891016712) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 1153049057083326472) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1135019264605519939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 9298023791147809767454) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 117661435084876) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3482023) (lf 17181081620) (lf 13624254603)) (node (lf 16040452239) (lf 83570400231448) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 14362001448) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 140747891343368) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321931657363) (lf 963856087936163868) (lf 135255768875116) (lf 86321931657363)) (node (lf 135802505322663) (lf 10201464856) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038389123694614) (lf 7896017207143898185774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513849524) (lf 15838961772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094462601) (lf 107213927465004) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 7822338307344378200092) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1135006070600597556) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 138004682899566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 936849886958518284) (lf 10000343173)) (node (lf 57727112241161) (lf 1135024762163740739) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1008893185466564638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1008922873220038740) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093893) (lf 3375485) (lf 140751448227862) (lf 112710479093893)) (node (lf 12282388627) (lf 7084333434206809341976) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 6715425585324827770924) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 1130511268139532302) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 819741998096760862) (lf 9003074047650059616292) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 711654511487467548) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101239497) (lf 112161863598126) (lf 15101239497) (lf 15101239497)) (node (lf 135805122822326) (lf 828752501791981604) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286173) (lf 954862082686738484) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 9298167905236374257692) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 123157516910646) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 140754334679156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 107761669537806) (lf 2617434119)) (node (lf 59926403915789) (lf 1032259) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 918829986595848232) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 138553498501216) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 702645109250031640) (lf 107764488110136) (lf 96217938911367)) (node (lf 99517816152213) (lf 7527091320773662916632) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 819749698637578284) (lf 14430134419) (lf 14430134419)) (node (lf 16040902830) (lf 1130533258775068692) (lf 16040902830) (lf 16040902830))) (node (node (lf 87421443301523) (lf 86869874860062) (lf 1044949475108126776) (lf 87421443301523)) (node (lf 499755) (lf 94568469331996) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1135002772065714222) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 1071947981182058534) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999886538786652302) (lf 1135007169977540662) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 954868681635692608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 91268592222216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1677795333) (lf 3342691) (lf 1071971070053826574) (lf 1677795333)) (node (lf 130304812884133) (lf 702645113209454616) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 1008911876090232872) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 738675560167014408) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 10201096216) (lf 127556637229126) (lf 12013707411)) (node (lf 1499191) (lf 918817894384107544) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 116559775957036) (lf 16443482325) (lf 16443482325)) (node (lf 68727329415253) (lf 11141341222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7895918115861830975622) (lf 819749701120606252) (lf 9076897071433748742214) (lf 7895918115861830975622)) (node (lf 1564851) (lf 7527091322972686172188) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 918833287546896436) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 1130512371275055172) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 88255274414894044026257412) (lf 105564056043584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 98966650126366) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 112163608428616) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 936839991085285384) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p33499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bee89490d1059a427a97cc1ef008e082297bcad7068635ca97ac0fd027d1c8e3838bac8e3f1c8c2f7871e8d7b006c05c91e28d731af42f686b8a5e711ac2ef52f18992164c25b52ef8e86162c05992910d3a099c976c8c70fdb227c3f647ef90321fba975c63b0cd94ba6319821089f713ec2bc47918d961e42973c09b01894b96379871c83c70dec1ba85bd03c54b8e1ec8322a5c303f40bf52dfa2be458c3709160a3a70364367907e83f70a343a291d28067079c019825f03f54b7607e8144a5b7026c07252d98136032239fc7490ef11cee39d85f70e7d4b5e09392d6901316fc0c142338cb208ca3ffc37310322022185c30b11a622e43ff52d78b3a0faa0e6c1b703994b561ea86d8a5a7026c06352d1837a06dc06348a7917a229a967c09b01c54b360f9825300494b2e181821ea593005c30452c787b6060a962c3fd00c610d2454c89711514b0e15c8390a513068494452c1809a050295fc1f10caa18223ced1d90f390416082852309c11f5e3eb92bd917a1e7a95dd1d911014ae600a801b01c54ade27488c5109b22e442651c58e86471295ac40308ca010c21346f98c121d2c37c8578a567192433852b183ce486c0ff52af8a7e1dfa956c3c107c54aae43685c8a5530fec208482591762092953c1e703f54a96033808ca547192433752a18e961bd42bc529f858e184c01b81fc90030d1c3efc7df1176200294ec2510142038294dc7190ec14a6607e8140a52f11d42bf848a819b05a42df81e48197032c00580cca3bf0f6c8ef529583620f240a981d4a52706c41e680db03ad49961e092648e231c543888608a5230e9434e8754a51f0e6c2c085a7251b172c1f3849190e621d440a41e183720782246c48d0aae1242945c58b0d2a47123b1c51d0f261f320a4c59f0ec5050e3a487610ec61bcc3148608812b050c0068148812702540048092a513019c0495287809a108a942c09f092e0322941c5cb0ede4a068d9886aa4ff21bc3dbc8b90f6d49f63128420a4f7184c0fd527983e208ba93bc1f10cb608ba93ac459249149ce283854aa4e307c4327822ea4a70c84929526f8c4619c2936c2c1072149ae2cc84b2a4d30ae41925267809a0512932c39b07cd200e92a8802a4c7006c0bf5261a3362e940598b5ea4bf0e5c8d4422b83e208aa21dc4050875497620181ef009e009292dc4a1099d22ae92d866c912722ec449478b8f1622aa92dd25511054966319804f0849495e4348820a4ab22f43eb52538de61cf221dc52b08b210ea3eec0ff07211e3e3c787dc8f631e3c3d840a5837a029214bc29705220e42928c40508754926202843ca487101492447998fa6172c3cc88768f93490c3e4524f898649363ca87cea3a318b435b4843a3a2210a925c67b0dad492632d843ca48f040c0be51a38b2e468a922c3b7039520fe41f9243919e21aa920c139024e009291fc123026600920e5c59d039511062028440a47b48842e5523b880a196c220521f836e487a91cc1f10cb608ca91bc593099212ba91ac4d90a1948760db921ca467233c41f5231823a207c3d7c8970f5d223e459888ea45f1bcc38d522d8b2612ba915c595076a48a63a48762a44f22f440e52258cb608c2428c8cf10a1488e3d5886c8f2b1e5442147e991861fa2910d1c110d9216643a88588f271e4c42a5211836e484290fc5a1243b0eb40e6521b904221a43ed52198b3e12d28d2c5a12349485e3fe88b90f8146ae2f491ab103548462d19210a42b19b4909c81d117a220a908c3bb0399483e44c86e2919b1ff445c88c48cef233446787f88ceb19d42f58676a41b17ac2f686d6a4171f1446452098d96480c903c6e5113323344678898913b1e5444e51eb874647aa902d1b3117d480e3a285b50d961daa900c32d070e0a8a8ffc0bf039947f60f981f5072146a63a286cb235147ee23c8578a3f31d241dc86b10ec947863a191e0a3ef08e486751f580da038a3f3c7950f5203d23dfc80f0f57230c3df4797902a03d43c1c7970f55093e3c187e7049d47ce06f81e28ff7230c3fd51f1880e10242bc51ef89aa14728e1c0c104020a0a373d1c30dcd47b634b8266a3d7163c34b8754a3d30ae48f3c25107620e42460c1af0b1e070a3cdd1c1101d1e463a183a50d2e1b8c44c889b0f361e4441f88c10eaa154c8d751e5876604b41f551e3839a07241d98144a3c3163c3a951df8372059c0f051dd8c5e109a8edc7d523b322ec3ef46df814e03d236ec6dd0bea1b7a074c0d72371039e073801301d1475e46c91d587c6205e3cc88168fef1e643fb48798f0621e42f451d3a39e1dba8e8c89f11a9473e46a87f3913e1fca8e6c3d50eed472e14688990fe3233c3f851c981fa00928e3c1b903c5471637187552387226c8e0c8c3118146e63a291b8a37f06c41e183e703ae46f640691bb919e1f228dcc5b703621b2c1e8876f03ae46de46b87d190ea1f428dac7a52367233c46651b1919a23543cd8795117e210c3aa91af8aae13128d6c5e9110246ae45d8878a3530f142da876f07ce469e46688cf101946960db80c323470edc0e651a1873206bc1f380af102a07143e2c7970f89467e0d780af038a467607a87bf11861e9a8cdc0af016233e28ccc5a90b95072e0db812f03950fae0db81ca87d30fac1ae83e88b9f06bc2c18399038517362e785530b99465e19c83bf07d1) (ReplayFast.packedGroup 6 0x4a4083539d8c36104a9cdc15708694e662828426a72f15ac2ef5395875a0faa9c9c3d703b94e461ed81dca71f01a4047538d857e041a9c5d32308694e262b784aea70f01a43d753858b7a077a9bfc8810ccd4c7e28591dca62b01ac928531388f20292900c3d924014c2e606833317fd4c0690986110cd51f8e3f187a2a5df18ac21252af87b64a6e2de91c6a523165c0e447af8536195493c40078f5e001a945c65b087d49ee2c185c8a3631d0c8d851ff8c524aba8f9c057261547b62249312a3d71d0c94551e3836e478a8cfc3a3233d10461fd8410919f0e9497748c3874a47b245ec40326fd22ee01e808a9173019404548b583524c7a451c3031179227e1fe9314912f0f7c980487f83ce49ea43ec743252121d63a4929a838706bc0e141d78362075a439c5a123fd1d5e3a1875683ff079c0ff41fd83ce07f20e2c1af038907060d781c0881f0fec207441587f610520ecc1b103b107560d881d483a706c40e9422183d2088221ac3fd086908760f4821c843707a410d486987ba47ca3b8c7450ee11db63a2876c8ed71d143b548198e8647aa3a9c7430ea51d563a187548edf1d143b747d390321f4a3e3c8190f8d1eb640c87ac908b21d4439483b90ea2112405c87510751eee43a87ba8f1b202c3c6478990d21e2241cc89f107120c644f88308f53227c3d447fd91721ff23c3c8c30f0d02664618098906b230c41a485d919e2172433c89711691e0645d87808de3228c37845e990fe17a2431c87d0bd11576433855c90c321842ae485f90c6157242ec85d0ab91e1e42f855c800f1e1c00347858f0a001a3c0c781000d1e263c480068f1b1e34003531b8eb218a498d53838bfa1ad29a7c1b7269d4c860d493208f47018c3d142fd880a0bf2974c1ef25d100ce30c8032820b102408240cd837203320a4c74902914e062db9292a53f090c94f528788064a1a21dc075087549f6201927ca34706dc8d141078376041a12dc1f304b508b60f8822c88f7101c23d41c7836e071a0e4c1b70391073e0db81ce842307bc108420f83de083a105c1ef041508360f7820c8847100c2114429880610a2341c74d0d051d863a487608ebf1d243af475d8e921d7221fc405087d0b0e0fa82c289c31024270420983de08220efc1b903bd07960dc81e483bb06e40ee47658e921d928f0c3a723c1109620184248843100c210452f8cae14ba137c1f304dd20a60378828a47301dc91c5259880649628fcc59f23f14dfe251842490cb057c012421f8c7a07a49b4821e900f1b8433343738aba0dcc4038864a6fb006c062537b80d64de63299248895318ac2545377855e479c158537580ce022a8f4c3d923d1201e43a88068fcb202c3f24321847a0c829b9c47909654dc61868390882300d40598410a6df194439b536d80861194195536b80ce060c006808aa50716ac9415309847a4c2242ac55d10aa14729b4d2bb0cd908c6045800b01c908be0f88231045e0c3414b46bd8b421af2983c657260d4d9e274936590da212e461884aa4771efc1f0450980ee48ea27dc50909f5104e1fd8412a6c7183c336534983d2087a190c1e90c7a4d22137c67f04dd08ce03981f1064208ca912c1f12449215642a88b910c148961899224903b20740445357834a4d5a965c7e50bd2202c43f44f989f215e2297c40500ea14bc21f48bd8476015c32292ca887b06ac21e488d917a2232459c61b09ce1c3244ac8b311294d8600d80eaa6bf140c2a6532d8c4a14149964805919e20141b9535d8bea19c29adc6f30e6d4d660d39357807e02329aac1f124494b2e96586eb116f1ccc45b87e4a6a7066c0485351807e022a213c403084d4d3e2ce81c8a69b17b436d534b807a023a3d9c8bb0f654d26180821e8953100c02484a8a68f0bb42838720a68b0b741498390a6870b9c16d8390a59707a496553418cf21a828d5c67923554cfe07d815c90530a6493847e38fc620a2254c4ab08490c7e254849b0af109be149826f0142096a18cc319063e0e4245bc80b116d21ee45e887b0bd14cf63678e66a55f1d64957871aa60b192c338482183e208c23c5c78b104122be45d88ae88ab193422a9304a67707a402b92cb8c8a4b2a99cc3fb005e104a99bc64f266b1884338532d88064cb2999c7ab0f954af612c8390903b4af440e533183d21914184821ea65b0134996532f8c9e19c23d1c1e90c8e087a04cc7a301314cb62318426a65706ac0495329911219b2445c88b0fc94c2618082cb10024c22993c009003218bc2818426a64b14140a0427984f209b41c85323a44e209a990c009002a4c7e28382ed02891f8e43487e2a63b15ac25645278a4e148c2bc531b8d6a17f438d524380ee490a98cc62f0a064ad28eec40323b94c5e18493089117202c4458668a62b190c28b8434a6274bac02c8889254b02243d0c8690f410cae0d092a486530ca41bf832aa62300f496c529f83ce4a7a984c1e926114c3e006800902f94c36004817ea61707a411d821d0f3a0222984c63d00be087a21cc405087110f6237809285fb01c421e42f985fa0ddc17c522580ee4892983c52908714c16312866ea6070e6c1ca8397199d061601e808b002603220c0c185002a0602980c33d25ed4bf697e92ff2192090487252ff848a091c86252fd9fd23f841218fdc8e6318e430786eb0cce220445d88af0e61)) (q (ReplayFast.packedGroup 6 0x472a9ec5f10be60092a95d52b1e1154e6230953885e3012c17853a58f4222249d2553b88c21284a9cc503084154de02c8434aa6318aca9855358c7219b2a99c62b08c254c62508424aa5f1b84334552d88b24de2a95cf0f088a3c6aa94c5ad04d14cfe28782ff00aa062c99f55278a520c9aa92c3c307c9548e0aa81d290eb166c1da8874a7b3196c03b93d8aa430bac105551f816a0712a24c57f016a0714a2491acaa3b160ca2d551ba4220114a56417782e205dc01255198b561d140d785830f0d545e29884d90aa10bc617894e8a35b15fca5047138e261c5c304469b810203e2347c69b0d1e46b2a82c24b01b25412a8ac3db0b7e05e40f055138b4e16ac6f555118bee17ac390550f8b0653baa86c3db02ce0772a85c5bf02d2077aa84c4c310af1e5442b55078b7e05a40f05505879e1b4c0fd550387b605d40ee55018b5253fe2c194ef29fb488c2e554fb81ae075ca7cc7c90b9953de2e680f529eb1eb443b54f3810a03e2a78c62f263e109c05f81ce84d31e640eb426584d20d7c13254ef874602bc0e254ed8b5616b4610517187ae1df280bd171202e111c8bb51ada35a19aaa75c3bb0ec1537626a84ec83b30f440ec54ab8b4652aaa56c5a329b923361cb94ac85af233416b54e98c620842a6fc5a329bd539e097934ea9830ecca60487d8afe48f443e54e589aa2172a71c697236153862cb91e4a9bf04b4a6ec3bb07d5536e1dd9211094a0522a6cc6d3051952f62ca94bca9af196411654d5814e071aa69c24b119d534626f8106a99f0f5415551b18b720f4406b91b0a99b0ebc3b99434a9970ebc91454c987520d441fb549b80de08aa297c52f25160c92462d49b1189531e36694c587a216e43b754c3826200928d8c6cb236251e2a60c12d038d52fe316820c8fef0a343fb84c4a8e70424a3954258c52509435b54bd8ee648a2a5dc58b0ea907668db81d88feb1fd414654b980e608aa3f5c39d056a0ccc0fc82cf0fd609a2a5bc62d04151fd63e887f4a96b0ea4a1a54b3875a0fdaa58c7f1051952be318862d0ec952b6125826685a307e416854ab877648a2a54d1b328f1529e2c5887c8ffb0eec0e547eb8ffa1faaa52c70728b1528e08484eaa94311d4247549f878a527636585b5241d526e42684eca933088c97154978f12218aa4ac3c50ed9524e19e92aca8f316d4a3c549187421c1c3a9485990b21472a34d20f0dc6156ca34889aa91f16dc1e8947887c70cf41f1548d8d9a1dbaa45c2b905ed52263158426a90f0f8ca42c79b0ea9520e2ca8760a903165c8d183eb008a02dc08f8024a8b30e84a2c8752a8ff1954116547d8b2e0faaa3dc4db020d51e6365876ea8ef48442d1827d245151d609682f6a8e71bf417b547188ea1312a37c13505ed51b6366920ea8d721142e2520fa41e1dbaa34c835091d519e92684c4a8cb16f48ef546387a21db48db81d68ee3036c2db87450da6131442088470f2a1e1c3e988d503b214543b852a1a5421c82a30c6d30edd517e2db8159085a493c0ec545d8e5a3932a2dc10f0385516646682d2a8af1dbc42184c4a8ab156c247545382760faaa28c69d1789513e42684e889ef13dc2bc544d8b2e4e52a25c72d0ed94fee9fd84888fef1fdc423544990721f0a42cc85911ad202e40588c8a88f18c41055445918e20e4247544380960822a20c14b0e4a0c9aa1fc795098550f6313820aa877165c90e54398b2e0732a1bc07524a150d61e9834f07ed50ce3d487cea863189ca17c04104190d1e9f982c9068d4f1e07e819d008a4f1a8e4c06d239150b6323821c86e713541b9542b81fe0b0a9b0c06d26c2061a9cec4e7273950a63ca885e8ff31fe416954278c7a19b2a12c5fd0e41508e023820ca843114c213541f87de0e42a03c633280d507631392b2a7f3012c9fc541b8b7e471a37bc6f705854f66319804f27b15066025863105e2083aa0bc8530a3150560248422a733114c9cc5413805606448f654118c66013c214540f805e0222a06c5fd0bda1c82a05c52b08a64a2aa04c2eb041d501e0278426a80b124c24f94038a4a14842bc53298f424ca2a00c287096d4ffe2829286a63f013498f48bd809222f29fec48f27f720e442f53f98c4e4fde174820ea7e70b249f953f58c3e4aa29f9c61d03f94fc623b8682a7df0ae41934803888619d21a3c803068d4fb6320821ca7d711a433a53e9a7ce08bc2f5820f041a0b64135829707220c4411553e784e60b9410447df84d60e42048c06901210d163ef8344a7cb00e416381fca7c7017c1809348a7c3213443053cba796220a9efc5eb2491058e0b18106a7bb189c10653db90461e3c0fe4349858e4a7c4018348a7b3208493c820f23d208329ebc633041d4f56319820ca7a709d4106419f80ce067c04553d1808208229e7d29f0c2622aa9e6c06901154f2e92a81fca79311f426653c78a0e05129e2c12d076616841f553c38c2619b29e0c1a5011512de31e823f043912c62588563096d13e628084f8a4a7196492953bf8b921e1c43653bd85720bca443c65924f1219e3998867110d4eee44186668a17142c21453b9813a096a9dbd2130ccd4ed6271854aa767483495953b18c924cd29d7c5a127294eb614282aaa7570fd4158475d8b2a1d729d4c7ab0b9d4e9e18781828643017c19053a58c2219b29d1c59309594e8623e840ea73f) (q (ReplayFast.packedGroup 6 0x585e10a90d2ac2b1fb43e156138dd61e2ab08d1c70136575ab07c71b05ed583609281370049582e6df83391631582641c94a0ac0f1efc1f355b58b161a74ada560582ee0782b01c0d5187d580623c95d6a69b17ac9a655ff9cb23434acf8bbcabfb0374012478b8f164e72afdc2f505ee57e6025820cabef161c8e247bb8f762052afaccd906722ad267bc69719ed57ce25a8461096557c615d80248feb4e041e687f4abdf16840e755ed9dce0beaa29c5a10766514c43983eb10d21af4af5c125004957a68cd8bbc8f071e0c40a55e387d6578c0e655e781ae30229eec04727b9579602392e6abc7011406455e1839a0fac02292d8a0b71efc1f45059a0b2419412282391f92571c82d55dfa3b6182400f80e4abbb0af41c84e1581aa075a5d5cbab2ace385208ec5ef0bd61cf2002c0050239576e06c80d717e1576665280811631575e0f091c700da0392aeac08b08e1574e1d882d90fbd57460248428ab9f006c0c155cd8b42444425281ccab97133c88855c9894a133aae3c06904555716050825aab87035c2db81d6ab8343ec7b790d0ab7f0b641c855bd8b0e1a5c3aa55bb8276073aadcc2d90505561e2ce9586ab6f16ccad755b581665282acac69d2b29095612a93f0ab6716cc0eb55b18b6e56be06b91beab5b033c8e355abab3e2f02467c39b294e233c46583672b53205c1f355a787b60e429e9c04727a556961d99452ab4705642d981d48dcf1a5437394bb8d2a52eaad0c58f29dd567e40c858f241653baacec34307d1566e34b9120ab330e1c14155978506094415755958166099aa9ac3b307d5548e059869aa8bf0f24a2f546d879e51b2941c745250553ee2d494faa8930e8ca2446bd80161af2a78c62f29e152361e7948ca3df169c8f748078c6e201a9aec60f2a69187630e935caa0b16d4a8254778b66548aa31c5b928c551d61d99474a8b70ee4a3b5401873e516a9d3c05728011d1e08193a68de31d1c3784099836a0262127c1eb049d4c260c69308aa3f0e8ca8f55858b725612a25c3cb289555b61d3956ca7eb00ec9fa542d80c650b2a90c6312a4152462c39490a73b00e49ce54538b3a514a929c52d24a54e660269398a81701d4a055307880a4c1a44fc061113d564e1eb929a90e706dc4394869837221a2ac8c3ad03950a0631682808def0b8c37b450b8c5e142a9eac04f27a952f61d794bca9d7168ca75528b80ee4a2a974c04f25d1563ea479281233156361eb9506ab1715fc2e5551f8b1a547aac4c1cd2a360322ac3c3eb039a026c92041398272073aac2c3d10ed951ce1d3858f0f5647040e1947323c1560e2c38111074e070aa25c5b128951a3e34c868ea9e310842d094f0ab031624a77557f8b7246ec8d981d5060a1db2ab3c58d2acd55f62d585c8a9030edca40557b8aca073a93dc5a724f51d8e3b181d4aaf30cdc1f4557783ae50cc07b55758766072a003c0970062001aab9c5b302aa0752ab8c5c925021db2ab7c16707b60c8aab6c58f038913ee02684fb291155ae26884aeaad31ac40a4556781620712ab2c72d1c050a0602382810421129e24c84a70af11b5633c86d4aa1316bc26a95090a35558e016861323d91bde07f86f6896f015c25b450b809a142a403c60d100d557e01d861f0825556603380fd0336060aaabc15502ae3032a9dc6530dad54c62ee8774a7cb3a8c0768eb8a6bb0b340fe53258c5654ea964d32724914a9e12e887ea54b0c0410f40eb80da03aa7b7c61f00763dba90dc03b0c3e4a9a8edc01925913dbe954921b254d3d667ac8191254a1f6a7acc61f27c905763ea87b302b93d568ed887e9e9b18449544f4188a254c279dc4511e753cfe91e87549e77128492c4ee7808e557a749cefb046e3bfa747c04f2a9d3a1e2b98f1e9cff22a43864b0996123d047b74b099d0e558c7494573aaae15dc2b385731dce39fc316954f04ee011c02784af16123a0caa08e8e9d073d347498e83047a3a1a747c5731cfe553c02395571d1d39fe77395571cfe3cec7439563266e3a4a79dd5571dce39fc79d93371edd3ceeaab8ee71cfe4cdc7a04e7f9e7639fc74182351d0d3b9e2b995571eaa3cfc31086710c9e3b9c73d4f558aee0dec2b3862d2a9e09dc0239521009e12bc9d587610d713cfeab38e7a9dcf431c11b8f5496134d74aac48b3809a4c923c5c78b116515ceaab8e7b0376159c2b981b91e7e18b4aa7827700960024027820b05623d64a90834b06a214347848f291da205f42738ee703162c227acd3eb1e06091c78d4f4d9eb2559279fd3eb2acd3cee79f824104763cea79fcf4d046e3cfaab3cefb048a3c6a7b7cf6f048a3cfa7a0c2471e8155967b7823f1e993d66123823b1eb1558e12182471cfd3d0674982411e8155860cd808aaabf18b4140820caaaf5584aab93371dfd555eaab8f03046a557aab0d5571e063c6c121955eaaaf06acaab555f9df65576020954eaab711bc33a55598c421adaa9ec1bb037a54f2aabd5511e29555677d95539dfe08e478d555188d6024aaa7c277297d502631894088faf1f5c94f55398c5e54e2aa6c0450189552e2818720aa9300f4063554185325502aa3c313045555162a2853b0871550e2dc81d6aa8306f40dc806f01d554fe2c783a70ea949de8de83e49d8701dc93b4eab8fda204a747cec31d5603b47475325837606dc9924007800e) (ReplayFast.packedGroup 6 0x515e2da94568f9f311410183b10f9e1df4ab447cfa0b2080c3e7965695fb0e645d581c32ace044457e54dd8b46484413e8764a9af0f24abb53e5846e434a9bac203055d22164478884a60b16241cc929d8222070a923c23921a508a63898025045205d4b5c50598406415e7558dee9f8f05aca4c47cfaca637ba101c2a5194a080c1a58c4507da0fd43e78fc7293608ac997807303ba415c13b9058a0af080c1f6834b1f8e526c115807303ba31141fa87cf265e0ec43af82eb20b13f1e10183ed2c053c0e08894dc84070a941014ae18bf217fc36b420384063292144c3d707ed080e1448c450e920ec410181b907ae3c0c82b8ae105723f1c1c896a121a609acb548fe095c32b146a88fe101022c745708b17042a1b34b6190d2a0af414cb388067070e22ec0458201007e5942781d68304052b1682b8dbe84070a2462287490762491c1f78ac50572080cb4a930525fa09ac13a83912a824f9473d420385720ec419296b92ce2080c781929d1fc209e4076902c84075a7c101969c958b4dd4109822d28fe535ca4d822b2b8e193c0398ac4a48f0ec41fb8c45051221d41bf83d3248e48e4a6b822b2b8e4c1403992fd04ee532c2b0855f0a62152ab12ce612c6a3102144c28907ae3294b128dbf05723f1cab75625aa0e354410a8e5905fe1cec7308e4b0d9a1cb486d947f22451f3e1d887170d5a1d7a144d6252d8a0fbcb538c411cc20ae4622874907620f44b1a82132d8e035470a96910f9e0e443f98288ad8f03a46a756c5ac4a0ec4a1a8dbea60b193c9825625ac4a3102b61d47f21d159861bf83f6ac4b3294b128e60ac6b16e41e882b9064a5ae4392814b2c6958961e48e591aa20854b12564d81620702622d64d2cc231141ea8deeac7758ec3de56c18ad602dc05256bf874e559ab5ed57f117d31e61d388c0988b59346f7966107da59841eb83d307de31e4b5e822d2936571c3278c44ad7b59841e983d72d4e31e41f790dd042a3542b46c56d03c9579e3d495e6acc35984b4655e781ae03da8dcc5652a6936f66048dbd2bce46e2b5dc3cb295140562229014acc30a94b3056b985720c8ab5bc0811cf55ad60f0806d238d5ace04588bb007e071ab58c8bf2d5f46cca2556a58ad20782aedd2db03b94c1633883b12bb5080e1019304ad3700f40465661ad365984b268def06960fd4115949b00e60774b344ffb9ff64012abdc3b12ba609d4174957aacc33294b4d964d2c0637bab0cc06501c2002c45c560387ea3cdc1fa90dd1e72574c8688239046e446c7f8867508da4442aedc2030c460bd2842cf7d1f62091c7504fc785723f1c19381dd1f97196403792789f8f06e415c83b102ce05d4b38927125fa09ac1c88e7d1e0a091c78e4c45abb63f2a562cc45158a3494040833b1fc13116b528fc72c0603546228a8f0d9a0cec8744fc79f8e5864182906a9f973f2c842824720ed410eb309042a48f36fc82b8c4121a60854562808102a63f848558067248e59c2b56c06525b54dd69ba96a7ad4a34929bad6a7158a2fc4040833b02a642ac7f0930f26e95a9eb5383c721a60cec58b8a8f2d022c72b55c4e10af15aa611b90c4ad4f0854b5256338b660f44a2581592c655a966de8c091b825a8e1e69680ad435a7c13583911cfa08ec780569fad3e090411d90c2ad3f3f7c11a8fdcad3b5a7411e823b1fd15a7686b82471fbd31e66308ca318f22f5465483c72d015a6eb4683b12d331dd41fb42df85be0e4282bc33b1631414e0ee823180ca08c27e3cfc720a6091c82b56718762019cb38808aad2f090c861569587624f34b38c2012ce15a4e10a833b1ff95a46aa08eb8ad1f01bc0399050ad1b59346f7568b80ce060ab12c0d51c2a1b34b1287cead1301cc3d7529d9e0641741c8806d25395a1e0068182910f01a4443568580d22082b41c3d707620fdab40c6cd1c2a46dca62567fab52232ab3ec5b1291959ee1ee91e6acf30f9c40691b328c156ee2ce95baacef16e494a537f90f24dfa7fdcffb0472407ab3ac3bf06720f92b39c0d70b6e55dab38c03f05e559be0c182bb01fa0bca5c1ca7706722e0ab36c39b0ea559ae0739669abb641b2b29cb190686329239fc73f1e713aae7559652accf20341f45653aca60ac282cd5db20b159963be90eeaca75934730877d076a55a41e28bbd0732594c1f356638aee1a0aaccc3b12b320bcab30c0ed2021597e3428266ac93570c06b96229d5704b4b2494ad1cbd233675588ccacbb3a1c7518b4b0162323ab03d6072acd596e71d87ab2b0159668f88142acaf133c871565187625942ad6d5ad01e90a261248288acab02c48ce5653901e1eacb23565185061d6417c564f81aa46fab26d6491cbd592e1cc9566ac9339841cd91a91cb151862da9460ac8f2ef4ab38e24ac8b068c0f05643a37659061e195c2987f30fc5f255abab56397261fcc3f2b3e2ce2b1fc39b2b6158f6406963ba376570ab1ccdbd2b3e2e0ab1bc257072158d6ac29633a36e0752a20d58528820752b18c5610ade12d2b17c1f52be158b679b8f3923d158ae243915aac5315ec8f24e158b7238523c1c78301ed21960b28864ac4f019404756258fe60a3ab01d6031a9d57be06195eeac471f9c3e7562182be51eab0fc1bb0576479aafec0df2bf95876100813105f1586ea53880b2b6956ce06a83cd2b65586682e949b21a5)))) (q (q (ReplayFast.packedGroup 6 0xac2171c20305620d14101965317061d241da814905720f6417183f70c82167caff87190eb21c2c0dd8577096a4f5496082f28e170ae42cf95ff0e321d241da83d905c647f495e8391052e0a4c19296b92bee003400495f50e6a05fc8e3856b096612d420d84d08c832e0c1da965302920f64101874905720b8c40443458406594c5c18749076a052415c83d905c6368ca1a968d068a167caff87590c8206f40dd85771d4612d45e08b3908064f54b1a82f303e2088ca6146419706052415c9653076a5a341ec8749052e58921a2c1490406594c5c18749076a0ae41ec82e31b460f7c0c482ff050a0b14af48b911d460e4414b829505265ae48159037204637b402e86411f8a088411d834485c70b8c06281bd2a990b8e023804505e505265c1814929be36f45c181492ca61c2c1ee82dd07ea2e0cb29870b07ba052416e83b529be302490894ad0b4606e43a482032cae37c47f090e3094a1d9417182f120ba0a5c9f290c485bb0ed417683f682931c3c0a4820305ba3064b5496369013080caf490de8e1f05241018c3f05ba30240a482030e1d0b76b29870b07ba541c39d814904065aa4b6f90388293052482b8c191706080c065859f2ca61c2c1ee81b9076a1d243be87612cca0b741c88257052603148e381dd001a00244045057a0ae0526ade83f504062e0c06583b50292129488855bdab7a302410196952bb23f82aded65317061c2c1ee82032a0e0d44ade965aadbf36fcb5bce612d431cb4725565b9a1a2ef4b2d8e60ab7b1c6409a95bd2539596e6df96a12cb62342b50d44b1c9558de1ac902ca1bf133c8184dbd983236f282ec3b50e920a1416282e305e21d6414b8391218a439c8698293052a186482e90e900ba190410e87e124aa07f401d90e30946437a6dec77d05da43ba61fd6a92d6d1c3e68696a120591c2e6de8c3e8bc31c3c2f0870a9b7b080c5c194df1b7a3104b5496d2aa9b58dcaa656bda07e401c0769072ad0f0f14a3c560bab565a1c06455ff876a58e43b255f7a5325b5aafac3b500221c4c17b804b05e95536aa69422ab7b3b9c17c55ab80260024064557f803e004406255438b720f440ea529d876a1c64673c59b0ec932561e895429707397c67396531706080c6d183a906a21dd468683a52bfe56946f88b191fe24a740408697192a32a26f8c3dd1be1535e2cc84b50ade1432673c20319ce0ac2755d50d053255ba6f8d6b301be3aaa64acdf119293aae03381dc9be31b2cafb4ded83363776b6b804105e52e0e72f8b831b45374e22193f497070ea45c1834b2ca60f64b4c4b839706368e10182b097072e0c1a88c3fabb2535a60cd60b1bdd30265628ca49723032caf4902c970730fc6738b831812306454783391ba52e0e6738c3f0ef643bc5c1960b1b452e0e10195f5170656945c88df106722c725c8c3c9074a55fc40688bf04323774ade8dec970757d4ad583c92afe1ef4ad08b831721374e3bc90ee9b7b36f46e04ce7aca633661d483d52d3130fe1018c3f278a33647558ce71b4630646f88dd307921de487796bd294d3366b2983d50eea532261fc20319b230fab46c1b907b2059cab782992d1a0a5a802c23d2009388e34e8e22adbb095c05c9312ad8f0efc1f05469819e51a294ecb170102328a66cccd92d8e4a745e096d2a53b0e9494e94e3177556aead58d10adb70e6c8d454d79b7e31042db80d729ad1d5e34b8756adb3475c3b756d785e6594410656d58c5a1ad295ec74d25795b4e06b96232d914a7694e95a0ada3188433896cf8bea1ad2b66c17502de0092b65c46909a15b261e495c2860f0f2c2dc9585060e0752aeec74b2bb95b1e68880e91a153f7e7f48fdf04723f72b62c00901c95b0e005808a85db0bb4a7556b787ea40eab54cd0d2d4302bc5de5695917600f400980c4ad23019c45d5683819e4162466c8cd2cb959c63d594eeabeb57d4673565d872e0f9aaf5c7cd0f6e065250ad5a5076606dc2d093c510e61af4af595349423284450a8024a8475944a1182f2aca7080c6a88d0d2a0a3982a20c5b907a246ec8d99440aca30bcc31882f68f5b1eb407c563b879e036436985b508ea1fda3abc3a504ce4bb43ab55a78572569a7f9c24b1fe558e617a862d2bf55856053921ea86751d41bf94c881df50cc0775541807e0502a6cd61504cd08661e283e6842f086410b949682fb01b40be54698b7e07929bac3cf01b25362968c3d7238d4ace3e087b7032541662df817903c9400632b87389ffb0f1c1e78dc09fe71b3c3fa47c58f8a235a66cd63919b130fe61f8c429f973f2c1934ed19a1e02bc5df4bc1978202bc6884be59ffa3fcc121900096732f940578b38988b1f0c3f6826495fb5a747f090d3047e43923e7c14b03291d8e06c80f485db0bb4a5647178efa21d2269c4d322211a8e2d9876284370f3c36694688407080c62287490f9e178c10d86850d6209f4157965d23d2415c1ac45e3876252b417694dc84371f3c1978203188a1d243a783b104ba0b149ba828504a241641ac82ff23d2159c78f876505da1c6438b82eb1da20a0c77d8619006e07fc3ea87d923b2223caa083e9101e1eac57e847d0d46178c33c8f2305364acc77f955304352bf69688afd007a2d2cb5b8a76aa832bbcaa08b90a53b0f24b1d4bab8b124a7257ec39915fa16245d5560387b20d62aa0c1111bb9) (ReplayFast.packedGroup 6 0x12ae25595d0a8d751ac46b572f8b565cb61e2928cae57173424883e8ae53121c818572782020502b92c5a30ec95c8e1e29282ab7702841c842bb801a0aec09496d6a73f0eccadd44db89b64e7ab90c083032d569e0dc95a6ae3f58341f5571d8092109ab8dc4090c0617e439c8530ae330e640e24d398afe15f469c5717a9fe2cc210cc39b04311aee31686ba82c7137c0b15715a1c6441c1238fe6ae27496421092870c5e0be2b88c5a32422026cac4570fa45e0bd2b86c6230c4e0bd2b85c625084d5c262c0857d1bc55c1e3968de8ae0b46f4b2e570387320e5c5af5701973202c46ec56ff8b0615fc2be8b9eadfb160c2be8b46adf70ed43898764aae316acab856f9860631f2b7bc3b3026e01240e356ababba1c6a15ec2bb07160af4b55562b877e4a32a17c5ad0f32074a9cfc2bb273d13fe316942e82c70aec0b142298452431227bc4ff09ed2ebe2c085830afa2eba8b0d62b22c15bd66eb8ceb2a3e2e52b79c39907362f22b78c50b05e95bbe3158420aba318acae8437f86fe0dd417d56e1983a5b845ec56ed82620142adfc399072e0e6c5b05145a0c640c40768fe6a26f01ac897c041011d40262d6879903a93fd617295be96fb334ca7f8b7c97cb40248968ff5047209145f2512da012091c11e8be49feb3fd411f912ca01344bc804823504822f92804d145046e4022897d137225e08ec7fb56eb8a5a0782b74c5f709c15b9e036806f2d7130b62c0857f18595b961d981b72be347f4af88390adc717dc2f5871aacff0e6cb3f966cadc30cdc60656d9879a54a270cc5810afe15f470c56c58b5a0f0c134560faca2583ab61c8450b995aa6041844c8f071e0c1f456a78b4e1462ae7c0132b9d5a8630185f10e415a769ea94b725f212c2b48d48d240a52eab46c16b04460ca2b41d2f92886071ab2cc1b72cb159ae0e58720acb3168cb2c56698c621c727acc02f1eb1476e2ce81cca0ef57dc8ed8608863701b40bf417d86360e4200dc01b02f91bee05e812b038d0c6e18d86faa087410c83b4fd18e0e046c7e8565780ca5b0c071561980165b12b02c00b0012038a070c0410115006e00d801501c157be11a90c6a3b7476c00f80e0abb307d4010801702fe0cb2a3bc3c32c911bee08186fb05854bee2679046a55b16d406c9656a41352b408f96832a190a86150832ca39f1c9490450578b4204acb4648c38fd2230a829c39b066252443cd92ac9bdf029c10d4b91a39e0a2a08bc159022d1d7e2df96048e170edcaf742f183f20bc2189c3131cc10bc634b82f0862704946c883131bde0e5438541398b3a0edc05e813886271d7c152875f07560c4c5c895d91cb12e461eb947707ed0c4e3af831328b655a41d582a520ae414c5c85057824a0f5c1448357177a35441cf905686271d7c15283131cb21d7c1d592fb28ee57666a896a3188151de1a783d728ee36fa97dcca507ee50d487783d706665a9a829d6192cd10c4e3af82a52cd632943af83ab024a0f5c1fb8313172357647f8431386ae414c189819f21ba00fc02092fb21a208e45c8557781aa55da70ac3cf1c2949369269470ac2f0cccb0b475f8ebe533e1ef82b09813511ca5b92f925d2510ca6b475f98121d7c6f794cf1a192e465c8911aab3707e486854cf824a32940fc9691014e02cc90f8e249da3533c1fb475f85623434b4e8ca5024a07e476883af21a2511ca5b875e9da332940fc812521a25a44a5b959b1da15a7665281251776342c05781f92d2340ec97c90d085a7029c9084267a05a4be4862424d872a0b4a055c24d0156099ab46c0bf03915a0ea8d95fcaccb0e541f3565b87361d5237cc6570df158062b59600acaf1b4ca385653866a0b4ab23c00b00360512b1dc5c10af1388ea56951b0289343e67b8e271a1e1a6472d4cf79c461a5467b4e239c46342aab4c3b92ad158de19f905b280158d62a184d0ac4b0ee41c855bd8b3212d4ade84b2ac0f18b435955f7803a005c07055e98036005407255bd882e134290bd217280120261d38808ab470f14b6c5477a8ee5536a83873aa9875a846df5477aa0e5a848955459873246a236bc5fb0c021b5a9f2c7070b0e0454a2c42d58dfa0b529ebc3992c0d491e5c1920b2921475619f923b2801417644286a0a0b30c2c8ea4c3fa0b230fc6aa50598da61b2c6a750579cb23894b2380b10f7a1f0c8d987a92cfa03d4b418e4aa0471a5410d4fcb82ae045a7e2c2bf064d36f68dd91b3192a53140678dbc8f2f1e5c1f44ded81ae51da6dec6bf0545368e2c694a0988b19343044c3f8d9e397260cc6cf098930260928d9097ab0f6c82c48c1849658ea185c3a71181045e1e5872d0616512a085c10b022e1e325e0d50d02ce3f2cab7428f8c4e083a145c28f06ce0a2a5c8c6230ce217dc38e48c18f56470446082cb23c12e0e1cf85890236070a59cc03f027d2026b5f920b29751cd61e495a28e1f0f2ca3c470b9cb237bc8d48e608c83040c16142f1815e3114ad042e3809e4f5a101c00d002a022a0a4c01d001e031a092c20302920d141018b8305c6594c0a48125056108a692390e4824b52b415c85a32bfe0bc41da83d90e9206dc1c882572b12049495e91fd2a364844a6f82dd052e5ae4114905d218a434c11b96911fc108a6b5c82b9064a291c38980250452192c033969d17aa58d465442e38292080c17183458696)) (q (ReplayFast.packedGroup 6 0x12ca002c661188a10dc7c18633088622f475780292ee6194c7d58f3b1f5219e40f795d11eb607a42b684050aca1d342ba838f0df23ebca0384e30c6a0b8c162977b0a063b747d686eb0e1a229445688790f62020c0024661886e110c330843b0cca091c11f866324863d42331c40508561d342ba838f0ada15940f7804f27aa18cc171977324b2501c12e95d10df20b14329847d09c65e0c7a78f651ec250249a08f6311221bac73f452980ee54b221dc40508561d342ba838f0ada15940f7852927aa18cc171977324b2501c12e95d10df20b1431a865308fa138c33186d11f3e3eec2818fb90dd61c3445291d9262e10ec77a46d1aee618d43a486d12a5e3a3c7ce95311f6d1b4692c847d27aa09744418881111a476436886a18cf21b8435046d18da2219e7478f9c8da315b420281ef0aca1d342ba838f0c661be479d911f262e10ec7794663af063d8433c86e120ba54ba294cf810cc63e244588f5126aa01dc94582ff26f2143c2948f871f1618dc36886eb10cd22c631e80572f023e1c368888123b24d2417f843b20023bb41848f8a8da354bcbc64663880a10ac3a68575071e15b41c28565071607bc31896692ba21be4bc583251ed25be47a84661886e10ac221860d2f1a501c28197908bcf311474a85e70cc6198465545e79d2222c42f384371d165dcc3298e9903de18ccae88e850886501c271863505c60b146228e950da22244446977f1152220c334823d0e1a3a241758e9a916307bc21b8e8b0c66574474297730ca63a642b684050aca1d342ba838f0df23a740f48443280e138cbb9863505c60b142818e9b0dd61c3445288790cf23a3c74b46d1aee6194c74c925908fa4f5412e8c451d2a3cec74b977f268110de202874d071a15d43a5838f0ada0e142b2838b03de0fec762861108964f7cae886f90c1218d432988b100a601d4038806b086e39e419682a31cea3a1474e8e9906120a1c0f48d231a5208843688727259522c6762844b03de4f7cae88443226e3a140f4874b0e9a101430486531d3215b42b28575071e1be474e8e910c6a18441fd8385071610ec9288e79065a143c184977f18f608f474496691d361bac39988b110f619e4bbe8e96a7bf3b1422584431feb18c431685eb0c220fec17e93df00a601d403b806b1cf23a1474b8e9b1cea18f4bc08e990cf20a1c7fa97971d393fd60f486eb061217a4778c7e504413b166228ec51d2a110c89b4c4583de189c6224ec587f6110c7cd95272cd25e5c7d68faf0c361bac21d8ef100aa5e7c9aa8f5b06121914bc08ec500e24944205838d0aea0e142b2977d099a134425a853b008e09d49738ff506ad3b167628f5b03d20e341c28fab05460a1c1108d290fc21b4443d579faf2e0e141c592430659549e221843b1ee20e141c58ef12a4e3d6c1918301047631f2a93d3552a4e4a2aa07c055031e503aae8c74d0e961014ae85739a80e1414b9c579d8a5a5e6e3a586590e6d5e5e3a59796a0031d2c8005799888a4e72bcbc6572f2b14a439b57938c22112c99c57918c1a183c7da8fa11e763e52b34c74b0e9259a2909d213284d59a61759668af1f1d2c39b87390a1e0bfc3f141d98b7207623f1c7e30c8d39be2968736988b1d343a58405188906d623e804704ea4b620d9c1b3036a39bc0f48788af1b5df47c2578b8e9a15d41c7856d0aca3e2c7bf84050df1207640e9338af130a7c36e488b91164ceabc3c48725515e16bbe8f20af073d5c7a88f531e763d72bbec74d0e925df2bc0c74d2a755dfe3a687490dc23a5cbbec2772da9503e225940eaa5f1834a97577b8c664e62bbcc52b286d5dde7b580631e9d5dd62f58736aee71d343a581ef080618cc30457718c22183c7c45751875e5d42897c069225d5dbe34a91b8aedb0eb40e353898b324e2428642a987ea0aa2bb5c2e925f15da67ef8245047e430abb3c6cd250509a606a8268aecb0f0c2d6928c9fe7036c7f95763874a1a5c8dc42698b5a1604134576181ae5b12bafc11118f25d76911927aa74316f41eb81e0a563187c95844cb8a8e132c27193a0a6a7019c01f9352900320043d1575b80ca02329eec27527a94b1613a93dc8c8f191c962568585fe5a12869d0c521a608dc7f041ff807607fa7ffc2351ffd5d662d685cb25025612babc28907560aaa898d73126953fe68988ff9201608d48015131aeae090411d9130aeaf44e411b9146a5634ac420a4a9f990e020c54f5755a6ca171a3afc3d70ebd5d4e0a983c920115d463b98760ae9f165c0e755b987620e1cadc574d8b1e171491091e0a66731e499981d49f970ad47e5546f85720d34a37574b8d964664ba4c6e3113a21c29f8c64d08711a9635293f08e2b1aac38a8764a8cf036ca3348c5a9221c1c4625747873e070aba2c209041600242f58820ae87205c1f454dd87725372b26c58d2c9950ce1a89432aac70914ab146bd836e1af2b10c1232c4151861e794608c3b00dc30e551d873e54723b8c3d10ee146e62c08f3e8a5f01d42974ff5836e0ba48dc8ff4ae6714acb995741878a0f041df8d28ae7f0e943a9573d8b5616b45ed556586ea0c9a602cc05289630826d5d5651b55058e0908162ae3b1894b8e573b8b5616b42d38c3cae73140c17b56d981aa5b62b9bd20b294d5cd61e19572a5c301cc970573380ea10fab98c01300120312ae8c65b0c11) (q (ReplayFast.packedGroup 6 0x10dc0028ee7008e4be47ce820d058a18c47d0806105d23b6c273939d033e207c45485e10d2a1a5c67c406180023e3c6228f9b008e08343188fa10bd63b9c7ce8f810c220fec21b80050e920184657874b0bca5e547d145e5a6ba1bac31c88810bca31444b0868b10f11796346869d12d221e20cfc611273a1e2c91385e527750186023820d25f20df41c58f6d2ca2091c748819f00c11ce613a8eac8003000478c4729904a47641fe81e90f46191c394872d10f232cc3458c928ddb016439c45718e9a1d24b0344cb991214fc65242218a7e1dd47d3419f825a032a031c0352f0d018613a818480731b2c7d94001915a0004031819f000a00e4235866104423a847be860f0c764d8c44188811112489c4128fc100c23e32110c661007211ac0318803210906ce25c885c80c301643d083fd0e82503c030802f1cda5e740d94039915a00040cf80050e821d2479c85dd1c0e3844707860f0c760ff42c085ab0b8a21ac43691b323821db43b5835d06d21d5433c8807110212e442e86ed140a21e2000c063033e200c002874b070a1d241c580011f063dc47d68faf0c62506476e871b0072138cbbe8fa90c2e104c40d88250442132c7ad823b0c8e3a54287880089971d24318874b0e3600143a681ef0cb25e6c2b886090a6e14d40c888f4844300044018fad0c625df47d48f830aea15949e98eaf096a121c6484001913e088444188811112489c3d080011e55018631d802f2672503ca9b92a909aa16bc23a858510a900064128063033e00140f78631283201840008f8b1ed23b5c265846b1d16224e02c802b0e73064404444cba3b21d343a58967191a182432c86511ea23e1c369942c80035064318863b000a1d2c3a4871b09c6104cbc98001007210d473b850f08d6132c2a09550844318ec0318005044219b4030d4190c6218ec031819f000a1d2c3a487391ef63da476a80390e36138c209881b104a224c929979b1dd6143c0308434912718ec2158005070a0e2cbbb8f4f086a08fc2878e8910031cec44983228e73091c11e8f010ae3506431880050e9a1d2c3a481ef1a523a7473b92530cb21c6cbcd8e790c1214d429b818d11e908860028f790cda091c11e8e9b1a523d8a031d66900c619847df4063833e3cccb348803000a1d343a585650ae2198474c850d1d2e18ec40087370e72143c29682ff062a292c03182210c8e1b6441582851de1292e7a88ed31dd24e74030938a9003198432c8f670ca259a400288030cc23a642b285710a1a3a5c11082ff0e76143c4008646844359a43308a4b04412006400882694971f84400d2271495088603196692ee218ec33080050f46088411f8eb10cce220c91388011c164e742358e8a900339dc770846b10013ac63678fbc9d2f3e0c76e939d09ce206c8ec88251d6218d432c86511eb63eac03186470a1e3a5c39d4eb18e961cdc39c850f062a191c7ad4e99900600143a588b105d206a4a21860b0bd618b41ab8737062a143caa88e991f063a547d48f5b005e191c413922704ea4aa42438eae9d333a847b3823f2f1d3a5e17f82210da61b3c7214e7f8406051273ac0050ccd34a6235912e833f19840cf489f8c221834bc64893808211ac195419f9126200c7d88fbd1f1a5df47db920d0c22001469493d31d6e121c7a6881b244e2094441889f25d63be473a819f2d123d9a0cfc23d047e3df40cf8ea09ceb1d343a5801100824afc7508e01847e3d9a694c027006a083413a8eb6912722b433088930dc25df47db48939006224c2f588ad0cc2001469496691c1632ac23590849a53190c40180052ee2382c655866708d6220c84292271162292e7df8f8d2f323b8a458c04b27ed22b640188b09127224c0f7874b0e9a18244018f1d14965df44564a4b8dc22942449c8030c5a224c45686e1116319847d848ad8cc23eda449c8030c6218b42f8860b0c8600141be856503de224c7d48f851f6a199c4418881244e2094bcc889f097e3b7c7798ec70096067407e806d004a026c75880350826138c0e69298912719e440186310c16190c1fe8005112619843a48e0b1496399429a8e411f623efc37f937e912718c43058803000a1d2444995311f61224e33c864307fa199c44088251126227c25f8a4b10f21bac77b8ecb00da22b43938e0d0daa32b423582851d3649e411f8f62915b3804a9b846b1d35200e2348802912308ec99d48038c2a1332400c6cf0da638323d8c46d0ce91b463308f98800b200c00246618bba179a30ac5750aca5df496284b48bcf1d243ba44378aea15942578ee70959001678e8005086e3c442248e7c886f00142218041086e179c14786151f22024c03480670cc23bba30ac5e705c60104147843700ca019c0348615088a3c7230ac4430ada0e141c58f831ea23afc776932b0c2a3da2331c02924b1179e2218093000a179c33188031f21198e21b8067000a3bbc03486619ea60194760856d070a0e2c30a81ab1ed518560f2832f047a0c0419180d7179d179e21b8189058a019c03485e7088a198419786d10cc60df41c586151dd91b461be838b1ea218560d386148cc70c0411e88008cc30df41c581ab034e3da430ad31905ed179e4018f1c886f0104221808e800b110c00291370bcd001621b8c45088619847c19259280e3a3c0148fa9000a18542818fac805315d42b28e8f27ba) (ReplayFast.packedGroup 6 0x21b43d584e70c9255b45198a1d014e1782335c4430cc717e42f8866e8ca3112c80a46318e9e17c4301871d0bc3101c20184090b32143425a81090d0a176e2f08c788ae35cdca8f4269879a09a2069c0d30acf10cc52344cb89ca2172219c5711e2a3c64318911087f3035c64a424f87ba0782085c3a905720d2ca3940d38b1e46642ed8a1d09960fe4203840310d621b443888770fe248cc3d591c109ce1ea444e8c792ada4784a9f8109014e018c37e86851036208ca6b84b511b615942b38a2f2b3e1a1c05485a901a61c0437789c112da042c06c86cf051603dc11f86e48217263c1d381af0e86269412782a523d21ffc4f783bf13a9034e30d878b10f2042c36380d30866131a2edc4cb0bb621b4324c7ab238255b4243953e8bb7163c8cc44cb8996176c523858f2ada181e3d58002899702bc26585db0e9e181c2ff85f90be2180c201877f14a2265c15295df135e1b6c06c86cf20f1176e32484cb080617542ed8f0b1e1247c2324c40321e518c62ec85d323e1185e3e0884d09d518561e283e48bcb04944e245e1a41654fa273c7ab238231e427391e08ae3177479b85dd0ba2175c79c91f08997100c87d448586224dc221dc5eb0bea1ada21bc06926ad10ae8ec882527364d22209c6130cd50e3e015823b11221e74376438d8e3251ba1bec3a50d2e16043aa4315875a561a110d4652a990816314875925c9018e30b806283d72f643328c468053329472c86651c0d00162ca9750800721b48cc400180020b8c1be838b000608142309738800700043198403000a1d343a58029257e08840018f9f03d6201c43341eb8006000417182eb1f420884bb980290cb23e8c30786eb058a220c453870d09c607aa001c00100521d34201874b0c664afc3308fbd000a000417182eb009e54cc230866124b211f411093d504ba000a110c0012ee600a43278f1c8053088400082e305d60c5478e802908c219841c6932b1d410e3600082e305d6088418a8f1d00521984230977308160e3432e842b2f22380421d438d80020b8c1758221062a3c7401486611d1e3edc00082e305d6088418a8f1d005219847b38057062a3c7430686bf00021184a0382e3071e0e149ea957b000a1d2411f8c8b191a2d0c2c784cb043e0dce1e592828053000474797730c6a0b8c16280050e923e847ab866300523e747d1860f0dd6119422994111d223e3c271823f0e1a1ca445243158002118c9f5866284430004bb9864b1e3a000474797730ca208143308fbd0002118492c82e305d64f5412e800508fa000e7df8fb70c1e000a102c0010e92198c0148221282107b63968cb083d700a4a08419f80ee1eba001c807110a1a82000c0010006067c0f581ed1f22018474a41ed8c4e3114746846d254607b47c941eb833e5e14000800503d63dfc7c883fb0c2e189c10293f92cd23b647ca939d103619c431a86490c96193c7c98f971ea619e437581e910f10816000838507163dac102864b0c9e3e5c7a9832504765be2102c0011ed6189cbc2874d0e9607bc30482050c4e00047bf861527a625ac2438ea8840b189c000823b1ea620a49e98ec101da3aa20f5c19f188a3c720dac0672ac1067e001819f00021b420cfc19f2f023c920cfc003036a0c5410286372f0a1b84002819f08b23c141238c86833f5e14306800527763a2cbc2860d000a489c0318e73033e4f4a0dac315040a18dcbc286e10c1a00141b988831102489c8ec966903d606d47458e9b00c64e74739838d1ced06d6b3492272f0a183400281b5274e3d447b18063273a3a9c769838d84ea5daa0dad7850d7e489c0da96690c6e18340028437071a07a411f8057096e4d2417f8412871b3d4475e806300e24b6c75341b58c1a00141c68385050a0a8c25b8f5100c600bc75381b51e9910de3068f63086e0a1425b44379f123b2c031807125b63aca209c2850c6e19e480092270c1a104c375897310f5104e7c58ecd00c601c496d8eb486e75e143068e74862b000478842058002018423581ed80821afc002838d0ada0e148979627011e3d4c76082a300ce0a1c0f280d717d507ae32d807724e9067e22c8ff480c3116c89b4003886e000c2b88f9c800701847c080011f1e31147cd8611000a1a340018f6d00023e3c6228f9b00c23e0430880050e9a194c2f286d904ea0a6c7568f572426018a001c0011f1e31147cd819f1f42018412e8f811ce200143a082051eae4d5403b82ff062a3e8c00187af1f3d000e31c86eb0c220fec33c86e1100e1cc444188810ed21d9c446922710f622bc350869f03d6000c0f6873308fe12143a88373082508160008f8f033e3e840308f810bc2081434586308d1b3e7c34688068d1731147cd8611000a1a2c346c883244e018c39c468ba84e08fc748806b278118c62f08c451f36001476d939d244e220c403920d1f3d17866228f9b0c7a07a430883fb080a00143a685750e960e3c2b6856503de1be445886091f463b6c32986eb273a46ac7cf419f80023e3c6228f9b080a3e04002874d0aea1d2c1c7856d0aca07bc31895d10df2182431a86531f3e1b84b348fa31eae18441c2838b1eda0c9411e8303111631d422f8e9080c310dc0308ead0bc2067c7ce45e5848e08f474893871ead17863a687490d75067e7c08749090e38b47c0848719f21a5c715406180023e3c6228f9b1f02))))) (q (q (q (ReplayFast.packedGroup 6 0x29841e2843329f6291a069c1e70c3e00eca4b4023872a0f8a008c0230022034c2a08a4681a729840698749037200442cd91f10b4a101c2fc84098732160cb9640d38812034a2fcc92b08131024008c01114c117c61ed8167069a4fba008c011086624ac5238807080e10161e2919910ee205c445401180460044a6f84332d422384a754011804610cc3b88011004617e42f886030e6e1de438d912b225225ac20282b9069a51d22b3c84d106d1026ad280230be2180c0e58751081106ce2d8874509aa15f42e2886b236621443b6876b0a320da40d940238046159a477c3c329f5198e885866321f9008e00889f714c2008c4958901036e249452d874911de28cc2be957d10d621dc8d9881712fa0e541cb89cd132e465c4ee91e928c226ba4bec92514b623bc519857d2e5d24961e285ab0b022212477c02312560f144be8925139a0e541f28731ad862052011c99b131e0044011858310da1eaca7789a5130e23bc4fd951d13721cc494e81090d6259344f549a58b0621b43d58877102e263c0df8399038604241f489250e62034a4cfc77d2ad1266e2c191989323160cabe849112c1263e480898f022228ca4c7c4070b06181c2e7498ba75221b24bec13b0e6125d61ca833f07c925861cc8614924b004448089f7067e273248ec2411eb1239e2b2856d0bbd2386008877c880f00444fb4403ac8a0a2201ac3d129f255ca008ca61006a00448d28a510866291c2d584070806034c495859f0d62160c25a85cb014e21b436587ab25060d740e2403594a210cc57084cf006922be04080f689cf0f4c273471d869649a22ffc5ab2919007e1e797668033436c891828720d5004600c892b0866291c0088019115e160c470886d0f5621ac8d985ff003e53bc4cf951d12fa160c38e898f28f21cc41ae8109038523862199199148d22be473950111c11da61ae94788e3b2eac1ae83a3132251e44cf470d87462eaa273c34b27dd00661d685ff0b461da42ff85a300320eb43b2870d0866004438e88ae8033006427385fe915f291c2e6886b237629841fc89588bff10cc2ff85f10d6a1dd44b09120914f0f44ab948919ff608dc12291548d771aec86847c18e8e0e4238ec3ad0b7e49cc1f54649ace221b200fc99129de2492008c4330022291c4958a610b56160c2e5886d0f56543c4cb4011886617e42f88671002208342ff83ad003e1c7435a877528663b4444885a10c921f048a0489187d6069448e401fab220eb400c8011003e48442d194df01921294b508764900316aca36466ba47a0df2202ca5b139a1c1c51940199002006433585f90be2101420188910b420eb41f581a70ce211c2400c8a70031198e25f90628033282400c866310010066335801911224d649d7466b8be20044335820d218d19ae3358ae1133622bc8c0897513221b2c4cf49758022007c12f80c9208922be4cd8ae10022007c457898b04be25d24c5cae1080645cc008801f1316121c4bac0c9209122be4cd86e1132225d42ff85f10d6e10cc5238011003e032490888ae933717fc2f886b715c2461c52886cb14c125d62198a4714b628744cb89198b5221f2457c8af144a24642d594fe915f100c4574973a03608dc8a7496d879e1b4c06c945692d72774530872d14791ce61ed81e08813100c204812f0e7125a6368951c92cf0f0cb2e496194a2265c34b8a5a923b06242f884050022441488d8ff123ca0844ab190d08c931924529899b0d32288247ad4eb0a0e52b246dc3c107cd229e2fc85f1080a00640088403114d22be8799729221122b6ba485cc914f19c4aea48a586ba52ea44fc699289122462ff85f1080e100cabf84af0962167c35a488d8786222e1cc83e6910b0e6c9464879ae6a46f4a92486782aa42da42ac58307325d92403c5830afa2472400c4050806200480b84450892404a401c0d720f52006202840322de19448bb47998f325cd23ffc49107c91fd62e3922317551f064ba89cd03f2265a3dfc583233d1e8e1a583f68f3b0f34abb471d8be2180c38e95a50e351e2e23a94448ee310142df81692a2a5c6a3b4c01f2b111d9e12580db0fe9103620690f28ea30eec38e47418776073a39cc59d0a191be61d486f88e6752ec34a88c71072123217bc3b505ed1cc620184090e32166c28647298efa0c4a386c749036e168c8f847018f7e070a37cc2b906960bda377c39b2ce91bb615c834b07a60c8a368d2230b991b1e17d81a905e91aee7f8823721b91aceb4f90d28d3f21b48e094908d1b035c833468b88ea1dc2069c0d314b519ae2f885f90ce119263248a170d3a2642324c6950d2e262a318c3d7283517961ee95068bc3157c1f544f780764ac2273c4a5242110569c58f4c81a7008c49540358d96442a011c43301a6110c20280190022100c335802321e243d4224808f1fc5008e069866b0886006427b8447088a3fa42f090e50046029cab693590f561f1c84a886d119617348f082cb0bc9008e06984f7088a19ac22184471fd21784872874f00460064008801f206600d432493590656023484a90b1031203ec20a886d0b9a179450882c5248e18c4515441589ce0c2c91891c109ce478430d84148c9317fc2f8847d090e1acc88945e1803200440d5808c89ef034c202866b1e22100ca95874f0be2101c30185e10dfa1c6c27b85a52e9a291a2f0ca470b9a) (ReplayFast.packedGroup 6 0xf9c40987a91d1e03d2063c1b90e9207cc0fa81ef0eb21d6c141839107ba0ab2010c1490bba0524007801d018e031435887490b2a1dcc1dc91f91daa17ec2f981f30c0a07d42568577072221e43908eb1004214ec2a28737055e275c339910f12ee1cb44b74021801e00840fa81ef02820bccb0182ae9d6307d4b3d82ae90f307cc3a4800f003a03141dc81f5018e1ac42ca81490ee647e476a84ad0aee0e442fd85f3002e008429f8541253a14cc3378879258e3ac243cc00f002e02342fd924910f219468798651220d3b562e9800f003a031c25185f30042181428184270a72138478a831e9da70a144bc83d7055d3b364f8976713fd3b2e35882829d8f0fbc3be4eb59d6a269e06a9622929f0e641f3880d101e46ec3d581c50aa6160c4a79293134d3b160d183589d83243c49086cd125d27661fa90dc91fb23f419c89d89d7f16d4a4a4989815e02c44c44ebd83e607d47918f2507213a1611c8e848f371e6c1b293e49d6f0ad49f24a038b5a4a524f2c5812cd926ee1cc923b260923c60a5851a8e83168c3a0487993ca23c44dd887914053ad62d692929d670f5c1d791fc9d6316f400b801d270a07841ee80e48ce717ec2f981f1001e005c0f7808f0ce63ab2757d5c312b93ab6bb48fdf21ae08dc86449d783e207cc00b801d0dae038c15183d9127a275c07489e09d531a5c49b4ea781ae03d243ccea7072a0cfc1f2880d236606240f8887912ba25447e585b12cfa24f4a4a89390e4a0f64aec4ea787860f144ae4ea5878a1e6ea48879b12e93a5e0d885b71d2d3a8648680b312290526007801d018a55a40a44e9788ea4ff26dec39f23a925e60db8749077647f247bc77d2451124624883e8868b25c447b834503e2003c0fa81ef003a25e406280c9036e168415883d3075a4e5419191fd036a5a7c782497983e207bc814902b046a40b247bc34511ee3a947518979056123de007801d018a0ac40db81f1001e07cc00b81f503de0f4c1d6834f0722022c77e8f011cfa08dc4b84345868a25c2472c0ed1fe123766de880c88db1b2c52643f1815e029c3a4921123fa24bc1c983af122646a449043e181ae241a1a2c46d07c23a5c1a2834f05610d16059800f002e022c1a2835b07a60fc446e80811cfa39ec8fe48dd814e237490f88f687c3003c00b8ea1126e3a5c1f0808b11ca020473e8e7b12f2533c4c1497987a60fc48fe43e1869a0d3c4bc898307860e54b1e83e09d4307c4007801703ea07bc75090d32ade022a750c3db2a2a17ec0f8860503ea3a840b3873706593a860dc800f002e022c47280811cfa47f41f882b088db003c00b81ef03e25a7c0478ea1001e005c0f781f12d3e023c11a824321ae11b486a4ea1a18608f4864846d218d3a661ec82a29d2f07c4007801703de08a4869808f08da438a748c963015e242a46ec8dd015e2392747c927015e264a5b1c0b301622d8a746ce8d1fae42e40c8908c9d1b3a347e7818f21413a360c6818b200d3a2e07b94f50b951f061eb85bd2d6a4e84ac981b90e920ebca5e877307ee09bc3e041d5a4ee0752744c7430b0e1e1a352c3dd2535131e21684c684b309643524e7782aa4022645c3dd191539d61fc8e738f924662738d4f501ed1a2e0d8868a9cdf0eb42cb94391a520faa736d1c72d6a27ea700c5a714a5366623a8f13277d124624885c89a534e846289592999f0e6ca4283e6998716ac649c57d247a5242646c4d50b8e4d9427647bb83321eec1f24c8b8b7a4a6c00881e0990f57ac0ea4c75a8ce4e0213fc3c52ae109c6138827f0721314604d8045002131169ea84ff09612fae17c93d529ad2d0e82d94ee95c316542de83bb07d650e4a8d929b03c2026c00849978316265a530c07124a1296e25892e9218d294e2be85c8800f31e4003956c94a313542d3851a9497186c1fd921b03fa1c0c34746558caa0a6c242822c948f012425584290c5e1d9251ec67d013e11ea008c01123910c5600883148ebf00443af4a3380225c7a517c0112df528ae008962e944b0044af84a2180225b9250ec0112c19285e00896cc90cb00444324a1580224822508c011142928260089452940b0044afe49fb8022561a4fbc011290105de008817693df004491f471380221c4a4f5c0112481277600892cc8e23004438841438022050a304c0110c110096008802493ab18f402b8613048200b44ea934913ba022419a93cb284d2776309932893ab18f4309824126d127363ba831289b7496423c8493280e0b8c4ea936d09b6273492e49d5a80e496423c849309360b8c87e977909b649740389144939b01ac87e49c5833a14ac22985050a9927060d184612a724d7c24f84930a4d26e6a4484b3084526be2829266934b16042d58f3e8cc33ce43308f18918b161c462499b8086108a4cbc02d00aa02224c7c3312d8d261e4c3898f19861a54665498f8d3a1a5c6bf49879b06333c34c8d9892fb188435a496b8532551a4acd1b328c124ae000823f048a3cf2480c9011a8e1b2c6a649018da61b3c72848e18c961cda192c74b070a0e2c19283230c9639ba445c03f271d06960d2809290f30cfc43c41c182220702403d265237a38523b8c38706f20bca3b6c6b90c5612ba3a8c7490eed180e0fc82648bf342ac7f0818b211d10ce5508c6d067e320a203c00d26190f8ea3091b7270100460088959080e)) (q (ReplayFast.packedGroup 6 0x42d4835968f12d511467509119213a087c3da910f24aa114210ec03121b63a8488c909d0c3a1f543d9821d09b6087e2218449220648949aa928b267e42d210ed09d0c3a49544418ea127864462018cea12232427401890cf0472087c7f780570db6002c004804920721494893861d0faa476410e80ed050a039483545258db6012481c8031219e3a8488c82390a4a087c7f7909d1e5e3ccc4478997221e270485a488f8a063a8488c909d006e1e7c92a887f0066097488f931b22551b6e01890cf0a4a1b6c893862f0a06109c3ecc461221d1b6e75091190472184c84e88ab0c391a86251910e8a4b00c4867825f09b73b1c7f7425f88863a8488c82390426015c2249103221e097c0058009009254b481c84510faa476410e828501ca0062228d09d0c3a00cc8939325223d097e7978f331e82447c228825d04be40e445e84a30bd65054ad5928509fa500c21f44519e82447c75091190472427401b82131e5e3ccc43f87d50fb24764447821d050a136c89180190d42114423e85eb0849136e32986db087217b42928a4280633a8488c8f2f1e6618cc9e990390062110ca0384fd1d8e3fbc224910309b6500c5308ecb81da41aa763c443265500c67509119006208fc7634031809e18cc1068f2f041e24549e990392812449c7509119213a00c4763cfef043f119499540318c1e015c018866d043e220444482ff23b21e8410e808901da0a140c4818b20d642d40ed801a833f18f431b90db033e448a760c243279d3ace92190da9d6303940ed95ba88a3114417e4eaf8a06501a751d243220512fe25f91229d43118c33a4e998c3a449a22bc457011d3a4628283ea9d1f091c7f74e8188d6443a570c00924a129761dd9724948710942138a3d893e124c27a8578903b00bc40e4a338af2500c2e8854894470034004818294335d74a8e4a0987324a324ffc2472825251e02f894684e3000413849f380024f620e0c589038127c60dc967a8d43183435049e7866a3f2a4ebc6372a5d06d601f81b492f325e4570471d87a61c721c6c3b507191c562cf871483ff187c0ff449d893a28f212ac6a904a9116e22d937a935300047a249a180023d224c4c0011d01260e0008f4292df00047a5421783d2085a4a8c7492cb1253e9e28a08928f08f49524941ab9e582a466c3c1119924be1d98a32857b0e2415e400f801e57d2490c3a52b29245600095d2922700049f44911865e44b2486ccab01d232c2485c3bb23f21ac4061870b2832565a483d1bb07f123f61dd95cd2955211e2c08cae8fef0f042a98557098a1fdc423835f2b511ffe3ff85c890f31d24b12434593e60e6c1a2446d8dc2333a1a2c1ef21a207c486e85fb0be619c488d8239235225da143d1a5055907d630085fb25a9045e15a811683e726a436589b282931b3410a9156804347dc86d4017804225e41dd80171d8e0522010c2870e9207cc0fa846d004206e41ee839107260d144898921235224ba1a2c28703e61d24236802107ba07d40dc839107720d141c9896f0b0625444a3858311fa1b5e1df83e18b524a32010c87912de250448385ad129e008448683e1237d0086053896f0b5a248423681f303de1b5c48a83b90afe562c14196c510e221dc34280cf113a205c371890b0d7e55e40108910921b21e41cb890d0726005c3a485fb0be607c40f795691d8e47f433895551215253e4a0887928ee241a4a0c87912de160c1cc8941128f181c0e2494190f225bc0f981ef014e02c405788551306251a43cc28713e511b64b7828708da21e44d089131282243e2c196d890f311b44b78879078225bc2368749002e21e448789070b0607cc0f793d7129e46844a380a7130724dc1dc8eca921f57dc0f981f50b5a0354b278eb920da0e4c763839090f3243c42a893888db0a1c00b846d133e0ab2236c989037225bc143874913060ef423691fd13ce0ee443c49838b06260c76689a09307160c1cc972f1305262600b82870c0217ec36c8ec10efa44924b7c017148519ce2c191a0850f19cc4bc83d5050d052690886010be60524a2d95cd0d6d19ce1438749054a003c00e80c5075e0f548fe85fb0be607c40f78efb1d463a443389552850f19cc4b786732bee0ebc3a486010bf607c48fe86d913563bfc75c82871e45260e51193d7125d0526a55814892ff03643df4951922654044c148fd922202bc4bf48799226260c4ff950f0b561eac436958a818f0e7cab3401792a2005c4bc887913120f741ec88fd077a0fa440691bb2366031c7574989949a254443c801712f226241ed88fd077a0fa440691b31da651e44d94989802e25e44b7c3bd149a255452e9681135521e600b83bb0b2a21e43b2868512f20ef4526949d14b925464a8877313e525464f9801712f20f54a2d82aa90f317cc30294e12cd51b5e4c48ea088db0f141e089b287e35954b25402183e207cc74c401780421b5c52e8017003a038c4aa846d0d19031eae1968712a1008601085950e9207cc0fa81b90b7a19cc1f885df018e275c1c88765077a0f7434282ad12de47e443c892693af19cc1dc82b087e30fc4339c1b90e923aca1f8c9f30dae17740dc80210b2a1d24892903b13ae47f494d83b9019e0fc4339899c93af0dd41de83dd24520ab476086b110f125be4f8949d13fd21e61cc83e7101e1eacb258a188ce71d248fe8393078a) (q (ReplayFast.packedGroup 6 0x112c7f7806b2486436c9ac909d253e1f548ec93e302b9013e0189119005643e400c844b09b50066887802b21f2013c01891190c220064881863b242a01dc7f7801922060164027802b21f200bc0488089031200c488c863b0c223cb479897931e9a1614336888108ea2094a9b850f09aa16bc43087930a3a052c0aa8157276a17445ec873918f9024601891190032440c31d802b21f2013c9d2401988b20062031c5e103c1013e027911f00c601dc7f7406380c6436c01891191e5e3ccc123824521da066c86740779d020062031c031223208fc11c8fef2aba433a027c0190062446402790db047e018a027c0190062446402790cf048a018e7408fee809f006403b802b21f200c488c86111e5e013c3d791230c6e1b84489804720724edc0314077806244648768e811d1d013e01891191e5e3ccc009800900de01a403b906b1fde440c12390ed27ce013c1358655097d013e9f38209041a0b642f585ed052e08b412d8484803300ac87c8031223218447978f3300323fbc0178091048e08fc12290ed21b6433c027819b223e067c3338883244e3d34031847d2072011c13a95ab1225067e7998f2f0062446412390ed047e436c12290cf0336447c370912b22461ebc14d947f00120aa4186831127ce1f7a0cdc62d04ee553c105800b00120b9416c822f052e17d412d8485045502468878091005643e401891190c224bac336805d2205024600c8fef005643e40189119005e220c91393c91e99017601891190c7a3aca027c031009e446200cc0312232006486d805d220644bc867863b00d24d6484e932b1d8243b202ec0191d6500ce15f94d0803300c488c8019047a4cac87640198032433c019955d223d00ce00c90cf008200ac87c910f00c2024cb139103011e41ac019922700c640e413a95ab2e624f1410440338fc20364a1640198062446411c80191106024200cc033220600ac87c803b0062446411c922724aa3d3443f847d04ba066c44091d9033e447c21d910f0426116c17e906b00ba00620cfc031223208e401590f90c2200ec92a81fd10fe489caaf8f4d0c7a07a403d83fb0d1e121c52584d7056e1eb4378419b80624464048c02b21f21844a1340578bfa1ada019c02b21f200ec0189119047201ec7968f31221e015c32380910fc250b414282ab00664a9a048c5af0076184491392551e9a557c43f84750b0a135420887ad0ab9015e01d8239104e20ac92a87e510fe50b412e93ac80ab09f4155401b80da3ac400d4019a1b6448c00c93ec80671f6c92b93c927e900c69f5910e805700ac018932d223100c63ec802b009a4c7c893860f00aa00c401980571fde0244867802d27e64954441819b2912447c4eb9123033e4bac881807726f1067e22491030a52443a0cdc505005502460158505280d015e019888b005500ce015931f224e00c430790db0a0a501c8678033128e275485a8fef0336015a019c02b0a0a501c86790db0062015498f912700663fbc224802d22064fcc4e287d5216a47641904033a1b600ac2828031034e015c85a83210fc249540194057809a109c2f980fd00ce0244012403380561414a0390cf009a522488f928700aa00cc3509038806300ac87680570062433a02bc05721d9024602692870d7a4a6202bc0911fde015c86d819f08923a8a0cfc0551911015e01581a9034a02447f7802b009a3cbc7998505250e109c2f580570892440c8879405087d015e015804d0a0a522488f928701223fbc02b863d00aa3cbc7998a9b221e067c2518493093e040481c8a330066440c3ea842b01fa42d20d2c02b002a443c0cfc04d0a0a26bc943814105ce128c24f81cc812306940154055805602448768031219e091411c8fef086e436a018c633116100ae7509119006243b401580550123091c11e821e80ab0244881802b033e42d410e803121da3a8488c909d00aa449c4ff9309043f3fbc86d8043271d01560158091220600c48768ea12232427498c85031fde501c22488930fae433a015c0912206015401890ed1d42446484e844308ca3fbc01582470322224c3cf87a124aa222494f9363219e449c895850323da183488f82772635067e0cf821d9d424464309860f219e3abc893419f806243b47509119213a024488189ff1fde010c1954091806243b47509119213a3cbc2298091219e27cca0390db0a06449c984815daef242d2048c453006243b47509119213a00dc12180911fde010c98c9127065642d4984818d21b60d1c32d96848123015401890ed1d42446404890db04be2752048c4532485015601890ed1d42446484e8f2f0c7618f431b910321b6448c22989f328164a2c9c3829b219e42d42878fef24724a7c02a818b01f60bfc0ae40319d424464018804f8c76067c88140319e5e00c486d80911fde0874867804f0c66244c9e9806f1d9640e210ec03121b602447f78ea12232091410e9039043e1f64209421f9d4244640488fef048a427410f87b5221e4954251861d2a72449a209c03121b602447f784510f5e448c7509119048a087481c84a9223e19e43708613213a00dc0f389650826220c92a887b0c3a07f43749127058a18bcaa544519d424464122909d00ee01cc88190b50892265c887879f08c249549938e988123010c23281ab0121087601890db213a087489393191fde1144447899701da) (ReplayFast.packedGroup 6 0x16c428f879311a6512a35ac7b3035e1d142468a3b11fe16c435a895727421f040a58a590b1e1e8236cc7450b621e8230bc7732ad1159e2c2848b0ace13aa246c61714361f6c3d9853b0a660fec1ff86d911f61fdc41788350f3e246ca1d80a7091612342c58685297a28d23cfc3fb07fe02c42c6848a8db31ecc29d83fb0802161436c884f09d60424a2689290f3e222236cc7db0f6614ec1fd83ff106220e43fb848b014e02c4a1d88de8c2f14cc518853b0db2185c36c853b0ebe2224427883111fe1fdc50348898b121ecc29d83fb080213ac27481110dfa001448146d992521b643d98593272a04241fd888909de1bf40028a5891131ecc29d875f1092213c919883111121dcc50587f7120522263d983450b2616ec2ef94db12b61b6e2db86da8db31ecc2c9939502120d1429d83fb0802161c275884f10621b643fb88fe8db3161c3af894503af06c420083fd07fe075c06b85b706d61b62441c3fb08020ffc2c5869527f51ece3d989f48f4310041fe87a091031c648fc487f809247723d9c7b3149d219641887f690c310e492885eb0012109242fd287282a5d3a42dc1d712b510ae1db91a3016e0fac05e842a90570fec20094910e0e4ada0ebc0d703ad209630094168fef0fec1fe96a88fab52b452c42ff85fe1f523f2c73b00311f7e9f084ea8fb71d7c50347d995c2108a3afca4f0ebe1ece3d98a5e8faf165c1db91a3002e0faa3d9c3c50f651f5639d872d0031185e30b88fe8f6751e442187b28f431804429851a8c2f163c1fd84010222185cac1479f8b1e0fec20084eb022223fa3afc7a113ea29643cf87d50a72151452f858f037e06bc51d88ff0b621d7a3eac53f14611f4e4af834512611e7e3cf89570f6b0d1449447b38b6a0ff41ff86cb09811ebe2de85970bbd1e864fa87a10f5b1dcc1d783d727420fdc0d185390f811e863cf895683af0ff41ff85b7249e075a3cfca5f0f030f441ff80d7149e1d9e36594568cf316cc0d8840107fe3a2433c451f88020ff4396851e8ebf1d0c20083ff10ba1ef4ac189288e27570c8dd880d04311c46516813b138d19e642986788de3162c34a8cce8dd310041ff885f0f2a1b6e1fe83ff01ae130a36cd43f10bd1af634a953e8d6b16cc350c67910b61f4c453468fa89e218233cc40107fa055428d466d8dfa0012333c08106820662279c3a9258513be277855509e5195606c80d717e5191e06c83c10b521fdc946919906be52c4435463d8b521ffa31bc2d903c918ce2e694f50d3518b694e87192bd9187e8b5901f0476455230ec8970865184e05889a725250bde15c82f68c230f3c2ab896c8c1b136c304d223018d18162c5957c8c030ffc20087868bfb0e9c8dc4559a92223144648559108a294a2fdc6e5113253122f9c5f3066a0ce46b945f395ae0cc457945ed8b2a1d922f0cd911c761c1c72f455d8c1e27fa294c5bd061a0782104c03b041114962d585ad18690f3e1e786d3250514761e0928c89b715fcabe44d78efe444225fc3bb2e21127e1cb972e827f009409f8145016e476a243c3b7039912162c3833308b70ad4a5244518b02172a21fd1b32d0d10de9039478859b0b34b094017802e3142215c0171915104e00b8d288823005c7364345802e39ba008c01700210c5600b83148657005c3af4321802e24ba18ec017145d0c5e00b8a1c8623005c4a8430d802e285a17ec01710c90bc600b8a1485cf005c50842e5802e253a16cc01714090ade00b89fa82ef005c0bb42a9802e27ba12fc0170e25096e00b89ea843f005c4fb421d802e1c420a1c0170285084e00b8608804b005c0124209aabe187c9ed405f80be4cc20fec55f03c107ee369876683eb0e54b9741f3879e07ea0f8c973218d07be36780db0fee5b120d2c8911ff644d411f913c833f160434b91c482bb0f3c2c09766829316048cc4039902a21148cc4017802e293200ec7772249005e00e801714ad007600b801d0eee00e2048c1050af1022634a858b078a333a01cc345003b00741d583ad0752249c4c9897105e2272200ec149011247f42b68039033e0074aeb893912ba24cc04883f502b902260cf81b912a900e60cf80170c0217cc15286b5007206e47548f1e8073005c2f98601054a1ad40cf814903e247f42b681a5007207bc34b8937133a4b4414f86cb011107be4d48f5d046a3dca01cc56d054a24cc4bb896325a21a5c14f8038834b005c2f98601054a1ad41fa815d1f6e1a5c4b1419f802e17cc300819f054a1ad40a481ef23fa069478f41ef8be6180415286b51e42069634b8992833f07440a486010bf617cc3029077033e035475c8ebb23f9067e30085fb0db207cc75e419b874a538a0a4c6050be618041eb85fb07aa41dc1e981f507de066c0cf81f1127a24cc0a48938833f26ac06a86cd2111066e0f889e112ba26cc4bb80d5042a41c20aec5fb0be607c47b3896f047219c47d840918c0217ec0f881ef0db21b3404491fd1eea3d7c11a8f46811326847bb82351ec101de83688e5207501862cf876480bb0f148eb9478809f1994042844e80630804515402b863a0c5c1c8402181f6016c3c04019805643e401891190032110c222844b2206443c7f7804f24860184010404f8062446401590f90032112c7f7910f088a440c0278061219d013e02790ed0032110c01590f900624464222910300ba)))) (q (q (ReplayFast.packedGroup 6 0x18043a183fb08020ff41ff85a7277e3c1c2288f0c8cf328a433c89c28db306c49df46a183ae0fec2008a1f1492169c2bf86a1021204bc28c8a348d43075c524857f0b4e0fec1ff86a10b8e21b441a848b016626641db81c68d43075c524857f0b4e147e1fd83ff0a3d18060eb85810b16284a277c1d709de28a42c28a1289df15f42bf8a0e88a3114c2114361856e0d8419385a709de11440d886a088a313bc0e884512b2227e41e1885a89df114419384ef12b6072c82b94e706ee02e4b1082fd0d1e298c30889b089df1144ac883270b4e143c3a1858109de250c1cd86da89df072c82b94e706ea02e417e860103b9114619385a70db213bc2d0845112964f148d29057137e26341d086db13da4e5490e811f01720bf43478a372a0a268a36dc5810e8610041ff85b9a77e0da49464451864e169c36c84ef0b4e16848d293c520ae11442c083fb07fa1b6c2dc87071e0e3c34793862f28411b6e1fd8401136e4e54084851888a316043a1840107fe114441593bf10ee25ec1b488172cb913be4ad8a35278a15f48d289cf13320e7427789df0db658ac4fc46dba0ae15f42d083fb08020ff41ff9395243a042405c84eb05fa21249c99233019e130a277c57d07fa0ffca8680cf09de130a36cc32714b206c42d386a187fe10043a18581277d1a3e1ee82d903b919e62c3882a8b731d0c1fd840107fe161c383868e86c30adc1fd840106c25644a568109064e169c518859d8afa1462285c3fb08020ffc2be87de86c3075c52289f5056e1ff42d3836108020ffc1b4836b077e0f0c1e093bf0afa274c4a582f113450d862d3840107fe17344358877102e0f9c1b1836110ba15f451842b7856e23fa277c83f0b8d0ade15b8928891b10041ff85c90b3a21ac1b1836110b90ade2dc8155064e169c285850f091a27d42778a3112ae055c0a58a5913b60adc9c844ef87f610041ff87430b020e6c9df859d09de3c1c0c685051d9d18061fd840107fa0ffc9df8f071e1a114c53042b7877652b415b80710c0119b637e91f88b3b10041ff87ff06d20dac9df448d875a05540a5848d07d61674315c54912951236084814b02aa169c24693931296569449d85cd10de1edc3338934891b0ff41ff80cf091a1732300c3fb07fa141487845b9864e169c1fe84010a361e4c43785cc8b13035c0e9456784b64d3a208c3ad07ae1042285c567064d10a61dd85a3148e1d04026850b085218ac52e457b861a55622b3ca5f0ace15f42d8874508020ffc9df456789c6143c277c1d707f60ff478684ef1e0d15261eb81fd2729147e053848b106a4aaa28cd75509d513be2298548891b20fc2614327948a075e24681d714820c9c0eb87f70f66147c3af83fd07fe283449887d3075a035ca2f950913c60554a1a890489130fec20083ff0acd0c9e3cf81d7091216cc277832702aa2412193c7b303ae12242d984ef02b2278c1e9814b0a3e16240d787f7069e50d4a66837714c61ed419344ef8a3e16240d787b307f610041fe851b0f42214c3a1884b14c619b4274448983ae257c3d9851f07fa0ffcac993a1089b033c0a5950883af1ecc28f83fb08021d142dc85b103ae06bc2c487811092113436c86a109d613a40a5872d0212046c37e93a1127e1be449d444d8b7216c43a2851f03ae16240d786010f961e043de87f70f661d7c1e89573089a23cc39a8b8313a252d44de444d83ae0f442dc85b10e8a147c2c481af0c021f2cab98781109220b40df87b307f610041fe844d0db21a84275807b02960564392810902361f6c0d683511395075e49484890b2613bc2dc85b10fee1ecc28f875f07f610041a293950212075c4a2851909d6238c432884e83af13bc0eb448989de16e42d887f70f66147c2bd86db0912245c2cb83450a32252433c88f8891313bc2dc85b10f66147c1fd8401104a06c42448833106e214442686e90b2e528c9ca46e98f6610041fe890911e24e82244c7b307f60ffc244848b0d2a1ba2412c4ef0b7216c43a287b307f60ffc3c088831066122c374c0a72876248a36dc7b307f60ffc50f892d28760d14053895b091606c43c088328af716e43d980050dfa52f434285b10a3e0fec20083fd07fe13a4424884f10a21e0441c851b036212240a593a1129113be2dc85b10f660ff41ff84ef109248cc26184c1019e1b2cac986db12a513be28f85870af61ecc1fd8a59000a1bf42778109272a24a22dcc7450f66147c24683fb104a247c2dc8597068a4e544a681090dd2161c51f80050db61bf4420884b09dd1ba624687b3068a25340d886e8904b1d1428f848d07fa0ffc0d785890b6a180442084c10d9628e23fbc48d14761fdc4948a5f0b621d143d987730a3e06bc2c487810c0222fc4688a59149e523440c89ad054a26523fbc7b3037e165c1a293950212297c3d985b90a3e1fdc2c3874307f610041ff895703621f7a3fbc7b30ee6296228cc7b30a3e0fec20083fd272a0eb4084943509d6212442887810a3206c4396893e8fb71ecc28f88df11d6046c27388e88f6b1d0c39286a08f3f123451d478188020ffc3a285b110b9147e28f8a5e8d4310041fe88248a3f123451d87b30f3e1e0428f85b9146256444ab86a111fd1e7e28f89288f03147c3da87b28b7312342d885b9123e0d144a6451f8a3e1ad63c089568a3f1ad43d9848d274251940a58a3b13b6) (ReplayFast.packedGroup 6 0x85e00182168f0b000c3c2478d80061e32431c00310c521ee001887a8bd3000c2f4478980061e22246c48d1c3e3524a698d069133233c683448d9132387c2468d4891333524932880d23662264a308e209133499440987a911321d7c5dc4899a346029c3b14897867236e23d0c0d90d9e214a3cfcb110f3e1e846f44893a6fa05fa448c3f91a112226a308d088f432edc44482a50f4122265db815d1112223e07389010dba1a363468c389117020c07b4889837216f41eb95932742575c00580a12b9e1b744808f2509e64bd484c810f1b19220e1fc96c91b75219634a848e90b739444048e2090a71a548f586e306be0d748e5484982224cca41fd19d2ad91e7e41f8de902ba1e7c4248e4d2876469405380e91a125924753836711861e9a424d1a52876029c61e8c3717c61a5c365949d0dc60d9c461889a8f3f057442488530f3e03a4726479f9c42586c3cf485382ba50ec0538c3d186e309c427c6950b16528441988392366231c4529478909350ec053884901ce1b74480868c909b588c64a4849987a30dc6138bef0b16408a421c5dd21f5210606a80f50f4a1e9c8dd883528aa4a4a28fc3b30a3d20fe0ae83451bd120de2c7940082bb0574725482fa4ca08646a6415d9ca605744928e54905b0cfc6c7415d82ba37a2415c00105f5209616c96dc8c8f1b3c323480590da21dc18597428fef1b7448091248fab36d439d96b7003105760ae8e4a8ebf4ab4421946082bb0574588419f874a067a0aec75f1ca605743ea83ad0eea0a943ef8df10b563fc40408c552ec632723efcd091ca21f6e2d497628fab0a9433bc6771a0d1f4e90f887325ae02e4186868e8f83341c2b88e1e8f6b540468347b388e613123d0cd072b3e39323c0d5dd0e6d1d7e7298e550b021c461e78d488dd30e84bb746db8b56172c43687ab0dd2007c36d46e99b1654745da46db96d2547468f46778cee16ac5dc959f1ca105767258e5318721b640ae8de88db31604bb046b58b02172c483886a82bb392c0ae8c39054a16b472986b51ca61e8472646a1a366561439291bb2a86052c194822328820afc05f4677aec653fc5da415dae761b640ae875f0d42469433b8781029221ac8dd91b31c2a550c36d95851a8e34ec0a587252ede139c1d08d1e82bb30ec5f78c3702ba30f236cd73b0dd21d7c33b87110b020f8c5b497590b961c94435886d23761eacaa186db2802052c36c475f8ebe395a374cb37187630f42c786e88f4316b42c097630b96315443880812bcd1e7e1528d088f0309a4561475f84d23532388cac32d462c3a374cbef003e30da36dce152cee348a36cc4e71a3d1ad65599763161d1a862d586770cf21a84bb183e31a8d1a8665b96a31a0919e65f19763186d19de61d8d4b2d46393a315c2b91d55188e15c8bc08c43526c115807327251806b6e80248b73139c970871c8b3b19dcac2451f8b2e50e41f580450a3d04de1d994390b2e54d409b851f2bc225049c2451f87b614a404d929a81b716dc36780db249a4e02201c5bd07ae0ebc3b984030f811466a56811f2422546c34780b905f9142e1e283972cf113be369972289571b2cb91440187865c149c0430787a21d140d891bb23660c1c40243ff90d6562a16ec77305b90c9eb0e95b923cd075e31784208007297c19381d70b0610041ff9519000512361e093d68917029c0848740802f0f5c2df80170c611146325844d87f619c21fec3bb0a3e53c42558740817f02e405f802487f7188c3108a5c856f21140a441f3849607ca0ebc2b71252297c3a2832709de160451d83fb03ae0ff422888e287fb075c2c085ab2a2a23ac1fe88ed0c62033c2e2886b246611321fec3cb0b561d1420083fd07fe4efcab8848d1e1a0c142958ee483af16043a785ab0e8a075c20083ff0916255cac6859c891716043a2845087f728ec2c085ab0e8a10041ff84510a164efc2c085c910e220c41fd848b12ad0fee084851907f60ff47838f0d0a0a114cb548a008a1724944fa44ef856e28ec52f892909de296424486b489df29642778a5f064e24a428589f50b72138c2e6886b10ee46cc40b86012d0e1c42300c3c512ea23fa2dcc5cd021221b44258a3107f610042be84ea8a3f013498f948914b9142ea56892889df24a43ea84ef13ea0adc51d8a5f0e8a0c9c2d58109125204bcac68a3112ae06c428544ef94be0c9c1ef85ab0e8a24a415b81d708020ffc277851f295a14dc51a857d0b3b4efc3bc8f348a3f16ac084812d025e14644df8395078a1cc41f3451987f610042ce44ef87f6100451f94ad0ffa04242ce8a26895712ac52e448b8b7e0fec1fe863107ae5db404d81e10656012429590f0891316fc31883d7242252b400bc01703c1114620083ff036216b49df444d87fa0ffc1b0c5a909850ade4948327056e0d842268451295a169c1fd8401021204bc2778519141d114615b8361089a52b4084812f2422029c2448a30889b1a84228844d064e169c30083fb07fe147c4f485c510fa21b44c28835076e5354245451f8b4e1d0c20083ff073616e2226c32708a25db4ac886a10c021d0c31586010e86147c2d3840107fe113436c8948889b4e542af83fd07fe15241eb844d238d147e2d3851f2ed918ae2d380a707f610041fe83ff141e122c419885110ba146c0d8814b0c551146350812d025e075c33c812f0256)) (q (ReplayFast.packedGroup 6 0x25e409b83db0bc6225c87448fb987a0b4e169964889e313c452e48f984464802479c3dd12f123c606b85b707f21b2c9264089811223c2474c8e91a1123c6b2e8d0691db15f42bf8e1291d70afc13c48c98196226644c903a911f02f401244e59c96223c2728de7176a160c1cc972f1ca11396447802109ca23b447588c891db267c3d784ab0f5e38845dc86072c9513964478021171e544ca7f8ce509ca267c6e844e5911e2e3c27280208f6b1ed45db44e58b064664435886d0f5620d42d48583035e02c4ab380c72c9a46b494b847506c635b4342885d253a13946ed4673878a19ca475c397235223a6a808bb891932d6468488ab8732160cb9748918efa23f2447cde900421df472694ab0d0a527c72a485b899e20be3be91108f5f160c2bf8ba08e6702041a081968dcf1ab435382128d8b16a406c867d8d9e51c2302ce5128ba36da193c0e720d10af61858960856f48848cc4221ad7e488c302421987ba09441db86fb00c61a3c16c82fd2d82471a031c15f023e018a103c39f0389066e911964a8043394c01087af033505762f793828043393401082b70a820adc193815d004216f4362854504324e84a1b82a51caa19841ea82212b26037417e80cf037206fc14f8293053219d432e964503421b9c5f281f72bca4f5410386790e3e52dc52d85dd232a187c3709192840f164c1d494c92bba081c1c885dd04260af433e84b08dcf1e4462a46c580420adc0ae8219064e4e84ac980dd05fa009c0df81890f5e032c35c88e911e206fc44c80cf050a0e9c42d953f209a231c1fa829f0532387c3d49041209640f4373873301e61b1422591f28f5f05741528327911e008415b815d0a8a5194ac98e551c9a35243668675293636e464f8e03042a199436e915284330adc0ae8219064e2edc8d2819b9c9a395461c819b1a0d0c9e5db82b702ba0c9c01082190b2e53841d687af054a57823d7d5910e3e19e415288f301ae1ae4843885b1c990c9e15b815d04322edc010959129c219e438f87ae84330d145db415d856e00844178de9073608640ae858f073606e42de83dd28ca471c0f088ab01ba0bf4b3f91a1199e0f9c37e8685101e1eacb8c80a70a8219e468383270fbf1ddc79c42199bd2008415b882f0fbe08642de83dd238e078406e88eb05f91f7e464889b11da538444892450fbe19e4b3f489191360e6c44883e691e7309cb0d8be291e33414b0d8e1c91db2cdc2468bb891d7415c5db48c99c3e586c5db842b1a0d20be6f4882f101a46cc6a494611ca90b9606c82e491130dd4b0847df8b0e162c70947af81ce232483444f18dfa13c233bc7af0a8a133215bc2b707be19da33cc6791b190ade72582b7043237a2165c68f0ad2047c9c642b7856e06e46f4858107361dec79c972f233244443ef886b10da21dc26785a923661eac8e08817234a4a344448c7913ca0fa445582cb23d2363a15bce4b1bd20adc41746fb876e1bea15bc2b7102923a6684961b1c41238e05f921e90d31a5440047f7a40a524233bc7f70cee37a233cc7071c6919de72582a50cee0a944718869243e029c2d485810cf2172c472c8710f523a9a434c2a510d1238e01088df10d11e263c4886291bf168490f9057272a02e408f82fd0d1d21a635c84cf221221a470e869d1a091f268cc87c92d91232606b80d917dd230e1239004917b1a14ade482d976a20b45dc427384d609cc1c848b189b6387a44cc899016602c45ac489999ea02bc5d047f78eea1fda434c6b92212216e34a869719e920b65d9801f16d11c4e36e8712905704ac05e976c8e27240488540218042394a2b3c09317c900860108b10891b0f0c38942e5816220fa010c79f004208661cd815d9056022640691bb18720f0cae18c388043057442d808900421e7c68382e51132086472a42e58b7a06e417288690d4a033c06e882d10261ea440791c101ea029c2b3848d1b1639447528e32891b0e6c34b848d0b0e596a44cc80f0f5656845db485b8112216c3cf4891901a46ec44c8891119e0fe4613489191222f8a44cce21119e342242dc8991c3d20b61f48219105920ae44d83e68a170cfc6c640898f3e0084044885b0736469445883df0a161ddc79b450b8a16163cb1b839b07ce59fc40786fd0f5631e408488bd1b160ec48f482b9105522f61cd866123d246a46c748b1977246a45da48a58b6a568a444c8a51769216e3cf88ab0736222442d889707c9216e42d880c91131e7c44488ab878a0efc6dd488982ba0084044879f07360f7c1f3880d23661ddc6dc88891ca2517475f4889912e0e6c1f3880f23821eac40691b307ba46941ef88a50b1e55b49828c7923c254fc44480a7091a042437e868529ae14fc20e866101260d64b0f82d920852296b438bb891071d2c936485ba36646ec44d885b11065a1c61e4889976e36f46c640898f3e0224444889b878630e2444c39b07ce203440791bb2382216ca5d95c3184d216eae18c368a170f1472a408982ba0084215879f0112216c1e2821927ae203421f8e1c8857165c215408997422ed40448bb880431e7c0108d4924ca20348d988890a163952010c0210f3e05746a491a524ca2034407881323661eac3d4889b260a229429f80d928c2222c70248a5a8c238da44dd461177112368d48e3680430574246879e8007000c01040078006001a069c00301a5) (q (ReplayFast.packedGroup 6 0x572a0b4c5bf02d218da4a1c6111bf5250652992232b051056221846b08b211842348fc920c2417c83280590c8600bc20a48b18762470a417c5c30ef905ee0bd81731161173e2e78363105e220448d493d89ee434248dc535124d20be2e783630b861df443a86ae8b9f170c2e7873f123620bc42a839906c61df479b91e9127e24f41f3493f878a0efc608491b8b9e20bc42a8399123620bc49ec5830071246e46d8bf48b9f20bc2c1919910ee205c43687ab0b9e246c1b183b103720f7412895dd02120e642e1877d2222133cab483e707d25cbc1df832f2c1e0ae46e4491b905e0e642c1919910ee205ca8a891a92670f046ae491bae820f9a417c6db0dee170c3be9569175e2f0c2558bca8997167c18e44c38b5211d42614363905e14d41b1891b0996160c8cc886d0f5624ca265c6f712362e521b1c91b1ae506be2c181af0b52559c05884752c9a0d8c2659296923720bc37b891b127a24fc29a858310aa466443687ab170630c249fc85517fd24f649e83950b5256bc59d493d8b862cb4bb085810afe2de44cf8b72927746a46cb491b905e170c3be853d123524e61df8dbc926f39d46fd49358afa2eb2499cb831bc118163028c4a926316042c18b96925f160c2be8b8c925b111488249298c2234c248bcd9d122e391a417c5c309a220ba493c5c309af134426b49238b0615fc5d2491f9bae02c45ca491baa2a0d542f990ee922f2e0c5e544d38b86134a458c8b10176009228ec3950a39244e92c862517c91a9e353940d14b917ce48985f31b49244e2f98ae5067e358a484cd731bf21c1c6f046af8efe572a2b7c5312a2e15bcaf9432d85720cb2354c6af0d52084a458c8b1004924161e289749187230c30f490388c611a425844fb89a212bc27d84b29203036469a48ff9ce2173216fc00105bd226e05b889a91fb23f4574833115b518de1ee863691fb0ce419f8d648ab304542ac48ed8b9a53d407c48b193ba4c4a44dc0bd02ed225e01f8740911f0e544c7482d816e223a3fcc57f1c5d1a862be86a08fab0afc43c47b58afa15fc70b4561876e158426f848707d602f40a2471381d2375231ec3bf0c791c4606794f687030e04b5a89dc82e316fc1ee91c703c205c416c46f7a34a1b6e2e1885a8d5b15f42bf8c248d4315fc70d4613872a4a32302cc310e0e2ffa052c0b7014a158c24344e5866a3ada183c49d0d5a4a82176c6d3172251820c2c089054a04dc0c284a5004255a45db8c390b5a387c3098d48830b0224152808907ae170c25280212ad204dc3d7882d030a0c1ca6482ed0b990c1e09b85c3094a008418388750a95129601080890ee6392c09b87b501120a9401080890ee604dc7258bb71caa160c3884307976e160c72a86db161e007c56142ed90da1eac0638d8c830b3874710801f1a7504de010818501120bb41d79435295a04dc48081a907ee0f54302424982d65264b4682c10e6e1384a8888fd14b906160108089075e04dc17695910b46479490e877311fe09241e9834f060e546c0c294ad023e029c2d181b70e9230e427280bf004a027404f888309c215e42d284a51c9513960b594992d1a088c1c382c10e4a4dbc15180cf00ca518c3598ca0894b23b42e5886d0fd239346c68d071c3e22c464f430791fe0aaa124c8ff004202243b985a305da487405391e5026e0ebc27283d50d42168c8f2921d014e1dcc272951b030a30e468383f5295a168c90e83af07aa04248f281b70e92129437e86f7072209246c68e551b72327c1ce82b5060e0ccc3fc44a594ba129486390e3221a0b246c646a1a95a168c0db87490d37578c04e805787221bdca158a5d0bde015a272c8971c950bb6010951b295a168c044921d036e0ebc3a4890109ca532ca7586291da20bb41ab83d311ea4f1c45a93472642544407f86f3045e0cb2302cd070e7600643028c391fe63522272c02101121dcc7258137011200842d1921d014e1dcc3ea889b1872139458883d5014e395434d83f50d411a6e3d280f901022432272c13712020224010973b0b46487405387730faa226c1ea81b7075e1d24af184e5013a21b443884f30fd21ea407c87130d362c3c5698a9d15f622c634c86028d371a6c64f47d58faa5cec61c88b10b992406010945b11ff008404485a3243a04dc3b982a51137226c72548fd893a58ea47dc01500120512458c86b10e246ec3d480f916224a540408c769137029c44bcc391d6a3522389cab301023152346c495099d178e01f8e7e8a1749fc33344e59162172c2bf8e20830b53a41408a5c826f022409b818509ca237c15544e5811200840c285a3272a04dc25f819d27250616044850b2b4a0084a8d8137030a0ebc38a82110b46487405c939504b64b5c15582d90d1e540c033807306ae1392285c089061f0d142a54185826e00843a485a301120f5c90e81b7075e12fcaf19393013a2504015839109e60c3c0c2968309cb1acc64f413781120d148d284cf054a1c4a044ce4d0112142c6f440899bd2139409b889b234a0222272c13709ca00848d288f3055904de7268de9026e142e5db83992352395209bce1f1bd213940108137055e23cc44d88fb0a16537c47891a9072a2fea285c8f1151904de2728021026e23cc72a88f1187104de0c48de909ca008448086dd0bc625e409b83db06aa142c87445e381ce1a3209bc1890042) (ReplayFast.packedGroup 6 0x2cc1b381d301e218fc247809902a2053403f86d5112a1e120c7c86b019a170c4c5818f10d646ec2d6929512c615fc4b5498b8b861dd44a2490790d6006c2e180cb120e2d8c86f418fa366561439294c50d7e46ec64a80cf2a86052c1d69201044a088c0db87492d6608bc26790e3031e3f9a4c2c3d9258525ee19c8c0c92f30f1462649779b36529c66649738b52562a4b8c35b21de10ce219834125ed25be3878bce92d7563c6e4496597b207e45f3422b819e08aa4b1c86b23764a546e1495fa802547c666419f8d9e067a4aed4ad0e920eb40db83d309e61bdc711476b8b5651ac3b5495b8d325142277d51f016a5362066c0cd09de34fa3abc583174913be06684ee879f092c3ab40cd819a0f3c4ad80b31ab6225e2bf889692b70f3c00d8cba879f0f3c059895981b253da1e7c3cf003634624abc6cb158d254e55b94a71641254634a869919b904a6094813d0049227e9c08b3e879f15fc1e740cd92a2170c06684cf003615fc24480cb113e16ac2e5895312ab2db4a808cba92a72564435489f8dba254c44f8d5892a7442c81886cf0166345244fcb6f113e32f24a8c57f0b52172c43591bb2366254c4a8895517ea53146ae49558afe007c06d8c4c92a7311c9c08d5692a31b3c4a8958f1ab91b9e3738d4292a31b2c5fb4949831a262a341c04d0d0521962c588648c5b0ed4316479b867e1e6a177c5a712910ad61cf82b485bf0bbc16f479f8e9e1e7a30ec3df0c3913ce1e984f28a530f6c29442ff8a1e0bfa250c395094124fe1e1893e830b006c0c2494f80ca22ea4a4c57d191907561e181d4868f090c1a347998b661e621a4c24306910c461dd831092370f041e283c317ed24562c183990ffd1d9619c876491831a54b2d489790fa529c34e855b28891b9e720801f1c8d03360668d3f09df184471740cd8dce13bc6ae857f093e033465d44ef819a1b9c2bf85a909de1f8e2e58877102e34643eec3c12cb91d961cc96c68dcf1b9c69580cd19c254146ec46e79a6203346fd88c119d51b86a3594608cdf346467c84db10ee205c55c919719b515be00d82ac8a170c5c3a042118422012c02387408a0300f444b44d78e3214321fdc3f512350cae1d3976e84670f4c3d1422d87f619ba00dc0cd054a006a045d0bf0316429200dc01b01ce022c36e906d0eca449200dc01b019a56341188630803708b429e822d011608cc00d80e72222110c23e825d1fe201dc13a84a321a243ec7b7824527d6446a00dc22d08860334045823308fa0eac2e183d70c6244441fb83d70b7e06e41d5825d2c223ce40f095152936006c1ab95b9122a496c35d95c086070354831422d8b86134411642e19aae1b4c733426b81b2035c5fa42338b86133c116c08b222108ae2d4947082f70f4c441408b819a0a940bd853d011505ee181808b019a170c1fa83ef065605ec07385bf2d6a5454115850082f7133c2f383f5075608b43ba85011d8605ec235859f0d6211a423092fd04d609d490c856b0aee0c642b7417b8d6201cc0bd823324e2030420d9631243215ac285422d899e0fd43ba86b123f2167c280822d2b8e14d4234951125fa0b8413a84d70aee57ca195c3030b86133c2f380cd0dc2039cb0c87750b3e0caa285c57708d6142a280c46b08d22bf2181c08b0886033428080e70b7e0f5cac6823103c25454a4d83f50fea143c87190d50a5614b487e801906061f8a280c0cd0a02252232ac55f26391406831863107ea438c32a87dd0a021b9c8854501a70e14023eed1451fce09d43ee4949819a1b863188949071e46942bf890d17a5140648d941d09fb4354af790e2871f160c4868b2a8117198406685c307ea0fbc33a84d121c61b8407396190b7e5634b5a81e12a2a022ca4d8fe721aa0cac2a8852b0a5a13f428090fd003219441c790928dc3170c06684d10cea441c1fa863120c61b844a780d918c5253e88390e31236090c89790c68dc3418c32a914504fa442437086dd2215252663196d917b11d9632a86e78d9624da341d2ef263e1d9210ec5810b062f220b9c59b0dce1d94341821c806705cc0194947803e348249bc0d701b22fda461d0c71186401c11b9142918709047ff4229845208d611a823d2d2d08d6864823521ad187e30f88c3202208fc8a5492da18e24b41218235229924b68af823922850b368799093218e0b348864929831e3f32493d61906570f5c2df81b903c20cac05185269237441c871823d21a91fd68718fe7047643523eec241218d1bde0dd87dc8b9f16042bf8b028ac313642b040a584a60292285cafd25fa3b0c000826b005614c226bc001075609aca0f44a187420e7c5cb42b5856a043cb294363822a142c2e3424d8b061fd20f8c6fd049903364178363019a21d448d4169925237ea0b1c92d2235033641785cf0dee1b6cab48baf019a24dc60e40cd8dee20bc36d9569175e173c26b83630b7e0f746fd85ab0b9621ac43691b30f5603344a489272a2a44440b881e10e1e11ac23482011d8a4bf463940cd8b56172c43887a907ba09440b18169019a080406088b1019e1a1414c80f700f65bb4ba584a103e2320226bc82f0b9e1bdc2e186db2ad2135c29e8946929b03a4544494ba4465afa4a3cbaf0b9a21b43d589471292007c5b38d2d1a66560c55f49499726377c6fa958315e1251e6f28b991bfa560c57b49458b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c09f88c91c3d04fe41c855b07ae262c1d7874f003e01fc2e181510b4652b4a8d850b099e110c2e6886b10de46cc3db8e2b0a96141c28285ff09c6569496b910d21e6186c207881f115204fc0be87270e1104fe09f819901be540a0a8c01f0eae007c71583d703720ebc3a487cf10d621b48d987ab0bfe05441a582b92b4e09c43868e1719f256045d2470d803e0a9469f4271a53a1c6433f82f504e2474231fc59b0e3257fa2adc01f00fe156c70f801f0b5621a42aa87cd06ce301a2adc98b0ab620e44ad801f0f6a04ec39988a68ab7262c00f883912be1d5c42c870d0f9e21ac43691b30f5617fc2ad8bed054a18fa4afcc291746160c38641999a3a317c04083410331256e38688a7803e30aa0bec3bb0e9206dc90884bf2bc600640ee809d02f91f36b198dae8e67055445387cd1b0232443db873286cf512c0ab83669293387c3e78877102e24146c04947803e38ba464c2ff1b5d1e8e1d487a2912b02bc66a46498c922e2a0a8c1510f9d21a63868c2a90b32ea43868b32907301fc00f8e1e904710b46d047cf8b4e17223ccc4cf1e291e3e1e089748a1701fc05ec5c30a9d002e0058009017a142a373c34b277918b603f81371071171e1ae95668a230a94073413b857204ec316939e89a7170c2a5446d84ae261201dc33f2e55007e01d85cd10ee205cace801f19610a061cb839519a1042e1cc8bca803f01fc085801f0383170c140401f8076136c43b88172b3a21b43d5964b0afe127c5a0803b07be136c43687ab2c9601fc044857f04fe1cb45c2803b07be136c43687ab2c9621dc40b807f011215fc3cc810b0572007c0e08749167627c45b641c187be170cb9183c50ef6134c79c91111e6e11a4ace91e922362d3c2368b6a803f136c43687ab2c9621dc40b857f003e49945e2857f2afa21b41ef85c30efa2f0c43a81c11c81042e01d84db10ee205c482857f07d20d0c2558c6a807700ec0858dfa891f4b747e2814485ef1bdc0a241ff89822e4a085c07f007602242bf95130b86172443591b310da48cc3be84c12222153c2a5845908c211ac234844309c6441487d8ff1223618ec04093012f2500ee01d807f0216170c0ff8281ab4a152a0ffc07f021604dc2bf85a70b9232c443787b703fd08ae0ab822a83ff02046ce83410332065c0aa8c4c8217042c5e5848f1a31042e2bf81850b4e171c43887a9196202045e580b101f100ee03f85c30216262c2d184db10e221bc3d487b705ee4e549088109099e153c2a592730a0a110c27195a514ba44348798281218e557c01d88230f1e07fc12e9523097e4fcc3e7939283ff486c33381fe85ef0bdc03f81370afe1c3426d88710f522f9ca918bd885ef15fc03f81370e1a0bdc03f81370e1a2252240d4eb24e652b21b3c72d10b106660cc81970212052c2a442f7803e311a085c10b11920bdc1b3857f0b561724435923323661b9c43643678afe16ac2e4886b2366512ca7f8cdb0afe16ac2e494ff10da07043d5964d021218341d78ccd19fe0d2c28841c190961eac2bf84d502220704a8c848109d5042e464857f0b56172443591b310da48cc17b80cb00fe042c35c836710fa13045ae436786ce2d82085c57f0b56172443591b328960884a7f810b19b90bde15288c90b5615fc2e2886b2366512c17b8dc3003e349a17bc8c910d216ac2bf85c510d648cc8d9886d05ee1b9e2608bc285ef16ac2bf85c510da1eac058964d0c1a070408482f7128e365a17bc34b05ee1c643734869854a16ac2bf85c512922db400f8e6510d22f0a4a4c86d0f5621ac8d985ab2ace08841ae876f120f39943668d5a919301fc41c4895854a2fd241cc4a5030a2322288c719291513063a284750d96480ca3c84c10a220da43c347c1ae0e36923c2d51b25ba52b2386c3d11ced042e2bf870d24f621b43d5951f12be5bd40858d168e1b1f0472946d5879a39da369c6d317e901fe36a807f1c5e006c67c925f1c551b5e04088fe8dab053403f8dd68cdf0e642c185ad078617243ff894920111926a008d6882a321b43d581508457020419d8196829b19242e1814d091208aa0a6c07f003616a40a646498c9201fc717464980fe30ac03f80e91c5518fe5f0870d0746070c61281090e321be22adcb3328022fe2261c6490b9905465d294011b01053667c94ff17490336b0d8af480ff01fc2bf80cd029a05441cb86d71b91054600d8d19019b05342bf807f093e006c337407f80fe15fc4c580cd0912054405984c31bee1a648cc886d106a46b2261c07f131603340a880b309b621b441a807f0912170c3be94ab0d0a46b20a8c489003633a467784db10d646cc91981510e1e334a0a8c15117a9033600d85c30196033405990de891f02cc2bf94ff2a3e156c3e18839091e1a6473340cd8036346400d80cd00fe0f745af84db10e21ea42df80b12b590d9e059895b206908ae3ba95ca829b545403fc07f029a2a4a0e9cab72a3e29e20a6c5ad00fe15fc00d85cb03a621b45918abd106a05320e9c57f1ce9063e3ac910c81330f14b2e407f92e621b441a857f0132053400d807f17cd0546365822a8133311c03fc5c300fe1df44a2407f80360334483818f0afe0a1403f886d106a02640a6c0b30d32528204cc8710f52035c4578c5c80ff16b443887a910da20d44359233237615fc52a8d1508ea570c06b94710986) (ReplayFast.packedGroup 6 0x56f241cca7929fe2ada126c24d0072250c1eb83510c22188c31086dd1b9232c499e883892ff25fc68c483b908a20ec8d785c4931b1cb45c2424d849a26345938a7b13261d7c5804993a34a541455c414d802e05324c6c6111319263e1eb834b2dce540a4c6c98d027d005e2d09395002e07324c6cbcb234a0aaa4b9c37d15c5252e8e087ab074e55b463c8755014e04243428bea917b512c56e424d807222f4126813f0b0618448cc8b0510d621b405887ab106a46b40d78685253a2c32126c611164e22f42c1919910d61fc4308897f0b86252c126828d8036152a126c0d912fe16a468a8d010d9e09341af835d0519252e3088719253a47e43428d150d9e22b245ec8bd027e160c3089199160a252c45348bd8c222c9c2e18583233221bc3db88710f5221b48e087ab10d648cc30880d912fe16a44c6801b030a25cc36794f7098a22b40538473117a152a4c6c5831a360e9c4a0883f18f21d543a9888b1a02029c08486850dfa33cc20b94d69317020c07c4973964637dc73483a718f21d4c08486fd0df237141158cac92d7360c00f8ad892c735746a482ff1a4d257e3ed8aa692b71a144d248cdaa3e2aca253c59f0e324a7426c84a7246917fe2ff8dc328962ed2453c13f165113a63678e6884a7094c98940398072348401c88cd12b6061445394df16da160c8cc886d0f56212cb2597191a7e029c2cf91f90d621bf438c8d4309aa13a420584b508e654646ae48a7959204fc2e691f910da1bf438c87ab1a864c1417788a716d9256e65d83971aba46a46ab48cd8072356c4928d5c807300e442dc6111b3900e6466803907be170c42d89498b3e1ac43ea48cd80722524466895b0fba205442291990afa1844723495b8c223462466d29d273e1a1405388cd0c8e344a4a4c3df0b861c5cb8183e1126b160c49a49478a2e4412493ce471796560468c48f79a2e543c5e4403991ee00e40c283c1251e191c7324039924e160401c9264924f0f04ad28d171c8a0e5c2d4857d251923de47b8611179524860a48bcc91ef0e642c183e187820f82464c72d2ae122a64228e00914f042438548698b06282231ec39b0b0218f216bd4910e0e046c16b48658f5620da42cd14107ea44e20c3c377020d00360068009030d214e4298859047a091c8014859a2a208ec80e40eb80da498c0754853a2ce402c11f914680eb01d40bf473381fa4b0215fd6ef0e65048e15f812328f521061a582b92e1a19c4997864b0e3920e610a90d8903f35546e082151951202e5d587c58f8a1c3a3f7ce610e76530c00c47d5876a23da12fc259044a097a108c3bb0b4652bc10847b5aa224d6a3d7c3db17811d5e3ac9638826354449374121824204c4012469d8b4647943fe94ab284a53aa2fdc6cd0bf519fe06c80d7150916363968ae48b1716543b985de84030804012455388ea162c3a1869d016656d49fe883d06de1fbc49044ef88ea1d9a240c5af29c90de61cd8865101652ea117c685297907ee19b8ae481b70de412b95e2816b163434c80b50f5e547a066cb19019a154c06d8b1e83a71b7483340db83a60a942ca874901b6564c493840281b7036c58041d3a97a1a142408aff156e2c8c0e98ac7049607ec53c83a309dd07ee5638ab7068a07ec54841d389022adc57f94bd000a18a435b867f0cf610ec3428773075e16543a480b3045e29e40e9858d0f5d08be117943a89032c043a48595075e1dcca5e843b000a18a435b867b0cfe1d5c06584808eaf50ec1a2822f01b62b045458ff3155d036e54980db159108be0db83d507ee56acaf0822f0545154e3ab87b5163d086ea36855304351ed63da8af28903120481d47cd866229b23dacb2724be2ae23abc75716022c9c3af8ac88eaf1d5c58f47afac121f0a3abc757164e10ac3c4c0e915251d5e58087890eae1a923c4cb2715260f4457993d714f51d5e0678af307e229ea399d41105051c361ad898506b11c265938b110ab70bfc572450b84a20f643ea448794de2bb408d8ace81f7187457940cd96322c040668b1f164a03ec35c84872876142c053884e8a17586c55e44878d2a032c81a8481816602c453440fb96022c7c59286950b160a9424080fb28760d140538a8504362a5a07dcb2509020a9407d84870d9a20244298a65019e564a243c80914d512061528b250d2a162c240943b014e121c10d8ac8890f2104566448181f62024b518a6a81f7202453f400781f6001a066c481019a2c7457b8b0516462ca41cd94bb1196205c9328acd0de20f0c54b842b119e2af2066c4810a16033458d8af5160603a454a848724be2aea243c42b0ebe2b2a066c50b0902156c5778aeb0b161a540748a89019a165c21584871bde2afa324c82d234503360668aac8ab75b6c285c48115fe2bc45908b17119e2adc2858a9108561d7c563450b96421234578448189022c1453f8b2310122ca2240cb1f0902142c5814481adb61204575450b95ea29f41e293d689032024537442f8b162302207c69706fa09c69768602833306645b98115173d066608781111af905f621784310f1104fe09f894682a316ac1e5872d06ce1554ab8413f931604fc0a8807f0b861df4240415182a204fc4c5801f00fe170c3be817d10ea5bfc3e7886d0f56375c5d293051c2d05f63ab87cf1292488c3244151827e007c03f8e1d1ba21ebc255413f80fe)) (q (ReplayFast.packedGroup 6 0x2a5c3878a8687472a041fc8aa4871f1734911838f074513162c1857f14e1129e9ea850505f1113e09f8abd027e2c1443e88a6886b170c268911087f701cc41042eb8bf20bac0c6892885d742cc85890ad1fa6157484542cd9556512c55e41c1917a2bda0c1c58d164d04a62ad8b26817b1c5c3bc403185fe2e1a005c5c30016572c17584e308fa0b1409d80bd01be037400581290a1e0f740dc85c30a9e105c0c18f3921f60ac412e91e709ee00c4868418385d604a428785c30a9e105c2cc82c5027602f414980df01ba002c1ee81b907523ce41fb82cd086a4d0cb52850c817b02f40058944817b02f4094850f038102f6162813b07ba077405e82b900160b1409d83dd03723ce48f4937707520d2c76840bd8252143cae78a2305d6138c23e800b058a4dac05e841721f601dc062825d0c45002e2e185e70252143c162813b07ba113c06e80df0526060c1d983171442569c51185490efe002c1584183889e0b1409d82990306170c267813f019e1df41fa82a5094e0fec27e94310fe9113e0c181290a1e0b1409d85c30efa1dd41d483f5054a4e4c26784d32b4a18fc15d80cb05725a2c8a241838b861df42e185e70252143c162813b07ba06e41d4844f0306037406f8293144a07842b4855f0eea134c09e841d09ad129e2aa8a66889f170c2f381290a1e0b1409d83dd0372060c06e80df052610d61d48a2509e6288a0c1c3f527260b1409d82a505d6170c0c182b90c7e1dd20c1c1290a1e0b1409d82a507520bac15d818300e65694b988a232d160f742e192d10ad61dd439d95bd0c7e006434294bf070e1acc15186bf115a31eca2e8cac85d704a40b8c50f09a504a631689b30b8604a40b88775222105c60948171075205340c285c30cba033c268853505d61b5c22742eb8b9a21b43d58aa105d62d34a87958318b50e8e1d18b4c85d7326c64b87db18a504a60b883a9058a04ec3a4859f0c6204a43b082cd87520f740dc934507ed04a60dc85bf058a04ec0b8863101ba037c09485c3059a1542094c7490252129a166c2c5027616fc1ee81e1030a05c41d4814d058a04ec26286310a6a110c06f80dd019e11f40bb852b0a5a009c20d8019059a11bc0c285cd21e63f9c87e886d00b2190c3d584350bfe209c91392a927ea182c30d90c7265e443417587f4859b110c2389695036a038425887590599132e26586ab04251316262865d8c6205c2262c5c3058a04ec268845908d2173443592330b52033c2cf87490b7e0f740dc81e10a4e14b42398477092a131418e86bf053219722ffd6fd169a0e8c2aac7bf15310e8e1d1811119310e8e5a681c3074631620f7d1e113ca2e620b8c2c5027602242e1807f02e2009c23e83dd03de1dfc2df81e10b865bac00c852b220a190c88884e789a211a4230844308d6446c87d8ff11e9a4c8ca9b41ef8b7e0b1409d83dd0b8601fc0f081b90e92167c3ea85c30efa149c3469110827707bc181893d007204ec2aa4273adc64d6c273413b952617fc4358e0124f61a8c53d813b04e51a8e58396a3161919be4a98afe8bff46ecad9455580720c0c0f78a9315ca58cc593444f932e2c92139c5a70b9616045924233875208ca0f7c30303de24f401c827285e7302c1be8bdc84e70ea428789b1079a055436a85550d461c9422783d305720d2c4db84e70e3a101c039817f03760bcc00082732dad113e4d8844f2b4a0f34ab987d111ae1b542c1850f0bfe2f2a227c3cd2ae61f4446b86d50afa3904b3e8e4684d330340a88c4c83df0c0c49e8039055a26fc227826903de2a4c1e085a70db221a453e41ef84d2569433781ef0db22c82337c3c10b4e17a44428a9484d32a241348af4889f113c42d89a70daa19bc2c081ef1789269e2d389a70f9e21dc40b83c124ca1d564348b3c889f04fc42d89310daa1f3c60f8b31183621b4438975f074e1eac8e08831182e070c0e287550ea6042405386850dfa535c5e8840b082e304c0438665089d26fe01c893d137e15bc54949bf855a170c4a4813e937b2bc4556976315e91cbe2e1877d0e5d26de08483cd0b4e143c36a81550aaa321c351832f0e4a4fbc97092688607061401c893d060630e44878137136d26ce4d98020936f2ed47f98b5893671294397c87509a5155e73395051a250c0e4d9893d0072170c07385570a6a134418145578b5a5b642ab857d0e5e1b3c63a49b3927a00e44d8c611189926be09f8afa800f0e9c2d69529201217249118006935b16042be8e44934f16042c18b3c9347160c2be8b348f1b04fc546472f87c6390a2f4c5810afa30ca2b7d4f9270105f62b7808880b7135408686ff02fa1e34b53872f0bd1001e02d80070385263e7398dec927b00e46ab8bf501d23572311c2751279093639681b2807300e4126898f1a4234c41eb958d06a2188c4b1498f849a34844d1824d135a2b244c791a5030a0ea42e6886d109635745b681510b06349c15c834b28e6356c8fc88810dfa3c0c6a1498f934e25544c78962935b04fc564498f931e0b9a4d5c72d1a4d269e1d48017003625524d1c24d007234c24bbc6cd03e520ae8e089771b01029641580a505fa4e4a4a1c685128526865bc8b512ec62dd242dd1a5027d0936126885a933b4b7447d95da8af715ecb569392933321b47004997963e2ae4acf8a7a932b2d4c3ed8dc293270364262494388e6) (q (ReplayFast.packedGroup 6 0xae41a68ddc882b0e342d68baf0b9221b43d5841511ed113e0908ddc882b0e342d68baf0b9221ac8dd816d082a5b241ea802f06a20ea42d68baf0b9221b48e0886b089e53fcb9f86fd170a0ae437c82f500020482227ccdb0572510468c441599d60e8ea7f8b94871b05b4007807b048200bc0968041183a0cbebb680a711d909060208be7043b540459d416d82da569410e89ad2ec108761ef804102da00bc9e2824082db56fcad8816c8397590c406416d80822cec5f386731899003e0e5802f001e0d441a6816d043a14dc1978da50792537c497831a865f00bc0b6821d0a6e537c49a9761039700bc0b6821d0a6e537c0e542419856312c60e88cf17cd08760b6802f0a6e0874017800f069a0d441978240843b05b4017800f06a20cbc020838d043a53049e280a72e56307c5ef889718290e3629b802e843b00bc0e5c00f06a2010419781cb2e5653b20b6c00f008205b401794df06a202241a6832f043a4eac43a421d8b4e072c10e892f0b9221ac8dd87351b4908762d383c3071a0fa448a881511522e020e5c9a30b9221dc40b83e9074505b6017800f06a20d34197804102da072cad2821d082a5d843e48da4882b2cec60e8b4317cd0e8eb8b8bde871b1cd48dd96668637035ca944241863616b42e4886b2376090418ed6c91b4909062d6849083ab05640ea41cb8042169c12081cb063723bcb8441cb8b4e09042e4886b10ee46ec40b873503963692120c5e90b9221dc40b81cb183905b64238bd92ec2320a090c2b91f8e07f40904107a45e57ea007c041005e003c0b683b529be0c7408385c304820f541fb831b0a7a19d426897148483170c3be83a30a7a10d2083d73d0482041c529431d8a6e04d494e8719035a0be400694be84133154a7f8b4882db170c66c82b0801f010401783d905723f1c1048749076a0e340fe81212dae508c3a081ad029605b4158884107ee1d5c252973b001e1c7439285cd10d621448f78afd04832d1ca7f8c52801f0ed43a482b9044a0a6c14b82912cc6003a104c3d90b860ac41d4969883fb06f423641cb87d25b8419b86d91b8d041e43687ab00b33164a878b4c80830c741ee82c5005e0104a6f83b3278a53040e5812d23ca157c0fe91c702964b6498880472dee541c2d480891c32170c3bc8ff1213e43ec86895070b8659142a385c921de110c4358241123a0824428805914a101061ee802f082a0ae40b385f1069a3f1c97182252a0e477ca86856901ba04840d681070d1e01049ad82f8882b0c741ee802f2a0e0e8e1138088871f15f470084d526cd0c861e28583234233fa18ec02f06a218ac01783dd2992170c18e94df0ee90c76017958d07ba532418dc22709490bae0588894844f04a45c2813baa02336a094c2ff1a3254045e5402f858a04ec01785c3044e04a4152873f0f3247a2134c019215e145c87e4227805e006c162813b0b86089c39f812923d23cdc01785c304d104a6017800b02520612134c77f1102152a113c02f058a0a9409d400b827e00bc1d882c50276094400585c305d61dd41528269030a006c39f82271e6e2612134c5c3058a04ec005802f027e0bac3ba82a5076209440c2873f1e6e261413442eb854a252215dc1b10b9221ac8dd83d1250655c464a95430a2a12f49df425987a253ea09ecced29fe2e5a017c00b005e04f409f85cf04b2169c3e7886d10ee470440b82bb05d626f433789671576230455742eb805e04f409f85cf001609643e7886d238221ac8dd82bb0e6a0bac15c82c502760f642d3834b2882113a175cadf1556529c57342bb95162a54a538a8284b304fc03f878d15f62acc58985ad10f904f6017807f0e5e00bc03f85c3027a0ae41a5863f0a9504f6316813f025102f603f89af119a29d2017c02f017a21d400582c5027604f412c83d90f460ac212fd2b90635096601081810252555c85b42278302219c094413d8a6a10d205ec5c30eea00bc94e80bd07521c5438c82c502760f542f3800b07ea0aec31f838707120ae412f84a5030204a42a782eb05be04f400582c50276170c2e0825909f211e401282270d6611bc11442eb894e0be49e984ff271211a422c82ea84bf170c005853509a2024c33a90e3220e3f9c1238a9f196203a45ec42598b9a21ac8dd91b309ee05542d68588805f0ac401784d282830a641118600805f050423e850f0b8610d4888845908d211842359105223643ec7f8863b005e139a0a0c2c50276002c2e1877507ea167c0a080cf05320a7cb0282591172105435985cd10da1eac2ff961529ed05062e187750b3e0fd4162813b001605040db96dd243e0c84053822704be0c72113c3d507520a6c148822709950c7618e807b11d90c762e185cd0aaa21ac43891b30f523a9c27b41418b861dd42cf83f5058a04ec23e800b04be0e8c1c7814105364f3412c841525fa4cdc327831c882b553c10685eb063905061ea83a90aaa080c0a096d7070e0a8c9d9920d041a08a212fc59f057257fc20a829b04bd105615c83d5064614b438e43a38012143c2e1930f0b9a21ac43691bb23661eac1c7855b05364d5441086590c9e198c00c84d108d6105497e804b09ae17e419d892707f230321c7c5cd10d646ec1c783a28ab7155402084fd0f6208a22aac7f52d962bf2265d5dd04b2132a2a8c9030ce913de5ed896f17ad135e2d480d71072) (ReplayFast.packedGroup 6 0x37e06f818780ae170c3be85430869037e1eb812900ae170c06f9601030e5434b0c92e72b7a1a145e58bc310022db20c3cb8916a654145b240df8252015c2cc85c3170a059c8ef950d069e048c2b580df01ba1a3c154841d035a150c898956a81eb1074b1a865480af015c07a8187080254146a1418781ea391a04ccd451bca191c721405781ea02640af805719fe586c70b405781ea02640038e4502be015a07ac0f50366061c01c85ab0afa324c3708d5a830f02640c384bf2a1604dca8681b301ea16ac2be85c510d646cca2586e11a4d06ce0c380f50132179409b822704ae09fc2d5857d0b8a324c43591b3289637e40d987251b8e059c1c6950c84ff15f4661849f1a2d095e2d5857d000e1714415886c844f02640c3800700ad061e07a80990b42057c01c8227030e143cac6950b2a0e57a41ba83bd039a02fc03780650b861de4003871f0afa095c2d58007260609fc3ff91291fe2228c86e4187844e02640af80390b4203d409b84d5030e4e5408488c51ab616ac2be86e0830f061c2be83c51986241c94142578b5615f464986e11a65089e04c815f01ea089c09b958d030e026407a8227026e541c1de815f007216ac2be8612844f52b4084815f09aa16ac2be85c510da21c4425889d09da1bf452e86850dc2355c36586e2830f34c4a828cea82bf415c0c3815f104a0bf20c3c3dd0d1e078408f80630ad2061a07ac099059603d4113958d2a1617946ec8cef1a6a12fca698dfc844f0b2c04c81370b4e095c01c82270afa113c2e28c9310d638c491986c51cd1089e04c82cb026e484405394ad0212095c01c85a70afa089a12bc5a70afa001c2e2886b10da1fa402b82571926346c718839d016611d465981f904c20dbc1b8848084af001c6688d851232367a02bc3dd03721d24a5685a305e20eecaf1825700ad03d61658099000e0a0416681372a16541c2f280cf097e0ef401c83e7101e204c8e087a901ea524468d80b31c610b36165857d0132169c26a8321059a324c735857d0b4e171443b881705e2223c6e443218b4e15f401c83210b4e15f43f1844e864312fca86974108b10b360038cd11b0a0c842a982f11b3d0b2e16582cd2b1a37ea166c2cb0132168400381370b52135423c8039079211b49ca810905990f260038479007215f4a5692110212029c113d2ab09aa1fa442584ed1a32357437e839d0496089a165c5a9059624cc2be8458859702642d483df20ae15f400385c30a320b2c38f877906420f24248c707225111e646f85191aee11b66498dfc88b3001c140928c889f324c6af43c9800e0a04b158dca8643001c140962b1ac90b2e8ef81670595089eb2f8a5c8387001c6664099838656341138099065e0c8422741c38792089c04c844f0b520cbc2c180072a02466467d8cc510d621b41cf91b30f56512c0e18cd70212059c1a7950d035a033c03d8e8a889f540467144018c2232d21e4c22701320c84197d5011a01089e5d680998afa02641978227049b181c5c14227844e16ac01c844f080209340b3950d071a1c940d983c90041113e003958d082b5404660424d800e0934a808cc6849b16ac00394ff049a32fa200c00729fe33021e4c4a5075e50d2197c0990afa089c2d5832f29fa2e0a197c3c50afa001c8d08ccc844f15f400386071706560466840998556179404c832f011102662be8007044e02645ca81672a1a0f241c6872503650e361a7838c879315f42d483b58b920ece43683a38f56245a1c6c299065102665af85a90b9221dc40b886d0f5602644934351a896469c447432fab1a2eda181c98d17950bae365876a859b2314735419f9bfa37dc0cf8cee848321ac43691b323820b34a25897315cd001e197838d06a20b14003830300720bac1208b3a85d70b141a882ea871b55d40174351858a001c49e830329f256ca197c2c5005e001c01c83030b4e0cbc1a8838d16764f145f38c4b10fa30aa1c6c02f06a20e34b148bae86a30b14003803906a20cbc01794df16750d4619782c5000e24f4017835129be0e342be892f08022d5a1c6c2c5000e5b6449e4351800e0cbc01794df126a0b14181893d079a0e341e982b9005e0d442d380390b9221ac8dd9441113d0e3649a900902b22e12197c2c5000e0c0c2d3832f058a001c487893c865f53fc16282eb800e00e45f342418b4e53fa09ecda9079205648044135817e073a020c4bb0a35003eac78dfc800f00bc0078007008204d443a929d0e3213fc9d582f8808300bc00394df005e003c0038749076a0bac1208935027a010218ec5cd10da1eaca778b3a85d70ae41a6844e82db37e4bb18df2827b0c6ca8083c9170901063e48cda800f0c74ad2802f063a04d40b6800f0082001c1d483511bba0ae412085ad027a0cbca7f82eb170d0cbe66e82eb879253ea09ec5ad005e04d41d483511bba0ae42c085c910d646ec09e94ff0a6e008439a8994827b16b42c085c910da21ac8dd802f026a0ea41a88ddd057204f439a8537004104f68e087ab16a655b48f082eb0dfa252a003c931065e16b409e83a30b5a172443691c10f56138c162802f031226045aa80072d7e47841e48ce10dfa2df41a6894a865f2f7c59894ed29fd0c760b6800f082a0cbc18e8df8865f00bc096807b065d0c761c685ad0b02172443591bb005e003c20a83b302da0c721d9c12d0766)))) (q (q (ReplayFast.packedGroup 6 0x19b403e857d0076379203ec7cf10da21c443788770fd2212c44e87b7102e1e3c6f28df719de045417784eb04960e7437e870300fa297434280ab04c61b8c16386c30d9206540a780d289770fd48744057964e015c3a784bb0b861dd4100816119620eac1eb943507ee372431085c0897705840c280570a1a37ea02bc0570b322c9c25d8201007213ec2c18bca89f70e541f044bb82c2170c27d8dfb075616b425d85c58eea50d225dccb3040200e43108dcb0976170610a89d88b5b08041eb960102c200e42e186b12b7a029c5e585830c0e081a27dc20102c215a40c285a700720b141da44cb89f62e0a094c5ad00fe29fc58284cb025116b62c1857f1751167e1cf95671c5d166e5cc97010b0653f410340578b36080401c80570b3e154c586828129222c54465814d102e2bdc3ee91a51579167e02b8201007201fc09b82811c8d015e02b859b8ab62c9a02bc2010072166402b83950aa62c342be83e080af00e416291a500ae2ca457b8e230f0a57a49c945998b861b74267933d2215163654b8969180516264648b2e8adf16b495545698b0615f45d8420184022fd43088c4d040315bc1008d568863170c448420181d215bc6ae41fd92461f3a0adc3b1069a07f409082b9277a3f1c100405b8b52135402d843102b6146a28ac5810a2915762d3828115625d8c583455ba48a05821e4c47506d20f222aac13f15d61ba457a4553a34a05822a3c07f0112169c4918b950252375a29bcaf3172a37840b08b83030a13ee3d5899887930dac24040d18b36170c3b186cf01a2029c1e484170e8211cc27d452d94de031c575407f80fe006c0b0451982c22ab4a7f8a6e8a2b20142e5450d87824a3a285c161000e2b6455487db15a913fe0038b752a02332a27cc1612ec62ae227bc2a502c10346367876307921b8c05384730d0a58c42bc407d80fa034447f44edab7a1b3c3d944e782c22c9226bc161158e257c56544cb8b4e16ac58a44c794a653d44c544c58ec653d48cc44bda5f2510c0e7426783f2099a25dcdcb2c2e32ca253d08120aa145c83d449f80ce05fa23cd07d048641ca0e4d2f928860722236c3772ac90d8e1b18dfa88c34944a1b807103b9116e17e81de88b328645b6444f924a2b6221bc13f14f508166f182051ae90cae6fe8df70656376220ac4ab17f9103e1cf886d20b221da15ecc1d057a312a200c395292504861a68120879316a44c942d7873e0b5a15fd415057d0df62d784c686df0ea442043678b620d9a1b6c58708b50d8e28787c0829b0eb40a6431d827e131200bc3ad002d06ee0dd850a84a7173c066400b8312002a05dc0bb04a5007e23e801e827f062409f42d58afa0d8a0b9c3b902e50ade3658436844f1184521421d905e55a20e1d4fd2d7d05860b08057043a2f9c2c1822682c308740e181612b222d7a10ed501038608740b095911786095e0748bca843b070c0b09591043907ae039927082c3058467f81eb0afa0584113ce751a3107ae02b8be702c305840f58e4101d2391a0b0c16103d70adc0f58007044e16b412b97631b2e0a0429e802084af0adc003822704ae366c73285ad038615f42e5886d0fd20b547168caf0d3202cc30142d58b5a15f42e588710f52487c0538ea6858f0b2416382ee844f015c62380570386095c113800717fe0adc38f83ad2d062f641b7840f2c2a1ae2113c227056f0b5412b9211014e15f415b42d5800e015c12b831d0afa31342d585c5073a484405394ad021221b43f487fb17b22594130c60304c21a141b682d514b90c7690880a70afa2ffc15bc8e52331095e2be821d0b5a172c43687ab1cea249a10ec057043907ae00381eb04ae15f46bc8e0f056e524212bc05703d6070c12b800704224844053857d184635e42d685cb10e219d464487a903f203e486490d107ea4bfa0f5c25703d60c742d6857d0b8a21b48e081c3075a001c1be8c931cca5a0c33a8caf03f21994864437d9b360df46cb431d800e07ac02b8c4b17fe16a464941eb84ae07ac90880a70afa16b42e288710f5253cc73a8cb083d7095ca5680070422015c5ff80570cea07ac5ec8965010a069c7fb425780ae0c7412b857d09862f2a18ec57d06390dbe1b78c4a86e3193c226436f988e259461886970e0e44fa190c13d1bd50b362d686b485970f04378427f8b5609fa154c4e12c75095e2be8e748387095c0e18df3051303a46fd425780ae30740e1c05704ae2f9c0e183952b61095e0d9825685031a7c700427f878a1ffa12bc39700ae311c126d1a91899089e02b8c4a841331241be8c4e840b160c12641d5835a150c0a3416180ae30c2091c1610245072e00384148367072c4b341878b0615fc599413b86620752099c1eb1845037e20e863680af015c06f813b000e061c06f958d094a00841d782ab00ae1664a6594b70512564409985ab0a86068c99582090cea4e4c14c81a48277061cac8958d0196129444c413380ae061cac880df030e563447441298c12172a06fc0570b86037c09487fd2b221aba094c0df0196170c2678129233640c2094c0df0b86133c0658bcb17862d7c5d286990166411c21d924b0d96412206fc05701be56440af82ac81eb0e548d440df830e015c00385c301be0aac1a78eab01ea0ddc76840f5a3be15a40b381232a1a1664347838d0266107407a82050a19037e06f81290275) (ReplayFast.packedGroup 6 0x15c43591bb140637220b4c0570b9a21bc3db8dc9045632c207ac0f5026e01f4626805701ae1b5c65840f580ae00e409f80f5029e067c626414f8a1e170c02b81890a9503d602b85cd10d646ec6f640b99bfa026602b8431027d015e05c809900ae053c0b4817d04020cc407a863d164108064928ae682d3080405c8057164216040b480990b5626f40a782cd0b962a44120807d004108060b4814f013216ac02b82010b025d8c55586cb06e5080602b8099017216ac0b489bd0402008403e818e840302640a78057017205a412085cc829f02e404c8057029e05f458f80f581ea02620bec02f089d053e05c81690a16015c04c85ab017205a44de814f007205f459082cd152201f40cf855d026d067e1d687d2831f03a454a417d80ae02642d580b902d226f41d6814f0b4200bc2e1877509f22aec25e959b154505a68d2814f817202642d58057005e094c2e5886d238205a40fa814e82d302e402b80990b5600bc56b8b1f02d213e427341698172015c04c85ab00722c7c1528554829f25ac56a842f15a104b61e2965d157102e605c83df086202e41ef86da817302e402b8b1e817305a405c805715e601f438440b980720f6409683bb0b461d240a78169272a487ca8d80b9061a1a3c0ee817385261bda0b4c0570f1202620a7c431025b02642d58057005e01fc09b812d15aa2b442bf84db10d621b48d99233098104b602b814f025a2c7a0a7c07f00ae1c22096c07f00ae0eec2d18749005e06dc01c85c307b2053c096821102d2133c90880db097e56ac1c893930e8e00ac27e8aa082d3015c579414f80ae04b45498b01157215fc34c80b3154215bc3f48602825b015c01c82a515e502fe152890a81332c9c02bc0570132154c05f803902c208640638169025a30b41e285a72ae2172c396886d181e301c6e191c1085d04b60a780bf0072058410c816904a20edc0968925180104b60db812c82d305a40a780bf078a0f7c01c81610432170c0b9857f0d5a1c5c5fc41738072058410c80c72ae21cb46064169829e1d2405f803902c208640db91e917f215fc20a414f817e0e5401c8161043207d42bf91a9185104b6096834d277a00044c2414d85fe30320a4cc15180a4a0426d40bf82c200e410c82a51839026602b803902c2086462640578aa602fc02b85810afe38b402b8099121a0f442bf94df0e62008c0a3c0e91afd02fe01c8161054a026402b857f0e2502663fc80579cea5d840d880c702c200e418d80d723320daca17886b00ae11d41528dd880af48cc2d3885d0a260d82029c2a50073026402b8039030a255201cc2010072015c02984590133014c09f820100720b140a3818901320eb496b85a1243a02fc03e805712c6540c067814c828f051c0298057040200e42e68877102e2414698414780a6015c1008039007634d2029c0530292031e0c2816080a7015c5648053029e143c063814702c20eac02b85c30eea50d44b14147840205841d586dd0a1e015c01c82c50b86258c8ef9435069e54343d7856b019e58641c382c102e617ac10781470d6256f40a6c0a729ed051e26792d321c6431c14182c9031d031e100814f07ae014c0b081470b4e015c10080390b862dbc0a685830b9621b43d58207018e029c6a096012b7a1a1435885fd1abd014e100814f075a169c287805700720b142e186dd02d205f44ab910b099e13442d08099234a487c4398443082e4e5427192d7154e135c10880b90af602fcae490f721963fb4029911d0c3207e440e417d8402015c2e181612b22154c0528d39128a033c2e588710f521dd436f921082d3053c2d380570b862b34ac885531a8a1a842678d4109aa3c5c6cc414f82fa053c0b48057040200e45b6858303e9053e02b814f0ab62b220bec0571ab9053e10080570072053c0be8553158e03d455f417d829e015c69c85c3099e1b741008039221607d43658d2e829f08042d3805700722b3469a8d4502c246941ca857d1c024a346a083c910d5053602b8201007235142658b6e82932b2402bc61100ad051e0b081850402563401c82c50292059c1a7950d019e57a4b0c8147035a01ec47f414985fe1cec00c898d099636ca069ca7d17062c2a068cdcf0c1a2e32055cb930c1a375203ed58d0299015e100803900ae01f43a7855901a202ac0c2802101a6053ca8e87ab10da05220a7c74f124221c406c87a9111614d45ce40d3865e2ec2068c07d0b02015c09f80d1243e029c26240d1840200e403e83a10b021d3c068818507c2067a068c05700fa080401c855901a20e842c0874f027e170c2d387cf0a3a21ac4808df7033e48cc60c91b90186250a068cde51c860f043ed8d01251e0612055ca19179501f6100805700fa02ac068803901a606144bf8bca81a704fc2e185a714322f1c2e680d90d9e21aca7b88ad2466029c34284ec81a304fc90f80a712b102ae100803900ae01f41628189027e02642b4919910da0b141d1409987ae16841d6921f272a21cc4ce407d80ae080401c80ab02fa01f402b82010072026402b820100720344398878e81a3015c3a485a7027e08040dc85c31bee240436785cd29ee22b441d886b10e2029c34288a124661ea4ade856b01a101f603e8057040200e4055c17d143200ec5cc407d80ae080401c807d013300ec6fe407d80ae080401c809902fa045409f84d505de)) (q (ReplayFast.packedGroup 6 0x2d7c1ce94790d960d94456868500c2016437e834105a102660558098817b002c21b40b9815601f42d5800b017202f42c185c910da21dc3d588172a3a04b428c40bd815601f403f83c5001629ec3988974817302ac03e85ab0016087409f831d0172172443687ab115614b205cc00b027e0c740fa8a6e815700e403e816101560a940b0821d0b5610240058546815700e40b082a502c2087403e80ab0016248c0fa40ab818e16ac0058b8b0afe136c435886d236648cc0ff407d803e01f405580bd0171034650c8b268173007c03e80ab0b0602e402b88fd16862af449c8cde815700e40b080c70b4e49ec43688770f56205c152800b043a166c447964b1b6101f600f80ab00fa02f602989690b06130c55e407d8b0602e402b80bd0112545442a807c817b169c50c94ff157902e600581851432087409440ab8072007c0b082a502c2031c93d886d0f5608742cf401f80162f2a007c00b001e2ebc01c801f0b56172443688770f56205c055951d2e8e2e0c05c80d3061656844b08ab1054a121a05cc00b001e2ebc00f85ab0b9221b43d580ab17060e7c01a80b9078a09fc207833d193502e6005800f175e007c2d585c910da1eac055951d0a6d02ae0058bad001e002c00f8cc31791007e007800b0156007c06383b324f5007e00780ab003e16a405c40ab80162ec45e685590502031c53f403b867e1f32007c03b0b56003c05580b9830a031c2c185c910da1eaca8e8b8329fe2ac2055c00f018e002c055857d14e6173443787b7017102ae007803b0b56172443787b7015602e60058bad001604543338b4c8157031c04c400f801e05c204cc00b14f501fe0058b94801f00e400784f7043a058203eca9717d20cfc5a1401f9432007a01dc6d10075015e0058b992a0233ba01dc00b122d007e2658b0c801f002cb7f800f0b56172443b8817003e0f14b32401f80165bfc00785ab0b9221b43d5801f027e002c06381850179007e007801f006a01fc269403589ee00e200fc00b2dfe16ac2e4886d10d648cc8d980ab01a2132c2608b8a801f002cb7f813f0252031c2d383b48017002c07a803a8017044c2d580b9001e015c005801f030a04dc03e8d7119825d8c04c8d74803f007c08980b9001e015c005813f0072054401a819f243e029c3198c64806b015c0898151003e16ac007800b1ae2358401a8cc12ec6050c6ba4035803e044c02b800b001e35c42e6886b236600e409f80b9006a170c48580c30e1604e46ba8127061a18dca3c856b06ba256cade4113801e015c005813f1aee487c053863318e1007e01d801f01eb0f142e6886b236621dc40b965d00ae5674007800b01ea5a1c66540f587be003c02b800b027e242c4928c6e803f015c00580b900720f7409f85a1031204d402b800b001e02e401c83dd029e16ac0c485c31ae2007c6ba9763051a330200fc0570016003c6b880b900720f740a785cd10d646cc09f801f01ea1c3c6b0401f80ae002c0078d71007204fc05f8cc1077635ac2be89b501720f740a785ab0b9a21c444e85a10312007c09b86cb05d65d2c372872b0e4e1a14344869310c6297492b86fd05de0e3c08481131e9a073c05384c6829f04fc2d081891aee04d61d69395039a21cc05392dd0e22077205cc03b001e015c0058bff001e015c00580e91b2d00ee00780570016367201ac0dd2db900ce3988904801f015c01d80330b02003c05c85ab00721724435886d236647041528035026a04dc03e825905e605a40a74135806a00e402b800f006602e415285ab13ce370cbb18cda806b00cc05c803900ae003c15285590b56096402b813f007200d4bb18e41033e311a01ac13519fd00ce00780b900ae00d40198dc302a204dc03e814f988e0f2ca7d40358066173443591b3001e02e401a807d01d205a201ac0b900ae003c09b89e70b9a21bc3db813f0b424e54084866718f900ce01c814f00ae04fc007819f0b9a21ac1d680b9006a00cc625803900ae04fc05c800f075a17344358033033e05b209ac19f17cd00ce8d991bb0b423254aa194c52b0a033c0a586bf0e4a5b7447c825b006604d201ac039029e015c09f800f033e02e409b8035189600e402b80b9001e04fc0cf8137006a05b65ec85cd10de1edc02b86330916199a0a7c00f075a00e41ea8057027e16840058189029e4e54439814525ba4e4c0f0856d02e505a63878c0c829f053c05c8057186216ac16a8bd8829f096405c400f801e1d3c05c80570b0216ac09f85c910de1edc0a7816d19d5053e38581090cce320a007c0b9001e02646fa8da70e1e5b0c46b400f801e37e40a1c5c30efa23d2007c0b90b56015c005813f0072003c0a7813701ea378c16a8c8481eb2f540bc83bb07b216840db85c30efa53aca55940d2a221aac0a1872105820a84441400f813237d4b84800f183d02e605c80570b021d3c0c48dfb01ea05a43cf818500fa16a42e5886b10da46ec8e0817d2ec60824b648dc482fb337cba98be882d3169c0b497631ccd05a601c82a51a3103d66fd80b900ae15642c0874f031203d43cf818500fa05a42d485cb10da21c48e087a90a6a3464bb182091c1a035c44541699c863404292976281eb015c2ac85810e9e04fc01c85a70f9e469443691c101ea067c0b4898f041105a64c78be881eb1604721866b1a0102e605c80f502d204dc03e8c4d0b9a) (q (ReplayFast.packedGroup 6 0x6e00f8031001e001c017803904a2006c01983dd006a0a9400585c31b862e1c4a48b7f0afe12aa00fc00f005e031c2d3801f0b0200ec1cd962b001e001c017803904a2006c01983dd006a372201dc01f0b021d3c0078007005e00e4128801b00660f7401a80c70b4e0a941d8800b0b862e646fb89fd1b520cac2fe85cb0d0a1a44343886b10da22c442887ab238231e4ab681ef014e02b405482830002587c16c80bb05fa18dc2b5805b2b7a379200fc03100760efc00f800f005e031c2d38868807700c400f800f000e00bc01c8251003600cc1ee8035018e0a9400585c31b9625240fe819b1b6100c60078007005e00e41528251003600cc1ee80350062031a01ac3b12b4e059c1a685f12f365ae2019c035001e00bc0638033029a00ec0078007005e00e41528033006a031cb1989251b4900ee01d8035001e001c0178039054a002c2e180c70b4e00cc02780531292303c60f83cb0ea9014e007802f006600d406385a7081200d4007802f018e001c01c82a50291013e01a803b1156003c01780c7006a58cc0038039054a3694019c039001e001c128802f054a0ec42e180330ef63cdc79c8984807700d4007802f018e001c01c82a50016170c01d8b3d166200cc4a483c5030e162201dc035001e001c0178039054a002c2e180c72c6600ec4a4877b2c5a2e1a01dc00b001e00bc01a80c72c6600ec5bf857f06065d6201dc00f005e031c2d38007001600e41ec82b9069a00cca2083ff174d00d601d80350e9e003c003802f00720a942e180c70b4e1dec79b8f3923d2013c610893f10d1013e007800700720a942e180350e9e1dec79b8f3923d200ec2c08855001e00bc063800700720a9409e403b806a16040078039000e0a940058b3f2ec22e6201ac00f000e00e415285c3006a252400f800f000e00e4152803b189d00d600f8583001e00bc06385a7000e00e41528035185e30840cd85ca806b007c007800700720a9401a803b90aa37f201ac039001e001c01780330b060a9400d8855064100ce3a481bb02b5003e00780330b5600d402c805300ae16043a7803b001e170c3bd804f006616ac04c83a700fe17244d2886d0d0a1eac8e08c792ada478408480a70dfa535c20b8434809f003c6cb807d0132015c11083a7018e169c2c0803b001e22ac8dc85cb1ad21a1443688710f5647044188c792ada478408480a70dfa150ca6b8d670816013c633409980ae003c005892516e101f606385a700ae160401d800f001600e42e18b7b1aee070c2fe885510d236142e5868518060efc4368d650f564704091816718f255b48f08109014e1bf4ade94d70ad6037a02bc0330b5600d4007805700b353fc666405780a600d4007805700b216aca7f807f0132087403e40999156330203fc13f11562b3a02cc5831b3e2b6c09f84c3043a334202bc035001e0584063927b10d621b43d5805700b201f64558d7480b348cc8d980c70b4e05842c1800f043a22ac6b884c11ad1015e6cf8d772c9608746c2403b80ae00ec01985ab001e0164029816129fe33144a08aa880b300ec02b8581006616ac2e4886d238247843a788ab1211015e01d874f006616ac007800b0072268449282a516e100ee01a80390076015c1528583006616ac2e4886d0f5621ac8d9800f001653fc27f8cc50ed22eaa02bc0350076015c09f800f0b8635d44cf81ca80af22ac019403b807600d401985ab001e53fc4558aa900a62b3a01dc03902c20a9401980350b0600ec20281610b86267c102403b8b0616ac2e4840910da20d43d5886b001e35ac0d78d68806b003c0058b768067003c6ce403186c61f92007c07d006a00c402c85ab001e160c2e4886d0f56547405e85ab0b06172443687ab2a3a21ac8d9800b00660c2c4c8851903820612019caf515ce0cc44c8400f80b2003c03e803500ae16ac01d85810b92008429a886f0f6e21c43d4803900660f54018800b170a29ec04c8b9b066a5c840a594691115015e03e803500b200ec2c085ab0b9221ac8d9800b00ad00ee0058bc8806716ac018800b094200cc2c085c910ee205c5ca800b00761852019c00b14fa00cc5cb405980fa00d4018807f003d00c601c8161054a031c018927b10d646cc02c944b10da02ac18589911b4902ae063803124f621ac8d980592896371a02cc16100720a9401880c724f621dc40b8dc9111e37ea018c0c70b4e002c00f8059018e002c01840598b02172443591b300af512c5c2403580ae00d402c8583007201fc2d585c910da1eaca8e82a529fe2ae203fc969164d016603f8581001e015c01a801f0b561724436800b14f6014c5af813f0f56302402c808103f23f74aa890c68133002c12c8b3a80ff002c03e8bc8806b00d402bc0570b56026403f84090b0616ac2e4886d0f565474579409980ae01fc2d5840900fe015c007807d0b06031c93d886d0f565d1c0848207014e21dc40b91c10072048c2d58745001612841ec85c3013226948f086850a8e1bf4a6b82bb083a0af416c816703ca15acade409980fa37e203fc05700fa002c03f89251791015e03e801f013203440c2802100ae545442a858c813301f400f80c70b4e37ec28a8e6a80fb01f42d580ab017202642c185c910da1eaca8e85ab017b53fc0298ab8813302e4055807d00a6026405e800b17860ebc00585cd10d621b48d987ab0ff6) (ReplayFast.packedGroup 6 0x2c152944d023e04ac08483d52b220d142878c4b195e39ac68b81f900b6017447181411f8e5a341c382c10e6e4dbc32582a300ca244202ecd171cca50ec1d68597036e38b406d86b92bc61a640bd89a9013e431c27085d50af1016e65782a51a2e07e41ce834f00b6238c7e3968d05661c942ce82ce80b7345c7328e2d0d721a6442c404fa89a047c09583d50ee6001445a94b2804700cc0058023009e1d3c3bb805b00ba01f41d085b30276370c0748dc880bb057c33b405b809e008c0198da51bf6512c46891c1292215046f0404f804600cc027805b001623cc02e807d989a0d44606405da422029c00588f3127e5922027c0230066002c6fc8da51bf623cca258c1d11ae05643e89542804700cca32805d00461d3c3bb871f009e01f46238c4d1862524421f88be80fb01f42488e4080fb03a42488e46809f00cc02e8023074251946f98c1d1bc237ec02794e319d5017692282b0804701f41ca803328ca008c6238c4d17b20cf402e402380fa00cc158839500160f642cb83b704a2087c1f582230212008c1e188dd07cd008e12883c3036e39ac6588879067a008c159880f0ff607c4a6e407d806637cc6fd82b128ca30748d288f11bad00ce00380331b2101bea48869704e100e6383858700b100ce003807d00de002c01a83d50066057c2d0921f272a029c084806300ae27341ce850f0072006cac288d10fd21fec03881f904c100ce00383130bce1dd401994ac80fb002c152803480df00d4037874f075a1712038c007194901be003800b003e01bc1788c4080df00d4a56811f24220d3c2d183ad286a002c2f395910a1e06dc0e8806f0492238a037c0352b22002c1d682a5286a074490894ad023e168c2f3850f036e036caf1817b013e0aa2031c0071a19015e0038c408017002c02b94e11a42015ca70800b1b3a018ca828ccc80c753848d2875f1b010166b58875280af002c009802f800e0492009c0071b21002e02b8013001600bc02c812f1a85015e009800b005e519402b9491117e3574b578d26802700bc0058013068a0ab202cc5970b7a4a4444483ea802700bc02b800b0b2e0d14a3285bd0e9e0b141db91a5043e491437d83eb0026059422d806f00e201640318db306a2391a031d0531b921d7c6d740598a1e1cec38f890906c64564860917f0a8a06a4411830122d9014e00380531b81015e017800b28ca016402b805b9cd60d446e34057805e0d1402b4059805e002c1a28df900af0a1c0178345055a52b408f92110ffa165c3a4850f0b7a0b140db86a7016e11ec2bc84e10dea5372029c75f1b5900d60038728801700bc162850f00160aaa019d2110776168c0db869a8017001c1899171139a0eec031951b24221df405b882d014a0bf403787ef0ffa002a017c033189a2fd40178c31248a54145f3402f806631342d8802f006a246ca4888bf23661b4c3b74033806600d4017854100a6350ca489643117d014e162874f0e3e03544038e470e0e0c9a01dc0071aa100e600396de806b00d45fa8035006600e46ab803b005e35741d094e3197500ee0178d57234a3574a1d80a7109e34fa01ccd31006b00cc01c803b188e014ca1d80a72b2200bc62685b1006a30c2029cc47234a00bc1d08c4d0b625a44615403b983a00e60198039005e00ec2ab802f007650ec05395910b6600d4b518e46806b1c1c2c383cf006a346201dd591234a00ec72085871c561a2c733403ba8764694053803b2d465644723403b8b6600d42c384d50e8600ec7174039807200cc01782ad1bc237cc027c58709aa468c05391a50e86375c01dc6951d2d00d63fb948c806700bc003874f139900be0198d5b005e00cc5fa8035007603a46ab403b92360eeca1c80a72c922fda01ac007072a56dc5f84033805e00d40198c472cfa236440b840117b100d60178c4d00670e542d9964e805f00d401782c5006600ec0278d5b005e0b1401a80330076013c625803b006a0b140178033009e46942d880d51cca25dc68b404f8b424e54ac8850f0ee60014a6694db01ce15140ce95110e7610e40a6804f13560062027c50f0e760354253403b806600bc0038d51000e469462080070b62035472c89771a1900ce01a80330076356c0178035006600ec3af8e2c80771dcca2d869c8067001c01a9591005e16c43a280331c4e396c6218d531c7a161436681b107a2035426a94c50bf6483c46888d50f0e1ea43f9848301e60a2c11f8ca68067001cac88d51000e31040038e25000e06c4a5681092422029c2d88745007613542c28e59298e086c4688685109600cc3c3403b800e38ea01ac035005d00e692282ac806b30746f996a31a6100ce23f84f0805f00bc0198e6b243e16849ca9591058a143c00d8773000a5334a6d93c701ce24dc2a2873b2a2210e42534033850e00ba018c007062500be01880332b22039c2d78c4f1abe38c47348e49126e1b740d884e9005d00ce162959101ce00cc3b994bd000a516ca124033800e1b742678e5d23a63552018cdf90ffa039c2d78c211a6a37946ec8df7126e1b740d886cf005f13542c284750cfa3b24a14401f800e397a00dc0071cc1003e199811680170d3c19487b529b9001e00f8031124a001c00f88ab0061001e018801f001e00bc063800b0036512c46b88d9108a205c26d95791792003c0038039054a002c2e189491689))))) (q (q (q (ReplayFast.packedGroup 6 0x47c00d80632a1a059c8e7838c80c7006c089811e805700ac08f801b00c6432411e80b3022703a402b40b3aa1a0a6414f86cb226501fe00781510062007c061874907e600ac152807e801f007c15280c3005e01fc0078333002501fe862806380fe018a00bc03b0186007c152801700c60624038819b005e431403fc1f90025005e01d80c3054a00bc00b807100c6004c057834104cd005e01d81890186007c0598017025603a409a401780fe005c359837125f9005ea568017036a08a422883288167015c008807e805704849de401f81860a9401794b725f250f4a2193d1288e00c41f99683003e00ac059814f024a365c05781130236048c6048ce7033d02cea5b944700564f44a21943d03ee02cc34b81a902760594604814905ae1c1c7e8811b048e429a059c063296e511c01593d1288650f497c86990166057c0cf817d181202bc0b6811b0227409c81282471f8502ce0308178805704ac0a086990d2e04b4030813c803f0a9401793d1287a52dc093812b00620a9401792f9296e0fcca2193d1022600aca1e8127288e007c09e8061016604b2093cfeb21ce091c889402ba96e3c7c9e89443287a00040a0818510a606b4ba282910055007e3a7968327a250f4a5b81f7024e214c00f812e824f52dc78f968327a2510c0009745052200acacf81ad02b102ce23e869901664bea00fc0af04ca1fb44638819003d045e14781eb0d6503d61a0908f1fc2080c59c40f38cfe41fa052c105014a15e206fc5eb2d9d01be85e915f031a428a029c0af1099005e28093cc80230d1406f83ad07ae00442df81e1113607342b281c700a6563400b80cd08225ad431884892a2a05c407a816909ca056c03796b3026a020415286212d2603ca089c3f50321037e0088345002e1224029811301be586c07a40538022005c244834500a6067c35c81dc80df06dc18b80a12685014e02980110c62033c00b9515068a0a940b98129024e0f2c2774053850a004431880cf002e54541a2805305da0854037410385d20722008c0110205030e1fa803080df04b43af814280230d1406191a5002201bc08b81272a0a053a037c34503a24e4c06783d703c2030c8d280110abe487405381e500de1f9c46a41e5868a006c0e8939307ae07840088345000e169406781f3007500460e8939307ae07842af921d0136152402282d905260042061c1d1068a0f5c0f083ad2726157caf080c3243907461d683d702ea06dc0e892d10ada157c90e9395008a0c3404e802b02de20b44718345099e079421d924b054600ec8e9811e83cb05bc0ba88e3068a04dc00581d125a2157c90e882d272a07940cf927314b907960ba816f11c60d140eec4cf221106468738feb0322425a0e8c175062a04dc005830e82070d140dd401187ae0eb40db81d125a207840818011072215949ca41d187ae0eb42af856d0dee4e52061c0c3099e0a940e7c6dd000e442a0e5c4670086109a0e1c5b302aa2122003c007187d0706003881e819b001c06641bb800e1fba0d7c0070bc106a60038cf6833f001c687419b800e2b120c5c0071ff9061e0038a8e830b001c55a417d800e2efa0bcc0071c4905ce0038d2482e3001c6e0416d800e38f20b4c0071c7d05960038cc882c3001c6b7415f800e364a0adc0071b2905660038a7682a3001c58c414f800e342a0a4c00719f9051e0038c688287001c6304141800e315a09fc00718fd04f60038ca68277001c5ad4135800e32a2097c007169504b60038c8e8257001c6514129800e34f2093c0071a9d04960038bba8247001c71c411f800e396208bc0071cb9044e0038e2881eb001c73140f3800e355206fc0071a2103760038e0881a7177423840d181ba14a2063c53f282102f67f8818b213d02e618691f4816f026caa440ada15e5de487e40ab8e5a0cec85d40a58e961d3410940998b5e1354216851a80a7001c0298d2480ff001c5de407d8b2e54d2037c0071a0632e4b3e8d1080bb128ca0a4059800e381a014c023054a002c09b853b0051013e00389cc8053001c00581370a7a00a433a8c3f0dba4452019c00b0a7604da011c00b026e14ec01a400f800e36fa005c00b29c200ba005c00b0066003c011834500b22ffc8d2804f1b3636741e88ccd1b2e1a5ca4e4059801600cc011804f068a003c02c8bff130e366c6ce8ccd074a46c46cb405980160a94011c00f0016008c0af805d00b22ffc02dcd9b091a367202cc0230016057c0078bff00ba00e61e182d28047003c011805b0072003c019800b11e61ff41fe805880bb003c6b9405b8046003c019800b08560edc1289245057e01665ff84cd00b2051c4788d9680b336246c2840d1af500e635c89870eee4482011c5450065003e019800b00460d14ac8944d0212013c02d800f00ba00e402c930b181a0db4618405980465644005803300b60d14027800f289a042402e80392876029c1e8806f00fa01647208db30d2e1faa02cc3a10e0e161ca488059118e370c3f686970c0500e61d08c7d00723262037c2a5001501766e48e47090a32c2007cc4b195e371c0078e6a80b7008cac8800b0066013ca2681092876029c1a28597054a072402d805d188e2f64618806f17cd0176053805d07420f4403e807f29c6390203fc4d5118901f66898cff292252a445f405d9cce391c658806f1a31016e1d69435069e) (ReplayFast.packedGroup 6 0x41400f871f2d3a46240fa90c682c70a9458f816302a1061e01880ad019a2c7c0c3818f02c5061e01885930b7a072a056c12f286e07e4056854f163e564c2ee8b270d965e248bc40ad83f204bca1b814b04be02b40c384d1100502b609785dd0159058e0b18b2683f304bc0fc4053952629ec55c80d700a507e6a1b910483ef09441ec91e905ed063e59380cd2ad207dc1528b1f129a5b6c0c741f781ce19fc36e8b2720ce1b2c17041f3812607ca0fac2c915ad07ce33a819a8017002c09b41e3813e078a0f7d107035243ca0cdc19b03dd07c6830819f20c907be7f18fe903223f920f6c12f21f907ae0f68c7c833707ac87a819b21fd07ae0cf81a921e10796817819f2065078e24b847a81cb039c072806d2741077602f8309116d07660048426820f053c08341d5880e5cc444941d3a7aa4e8c773922c83a304bc7f24117822e4bf20e5c4c90bbd07261d59434838f14cc0a141c590f20ac20e0d597056106c68fc82b081e302c406b80f10f4a1e9c8dd87ab035f171cae140598cca01620d4c44b00b102160428058833f112402c419b888e01620c8c44500b102ae0ab80aa831b004401a40db84a2036a0bcc46302f1062e0c4843281a30344352418585ba00ba0c1c625039505fe0c4897082fb165c948803f23c505e6066854124f9020e041805882cf004406691a5164e2c7c0b1cab90d9616d454983d101ae1e44907822f164905860af8fd4826b0164219835b012604d20a3c0672d164abc0bf4113824a47a4219411182223782031c2e100c6044a0a0c65b0c9e048a09fce4102222f0a096c12d1955046e977811b084904ee02c816321f504be2168058825302040384127ab9e288c0624125824a049c0fd8af2824b04945504087810e0162091c4710ca2016208fd3ad001d04660588da2821b0a5c90040d9855e10ac15840599c2203646e6805917360e648d48e0a80b3384406c8dcd078a016470580e928f2497c8d48c2311aa33c41af87f308564dd469b40d99c16384402c80d91c1e0264611810d11e237fa086ce1100b20364707809918460f443b9956919e2592405380af28762e6a06cce110cc21d3c02c810d184606e41eb801127422e6c404959f1bfe33c42c980d9117e46cc1528d372c0259f4293802081b3043461180111736567c67882a500b204346118e1100222e6c4048dff2b3e33c4a9f86850232478437e859327420f5c0dc86611a6e58042938e0301b259f4a3286f911a22be44328d788233164c9d0801107ae104c0ce8129054a580425a410d81d2384206ec0dd06860d040b040dd827e0cfc0a340998b7a06e42ca87492742100ca5e87730bbe04ec24a809881b31cec00c8dab1c21023e04782a501ce02a60b8800703a5023e038802f005200c400783f5054a02a40b3950d0dba001cb0c80cf2bd20364032808f08d6442a06cd0e91fda0754042823b05da0372054c2a500620fd400780710c42062c08f80070dba436487481c1047a0ada02dc58f024501061d486e68077165c94883eb2d3601940f1402b9b2e00ac6ce804101d21812015c9090056016c302402b9212365c6cd8d870b0e06bc2de802b15ae03640868d81234a333401d86971ac654541ed867903c2052c054410d835e00ac06c89091b2e366c0868ccd08560b2c690410d9212233c6cd40d995ae05e45bb40a989aa161c3a18ccf2cb60da445f88c710a222742d784810a3612e4371404180562b5c6cb801116ee366c1d38d8717561ef48d98d9d008219e4a8a870f1ac5010601580411b3600ac05489091b3a0e6c49d40a995ae361c0088b77012a044484f40419b3636746cb8ad71b0e13541b38d63035e1ddc1e980410c0a16f4ac980112d6a2ddc088959f199a20242ed85dd0bb20a946c086852c024b6c25940419b36365c56b8d8702aa06c42d884d5291e050446888d31d121e4c020402b835e366c01583dd0bca19e42a28d7908c210b487e85dd220900ae0d78d871b36348405495932b1a4e840678679029615146cb802b1af102a6054802316ed02a66cd8909073606bca328d63078e361c38286ff0b0e365c0979265199e043408c880d101e1a1c3f887ab038a02a436780d9042e0a2a0bccd8712124c143d5880f2b3a050a0b9cd971cca1c1c720417181ae015a0b6d217056905a6142800e82cb0f6cad381e102de0e020afd5570305056e6e189511b5d050e0a18cae82b31c8c5e4414f8bde5dd2009c01302a20d0403841498222361a0a1cc990e0e31b20a0c1d9291d04560878115175904f667c8e2d2b3e2e9209dc5d70a4d04d68ad915d088e401a097c3990e02236a096c3431be504ae22f9314824b049464141298a0a1cca093c34306763692063c0c724b104961a1833918f9048e34a878b0d79046e31785ec82271b2c6ae40c39962327c17f8c7c80c3522421191dd00c102ce2b19396813316f42c587ad099901fe26c84df0289018e366933c80571b3c015403b8d2e0e941df8339290d00ae04c885706f9007e0dc95a70af20a4c34095c480370a9400d8d13003e19942a28cf0803f345c666801f0e0e150467f401f9a32344c68b801f16be005c8f09465117e5aec66d401fab22002c38f80210a7a19d48b4401b9a2633341998cdb28ca005e5f380e91a31003e027803b002e01c4007807f02a20a9400f80c300620fcc3a4802b0cbe)) (q (ReplayFast.packedGroup 6 0x5372064c007015600a429f85390882005471140ab8052015c15283550be602fc05480c9045a02aa064c0a900520d542f9864d015713340c340a9800e0edc2148139023501fe003859700fe17741f58683030d01fe003948311ea544202bc0572a3606dc02b874900520edc03f81f70a0e537203fd4ad00ad01e68d1800680eb26247428e9480af469402b40718a7e001a02bc2a5005203343bb817e809f4acc63c4045810603e2020c7c5106d003e0078031009e50eca2680a70212015c0b38045004201040aa81930f721ea407c40418082013c02b800f0022024c33a8133203e177488340458082013c02b800f002201e4049867500ea024c0b3800f1fa6054c02291a5099a3f9a022c093001e39f4a26943b008a165c01881b700fe1ae40648feb013e01c40ad407f812601fc7f38e7d250a500a03fc09303e6128c7f340798082013ca2693532876015c00783ad1cfa165c0db85330a56149c0f9849b10bd01d60998fe88083013c29c807f009e50ec03c827500ae059ca268045001e00c400881b7004214fc03a80410e3e05142f1860501fe3f6474d827907a6555a020c041009e015c03c943b04ea14fc03a8031004201fc1368167289a01142cb800f002208ccaab873b015603541f6811f279a11bc23580a9218d0356a2681b7268652ca055c56d25e639e2020c04f00ae01e4a1d82750a7e01d403f826d234a059ca2680450b2e00c41d68011036e0fbc1fa85dd0ba602ac02080a28157008439d80aa808316e402086ed0f024f340a04075a34a5134a1d804500221f5c07e814703024b7403a836f0082034c119407f809e015ca1d807904ea0a94053944d001e00c41d6801100fe569429c802101aa258c2dc82b90696053cb87407f809e015c0b3943b289a003c0188539008a00840aa80ef02aa22e40da80d720a101e6027805702ce50eca26800f006201fc010807901b2055406d81070a7e178a083c04501df3f4c29f92dc81b70eb400895a50b720ae41a5810681b306dc00883ad0062003c027943b289a165c02b807f00f214fc06c834b07ea1c7c2f18605204103661e98ed10ba6028c2dc82b9020d035606a80ef2b6501e603f8057002206040188021009e059ca26943b008a003c0db82ab07aa14fc39d807907ea555c06c80da823f3f547ed81eb02070cec60640db80323f4c85581eb279a11bc2f182df0469036614890a900323f4c85581eb08de08f485840ab97b231340558c0c80f301fc027873b05560f5402b8011030200c4010944d2876165c1d681b72966040c1ab82db01b256ac26488e726860a5c14990c700f210f4054815f231d02a6854873b216208e40b2801880f3060403c80a908ba069206cc35707aa003c1d68011036e5acc17380db268639e40af8e9c80ff14e402740578066013a007c07f0022003c08f8511099e05c4831400f8022487c053807f001e015c1e6964880ff01fc019816680ff020c29c807e81531cec054802080ff01fc39d803100420204054c1eb003101fe0418081031250eca2680450b2e00c41d68011036e0f4c29f8539004201fc1fb85d301460ae42dc814f245e4f4c17a40a3808a051424792dd020203fc191979b063215e414b82790d024ee203fc18906961c7c0a192dd17b2055485940718b7650eca2680450b2e06dc2bc807100fd026e64888f11961013e0278031813600c401980a3015203641ea8011021b018c36e80e704d6419a06cc18506ae52ca054d4ad0b460eb43b08507006200cc90894ab0c521d240db823312ba1c849e382ab070e0a5413786f30219028ea2d809b81361dcc00782850022039a04dc77302d21dcc00880a8811f028c04d9236811b14f40174067828601640b94035a65a06b2017c53b006a003c2688285039d004e033808c800f00d4003808f023d001e01780350062004c003800f0069001e14280070dba12ea04ec3d10385010615c834b07525bc40204071836e0ea41e982b909e609e404e95e28047008c8d281fa804701c4008802280e301c406c802e81bb020c7f0407180e2036600880d880e300440c680cd01ba04a41a9807101023f844a788bb00ce077c2df81ba8253033400880dd031a07f40ff81291fc107fe4a79503117507f6008835a831b06348d181fb80220ac2046c08d0a66288a0fcc59326e507be67c81ef1a2d07d61e193d683df1a5468941dd981a371cb1f8da48397191437581dc832f055c0754187a2b6401c0d4915e82f70f64945852f25c505d609580ac82df1cec00c8ead02c9031e2de81232e26031cb22416583d6327a0b1c337170905760cf8fe682a3458481f411183de3f9a063c0c708424ffc317837e81e704445ca40eb8106065a056d0fd21e606448834053964e054400f93a10f122c7a00fc151019a007c02986170041014e0b38021164e026402940a5ac32059200fcb1f015a0544593801f0dba02941d5816307a61b2c06684c90b2603ac0dc85bd2b2605bc0ba96010a7e58644ee817b020a3e7c2bc40eb8d9603ac07940a5803e033458f80ad02a2061c3b9816307a6029407586dd164e132436580f2814b13242c981b90b7a14fcb00961109661db40ae80df0149058e0c095cf07ae16f4aeb401f963e061c0a88b270d9602b415281630e12564c06685bd0a7e13242c98773037203341f983f505260a7c8b1817b1f3e) (q (ReplayFast.packedGroup 6 0x4db40008661001a05140b58061023e03240398049282901ce8a280732c0a108a024c0490936109ca9e85ef012101ceb0292cf01c652240e34061805a5de49b68214801b00042a64009805a4db4004852b042a002429181290cc20184016936d0002003421181af02ee47d48a2400d80120234016936d00024c3c00683f51d890036094940700e600340c5871f25fa0694886407383720134a03971305f21dc420f80c7001b0494871400980c200b49b68001280e030c039856b0aee02cc004931f03ae477431784990a9a00340d1807f0ee2566406382a702d20a640b740c783160f5c1d496aa80ff1c7c04c875b03810026000854d005a4db400094070346067417c80090846109c2f5820f018d0026000802d280e06740d182f926da0024006807f018e2f94a5c80fb853205a2063c0c702864432063c005036101fea0387d9084217ac08e882117ca059403f9182818700b49b680010152026c3ec84230842075c0048a23001a17bc2f581a3018e1cf4410891303f501ce030802d000201cc51189b880e700b433081a301864db4000940716122f9403988210bee17ac08284270af203bc0064061805a4db4000940701f60124254941510fe126c21385ef0bd60414b9986610246018418f80ef023e04740c081bb0346067417c81fb041f0fec5f241fb828605940fd40618002109c9b6940703720e241bd953d03020184363807303462f940a18f28824700042139407011a149c1c4837b116654f403082fb00e60d5c2b381a51e5100b694497790245000607f8071005a01c407f80930002082633a811101a63fc2000c07101fe000401680d301263f9a0e8c0d31fcd00b60418085154100060168107000203fc03880530126020c7f3402d81fe041c000805300e2024c08d8661005a28f40418e9e800303fc0388093020e022400080cd010621840e840018002198408d8f37147900b603884cc800303fc000835b0059000607f800106b204948b24001841e107410485050a060ae410882fb2a9e4f5400082af27ba47a42bb926a842303fc038809306ea084410ad18522fa067c80d4211820e01c49459307286e0cb2107c0ff00e2024c0668083203508260388674805b00b48b242078caa026c06a4205883204d2080c661017e046c9ff804d0a0a128c249822703d617bc1028101011a1382102c04d0202478cb9341d9a4a2076421c4201811a03fc0aa925103b317ac0ec41ff819a03fc04687d883ef02fc08d849303ee07ac2908015a4a210e400a96e883fb11944cd407f80fe45ea0fdd17f00fe46420fcc35b065a0d6207dc0fb013650520fbc0fb023613d40f541f3a2363fc40d490fa83d719842bc41df8cea02b20e9c0e700c609ac827907520de0d2484141c59be638ac9eb8bc280d706cc6894037806e0d1a021c04300d6115a062c1c50eed027e06280cb013e063a0e7c3c32ce503c60788c1c837b2cec9eb8c1c835f026c0de91fa82330464419883d23761f1c0d740f19bae03c45ca41cd974a5164717408f967620246154007811e001a0e3c1f9000d070e915800683771d7400340138026001a063c0c7000d00ce0198006836b074c00341a5838e001a072c0e5000d05e60bc800682fb05f40034147828e001a0c9d22d000d063e9d18006807700ec00340998132001a00dc01b000d063628f8006816702cc003407d80fa001a068c0d1000d062e2c58006830b10ac003417f91e6001a0b8c843000d05a6352800682cf239c003415fa89a001a0add3a1000d0016002800682b3564c0034155aa8a001a0a9d4bd000d0546a1c8006828b51940034141a70a001a09cd291000d04d69788006826748dc00341298b76001a08fc5d3000d046e2e88006820f14cc00340ff8a82001a07ec539000d03ee2c8800681f3151400340ef8b7a001a06dc773000d0366264800681ab177c00340d38bba001a064c5d9000d02fe2eb80068157165c00340a98b2a001a04dc593000d01fe0cf901880af2f6404d8caa80970564015402d831603ea014c0070b2e0edc1f580070052015c1db8251005a0f6437b8648805b00a402b83b7005a06dc41085f728560a5a014c00700520a9421583b7036e0e2c1c2804a80af46940038029015223ec152802d044617cc1a98069019a14fc06e404b86b6094443c83910eee012c0c58f7c80971ddc0c7402d800e0edc2cb804b039a00a48d280cd015601fc02b82a504ba0a142f983551fc2020c29f846904ea00b2025c00700fe0a94014804b0cea14fc05488fb017e001c1db82510b2e1d448e681cd0dee20b205fc05700520a942f9835322c9012e00382a50052015c2f9835301560edc2cb804b0a7e3a440c3404b800e0a9401480570be60d4c055807f076e094412e8285005a0004171827704ea12c4ba7815111f6591c0258e2b004a4b7c14e86f6805b1c7c5f28143227640348b49149005a3d5425b40ab800e00a41db8597012614fc2f183ea8153001c1db947c80ff01fc00380290126080c29f8e2280ff0a9405f80ab00fe001c054853f0852032406a844c8193001c29f83b70b2e06dc09180d30ba2520ca558307039902a60038029019a02a42a681350bba23d203fc007015600a402b82a506aa17cc05f80cd076e16ec29985390d4e10a409a86750bba01fc2b08785062214c2055c0070156032429f80d5aa22) (ReplayFast.packedGroup 6 0xf64012805526ee00f42ba819304fa063a02ac003013615dc74386851cf612cc13a8e92807b0abc1ec82b926ee3a8403a40278006009c15782b1004a00f47508e8317ca01d48f482e2807b009c15782b1004a000c06c802f118500961ec80d905360a64112822304aa02ec3548213040a10640608077031e00942ba88ea804f005409282af0562009c001829b007a4ecc5f2403d8006036414f82752d79009e00a81250006009c040803d002a049406c9162807b005458f86cb164d009e06c90068007005401380930406000c11880fd028e0502013c027002a024c23280030086026c06a80b30caa01540994027802a024c232955b0006010c08f803d004e129400a8203093e010c0068268807b026c44382af055601cc0434027802a03f40494003802a024c07e800302d20054049846f002a0194070829900b208a2001c0152cae0054101849f00b2024c021847d08de119401e805300f601a49e680e111764d4401390c703ce11e40378243214240fc85c915b012e000c40d8dd280f7005401e82a50086024c237805900f63114496403d802a024c232846f00b2021401e93cd0562021e0178228810b005404984650086064c05980150086024c23281930aea12c4aae807708de000402c820302fa0ac48ff95410d5209ec11482f9044a0b0c14b4059802a024c021809b08ca016415280730ad604cc03dc00f2d29016600a80430126119403b835906b6016415840778aee15cc0c7405984a20ae41ec91e7018a059a021c0d901250036006845d001a117c021800d01fa016203ac0751256260c11b8f5a80b31424756404782c2403a021c00d08a600bc158800d08a6036401781b508ee15ac0c596d5026a011c007809e805f09dc13a8134801b19d49218077226e2bf400680770cea0fd489b8009005e2c7c02c911a805f021c7f8400d80ee19d40219243226e003400a93072ef20ca4092818701a6187a006c00d002a5de41ac9243260e00bc15740778cea003403b92431d5901de0468092805f00bc1ec81f8801b0054006404388aa010a039c3f501a9010e0218001280d010e92180431d59006e00d8009019a019e0408c908037006c00480671fe1006e5d28d81001203340878c9101b600240668081003603d2033c0cd0126080c0388b390332427a00dc01b05620abc0c4835b076209443bb8f391e6e1c3202ec1b70fbe47a200dc3f500360fd4888401b831255440408ff0802b03e433a801501f2006c069805d03e603e4100405d8036034c00a80f9009301247f8401b81f2006c00ac1a10029012688d819f220900de6269459167500d61448c1c8033311c0fa8bc2802b03e404693150016034c00a955b0159005604680f9262a0024044800b01a606ac0d380ff0312060c95a9319280e42bc8638015029e006200ac5172122438487f80372201002e00a800b01de093a005c035001601ec06c8009006603c407181cf037a30aa005c08d009219d407f9315001501260469315001201240444035811a03fc07c803503fa04ac33a80f9015900d607f8009011a02240958035256a053c024c049003100d604d80b3095e12b407c803304fa44c200ac009055d002e0a792b50275002604680f900160024042867502e900260578009011a005403d81a102b600d40e482aa806b258c01a85b70f3900d661c814d1899005608d80bf001602bc07c80ff011a05dc0cd8a6100e6055400a85f503d6078c03b400b81f219d400580af00125d5c07f80f9006a002c057806700ba0024076837b020206b4bbc80e7018d03b607f80f9006a002c057806700ba002404683f7286a0e0c08081ad26c25de4063cff103ca03b40f8406781fe02bc00492b5269a018c892403581fe03e4a0380af001600241ef818900ce026c06a86dd01de00d40d3818303a500d606380f90402002c01a40c781f208040d08675012102be00480f901fe023406980af03b2031c0d080912e165c74b0c9144818f023407f80f901a602bc0ec84a5018e4ad40a78268818f023407f80f90016034c05781d9006b00d404840af81a603e40468085025603e406981de810b19d4088406782f207f40ff80908037031c048400b8012068c0ad810c80130234005817707aa03e407f800901b600140a983af299254441fb81ab02aa0244992819a801305dc1ea80f901fe023400480d3054a532438f8067069e05740bd8fc7010a4d2c0d3801a80cf002406980ff07aa532438f82a502ee03e409081a7035644c400dd3d102d6012c0a18067003602bc819416b87be0624875911721360d24866412181fe03e4046808502aa14242f5820b02dd021638f80d3010a445c880819f1fe102160a180851fe100260b5817701f203fc0468009024209cc38f412182d603e4330817701fe06441d481210df106468838067221905de07c867482d7023439d802101f219d400482690256031a0b2c0e91cd505761bb96608143028414980e48253370c6f983bf038900ee01d803f26a65d6c0a04123989a30ac9568bf4823b1b7414f816881c70f0c4bc40c9813612ca01bc305006d031e07c808d04024fc408840c38c7219a495d805e812343f40ae910680ff22cc08040739e363c240c881a91e1e04ac73d406181de1ce2024c947216d00b633a84630cea0364016867501b209f4103402d816604ca004c009005a)))) (q (q (ReplayFast.packedGroup 6 0x646eb809b007a00740128df90076076c3bb800a807700b40418b9503c2052c014810701e6013a014c0590111009e01280190022375c6fc801d234a033c67587911bf5005e0128035001e009c00b81651895005e00b82571675005eacf8016804f009401a82a50219006e00c8e2b003630ac0748e2e8037198401280191bae38ac008813d003636bc0ac80cf1c5638bc648870f236a22ba00dc02d0756056400882a5014a006a012c01900520094716839b235238ba012c025234a00a401d80470736009a023cd170366312a01dc025234a011c01d8029037e06341ed9515260604dc8d4805900e2014a023c029004a00cc023403b80520094019803b008f2c941cd91a9164d00ee014802507be006401d8047232e20348d980492d0e38ba024c01907be009401d8047232e20443db8339006603f406c813702ae0654084807d06aa438a023c02d015636bc01ec0d90eee035201dc02500660f7c041803d03ba00ec022c1d11fe100f604183bf0672465c40987a9008a029c0a88139072604243dd4029804a00cc1ef80191c56399458f91a500d6311c00e80cf0052370c37788130f5200f404180f6807b03f409b82ff1ccd00a68d2806b188e00cc58f818d07b654546cb81370f3601640388e40804b0f7c0128029008e01246e1814500c22c7c0a5803d00a90166230812f03da034c882403d963e2f0c40788110f561edc63c803d00e204b40754049808e2f0c0248057802a2c7a024c3bf07be0ce43b289bb102239043db810700e2065c0444047ade646a45e580472de646a400a8b26808f00941ef8029003a033c02b96f3235200640c480590092560c02388130f5203dc457808300e2326202ccdaf0672019c3c1405780ae5bcc8d48bca80af00a40a296f323520f7c00e80cf004a016402b80f70f52204c0234059828a2c9a02bc0190102020c6488025009201c4ac18c98808f49941f4959f0cc235740238d18809300941ef8029003a033c41f80a72b3e1984b7987c30f561f1c3d4880f119603dc93283e907ce54fc3428015077e0ef402b80471572336c04180d1083604d2023c049008d015eb008ac9019203640414049837247a430e404787be049200ec1690dba018c00e4029ade600a4ad88c4680530094b798027ac7e0932012d6f31cca46a4735401988fa00940668009006600640a28029004e37e2014c47d004a03340048033003205140948809008e017a013cbc9004e371a00cc019179237e40fa8c4a803311f400c891f172a016c6f9401988fa0064b1f808e804b00a4012805908fa015c008818500921ddc35c88cf03de448202bc02508fa003c3bb9111099a11ac7f8808100ad00a6012800f004a01641588079005201740c280a703ba5b4c625405980b20194b0d87a1197601e4053884f1ab901966ab847512da399a012c02500b2017c5e182e51aad017e3d0880916d9016623a8d5b12da39aa012c04700b2399405a8d17054a37e40fa83f1004a312a02cc0470162016cb5f85710f56344c4078055054a37ca02ad59d1955011e23e847517862f2434a8055054a2e54b1f8379008e2cea02ac6b90196498481a401f8012007a029cbcb1cd6391c0c6879b1b39014684d816d029101260c2961b19d5011e23e891f169a0e6c21788cb102e5674066814502c65b1c5c2402f9a265604720402d823e046c8884027877e4f5a012c0cf02d1003626e8002801700340058093001b00bc0068015005a01fc01280cd0cbe009a016c02d005f19d488d402d801a3fc40d48170804f012479b81f6804b02f485b400d801a197c10a8025203642dc0d49175260e463c01392c92319009e0d49175004e501c8638245002a153428792430396453a013c10708710096006865f042a005433090b70c6a17ac329865b0cae406c0d491751f4a462c8a7918f273200940f4823f0116463402f8b270c1e1bac3f080c30d8221ea012c5eb0bee005428195110e36153421080a903861264a01400d8cea4612003c0ad01a604ea001c02501b2000c0698007001a0122012c025004e03f400a8053000602047f34025804a009e0038003001a0242003c675004a19d407e88e10cea03647508001013601540988005000e0fd40398655005a5b42003c67501fa000402a80d91d4201dc00a80530006026c02383d3000e0ca423693370aa21954051867501b23a32003c055008e001c0008131000a005433a80fd005e000c2038051266a009c06f40518002015400a8047000e19d407e840725ba057c01780030aa20754013c2a5022d001e000867501b23a8403b8015005e000c04d80ef0046056c0ac8095020a20a400380b9064a01442bc849d004e3fe2023c00100aa04c4002867501b23a8403b80fd0006005404d804701de008c0ad815907ae573c32080e501aa0a941f98127257a25f42a84047800a014c040800f008d015633a80d91d4200bc001809b00aa0fd40398655266e1aea02ac00f002a19d407e805301020ea41b7802f0006015402381530d62036c76840478302000401080470676040c6d98dc9170a02746e340558752056c0ac806d2cdd00be00180150c4e3a8433a867101b203f4962802f004a154410695f901be014c0028099080e5484746403d827e2c7a013c0d90d0a195406c800301361acc0398025802a009c1ac835b0572036400182af0562) (ReplayFast.packedGroup 4 0x7c031801d81a6442a00dc3b90e92006c058801d055e007e0c481b902d20a4c089870d21c6036402180dc803b073448f401b823a06240dc903700c605a414981130e1a40b200ac0110312002c3a4800303720474892806302d20a4c00983b902261c34877401380060ac2008c00d0016000c008817f002a2bcc53d9459164d004600182ae801b015c0018df31cce0044096800c80230e5c1cc8d13178646940c28e2b0ebe355a006c0031be6002c73383c5114a0f94031880f02fe0f743d58bc3260a390403881070051002e0018025001637ca001c0090022056c04c800d0036000c009801d003e0364038871f004200ac8864021822a424a00fc0990006545401083d700b1007697a8095007e013403880830411004e0ac83a901421984ad34003801a02640ad80110012004c001801c802701c400980830089007600480950e3e007408a909b009605cc1cf801f1756491c3de8e6b2d76371a00fce451b660104723401d8e3e002404a8b771b36358c015858f00a1000e04c800d003605641eb8011037200741d480030142577200ecb4d195632bc6588c7d19320e9c40540198106024c022400d805a0564067815b001206e458f80cd003e026ca8a866115ca2c9c1e5876708e615e40068aa08017009c012800b002a2bca005c02d004a)) (q (ReplayFast.packedGroup 3 0x43d5802e801f0034001800f1786311cb2091bb101a2232007c00d000600dc00680d70b6e03a408591be801b000c019800d004a4844053800f28ee2a4a007c00d001e000c0128749036e00440718c4d28f2497c8d488d511b22f9c1ca8795102e46945ff812307d247a44bd4011801a00e4012400f801a000c0129211014e51dc623400d801a003c6f9400d800600d40018031002d002e00b80038046000c006801100162e545e583c528f2236440b959d1699002e00580130772000c0068015002206243a481b90036029c1368275003e0074031816901f6033c05b81130e1a1acc3cb8c82803b047400e401f823a) (q (ReplayFast.packedGroup 2 0x44945fa867b2a764ec415286b701b2001a004c001001e03a46fd802d000203a4005800d0012054c0c58bcb164e1a1408c8e2f01b20062005c00b0003003c00680031be62f0c62380011cca399c1fc83e30f96355c3d582a52b42344a000c003188e035c0068bc3001e37cc06d8e6720da0fe407387cb054a) (ReplayFast.packedGroup 1 0x2d0006003c0008009183a005c06d8153000a062c62686850c524c9436585b528da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33499 : (runProg 6 (evenMask 217) (s33499,get4 s33499 0) p33499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z6812,(R u1 Z3 1)⟩,⟨Z926,Z4563,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5245,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5775 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z158 8),Z3793,(R Z7150 u40 40),(R u8 Z158 8)⟩,⟨Z1140,(R Z4921 u84 84),Z1140,Z1140⟩,⟨Z1931,(R (R Z5369 u84 84) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2726 113),Z5976,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4112 u60 60) u124 124),(R (R Z7458 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1368,(R (R Z5026 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u108 Z2175 108),(R Z5493 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2953,(R (R Z6300 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z561,Z4325,(R Z7804 u40 40),Z561⟩,⟨(R u93 Z1490 93),Z5131,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,(R Z6540 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R Z6882 u64 64),(R u65 Z31 65)⟩,⟨Z962,Z4616,Z962,Z962⟩,⟨Z1759,(R Z5267 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z5806 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R Z7240 u40 40),(R u65 Z232 65)⟩,⟨Z1186,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1186,Z1186⟩,⟨Z1962,(R (R Z5407 u84 84) u127 127),Z1962,Z1962⟩,⟨Z2757,(R Z6028 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z488,(R Z4174 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),Z488⟩,⟨Z1406,(R Z5052 u120 120),Z1406,Z1406⟩,⟨(R u108 Z2217 108),(R (R Z5518 u60 60) u124 124),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2996 u124 124),(R (R Z6332 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4378,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1507 29),Z5159,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z5653,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3357,(R Z6620 u40 40),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z6987,(R u65 Z64 65)⟩,⟨Z1003,(R Z4691 u127 127),Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R (R Z5304 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3874,Z7395,Z292⟩,⟨(R u93 Z1293 93),Z4970,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5432,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2789,Z6136,Z2789,Z2789⟩⟩,⟨⟨Z507,Z4210,(R Z7560 u64 64),Z507⟩,⟨Z1427,(R Z5073 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2281 108),(R Z5558 u127 127),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3105,Z6378,Z3105,Z3105⟩⟩,⟨⟨(R Z693 u16 16),Z4444,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5186 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z5701 u127 127),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3454,(R Z6712 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R (R Z7073 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),(R Z5335 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2640,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2640,Z2640⟩⟩,⟨⟨(R Z347 u72 72),Z4052,(R (R Z7435 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1342,Z4997,Z1342,Z1342⟩,⟨Z2133,Z5455,Z2133,Z2133⟩,⟨Z2841,Z6220,Z2841,Z2841⟩⟩,⟨⟨Z541,(R Z4253 u84 84),(R Z7707 u40 40),Z541⟩,⟨(R u29 Z1471 29),Z5100,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z5587,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z6436,Z3207,Z3207⟩⟩,⟨⟨(R Z773 u80 80),(R Z4510 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5213,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R (R Z6782 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,Z6833,(R u65 Z19 65)⟩,⟨(R Z930 u84 84),(R (R Z4580 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5253,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5782 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z165,Z3799,(R Z7169 u64 64),Z165⟩,⟨(R Z1169 u24 24),Z4926,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1945 u40 40),(R (R (R Z5379 u60 60) u84 84) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2738,Z5988,Z2738,Z2738⟩⟩,⟨⟨Z459,Z4123,(R (R (R Z7463 u16 16) u40 40) u80 80),Z459⟩,⟨Z1380,(R (R Z5039 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2180,(R Z5498 u127 127),Z2180,Z2180⟩,⟨(R Z2967 u60 60),(R (R Z6310 u16 16) u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z565,Z4334,(R Z7812 u40 40),Z565⟩,⟨(R u93 Z1494 93),(R Z5137 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z5637 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,Z6560,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R (R Z6932 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z982,Z4655,Z982,Z982⟩,⟨Z1763,(R Z5281 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R Z5810 u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3847,(R (R Z7294 u16 16) u80 80),(R u8 Z249 8)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4953,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1968,(R (R Z5411 u84 84) u127 127),Z1968,Z1968⟩,⟨Z2770,Z6068,Z2770,Z2770⟩⟩,⟨⟨Z495,(R (R Z4179 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),Z495⟩,⟨Z1410,(R Z5056 u127 127),Z1410,Z1410⟩,⟨(R u108 Z2223 108),(R Z5531 u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3015,(R (R Z6338 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u108 Z607 108),(R Z4406 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1527 93),(R Z5164 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5662 u127 127),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3395,Z6656,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R Z7012 u40 40),(R u65 Z68 65)⟩,⟨Z1042,Z4703,Z1042,Z1042⟩,⟨Z1828,(R (R Z5309 u120 120) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z5852 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3878,(R (R Z7405 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1322,(R (R Z4976 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2067,Z5438,Z2067,Z2067⟩,⟨Z2794,Z6155,Z2794,Z2794⟩⟩,⟨⟨Z511,Z4219,Z7585,Z511⟩,⟨(R Z1439 u60 60),(R Z5082 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2290 108),(R (R Z5574 u60 60) u124 124),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6388,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4458 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z5706 u60 60) u124 124) u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3460,(R (R Z6733 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R Z7079 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),Z4906,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1861 108),(R Z5347 u84 84),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2650 u60 60),(R (R Z5871 u120 120) u127 127),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4071,(R (R Z7440 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R Z5001 u127 127),Z1347,Z1347⟩,⟨(R Z2157 u44 44),(R Z5460 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2893,Z6244,Z2893,Z2893⟩⟩,⟨⟨Z545,(R Z4277 u84 84),Z7720,Z545⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z5599,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3229,Z6496,Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4519,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5221 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R (R Z6787 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6838 u64 64),(R u65 Z23 65)⟩,⟨Z934,Z4602,Z934,Z934⟩,⟨Z1735,(R Z5257 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3814,(R (R Z7193 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u88 Z1175 88),(R Z4933 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1950 u40 40),(R (R (R Z5387 u60 60) u84 84) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2745,(R Z6000 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z472,Z4142,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z472⟩,⟨Z1391,(R (R Z5044 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2203,(R Z5502 u127 127),Z2203,Z2203⟩,⟨Z2978,(R (R Z6316 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z579,(R Z4356 u120 120),Z7840,Z579⟩,⟨(R u93 Z1499 93),Z5143,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3331,Z6580,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R (R Z6938 u16 16) u40 40) u80 80),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R (R Z4663 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1783 39),(R (R Z5295 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2557 113),(R Z5816 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3852,(R (R Z7301 u16 16) u80 80),(R u8 Z262 8)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z4959,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨Z1973,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z1973,Z1973⟩,⟨Z2780,Z6084,Z2780,Z2780⟩⟩,⟨⟨Z499,(R Z4187 u127 127),Z7496,Z499⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨Z2241,(R (R Z5539 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z3021 u60 60),(R (R Z6343 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4415,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5177 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R Z5679 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3420,(R Z6672 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R (R Z7053 u16 16) u80 80),Z87⟩,⟨(R u93 Z1070 93),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,(R Z5318 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R (R Z5859 u120 120) u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3882,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u8 Z306 8)⟩,⟨Z1329,Z4982,Z1329,Z1329⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5442 u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u39 Z2801 39),(R (R Z6174 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z517,(R Z4238 u120 120),Z7618,Z517⟩,⟨Z1451,Z5089,Z1451,Z1451⟩,⟨(R (R u108 Z2294 108) u124 124),(R (R Z5578 u60 60) u124 124),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3176,Z6412,Z3176,Z3176⟩⟩,⟨⟨Z724,Z4475,Z724,Z724⟩,⟨(R u29 Z1569 29),(R Z5197 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 Z2466 108),Z5719,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3465,Z6761,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7106 u64 64),(R u65 Z127 65)⟩,⟨Z1128,Z4912,Z1128,Z1128⟩,⟨Z1867,(R (R Z5351 u84 84) u127 127),Z1867,Z1867⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z5922 u40 40),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4082,(R (R Z7444 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1353,(R Z5008 u120 120),Z1353,Z1353⟩,⟨Z2161,(R (R Z5470 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2916,Z6272,Z2916,Z2916⟩⟩,⟨⟨Z551,(R (R (R Z4302 u60 60) u84 84) u124 124),(R Z7742 u40 40),Z551⟩,⟨(R u29 Z1481 29),Z5116,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2323 109),(R Z5604 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z6512,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4538 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),Z5230,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),(R Z5746 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z6861 u40 40),(R u65 Z27 65)⟩,⟨Z954,(R (R Z4610 u60 60) u124 124),Z954,Z954⟩,⟨Z1750,Z5263,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z5800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z218,Z3826,(R (R Z7198 u16 16) u80 80),Z218⟩,⟨(R u88 Z1180 88),(R Z4937 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1956,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1956,Z1956⟩,⟨Z2750,Z6016,Z2750,Z2750⟩⟩,⟨⟨Z477,Z4156,(R (R Z7477 u16 16) u80 80),Z477⟩,⟨Z1401,(R (R Z5048 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2210 u44 44),(R (R (R Z5507 u60 60) u124 124) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4363,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R Z5147 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z5648 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R Z6600 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R (R Z6944 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z993,(R Z4679 u120 120),Z993,Z993⟩,⟨(R Z1812 u103 103),(R (R Z5300 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),(R Z5843 u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3861,(R Z7345 u40 40),Z282⟩,⟨(R u93 Z1281 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1989 39),Z5426,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2784 u120 120),(R (R Z6110 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z503,Z4198,Z7517,Z503⟩,⟨Z1419,Z5068,Z1419,Z1419⟩,⟨(R u108 Z2273 108),Z5552,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4428,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5182 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3436,Z6692,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R Z7068 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1849 108),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2616 113),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3886,(R (R Z7419 u16 16) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1335,Z4989,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z5449,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6200,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4244 u60 60) u124 124),Z7630,Z531⟩,⟨(R (R Z1464 u84 84) u124 124),Z5096,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z5583 u120 120) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3195,Z6426,Z3195,Z3195⟩⟩,⟨⟨Z750,(R (R Z4502 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1590 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),(R Z5724 u127 127),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3491,Z6776,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z7133,Z139⟩,⟨(R u88 Z1135 88),(R Z4917 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),(R Z5358 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z5968,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4087,(R (R Z7451 u16 16) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1357,(R (R Z5018 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u108 Z2166 108),(R (R Z5478 u60 60) u124 124),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2933 113),(R Z6292 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4318,(R Z7772 u40 40),Z557⟩,⟨(R u93 Z1486 93),Z5125,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6524,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z894,Z4547,Z894,Z894⟩,⟨Z1659,Z5238,Z1659,Z1659⟩,⟨(R u113 Z2513 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z6801,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,Z6813,(R u1 Z6 1)⟩,⟨Z927,Z4566,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5246 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3794,Z7159,(R u8 Z159 8)⟩,⟨Z1146,Z4922,Z1146,Z1146⟩,⟨Z1934,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1934,Z1934⟩,⟨Z2731,Z5978,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z4115,(R (R Z7459 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1369,Z5027,Z1369,Z1369⟩,⟨(R u108 Z2176 108),Z5494,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2956,(R (R Z6306 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z562,Z4326,(R Z7806 u40 40),Z562⟩,⟨(R u93 Z1491 93),Z5133,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z5623,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,Z6548,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R (R Z6886 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z979,(R Z4618 u127 127),Z979,Z979⟩,⟨Z1760,(R (R Z5274 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z5807 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3841,(R Z7266 u40 40),(R u65 Z233 65)⟩,⟨Z1200,(R Z4950 u84 84),Z1200,Z1200⟩,⟨Z1963,(R (R Z5408 u84 84) u120 120),Z1963,Z1963⟩,⟨Z2759,(R (R Z6042 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z489,(R Z4175 u120 120),(R (R Z7484 u16 16) u80 80),Z489⟩,⟨Z1407,(R (R Z5053 u120 120) u127 127),Z1407,Z1407⟩,⟨(R u108 Z2219 108),Z5526,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2998 u124 124),(R (R Z6334 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4395,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1508 29),(R Z5161 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z5658,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3363,(R Z6624 u40 40),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z6991 u64 64),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z4698 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R (R Z5849 u120 120) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3875,(R (R Z7398 u16 16) u80 80),Z293⟩,⟨Z1304,Z4973,Z1304,Z1304⟩,⟨(R (R u39 Z1999 39) u40 40),Z5434,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2791,(R Z6138 u40 40),Z2791,Z2791⟩⟩,⟨⟨Z508,Z4211,(R Z7580 u40 40),Z508⟩,⟨Z1430,(R Z5078 u84 84),Z1430,Z1430⟩,⟨(R u108 Z2283 108),(R (R Z5569 u60 60) u124 124),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6380,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z694 u16 16),Z4451,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R (R Z5702 u60 60) u120 120) u124 124),Z2435,Z2435⟩,⟨Z3455,Z6714,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R (R (R Z7074 u16 16) u40 40) u80 80),(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),(R Z4731 u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1858 108),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2644,(R Z5868 u127 127),Z2644,Z2644⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4055,(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,(R Z4998 u120 120),Z1343,Z1343⟩,⟨Z2136,Z5457,Z2136,Z2136⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6232 u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z542,(R Z4254 u84 84),(R Z7708 u40 40),Z542⟩,⟨(R u29 Z1472 29),(R Z5101 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z6440,Z3208,Z3208⟩⟩,⟨⟨(R Z774 u80 80),(R Z4511 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5216,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2495 49),Z5736,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3505,(R (R Z6783 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z6834,(R u65 Z20 65)⟩,⟨(R Z931 u84 84),Z4583,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,(R Z5254 u120 120),Z1712,Z1712⟩,⟨Z2522,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2522,Z2522⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3800,(R (R Z7173 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),Z4928,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1946 u40 40),(R Z5380 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2742,Z5992,Z2742,Z2742⟩⟩,⟨⟨Z465,(R Z4126 u84 84),(R (R (R Z7464 u16 16) u40 40) u80 80),Z465⟩,⟨Z1383,Z5040,Z1383,Z1383⟩,⟨Z2182,(R Z5499 u120 120),Z2182,Z2182⟩,⟨(R Z2969 u60 60),(R (R Z6312 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z567,Z4336,(R (R Z7814 u40 40) u64 64),Z567⟩,⟨(R u93 Z1495 93),Z5139,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z5639 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,Z6564,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R Z6933 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4656,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5282 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3848,(R (R Z7296 u16 16) u80 80),(R u8 Z250 8)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z4954,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1969,(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),Z1969,Z1969⟩,⟨Z2777,(R Z6070 u40 40),Z2777,Z2777⟩⟩,⟨⟨Z496,(R (R Z4180 u60 60) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),Z496⟩,⟨Z1411,(R Z5057 u84 84),Z1411,Z1411⟩,⟨(R u108 Z2224 108),Z5533,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3016,(R (R Z6340 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4410 u60 60) u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1528 93),Z5173,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3397,Z6660,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7027,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4709 u60 60) u120 120) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z5310 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3879,(R (R Z7407 u16 16) u80 80),(R Z297 u72 72)⟩,⟨Z1323,Z4977,Z1323,Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5439 u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u39 Z2795 39),Z6160,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z512,Z4227,(R Z7587 u64 64),Z512⟩,⟨Z1440,(R Z5083 u84 84),Z1440,Z1440⟩,⟨(R (R u108 Z2291 108) u124 124),Z5575,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4459 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5707 u127 127),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3462,(R Z6747 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R (R Z7080 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u88 Z1122 88),Z4907,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1862 108),(R (R Z5348 u84 84) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2651,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R Z352 u103 103),Z4075,(R (R Z7441 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1348,Z5003,Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R (R Z5461 u60 60) u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2895 49),Z6252,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z546,(R Z4280 u84 84),(R Z7722 u64 64),Z546⟩,⟨(R u29 Z1476 29),(R Z5111 u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z6500,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4520,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5225,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5742 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,(R (R Z6788 u16 16) u80 80),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6840 u40 40),(R u65 Z24 65)⟩,⟨Z936,Z4603,Z936,Z936⟩,⟨Z1736,Z5258,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z5796,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3818,(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1177 88),(R (R Z4934 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,(R (R Z5389 u84 84) u127 127),Z1951,Z1951⟩,⟨Z2747,Z6006,Z2747,Z2747⟩⟩,⟨⟨Z474,Z4146,(R (R Z7474 u16 16) u80 80),Z474⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2204,(R (R (R Z5503 u60 60) u120 120) u124 124),Z2204,Z2204⟩,⟨Z2979,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4358 u60 60) u124 124),(R Z7847 u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨Z1500,(R Z5144 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z5645,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,Z6588,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R (R Z6940 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z988,(R (R Z4664 u60 60) u124 124),Z988,Z988⟩,⟨(R u39 Z1784 39),Z5296,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2558 113),(R Z5839 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3854,(R (R Z7304 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1254,Z4960,Z1254,Z1254⟩,⟨Z1974,(R (R Z5417 u84 84) u127 127),Z1974,Z1974⟩,⟨(R Z2781 u120 120),Z6092,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z500,(R Z4190 u84 84),Z7497,Z500⟩,⟨Z1415,Z5064,Z1415,Z1415⟩,⟨(R u108 Z2269 108),Z5540,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3023 u60 60),(R (R Z6344 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4418 u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z5178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,Z6676,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7057,Z88⟩,⟨(R u93 Z1076 93),(R Z4716 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1846 108),(R Z5320 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3883,(R (R Z7412 u16 16) u80 80),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1330,Z4985,Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u120 120),Z5443,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u39 Z2807 39),Z6184,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z518,(R Z4239 u120 120),Z7619,Z518⟩,⟨(R Z1460 u84 84),Z5090,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2297 45),Z5579,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),Z6416,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4487,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5199 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2467 108),Z5720,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3467,(R (R Z6764 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7120 u40 40),(R u65 Z128 65)⟩,⟨(R u88 Z1132 88),Z4914,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R Z5352 u84 84),Z1871,Z1871⟩,⟨(R (R Z2677 u84 84) u120 120),Z5956,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4083,(R (R (R Z7445 u16 16) u40 40) u80 80),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1354,(R (R Z5009 u60 60) u124 124),Z1354,Z1354⟩,⟨(R Z2162 u44 44),(R Z5472 u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),Z6276,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R (R (R Z4303 u60 60) u84 84) u124 124),(R Z7744 u40 40),Z554⟩,⟨(R u29 Z1483 29),Z5118,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R Z5605 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3306,Z6516,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),(R Z5231 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,Z6793,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z6862 u40 40) u64 64),(R u65 Z28 65)⟩,⟨Z958,(R (R Z4611 u60 60) u124 124),Z958,Z958⟩,⟨Z1751,(R Z5264 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R Z5801 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R (R Z7199 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),(R Z4942 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,(R Z5401 u84 84),Z1957,Z1957⟩,⟨Z2753,Z6020,Z2753,Z2753⟩⟩,⟨⟨Z478,Z4163,(R (R (R Z7478 u16 16) u64 64) u80 80),Z478⟩,⟨Z1402,Z5049,Z1402,Z1402⟩,⟨(R Z2211 u44 44),(R Z5508 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2993 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z593,Z4364,Z593,Z593⟩,⟨(R u29 Z1504 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3341,(R Z6608 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z997,(R (R Z4683 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1813 u103 103),Z5301,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3866,Z7351,Z283⟩,⟨(R u93 Z1286 93),Z4964,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1990 39),(R (R Z5428 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2785,(R (R Z6112 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z504,Z4203,Z7519,Z504⟩,⟨Z1421,(R (R Z5070 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u108 Z2275 108),Z5553,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6350,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4430,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5183 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),(R Z5697 u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,Z6696,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R (R Z7069 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1091,(R (R Z4724 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1851,(R Z5325 u84 84),Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z5864 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3946,(R (R Z7421 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1336,(R Z4990 u127 127),Z1336,Z1336⟩,⟨(R u109 Z2116 109),(R (R Z5451 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6204 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z532,Z4247,(R Z7689 u40 40),Z532⟩,⟨(R (R Z1465 u84 84) u124 124),Z5097,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z5584 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3197,Z6428,Z3197,Z3197⟩⟩,⟨⟨Z767,(R (R Z4503 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1591 93),(R (R Z5207 u84 84) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,Z5732,Z2475,Z2475⟩,⟨Z3495,Z6777,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7137 u40 40),Z141⟩,⟨(R u88 Z1136 88),(R (R Z4918 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1920 u103 103),(R (R Z5359 u84 84) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨Z1358,Z5023,Z1358,Z1358⟩,⟨Z2171,Z5488,Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4319,(R Z7774 u40 40),Z558⟩,⟨(R u93 Z1487 93),(R Z5126 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z5616 u127 127),Z2329,Z2329⟩,⟨(R (R Z3314 u120 120) u127 127),Z6528,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z906,Z4548,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5241,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R Z6805 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z6817 u64 64),(R u1 Z16 1)⟩,⟨Z928,(R (R Z4577 u60 60) u124 124),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5247,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5778 u127 127),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3795,(R Z7162 u64 64),(R u8 Z160 8)⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1941,(R Z5371 u84 84),Z1941,Z1941⟩,⟨Z2734,Z5980,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R Z4119 u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1370,(R Z5028 u127 127),Z1370,Z1370⟩,⟨(R u108 Z2177 108),(R Z5495 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2963,(R (R Z6308 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨Z563,Z4327,(R (R Z7807 u40 40) u64 64),Z563⟩,⟨(R u93 Z1492 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z5624 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,Z6552,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z6906,(R u65 Z34 65)⟩,⟨Z980,(R Z4620 u127 127),Z980,Z980⟩,⟨Z1761,Z5278,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3842,(R (R Z7271 u40 40) u64 64),Z244⟩,⟨(R u88 Z1229 88),(R (R Z4951 u84 84) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1966,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1966,Z1966⟩,⟨Z2768,(R (R Z6044 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z491,(R Z4176 u120 120),(R (R (R Z7485 u16 16) u64 64) u80 80),Z491⟩,⟨Z1408,(R (R Z5054 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u108 Z2220 108),Z5527,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2999,(R (R Z6336 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z605,Z4396,Z605,Z605⟩,⟨(R u29 Z1509 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R (R Z5660 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3392,(R (R Z6626 u40 40) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7010 u40 40),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z4699 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1821,(R Z5306 u127 127),Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R (R Z7400 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R (R u39 Z2001 39) u40 40),Z5436,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2792,Z6148,Z2792,Z2792⟩⟩,⟨⟨Z509,Z4215,Z7582,Z509⟩,⟨Z1434,(R Z5079 u84 84),Z1434,Z1434⟩,⟨(R u108 Z2286 108),(R Z5571 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6384,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5188 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z5704 u120 120) u127 127),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3456,(R (R Z6716 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R Z7076 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),Z4904,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1859 108),(R Z5340 u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2647,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2647,Z2647⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4062,(R (R Z7438 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,(R (R Z4999 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2145,Z5458,Z2145,Z2145⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6233 u16 16) u80 80),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z543,(R Z4275 u84 84),(R (R Z7711 u40 40) u64 64),Z543⟩,⟨(R u29 Z1473 29),Z5103,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z5597 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,Z6444,Z3209,Z3209⟩⟩,⟨⟨Z776,Z4514,Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5217,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z5737 u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3506,(R (R Z6784 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z6836,(R u65 Z21 65)⟩,⟨(R Z932 u84 84),(R Z4587 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,(R (R Z5255 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R (R Z5785 u120 120) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3811,(R Z7180 u40 40),(R Z189 u72 72)⟩,⟨(R Z1172 u24 24),Z4931,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1947 u40 40),(R (R Z5381 u84 84) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2743,Z5996,Z2743,Z2743⟩⟩,⟨⟨Z466,Z4130,(R (R (R Z7465 u16 16) u40 40) u80 80),Z466⟩,⟨Z1388,(R Z5041 u127 127),Z1388,Z1388⟩,⟨Z2187,(R (R Z5500 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2970 u60 60),(R (R Z6313 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,Z4343,(R (R Z7816 u40 40) u64 64),Z568⟩,⟨(R u93 Z1497 93),Z5141,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,(R Z6568 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R (R Z6935 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),(R Z4659 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u39 Z1770 39),Z5283,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3849,(R (R Z7298 u16 16) u80 80),(R u8 Z258 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4955,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1971,(R (R (R Z5414 u84 84) u120 120) u127 127),Z1971,Z1971⟩,⟨Z2778,(R Z6072 u40 40),Z2778,Z2778⟩⟩,⟨⟨Z497,Z4183,Z7490,Z497⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨(R u108 Z2225 108),Z5535,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3018,(R (R Z6341 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4411 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z5675,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3399,Z6664,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7030 u64 64),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z5311 u60 60) u124 124) u127 127),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2604 113),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3880,(R (R Z7408 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1327,(R Z4978 u127 127),Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5440 u60 60) u124 124),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2796,Z6164,Z2796,Z2796⟩⟩,⟨⟨Z513,Z4231,(R Z7606 u40 40),Z513⟩,⟨Z1442,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1442,Z1442⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z5576 u127 127),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6406,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4460 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5192 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z5714 u60 60) u124 124),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3463,(R (R Z6749 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨(R u88 Z1124 88),Z4909,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1863,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1863,Z1863⟩,⟨(R Z2652 u60 60),Z5890,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z4079,(R (R Z7442 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1349,Z5005,Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5462,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2901 49),Z6256,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z548,(R Z4288 u84 84),Z7730,Z548⟩,⟨(R u29 Z1477 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5602,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),(R Z6504 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4527,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),Z5226,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2507 113),(R Z5743 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R (R Z6789 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6848 u40 40),(R u65 Z25 65)⟩,⟨Z941,Z4604,Z941,Z941⟩,⟨Z1737,Z5259,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z5797,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3821,(R (R Z7196 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1178 88),Z4935,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1953,(R Z5398 u84 84),Z1953,Z1953⟩,⟨Z2748,Z6008,Z2748,Z2748⟩⟩,⟨⟨Z475,Z4154,(R (R Z7475 u16 16) u80 80),Z475⟩,⟨Z1395,(R Z5046 u127 127),Z1395,Z1395⟩,⟨Z2205,(R (R Z5505 u120 120) u127 127),Z2205,Z2205⟩,⟨Z2989,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4359 u60 60) u124 124),(R Z7850 u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),(R Z5646 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3335,Z6592,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R (R Z6941 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z991,Z4667,Z991,Z991⟩,⟨Z1789,(R Z5297 u127 127),Z1789,Z1789⟩,⟨Z2575,(R (R Z5840 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3855,(R (R Z7305 u16 16) u80 80),Z267⟩,⟨(R u29 Z1255 29),Z4961,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5424,Z1975,Z1975⟩,⟨(R Z2782 u120 120),Z6096,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z501,(R Z4191 u84 84),(R Z7500 u64 64),Z501⟩,⟨Z1416,Z5066,Z1416,Z1416⟩,⟨(R u108 Z2270 108),(R Z5541 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3045,(R (R (R Z6345 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4425,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5179 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5693,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3424,Z6680,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R Z7060 u40 40),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z4717 u120 120) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5321 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3884,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u8 Z308 8)⟩,⟨Z1332,(R Z4987 u120 120),Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z5445,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2809,Z6192,Z2809,Z2809⟩⟩,⟨⟨Z519,(R (R Z4242 u60 60) u124 124),(R Z7622 u64 64),Z519⟩,⟨(R Z1462 u124 124),Z5091,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),(R Z5580 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),(R Z6418 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4488,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5203 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R Z5721 u120 120),Z2469,Z2469⟩,⟨Z3488,Z6768,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7124,(R u65 Z129 65)⟩,⟨(R u88 Z1133 88),Z4915,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5353 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z5960,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4084,(R (R Z7447 u16 16) u80 80),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z5475,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2927 113),Z6280,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z7747 u40 40) u64 64),Z555⟩,⟨(R u93 Z1484 93),(R Z5123 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z5606,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6518,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2511 113),(R Z5748 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,Z6795,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,Z6869,(R u65 Z29 65)⟩,⟨Z959,(R (R Z4612 u60 60) u124 124),Z959,Z959⟩,⟨Z1756,(R (R Z5265 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z5803 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R (R Z7200 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1183 88),(R Z4946 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1960,(R (R Z5404 u84 84) u120 120),Z1960,Z1960⟩,⟨Z2754,Z6024,Z2754,Z2754⟩⟩,⟨⟨Z483,Z4164,(R (R Z7479 u16 16) u80 80),Z483⟩,⟨Z1403,(R Z5050 u127 127),Z1403,Z1403⟩,⟨(R Z2212 u44 44),Z5512,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2994 u124 124),(R (R Z6328 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4366 u127 127),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1505 29),(R Z5156 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3351,(R Z6612 u40 40),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,Z6966,(R u65 Z62 65)⟩,⟨Z998,(R (R Z4684 u60 60) u124 124),Z998,Z998⟩,⟨(R Z1814 u103 103),(R Z5302 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z5845,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3868,(R Z7371 u40 40),Z290⟩,⟨(R u93 Z1287 93),(R Z4965 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),(R Z5430 u127 127),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2786 u120 120),Z6120,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z505,Z4206,(R Z7556 u64 64),Z505⟩,⟨Z1424,Z5071,Z1424,Z1424⟩,⟨(R u108 Z2277 108),Z5554,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R Z3049 u124 124),Z6352,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4431,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z5184 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z5698 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R Z6700 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R (R Z7071 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1095,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1095,Z1095⟩,⟨(R u108 Z1852 108),(R (R Z5326 u84 84) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,(R (R Z5865 u120 120) u127 127),Z2626,Z2626⟩⟩,⟨⟨Z340,Z4050,(R (R (R Z7422 u16 16) u64 64) u80 80),Z340⟩,⟨Z1337,Z4991,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z5452,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6212,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z536,(R Z4250 u127 127),(R Z7697 u40 40),Z536⟩,⟨(R u29 Z1468 29),(R Z5098 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,Z6432,Z3205,Z3205⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4504 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z5210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2478 108),Z5733,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3496,(R (R Z6779 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3773,(R Z7146 u40 40),(R u8 Z146 8)⟩,⟨(R u88 Z1137 88),Z4919,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1924,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4110 u60 60) u124 124),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u65 Z434 65)⟩,⟨Z1359,Z5024,Z1359,Z1359⟩,⟨(R u108 Z2173 108),Z5489,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2946,(R (R Z6296 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z559,Z4320,(R (R Z7775 u40 40) u64 64),Z559⟩,⟨(R u93 Z1488 93),Z5127,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z5618,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6532 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z907,(R Z4549 u127 127),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5243 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5752 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,Z6807,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z6831 u40 40),(R u1 Z18 1)⟩,⟨Z929,(R (R Z4579 u60 60) u124 124),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5249,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z161,Z3797,Z7164,Z161⟩,⟨Z1167,Z4925,Z1167,Z1167⟩,⟨Z1943,(R (R Z5378 u84 84) u120 120),Z1943,Z1943⟩,⟨Z2736,Z5986,Z2736,Z2736⟩⟩,⟨⟨Z455,Z4122,(R (R (R Z7462 u16 16) u40 40) u80 80),Z455⟩,⟨Z1376,(R Z5038 u120 120),Z1376,Z1376⟩,⟨(R u108 Z2178 108),(R (R Z5496 u60 60) u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2965,(R (R Z6309 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z564,Z4328,(R Z7808 u40 40),Z564⟩,⟨(R u93 Z1493 93),Z5136,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z6556,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6911,Z35⟩,⟨Z981,Z4651,Z981,Z981⟩,⟨Z1762,Z5279,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z5809,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3843,Z7280,Z247⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4952,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1967,(R Z5410 u84 84),Z1967,Z1967⟩,⟨Z2769,Z6052,Z2769,Z2769⟩⟩,⟨⟨Z492,(R (R Z4178 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),Z492⟩,⟨Z1409,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1409,Z1409⟩,⟨(R u108 Z2222 108),(R (R Z5529 u60 60) u124 124),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3011,(R (R Z6337 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u108 Z606 108),Z4402,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1510 29),Z5163,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5661,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,(R (R Z6628 u40 40) u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R Z7011 u40 40),(R u65 Z67 65)⟩,⟨Z1009,(R (R Z4700 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1822,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3877,(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z295 u72 72)⟩,⟨Z1321,(R Z4975 u120 120),Z1321,Z1321⟩,⟨(R (R u39 Z2002 39) u40 40),Z5437,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u39 Z2793 39),Z6152,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z510,Z4218,Z7583,Z510⟩,⟨(R Z1437 u60 60),(R Z5081 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z5573 u120 120),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6386,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4455 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5189 u120 120) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z5705 u60 60) u124 124),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3458,Z6732,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R (R Z7078 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),(R Z4905 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R Z5341 u84 84),Z1860,Z1860⟩,⟨(R Z2649 u60 60),(R (R (R (R Z5870 u60 60) u120 120) u124 124) u127 127),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4064,(R (R Z7439 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1345,Z5000,Z1345,Z1345⟩,⟨Z2156,Z5459,Z2156,Z2156⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6234 u16 16) u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z544,(R Z4276 u84 84),Z7718,Z544⟩,⟨(R u29 Z1474 29),Z5104,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z5598,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3228,(R Z6448 u64 64),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4518,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5219 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),(R Z5739 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3517,(R (R (R Z6785 u16 16) u40 40) u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6837,(R u65 Z22 65)⟩,⟨(R Z933 u84 84),Z4595,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5256,Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3813,(R (R Z7191 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1173 u24 24),Z4932,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1948 u40 40),(R Z5385 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2744,(R Z5998 u40 40),Z2744,Z2744⟩⟩,⟨⟨Z471,Z4134,(R (R (R Z7466 u16 16) u40 40) u80 80),Z471⟩,⟨Z1389,(R Z5043 u120 120),Z1389,Z1389⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨(R Z2972 u60 60),(R (R Z6314 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z573,Z4344,(R (R Z7817 u40 40) u64 64),Z573⟩,⟨(R u93 Z1498 93),Z5142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R Z5642 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,(R Z6572 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R (R Z6937 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),(R Z4660 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1782 39),(R Z5284 u127 127),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2556 113),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3850,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u8 Z261 8)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z4957,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨Z1972,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1972,Z1972⟩,⟨Z2779,Z6080,Z2779,Z2779⟩⟩,⟨⟨Z498,(R Z4186 u127 127),Z7495,Z498⟩,⟨Z1413,Z5061,Z1413,Z1413⟩,⟨Z2235,(R Z5538 u120 120),Z2235,Z2235⟩,⟨Z3019,(R (R Z6342 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4412 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z5176,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5677 u60 60) u124 124),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3417,Z6668,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,Z7049,(R u65 Z71 65)⟩,⟨Z1065,(R (R (R Z4711 u60 60) u120 120) u124 124),Z1065,Z1065⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5312 u127 127),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2605 113),(R Z5858 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3881,(R (R Z7409 u16 16) u80 80),Z300⟩,⟨Z1328,Z4980,Z1328,Z1328⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5441,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u39 Z2797 39),(R (R Z6173 u16 16) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z516,Z4234,(R (R Z7611 u40 40) u64 64),Z516⟩,⟨Z1445,(R Z5086 u84 84),Z1445,Z1445⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z5577 u120 120),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3158,Z6408,Z3158,Z3158⟩⟩,⟨⟨Z722,Z4463,Z722,Z722⟩,⟨(R u29 Z1568 29),(R Z5196 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5718,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3464,(R Z6756 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7091,(R u65 Z126 65)⟩,⟨(R u88 Z1125 88),Z4910,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1864 108),(R Z5350 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2675 u120 120) u124 124),Z5902,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4080,(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1350,Z5007,Z1350,Z1350⟩,⟨(R Z2160 u44 44),(R Z5463 u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2902 49),Z6260,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z550,(R Z4290 u84 84),(R Z7733 u40 40),Z550⟩,⟨(R u29 Z1480 29),(R Z5114 u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2322 109),Z5603,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z6510,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4528,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),Z5229,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3534,(R (R Z6791 u16 16) u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z6857 u40 40),(R u65 Z26 65)⟩,⟨Z953,(R Z4608 u120 120),Z953,Z953⟩,⟨Z1749,Z5261,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R (R Z7197 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),(R Z4936 u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1954,(R (R Z5399 u84 84) u120 120),Z1954,Z1954⟩,⟨Z2749,Z6012,Z2749,Z2749⟩⟩,⟨⟨Z476,Z4155,(R (R Z7476 u16 16) u80 80),Z476⟩,⟨Z1400,(R Z5047 u120 120),Z1400,Z1400⟩,⟨Z2209,(R (R Z5506 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2990,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4360 u60 60) u124 124),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),Z5146,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,Z6596,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,(R (R Z6942 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z992,(R Z4671 u127 127),Z992,Z992⟩,⟨Z1811,(R Z5299 u120 120),Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R Z5842 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3857,(R (R (R Z7306 u16 16) u64 64) u80 80),Z281⟩,⟨(R u29 Z1261 29),(R Z4962 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,Z5425,Z1976,Z1976⟩,⟨(R Z2783 u120 120),(R Z6100 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,Z4194,Z7516,Z502⟩,⟨Z1418,Z5067,Z1418,Z1418⟩,⟨(R u108 Z2272 108),(R (R Z5548 u60 60) u124 124),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4427,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5694 u120 120),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3434,(R Z6688 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7062,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5322 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z5862 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3885,(R (R Z7417 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1333,(R (R Z4988 u60 60) u124 124),Z1333,Z1333⟩,⟨(R u45 Z2089 45),Z5447,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6196,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,(R (R Z4243 u60 60) u124 124),(R Z7629 u64 64),Z522⟩,⟨(R (R Z1463 u84 84) u124 124),Z5095,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R Z6420 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R Z748 u16 16),(R Z4498 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2472 108),(R (R Z5722 u60 60) u124 124),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3489,(R Z6771 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7127 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1134 88),Z4916,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R Z5357 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z5964,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4086,(R (R Z7449 u16 16) u80 80),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1356,(R Z5011 u127 127),Z1356,Z1356⟩,⟨(R u108 Z2165 108),Z5476,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2928 113),Z6284,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R (R Z4310 u84 84) u127 127),(R Z7770 u40 40),Z556⟩,⟨(R u93 Z1485 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z5607 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6520,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z883,(R (R Z4544 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5234 u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z5749 u120 120) u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,Z6800,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,(R Z6873 u64 64),(R u65 Z30 65)⟩,⟨Z960,Z4615,Z960,Z960⟩,⟨Z1757,Z5266,Z1757,Z1757⟩,⟨(R u49 Z2532 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1184 88),(R (R Z4948 u84 84) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1961,Z1961⟩,⟨Z2756,(R Z6026 u64 64),Z2756,Z2756⟩⟩,⟨⟨Z486,Z4167,(R (R Z7481 u16 16) u80 80),Z486⟩,⟨Z1404,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1404,Z1404⟩,⟨Z2215,Z5515,Z2215,Z2215⟩,⟨(R Z2995 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z599,(R Z4368 u127 127),Z599,Z599⟩,⟨(R u29 Z1506 29),Z5158,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z5652 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3352,(R Z6616 u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z6984 u40 40),(R u65 Z63 65)⟩,⟨Z999,Z4687,Z999,Z999⟩,⟨Z1815,(R Z5303 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z5846 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z291,Z3873,(R (R Z7376 u40 40) u64 64),Z291⟩,⟨(R u93 Z1292 93),Z4968,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z5431,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,Z6132,Z2787,Z2787⟩⟩,⟨⟨Z506,Z4207,Z7558,Z506⟩,⟨Z1425,(R Z5072 u127 127),Z1425,Z1425⟩,⟨(R u108 Z2279 108),(R (R Z5556 u60 60) u124 124),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6358,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z671,Z4443,Z671,Z671⟩,⟨(R u29 Z1554 29),Z5185,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3452,(R Z6708 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R (R Z7072 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1114,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1114,Z1114⟩,⟨(R u108 Z1853 108),(R Z5331 u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2628,(R (R Z5866 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z343,Z4051,(R (R Z7434 u16 16) u80 80),Z343⟩,⟨Z1341,Z4993,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z5453 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6216,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z539,(R Z4251 u127 127),(R Z7706 u40 40),Z539⟩,⟨(R u29 Z1470 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R Z5586 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,Z6434,Z3206,Z3206⟩⟩,⟨⟨(R Z772 u80 80),Z4507,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R Z2485 u80 80),(R Z5734 u120 120),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3498,(R (R Z6780 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3774,(R Z7148 u40 40),(R u8 Z152 8)⟩,⟨Z1139,(R Z4920 u127 127),Z1139,Z1139⟩,⟨Z1930,(R Z5368 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2714 113),Z5974,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4111 u60 60) u124 124),(R (R Z7455 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1360,(R Z5025 u120 120),Z1360,Z1360⟩,⟨(R u108 Z2174 108),(R (R Z5491 u60 60) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2952,(R (R Z6298 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z560,Z4322,Z7794,Z560⟩,⟨(R u93 Z1489 93),Z5129,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z5621 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6536,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z908,(R Z4550 u127 127),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5244 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R Z6810 u40 40),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33499 ok33499)
