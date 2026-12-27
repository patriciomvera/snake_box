import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s39702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 972868788372684812) (lf 57349)) (node (lf 1269907) (lf 5756068777307456864272) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 954862088324022324) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 3539291) (lf 90170020102166) (lf 40133852274697)) (node (lf 101716168335497) (lf 105562780467216) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 12080037940) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 91269867372582) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 711652308504789016) (lf 114362497499206) (lf 87420906365067)) (node (lf 31339638464533) (lf 963853888912949272) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 116561923440716) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 118760544624710) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 94568939323436) (lf 9445624786226239815748) (lf 117108257235077)) (node (lf 417835) (lf 7896161312436369653788) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130504670935449612) (lf 1728715) (lf 1728715)) (node (lf 2105569) (lf 134149546344456) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3440955) (lf 972891878117212172) (lf 1597579)) (node (lf 10551960982613777399830) (lf 702640711539064848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 12886278208) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 2056240) (lf 6778560549) (lf 6778560549))) (node (node (lf 756683911430455428) (lf 3309929) (lf 972878684648570902) (lf 756683911430455428)) (node (lf 1400971) (lf 7084252369413516525592) (lf 1400971) (lf 1400971)) (node (lf 5033746447) (lf 9371864822732938641460) (lf 5033746447) (lf 5033746447)) (node (lf 130307497500845) (lf 1130534359494672422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 878288799225069596) (lf 16510550134) (lf 44531361882121)) (node (lf 103915996881045) (lf 7526983236581629083676) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 114359612170320) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001657) (lf 1062963871671484496) (lf 17249001657) (lf 17249001657))) (node (node (lf 47830836387863) (lf 442403) (lf 1098997069622706246) (lf 47830836387863)) (node (lf 2056363) (lf 7527046288075924013086) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 8560172030501967134728) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7674737325460087685134) (lf 10000343173)) (node (lf 1466531) (lf 864783497096069136) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 810742495758942252) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 16846225512) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 3449251) (lf 140748495257636) (lf 42334217707533)) (node (lf 130303739125925) (lf 92369177722904) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223377) (lf 589878) (lf 6510223377) (lf 6510223377)) (node (lf 16040927441) (lf 138004547862576) (lf 16040927441) (lf 16040927441))) (node (node (lf 114358941237384) (lf 1144021518205829148) (lf 8560181053094384680996) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 7527046286976412385308) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 85221278351368) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913395896) (lf 1130534363923857512) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 963853893275631750) (lf 116553870278723) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 864795044384964764) (lf 10603642910) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193522637217886) (lf 1130517865209397262) (lf 193522637217886) (lf 193522637217886)) (node (lf 3195157) (lf 1098997065461956616) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 140747421515796) (lf 4764852231)) (node (lf 8412526040113757855906) (lf 7084360451406527102992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1053954476615417994) (lf 9371810775139363586092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 1130504672546062372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 711647910458277904) (lf 108863999754296) (lf 112711552868493)) (node (lf 130853293572238) (lf 810731499434704920) (lf 130853293572238) (lf 130853293572238)) (node (lf 16309199059) (lf 112163071557696) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 1130517868833275972) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 13087522846) (lf 135254426697776) (lf 29139004497941)) (node (lf 101716973658265) (lf 10469425180) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272217) (lf 1130534357481406472) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 8559955857719852957704) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101715094462601) (lf 14227767363) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222010417) (lf 117658348077086) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 891797948303196180) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 108861046964236) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 936825693676109836) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 6641512492847125954576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 1144013272673927220) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143286557491204) (lf 3440993) (lf 108861718052886) (lf 9740205143286557491204)) (node (lf 128105521160357) (lf 1143993478645612560) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 1130511269750145062) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10671497359) (lf 107212584697880) (lf 130855172161606) (lf 10671497359)) (node (lf 93089501971846011145191444) (lf 9371864807339775852568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 139651667968076) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798700558169410289718) (lf 1130531063107223622) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136348821) (lf 11544059948) (lf 9445669822222513602628) (lf 117110136348821)) (node (lf 1548467) (lf 123155772080156) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130512367516958732) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 882780298319101960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3408193) (lf 972859992413749262) (lf 1089541)) (node (lf 855771350710796430) (lf 9371648630159615164432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 1376328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 13154607172) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3309933) (lf 7674728322658879438870) (lf 1006739467)) (node (lf 26941055131685) (lf 85772107743256) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449665551) (lf 9371900851529957670964) (lf 7449665551) (lf 7449665551)) (node (lf 8523735143) (lf 1130538757541249062) (lf 8523735143) (lf 8523735143))) (node (node (lf 10035389073414974177288) (lf 107212853133340) (lf 135255500439656) (lf 10035389073414974177288)) (node (lf 9002857885867424759972) (lf 774711505353801756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617996332616565440534) (lf 698134917183275016) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248985321) (lf 1098992668690514000) (lf 17248985321) (lf 17248985321))) (node (node (lf 47832447049751) (lf 139646432993334) (lf 1044953874765250640) (lf 47832447049751)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 1130485979371716622) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 972886380290555912) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 1108004265119367182) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008898685172187152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 16846323828) (lf 7986798663) (lf 7986798663))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 135251071254566) (lf 80999653353768227677749252)) (node (lf 1062952877763674276) (lf 954855490180513816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 1144026463994478646) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248919761) (lf 1130511270958104632) (lf 17248919761) (lf 17248919761))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 7084360458003596869660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 891797947497889800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 1130537662727225452) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 589891) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523358271) (lf 7822284265248361283614) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490649) (lf 1130534357884059662) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 7231952420594004721684) (lf 9597689991)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 112161729380396) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 118758262923300) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 107212047974416) (lf 130854232637496) (lf 112711552966797)) (node (lf 167130062790700) (lf 98966247473176) (lf 167130062790700) (lf 167130062790700)) (node (lf 16309182611) (lf 116561118134336) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1044942876092203076) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 107214464679988) (lf 9076680890955053170744) (lf 46732801187861)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 698136016963354636) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 7674521149379438624776) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119309428007049) (lf 14362001475) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601592) (lf 139648580960286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1044920335634071572) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 129751768203276) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 8707691942095406694412) (lf 1335429)) (node (lf 846763051944411276) (lf 83572547584016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 117659019165750) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 3539297) (lf 130851950936086) (lf 92918464454791)) (node (lf 1044936279962468516) (lf 9371900831738748370960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854109071898132620) (lf 9371810779537410097204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860736556) (lf 1130517866820010022) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1187857) (lf 918841536568459288) (lf 14497218640) (lf 1187857)) (node (lf 101716973740181) (lf 123155503644696) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 123159664394326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 1098987171132375110) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309074) (lf 954862082686738484) (lf 9445777908613570691140) (lf 7822230220957885309074)) (node (lf 1564851) (lf 864783498035593246) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 138003205947404) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 7231952413996934955016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 108861181181966) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 711647909585862672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 14228455508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 16845946950) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3195253) (lf 8560226081394077073430) (lf 13624270987)) (node (lf 59926403964965) (lf 6641539518842936737816) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407022094) (lf 105557948629046) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958119) (lf 138001863180336) (lf 1958119) (lf 1958119))) (node (node (lf 79724190736521) (lf 918841536836894748) (lf 135255903092846) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 92369446305820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 698140414741495816) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443580601) (lf 138004280311912) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301511) (lf 954870336271843392) (lf 9076843033735778336848) (lf 87421443301511)) (node (lf 4094074909) (lf 98966650126366) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 1130493675953225742) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 972891877848776712) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 101165002326036) (lf 13221798021)) (node (lf 95119098552453) (lf 774698304369164304) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 918828887084285996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 16846340214) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 3506559) (lf 13288128560) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 1144006674530418712) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206673) (lf 14362001462) (lf 15101206673) (lf 15101206673)) (node (lf 140753462198480) (lf 138003206307896) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14161436819) (lf 918821190502998046) (lf 936856480001851440) (lf 14161436819)) (node (lf 31339772813337) (lf 7896017197248293535772) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384981) (lf 118757658787848) (lf 14564384981) (lf 14564384981)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211))) (node (node (lf 10330428896601853558792) (lf 963882483530252364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 9371810767442782191646) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 16845537300) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 8707502790911056789516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 972885281584218132) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 918813493921497104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124497688531386436) (lf 117659287601196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1908967) (lf 1062939680268189732) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980976582794) (lf 963877532305375248) (lf 114362363281476) (lf 7527046286980976582794)) (node (lf 1466419) (lf 963853888912801816) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 123158187999296) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 1071964473856475204) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 13087604808) (lf 8560181064089500958776) (lf 117108257235091)) (node (lf 516157) (lf 918820090991411228) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9396248588) (lf 1810643) (lf 1810643)) (node (lf 211114890608736) (lf 9127198728) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 7969822186296669536392) (lf 15033172003) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 94569274867756) (lf 106115624304824) (lf 106115624304824)) (node (lf 942115) (lf 10403102742) (lf 942115) (lf 942115)) (node (lf 3162407) (lf 738667307924226060) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 972886380558991372) (lf 1335431)) (node (lf 8117414155484147122316) (lf 6346382602065745772560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 105564391145536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 16845668388) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3342691) (lf 972867689532129302) (lf 92919001325701)) (node (lf 1400875) (lf 5829873772398985314328) (lf 1400875) (lf 1400875)) (node (lf 7449747527) (lf 12080185396) (lf 7449747527) (lf 7449747527)) (node (lf 130307900154029) (lf 1130531060959739942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 10939990040) (lf 140751448047696) (lf 26939175854089)) (node (lf 103916265447589) (lf 6641539521041959993372) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 137998641618964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896665) (lf 118761215713360) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237015) (lf 105564055535670) (lf 9076734941847163109446) (lf 1237015)) (node (lf 1466539) (lf 1144006674933071902) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1062934733606715404) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8560117987306438590472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 135249460641806) (lf 2483200005)) (node (lf 417827) (lf 9371657637358869921808) (lf 417827) (lf 417827)) (node (lf 126457193447558) (lf 1144037461929738336) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 1769627) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3162487) (lf 114360215797796) (lf 42333143932939)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 1008911876090232886) (lf 6510223437) (lf 6510223437)) (node (lf 16040960233) (lf 138002668585008) (lf 16040960233) (lf 16040960233))) (node (node (lf 79724123619464) (lf 10940022812) (lf 140753998184566) (lf 79724123619464)) (node (lf 65424767508519) (lf 1144006674798854172) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 738675560167014408) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248755897) (lf 138005219836022) (lf 17248755897) (lf 17248755897))) (node (node (lf 118208171532423) (lf 1144019869408149568) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 918821190502891550) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 882790748645785614) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 9445669789237164769288) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 14496727060) (lf 2617319431)) (node (lf 99517413499013) (lf 7822194185559232315408) (lf 99517413499013) (lf 99517413499013)) (node (lf 630859) (lf 1144008871808253996) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3244417) (lf 15838576688) (lf 95117487743109)) (node (lf 16040386703) (lf 7822194189957278826520) (lf 16040386703) (lf 16040386703)) (node (lf 7718215763) (lf 963875879145504832) (lf 7718215763) (lf 7718215763)) (node (lf 7986896979) (lf 1130538758749208632) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004465171) (lf 1008893184392585246) (lf 1062958370958917680) (lf 29139004465171)) (node (lf 1405158271937314840) (lf 85766739247132) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564384921) (lf 1130531058946473992) (lf 14564384921) (lf 14564384921)) (node (lf 70927023792239) (lf 972855593964519432) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1261038683667202056) (lf 1144026463994478659) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2089151) (lf 7896125284738862252062) (lf 2089151) (lf 2089151)) (node (lf 1153045214564942040) (lf 1130494775867523092) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 90169349013516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 972886381095862292) (lf 13355901063)) (node (lf 1035920284480454790) (lf 1143993478645465104) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 918833285130797108) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 1098968479434702884) (lf 15638241449) (lf 15638241449))) (node (node (lf 2080514063) (lf 1144003925214478352) (lf 130855037943876) (lf 2080514063)) (node (lf 16308920467) (lf 7822284261949826400280) (lf 16308920467) (lf 16308920467)) (node (lf 1531270608053633044) (lf 14227767368) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443547829) (lf 1130538759554515012) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 1597608) (lf 7674737355146901635140) (lf 86321931657349)) (node (lf 1007677) (lf 7822338307344378200092) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 747682759690207244) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 114358336749576) (lf 17249067201) (lf 17249067201))) (node (node (lf 237595) (lf 17046683683) (lf 237595) (lf 237595)) (node (lf 140750441922744) (lf 98967321231412) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 747682760361295894) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 972867688861040652) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8707610877302113878028) (lf 90119)) (node (lf 1269899) (lf 5829855753602429288464) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 963869287578779700) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 891797948437413910) (lf 1892547) (lf 1892547))) (node (node (lf 9739988966106397196292) (lf 3318163) (lf 10066722838) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 9371810759746200797200) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510062301325) (lf 1144013269854765108) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 137999849750566) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 878288798956634136) (lf 14497136710) (lf 9731956875)) (node (lf 64325255864357) (lf 10201137176) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237829) (lf 117661435084876) (lf 121510599237829) (lf 121510599237829)) (node (lf 65428660084791) (lf 138003206422598) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 117110136316053) (lf 107213927022636) (lf 972891881875308612) (lf 117110136316053)) (node (lf 417819) (lf 116558702215196) (lf 417819) (lf 417819)) (node (lf 2056403) (lf 882790748511567884) (lf 2056403) (lf 2056403)) (node (lf 2105537) (lf 135249057988616) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1044953870201847820) (lf 1335443)) (node (lf 10551960982613777399822) (lf 7526974222785304559632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276964839618) (lf 112161460944968) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906709733) (lf 12349300792) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309476966532) (lf 3342697) (lf 8560117995003019984918) (lf 756688309476966532)) (node (lf 1925291) (lf 702645109585575960) (lf 1925291) (lf 1925291)) (node (lf 7449698319) (lf 7896161325630509187124) (lf 7449698319) (lf 7449698319)) (node (lf 1067481769849749676) (lf 1098969578946330662) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398541) (lf 92369916755996) (lf 17181638784) (lf 44533509398541)) (node (lf 134702859460773) (lf 7895918118056491204636) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 129752774959212) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577798361) (lf 1130533262801600592) (lf 16577798361) (lf 16577798361))) (node (node (lf 47832447000599) (lf 1335350) (lf 9003056051943247773766) (lf 47832447000599)) (node (lf 2056347) (lf 94568603549726) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1107970729880502284) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 9076680864566774104072) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 972886380693209102) (lf 11074084997)) (node (lf 1351717) (lf 92368640999440) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 7527082324569524437036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 15838961772) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888517) (lf 3187075) (lf 11140464678) (lf 24740957888517)) (node (lf 130304812884133) (lf 864783497632940056) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 139646433034294) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248936145) (lf 130852286480432) (lf 17248936145) (lf 17248936145))) (node (node (lf 114358941221000) (lf 107213659291678) (lf 8707755005684329529380) (lf 114358941221000)) (node (lf 93696104730989123407855654) (lf 94568469331996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1130504670667014152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1108019664322756792) (lf 1099005862830047336) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 963857191877664902) (lf 116561319460936) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 1144001175226859550) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922192) (lf 118757658837006) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3277077) (lf 1108004264716713992) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3342675) (lf 738671705970737172) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 810727102596153360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 918828887084433452) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 882795697320525860) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 92369916657680) (lf 114361557975096) (lf 95118293049477)) (node (lf 130854635782286) (lf 7084360455804573614104) (lf 130854635782286) (lf 130854635782286)) (node (lf 14295916691) (lf 9371864829330008408128) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 118760409694235) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 1144001175226966046) (lf 7305793459875714990136) (lf 46731190542357)) (node (lf 12416622761) (lf 1144000075715231772) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905638552) (lf 1130537656016338952) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445881521099734106334) (lf 82472499068936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119307280507017) (lf 14228676692) (lf 119307280507017) (lf 119307280507017)) (node (lf 70922862567473) (lf 9371909846634584522782) (lf 70922862567473) (lf 70922862567473)) (node (lf 876645) (lf 1130512368053829652) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 114358605185036) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 118756651433996) (lf 1106053)) (node (lf 1279055281468424212) (lf 684626311821590544) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1663171) (lf 105564391079990) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143287027277830) (lf 3473761) (lf 114359276273686) (lf 9740205143287027277830)) (node (lf 128104447385737) (lf 112159850332176) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194860933196) (lf 891803996086911014) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10671480971) (lf 878307490654584856) (lf 134153707094086) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 116558433779736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 117661971955796) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783987) (lf 1062958374113345606) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 11543273516) (lf 1044953873959944260) (lf 117110136283269)) (node (lf 1548459) (lf 139648446742556) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 936833944040112140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 891787497708060680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3440961) (lf 90169483231246) (lf 872488965)) (node (lf 999886538786652302) (lf 756691608480759824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 139649252048968) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 13154345028) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3285391) (lf 8560172038198548529174) (lf 2885787659)) (node (lf 26941055131661) (lf 9371648634557661675544) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407054918) (lf 117659824472116) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718443) (lf 1153059504457252902) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 878307490923020316) (lf 140753058660456) (lf 10035389090457605750796)) (node (lf 9002857885867424759956) (lf 810740302372831260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 1130480481410842632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248985305) (lf 1130537660848177232) (lf 17248985305) (lf 17248985305))) (node (node (lf 84023517546404981246148614) (lf 107215269199936) (lf 1098997070293794896) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 810734799177547806) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 10403037198) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 8560181037701221892104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 82473304375316) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 11275468816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 16509747227) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 140748629475366) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 963862689435271192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 963886874261880886) (lf 15101206733) (lf 15101206733)) (node (lf 17248886993) (lf 891813891691561016) (lf 17248886993) (lf 17248886993))) (node (node (lf 14161191059) (lf 86865915330590) (lf 972886382303821862) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 810733699665920028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1130512367248523272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 1130537662861443182) (lf 1040507) (lf 1040507))) (node (node (lf 31337759301653) (lf 1597512) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 698140415546802196) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408153) (lf 7231763265011608305676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 7305739396888977145876) (lf 10134560903)) (node (lf 1324087979878400006) (lf 9371756716550672252944) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535388872717) (lf 9371864818334892130348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 1044925283906158628) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6346382602072256233604) (lf 918841536031588368) (lf 135252279214136) (lf 6346382602072256233604)) (node (lf 167129056116752) (lf 9371756720948718764056) (lf 167129056116752) (lf 167129056116752)) (node (lf 8929188018558074372242) (lf 9371900858127027437632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675403390463279188) (lf 1130531062973005892) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 83418980840614172431630340) (lf 11274731555) (lf 9445615772429915291704) (lf 83418980840614172431630340)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 698139315498287116) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 972859992011096072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 14362894422) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705601584) (lf 810742502201393196) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843843) (lf 1130531059751780372) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 135249326424076) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 9445561705045130936332) (lf 1597573)) (node (lf 990878240020267148) (lf 9371630615761105649680) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 123156577386550) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 1130538756467507222) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3162467) (lf 134150485868566) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 117657408552976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 918833285130944564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194458083372) (lf 118758397141030) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 9346855575561) (lf 954846689523949592) (lf 127557308317776) (lf 9346855575561)) (node (lf 134702591025331) (lf 139648178307096) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 139652339056726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 1130537660177088582) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 12080930868) (lf 972891882009526342) (lf 7822230218758660702340)) (node (lf 1564843) (lf 918826693564137502) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1044920335097200652) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 7305739390291907379208) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 114358739402766) (lf 1409392645)) (node (lf 303139) (lf 7084261372214724771856) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 14362673238) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 13959913552) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3228021) (lf 1044953870872936470) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 711652307632373784) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879004368910) (lf 918839882200645686) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2089199) (lf 108862053597232) (lf 2089199) (lf 2089199))) (node (node (lf 114908697059469) (lf 954848888547205148) (lf 140753461313646) (lf 114908697059469)) (node (lf 31339772796951) (lf 918826693429919772) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1130485978969063432) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443449529) (lf 138004548747372) (lf 16443449529) (lf 16443449529))) (node (node (lf 118208171548823) (lf 12886237248) (lf 9445777915210640457808) (lf 118208171548823)) (node (lf 4094009373) (lf 9371756724247253647390) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 747682759824424974) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 8560226073697495678984) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3440973) (lf 107762072190996) (lf 1105927)) (node (lf 125905692598437) (lf 7084324422609508073488) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101424440460528091144) (lf 954857684640120876) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257831) (lf 17181139072) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3539327) (lf 13959299120) (lf 95118293049483)) (node (lf 11476983951) (lf 6641602569237720039448) (lf 11476983951) (lf 11476983951)) (node (lf 123159329734800) (lf 15033172022) (lf 123159329734800) (lf 123159329734800)) (node (lf 140753462165712) (lf 1130531062167699512) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 118760409694256) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 98966515908636) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441764505) (lf 118756383612936) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 76974940848136) (lf 2056435) (lf 2056435))) (node (node (lf 1261021641035644936) (lf 13691543628) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575583) (lf 918821190503039006) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 738675560972320788) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 81373255860236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 9076680871163843870740) (lf 11208351879)) (node (lf 11342766215) (lf 954842291477331984) (lf 11342766215) (lf 11342766215)) (node (lf 12248998395249496195084) (lf 123156845821996) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257833) (lf 1130533259848810532) (lf 15638257833) (lf 15638257833))) (node (node (lf 7527046286980775231620) (lf 10939924496) (lf 14497120324) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 10200989720) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 139650862661696) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662517) (lf 1098986071620747332) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626131) (lf 117660831776854) (lf 8560226100085774745656) (lf 99516339626131)) (node (lf 499763) (lf 954848888547246108) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 16845471756) (lf 1810635) (lf 1810635)) (node (lf 211114890608704) (lf 101164197019656) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 972878684850667656) (lf 15033720928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 918828893258481708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 10067337238) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 6789140486433576091660) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 8560181039900245147660) (lf 1597575)) (node (lf 1302559) (lf 6641530507245635469328) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 918839888374759488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 11141341222) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3178857) (lf 118757322522646) (lf 92919001391241)) (node (lf 1417387) (lf 756690509505986584) (lf 1417387) (lf 1417387)) (node (lf 5436399631) (lf 7822338320538517733428) (lf 5436399631) (lf 5436399631)) (node (lf 15906676941) (lf 1062940781927301158) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898505) (lf 10201096216) (lf 15571026024) (lf 44531361898505)) (node (lf 103916265447573) (lf 711654506655629340) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 2056219) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896633) (lf 138003206504528) (lf 16577896633) (lf 16577896633))) (node (node (lf 17044108140563) (lf 4832387126) (lf 9445669823322025230406) (lf 17044108140563)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 140747018862606) (lf 4630683653)) (node (lf 1351843) (lf 774711504548495376) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 17047027838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1769595) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674763) (lf 3211639) (lf 14496858148) (lf 42334217674763)) (node (lf 90673421184014633310388236) (lf 9371657641756916432920) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448785) (lf 12885426230) (lf 5436448785) (lf 5436448785)) (node (lf 17248936173) (lf 127553751547952) (lf 17248936173) (lf 17248936173))) (node (node (lf 936828446616682632) (lf 10469531676) (lf 891802890870849572) (lf 936828446616682632)) (node (lf 65424767508503) (lf 6641602571436743295004) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1130493675550572552) (lf 135804250415255) (lf 135804250415255)) (node (lf 15638143161) (lf 1062977065811017832) (lf 15638143161) (lf 15638143161))) (node (node (lf 711652314142883974) (lf 1144019866924638272) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685058221) (lf 954849988058726430) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 891797947900542990) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 1044953869933412360) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 127553281785876) (lf 4764803079)) (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772262603) (lf 7822284272944942678060) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 90170355744804) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 139651063988259) (lf 16509747248) (lf 112709673787525)) (node (lf 16040583311) (lf 7895981166252251250712) (lf 16040583311) (lf 16040583311)) (node (lf 5704933395) (lf 12885491776) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 891820488761327684) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 10603487262) (lf 118761215098928) (lf 46731190509587)) (node (lf 106115288703145) (lf 918820090991263772) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272277) (lf 1062934733338279944) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711704186634747998) (lf 81372987424776) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84122774184073) (lf 1144026468625399884) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 112160789856286) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 1130504671472320532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408159) (lf 91268860657676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8560181044298291658772) (lf 13356032135)) (node (lf 101716168335525) (lf 864770298124697616) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 954862082686631988) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908905) (lf 1130537657895387172) (lf 1908905) (lf 1908905))) (node (node (lf 2080497675) (lf 1143993478645571600) (lf 134153572876356) (lf 2080497675)) (node (lf 1089970077883973778) (lf 105563317338136) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1531287650685304852) (lf 14362001480) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16443416757) (lf 1153059506470518852) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 972886384317087812) (lf 99516339658901)) (node (lf 516147) (lf 7896125283639350624284) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 85221546786828) (lf 1827019) (lf 1827019)) (node (lf 17249067233) (lf 14496628744) (lf 17249067233) (lf 17249067233))) (node (node (lf 253979) (lf 17046986878) (lf 253979) (lf 253979)) (node (lf 140750441906360) (lf 864790095776448564) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 8707601870102859120652) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155659) (lf 3244337) (lf 828739301008605196) (lf 155659)) (node (lf 1286173) (lf 756688309945827344) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1008905283852566580) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130512368188047382) (lf 1892515) (lf 1892515))) (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 101165136543766) (lf 79791760533807327459983364)) (node (lf 128104447402121) (lf 918813493921644560) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323533) (lf 864790089333997620) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1130504672680280102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 107213659242520) (lf 127556637229126) (lf 87420906365063)) (node (lf 64325255864341) (lf 1143997876692123672) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 9371909871923351961676) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975031351) (lf 1044943975603830854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 918828892922937388) (lf 8560226106682844512324) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 9371900838335818137628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1130511268005314572) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 140746616209416) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1062968268711362572) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 7822122127965194256400) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 954875284410613892) (lf 116559507521608) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443580645) (lf 16845832248) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309946753158) (lf 3195245) (lf 9076626829067826954262) (lf 756688309946753158)) (node (lf 15771984011) (lf 7526974227183351070744) (lf 15771984011) (lf 15771984011)) (node (lf 7449862215) (lf 8265096207105371308084) (lf 7449862215) (lf 7449862215)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 107213659275292) (lf 130857453863016) (lf 44533509398537)) (node (lf 134702322458773) (lf 86871887822876) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 130852286586990) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798329) (lf 1071971070926241872) (lf 16577798329) (lf 16577798329))) (node (node (lf 30238650327059) (lf 548918) (lf 9076843028238220197958) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 9371720695450234617886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 698139315632504846) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 9445615746041636225032) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 972891878251429902) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 918826692624613392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 7822230229749414133804) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 15838699628) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217674757) (lf 3219847) (lf 108862791794726) (lf 42334217674757)) (node (lf 130303739076749) (lf 92369177870360) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 963882476215304246) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248919785) (lf 138005084799024) (lf 17248919785) (lf 17248919785))) (node (node (lf 1543675923) (lf 878296495940796446) (lf 1062968270321975332) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9371720694350722990108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 882790748243132424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760108089528) (lf 1108013062084804712) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 963857191810515078) (lf 117660831105096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592311) (lf 864777994706092062) (lf 4362592311) (lf 4362592311)) (node (lf 193522637217872) (lf 1044920335231418382) (lf 193522637217872) (lf 193522637217872)) (node (lf 3277079) (lf 9076842994153359736840) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3375445) (lf 882786895388868628) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 7527082309176361648144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 11543314476) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621353597059760200) (lf 891802896575283236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093893) (lf 774698305241579536) (lf 14497022008) (lf 112710479093893)) (node (lf 130854635749518) (lf 810731500642664472) (lf 130854635749518) (lf 130854635749518)) (node (lf 16309215443) (lf 7896161332227578953792) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 118760410406980) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 94569275613228) (lf 7674728341350577111096) (lf 46732801155093)) (node (lf 12416622745) (lf 864776895194464284) (lf 12416622745) (lf 12416622745)) (node (lf 778323) (lf 1107970729612066824) (lf 778323) (lf 778323)) (node (lf 9445881521099734106302) (lf 7231799291609604079624) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715094446217) (lf 1144030866671910996) (lf 101715094446217) (lf 101715094446217)) (node (lf 70922862534705) (lf 123155906297886) (lf 70922862534705) (lf 70922862534705)) (node (lf 827459) (lf 936833944576983060) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 14496661516) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 7305739392490930634764) (lf 1138821)) (node (lf 1279055281468424204) (lf 7526956208386795044880) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1728707) (lf 11274879030) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1130533258909286422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277828) (lf 3490145) (lf 14496743446) (lf 9740205143287027277828)) (node (lf 128105521160329) (lf 9371864802941729341456) (lf 128105521160329) (lf 128105521160329)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639370194860933164) (lf 1130512369261789222) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671480967) (lf 83567716098072) (lf 135253218738246) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 9371900836136794882072) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 123159530176596) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1130533262130511942) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 1071975471724216388) (lf 6641530511650192507012)) (node (lf 1548443) (lf 774711505488019486) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 1130517865075179532) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 936823494652854280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 9529851918) (lf 1409359877)) (node (lf 999903581552459926) (lf 6346391609265000529936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 13691584588) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 16845930564) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3482023) (lf 9076680872263355498518) (lf 9597722763)) (node (lf 59926672416811) (lf 756691609017630744) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322848423588385046542) (lf 123157382692916) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1958123) (lf 138001057775664) (lf 1958123) (lf 1958123))) (node (node (lf 10035389090457605750792) (lf 85766739353628) (lf 135255768875116) (lf 10035389090457605750792)) (node (lf 9002839869819446395028) (lf 92369446158364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 698136016694919176) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248985273) (lf 1153035864219058256) (lf 17248985273) (lf 17248985273))) (node (node (lf 87421443301523) (lf 918841539252813888) (lf 1153040265822339152) (lf 87421443301523)) (node (lf 4362575901) (lf 7527082316872943042590) (lf 4362575901) (lf 4362575901)) (node (lf 8523603999) (lf 16845488142) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 9076689871766028861448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 7674521155976508391444) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 1144006673993547792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 9371756731943835041836) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 16510050422) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3408255) (lf 12348489776) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 1008898685709058072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556881) (lf 14227767350) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753462198504) (lf 1130512370469748792) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12013723795) (lf 107212987351070) (lf 936849882931986480) (lf 12013723795)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 936833943771676680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 1108016360619688046) (lf 1007731) (lf 1007731))) (node (node (lf 31337759301641) (lf 139646433034307) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341879) (lf 8265006123018195828766) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 1130485979774369812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424537) (lf 7305550241306580729868) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 7674674278363839266836) (lf 11208302727)) (node (lf 1324114369164140578) (lf 864770297587744784) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 59928820162573) (lf 116559775957036) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266056) (lf 1130531060825522212) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7526974222789667537028) (lf 954842291477438480) (lf 140749837434936) (lf 7526974222789667537028)) (node (lf 167130062790672) (lf 864774695634255896) (lf 167130062790672) (lf 167130062790672)) (node (lf 1744981) (lf 117660629778496) (lf 1744981) (lf 1744981)) (node (lf 1675403390463279156) (lf 1062957274601717828) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 86321931657363) (lf 13087604790) (lf 7674737348549831868472) (lf 86321931657363)) (node (lf 12416524441) (lf 105563585773596) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844098957338) (lf 698140415009931276) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2105473) (lf 8559964864919107715080) (lf 2105473) (lf 2105473))) (node (node (lf 972861642219094152) (lf 1144031961552699459) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11806492703664705568816) (lf 94569274720300) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 876611) (lf 1130537656821645332) (lf 876611) (lf 876611)) (node (lf 3309861) (lf 140746884644876) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 972885281047347212) (lf 1138823)) (node (lf 990895282651873428) (lf 5829873768000938803216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 1376310) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 11007123492) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3195235) (lf 135249997512726) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 123154966773776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898083468) (lf 954862082686779444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 138003206160422) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175854093) (lf 963853888912908312) (lf 130855843250256) (lf 26939175854093)) (node (lf 99517816152213) (lf 756691609286066204) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 139653010145376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144050111280365782) (lf 1107994370387132486) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230220957683957892) (lf 12080144436) (lf 8560226107782356140102) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1008898686111711262) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1130531059214909452) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7674674271766769500168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 14496677902) (lf 2483134469)) (node (lf 319523) (lf 7526983229984559317008) (lf 319523) (lf 319523)) (node (lf 126458200121538) (lf 1144031964371599446) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369543845) (lf 16846028880) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3277173) (lf 11006246948) (lf 1155085)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 954868679756480566) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 138001997414448) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 963856087936163868) (lf 135256305746036) (lf 114908697059465)) (node (lf 65424767508531) (lf 954855490448949276) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881991) (lf 10402988040) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248887001) (lf 130856380489838) (lf 17248887001) (lf 17248887001))) (node (node (lf 118207768879239) (lf 12885450816) (lf 1062977069904658536) (lf 118207768879239)) (node (lf 12953559221) (lf 864777994169139230) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 85221681004558) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 8781587002582412951560) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 108861583835156) (lf 1006706695)) (node (lf 99517145063557) (lf 774698305577123856) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532526851584983048) (lf 1008900880973873196) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577847527) (lf 17181925504) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3178881) (lf 1769520) (lf 112710479093899)) (node (lf 16040419471) (lf 774702702415675416) (lf 16040419471) (lf 16040419471)) (node (lf 1728595) (lf 17046683702) (lf 1728595) (lf 1728595)) (node (lf 140753327947984) (lf 1130534360702631992) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220629) (lf 963857187447791646) (lf 936857579513495600) (lf 1220629)) (node (lf 35737953542169) (lf 9371756723147742019612) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 138003205914632) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 972854494452875272) (lf 2056427) (lf 2056427))) (node (node (lf 1261038683667218452) (lf 13690830915) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 17114341567) (lf 963857187447832606) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191888) (lf 1130493676355878932) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473693) (lf 666609713886167052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 9445615752638705991700) (lf 13355835527)) (node (lf 15503532199) (lf 1008885487811084304) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531386380) (lf 139649520484396) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908965) (lf 1071946881670430756) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980976582788) (lf 9664225296) (lf 127556503011396) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 1143997876691976216) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 954875276826345544) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1130537660042870852) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670547) (lf 1376419) (lf 9445669815625443835960) (lf 117108525670547)) (node (lf 499755) (lf 10469572636) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 2105599) (lf 107761266884616) (lf 2105599) (lf 2105599))) (node (node (lf 972878684850651272) (lf 15033172035) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 11544100908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 738675561106538518) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 7305649320498383061004) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 8707754992490189996044) (lf 1204363)) (node (lf 10551816850382935736334) (lf 702640710331105296) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115943859833552900) (lf 954868685393788992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 16845684774) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 3211625) (lf 7305739397988488773654) (lf 6198790635083801870468)) (node (lf 11611234443) (lf 6346382606463792283672) (lf 11611234443) (lf 11611234443)) (node (lf 7449747471) (lf 7896125296833490157620) (lf 7449747471) (lf 7449747471)) (node (lf 15906676909) (lf 1130533259983028262) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398543) (lf 13087473688) (lf 15839461484) (lf 44533509398543)) (node (lf 101716973625493) (lf 7084261378811794538524) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 90170356359204) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 1044949473161969744) (lf 17249001705) (lf 17249001705))) (node (node (lf 17044108140551) (lf 116553870237750) (lf 1044953874094161990) (lf 17044108140551)) (node (lf 2056371) (lf 774706000950558750) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 1071941932861472780) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 118756785651726) (lf 4630814725)) (node (lf 1368227) (lf 810740301567524880) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 810742494550982700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 2056408) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957921293) (lf 3252619) (lf 129753378816036) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 774711505085366296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223433) (lf 1144019866924613686) (lf 6510223433) (lf 6510223433)) (node (lf 16040960209) (lf 138004279394352) (lf 16040960209) (lf 16040960209))) (node (node (lf 936828446616682632) (lf 13087506460) (lf 118758262046756) (lf 936828446616682632)) (node (lf 65424633258007) (lf 774704901438930972) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 747682759421771784) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153056760913527000) (lf 1130533264412213352) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7895918115861830975622) (lf 112155286896675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685058205) (lf 963857187447685150) (lf 12685058205) (lf 12685058205)) (node (lf 1585337444088922192) (lf 1130512367651176462) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3490065) (lf 1062968268442927112) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 129752305074196) (lf 1543626759)) (node (lf 125906229436549) (lf 9371720687753653223440) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980235) (lf 7896071249239915102252) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 137999715532836) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 878285499884830736) (lf 17180917808) (lf 95118293082253)) (node (lf 104465014505614) (lf 94568200896536) (lf 104465014505614) (lf 104465014505614)) (node (lf 102158438002440724053245970) (lf 7822338327135587500096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122323) (lf 10940039198) (lf 127557845188656) (lf 46732801122323)) (node (lf 106115288703129) (lf 954848888547098652) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 1130533257969762312) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457138711704186634616894) (lf 7305577260705321746440) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101715094462613) (lf 963886874261880899) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 9371864810638310735902) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 882790749048438804) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440927) (lf 9395634188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 8560226080294565445652) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 7527136352371890192400) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301381) (lf 963869282075590708) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 1107975678689460260) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 702645109250031640) (lf 135253084520516) (lf 2080497671)) (node (lf 1482805) (lf 9371810764144247308312) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 15033172040) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 936857584546742342) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525703317) (lf 864785697394393132) (lf 8560181070686570725444) (lf 117108525703317)) (node (lf 516123) (lf 112160655638556) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 137998104920076) (lf 2056415) (lf 2056415)) (node (lf 17249067201) (lf 127552476479496) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286299) (lf 17046683715) (lf 1286299) (lf 1286299)) (node (lf 1597507) (lf 98967321378868) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 7231871351402665394188) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 891789696731316236) (lf 286739)) (node (lf 10478020865789331144716) (lf 6346364587667236257808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 12080971828) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 936833944711200790) (lf 1990891) (lf 1990891))) (node (node (lf 9740205138888510980100) (lf 3408225) (lf 107762206408726) (lf 9740205138888510980100)) (node (lf 101716168319113) (lf 9664266256) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 83567380447256) (lf 129755660517446) (lf 9731956871)) (node (lf 64324987297813) (lf 112160387203096) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 123158993305676) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798732086116386390102) (lf 1044943973456347206) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 9076734940747651481668) (lf 117108525670533)) (node (lf 1564861) (lf 117658213859356) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 891797947766325260) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 972867688592605192) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 82472901722126) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 85771570872336) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026932878448541828) (lf 117659019165768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 13153894427) (lf 15638241477) (lf 15638241477))) (node (node (lf 756688309946753156) (lf 3244397) (lf 9445561710542689075222) (lf 756688309946753156)) (node (lf 1417261) (lf 7895909108658213191704) (lf 1417261) (lf 1417261)) (node (lf 6375923727) (lf 116560312827956) (lf 6375923727) (lf 6375923727)) (node (lf 8523735147) (lf 1107976778201088038) (lf 8523735147) (lf 8523735147))) (node (node (lf 10035244958226898321416) (lf 85766403702812) (lf 134155988795496) (lf 10035244958226898321416)) (node (lf 6936804533563976614036) (lf 9371657643955939688476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672326) (lf 138005084799003) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577667257) (lf 1130534362313244752) (lf 16577667257) (lf 16577667257))) (node (node (lf 47830836371475) (lf 1597494) (lf 9445777909713082318918) (lf 47830836371475)) (node (lf 1548349) (lf 810734797969588254) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 698140415144149006) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 1044953870336065550) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 954855489643642896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 7896017206044386557996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 15973179502) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217805837) (lf 3416479) (lf 14496874534) (lf 42334217805837)) (node (lf 846771849111306380) (lf 918826693161484312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395921) (lf 13690830902) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 882806692436803640) (lf 15906709713) (lf 15906709713))) (node (node (lf 10134659219) (lf 810734798842003486) (lf 1108004266595762212) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 810733698457960476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 1130511267736879112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153055660596461752) (lf 1130534364192292972) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1253401) (lf 1335368) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 7527136360068471586846) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 1071941932995690510) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 9445777875628221857800) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 1062930883168043028) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 7822338316140471222316) (lf 42336231399437) (lf 42336231399437)) (node (lf 197919140266084) (lf 1130512369127571492) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835717) (lf 79169669586960) (lf 127555697705016) (lf 112711552835717)) (node (lf 35737416605713) (lf 7896017195049270280216) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 138003206406212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 107213927809068) (lf 8560172056890246201400) (lf 29139004465157)) (node (lf 106115288604825) (lf 7822284264148849655836) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 1130538755527983112) (lf 778315) (lf 778315)) (node (lf 9445881521099733975230) (lf 7305586267904576503816) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307280490633) (lf 14362632278) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806208975238779568176) (lf 9371954882630858309662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 118757658886164) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 127552744914956) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 7674674273965792755724) (lf 1204357)) (node (lf 103914386137229) (lf 7822104113566684741648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 112161460944950) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3514795) (lf 127553416003606) (lf 84122371432583)) (node (lf 828755251310133384) (lf 116557896908816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707800064226900869260) (lf 105565196386356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 936839992360697894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 711647915559436422) (lf 107212584845336) (lf 140750776959046) (lf 711647915559436422)) (node (lf 101716973740197) (lf 117657945423896) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1071965573368102982) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822122132367603810436) (lf 954862087988478004) (lf 9076843027138708570180) (lf 7822122132367603810436)) (node (lf 2056381) (lf 92369580376094) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 118757658820620) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 118756382998536) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 107761669537806) (lf 2483101701)) (node (lf 999903581552459918) (lf 6641539514444890226704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5839069255) (lf 1144026466813460556) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 13288824902) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3178869) (lf 972886381230080022) (lf 13624254603)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879407054862) (lf 139650057355316) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718439) (lf 107762541953072) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605734408) (lf 107212853280796) (lf 140753327095916) (lf 10035389090457605734408)) (node (lf 9002857884217955877012) (lf 864783497901375516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 698139315229851656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443580633) (lf 127557845606504) (lf 16443580633) (lf 16443580633))) (node (node (lf 118207768879251) (lf 954868679756505152) (lf 8781695128555888640080) (lf 118207768879251)) (node (lf 4094074925) (lf 8264952079822667284510) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 738675560569667598) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 9445624753240890982408) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 9932505108) (lf 13221666949)) (node (lf 99517413531813) (lf 6641602564839673528336) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 864785690750533676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 16509788278) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3441023) (lf 13153894448) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 11275534360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 1144030862041055286) (lf 14027432081) (lf 14027432081)) (node (lf 130857723298000) (lf 936849887965347896) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14161207443) (lf 86866250981406) (lf 891820483057057840) (lf 14161207443)) (node (lf 35737953558581) (lf 7822230220953321111580) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509781) (lf 1130517864806744072) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 1130538762373087342) (lf 1007723) (lf 1007723))) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474265) (lf 10403086356) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 972855594232954892) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 7305793440084505690132) (lf 13355786375)) (node (lf 1324114368157466630) (lf 79169669480464) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140249672) (lf 1062939682415673380) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7527046280383705464964) (lf 963849490866397200) (lf 108864805060676) (lf 7527046280383705464964)) (node (lf 1369129474381414416) (lf 918817891968008216) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 64327135158341) (lf 9371909865326282195008) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724904574675183108148) (lf 1130533261996294212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190675) (lf 11275624520) (lf 972886383511781432) (lf 99516071190675)) (node (lf 864792845361676440) (lf 9371810766343270563868) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827037) (lf 10403020812) (lf 1827037) (lf 1827037)) (node (lf 70927023611969) (lf 90169080578056) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 972878684850667668) (lf 1144031966183538774) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806492703664571351088) (lf 864785697729937452) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942147) (lf 1130538756333289492) (lf 942147) (lf 942147)) (node (lf 3326245) (lf 6125057699778824273932) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 8707745985290935238668) (lf 1204359)) (node (lf 990895282651873420) (lf 756690508969115664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 139649252048950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 11006861348) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454789) (lf 3309923) (lf 140747555733526) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 139647641436176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436432455) (lf 963869282075738164) (lf 5436432455) (lf 5436432455)) (node (lf 15906726061) (lf 1044926383417786406) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898509) (lf 10200834072) (lf 135253889826896) (lf 44531361898509)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 85221681618958) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001717) (lf 1153059506604736582) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957885309060) (lf 13087703092) (lf 8781587036667273412678) (lf 7822230220957885309060)) (node (lf 2056383) (lf 11275583518) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 1062926485121359884) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 972878683709046792) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 130851414065166) (lf 4630618117)) (node (lf 352291) (lf 86871082516496) (lf 352291) (lf 352291)) (node (lf 117661100425350) (lf 15033761888) (lf 117661100425350) (lf 117661100425350)) (node (lf 9003074085041038983332) (lf 1769499) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3342709) (lf 108862657576996) (lf 24740957888523)) (node (lf 59926672416781) (lf 7526983234382605828120) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 963875879145439286) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 114359611818032) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697043081) (lf 963877533110681628) (lf 140753863966836) (lf 114908697043081)) (node (lf 31339772698647) (lf 11275567132) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 16845438984) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248886969) (lf 138004682965102) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171532435) (lf 13087801408) (lf 1108013066178445416) (lf 118208171532435)) (node (lf 12953559213) (lf 86866250874910) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 1130504671069667342) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9076734907762302648328) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 114359142055956) (lf 1543577607)) (node (lf 125906229469349) (lf 7527046280379342618640) (lf 125906229469349) (lf 125906229469349)) (node (lf 12101532530700077006856) (lf 11543167020) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 3211649) (lf 15570108464) (lf 86321394720901)) (node (lf 16040583335) (lf 7527046284777389129752) (lf 16040583335) (lf 16040583335)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1130537659237564472) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 963877533244899358) (lf 118760543928368) (lf 15944596496403)) (node (lf 1405154423445291032) (lf 864776894657511452) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509721) (lf 1044920334828765192) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 78074452492296) (lf 2089087) (lf 2089087))) (node (node (lf 1261038683667218440) (lf 13691805772) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564831) (lf 10603790366) (lf 1564831) (lf 1564831)) (node (lf 1013431976714764496) (lf 747682760227078164) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 972859992279531532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 7674737328758622568468) (lf 11208417415)) (node (lf 15503515783) (lf 9664118800) (lf 15503515783) (lf 15503515783)) (node (lf 114912724082885) (lf 864790088797044788) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 1130534359360454692) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 13087408144) (lf 129755526299716) (lf 1171471)) (node (lf 16308936883) (lf 7527136356769936703512) (lf 16308936883) (lf 16308936883)) (node (lf 1531287650685304900) (lf 13690830920) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547861) (lf 1107993270875504708) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 1376323) (lf 1108004267937939512) (lf 117110136283283)) (node (lf 499739) (lf 1144000075715379228) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1130493675819008012) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 108860778528776) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 1144008874627416108) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 1130493676490096662) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 7674584201973245181964) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 9445624755439914237964) (lf 1335435)) (node (lf 10551960965571011592206) (lf 7084252365015470014480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 1008911880922333248) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1269808) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 3228009) (lf 7674674279463350894614) (lf 684626317392527492)) (node (lf 15772000427) (lf 702645108377616408) (lf 15772000427) (lf 15772000427)) (node (lf 7449698375) (lf 112162266251316) (lf 7449698375) (lf 7449698375)) (node (lf 15906480301) (lf 1071947981182058534) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175837705) (lf 711654507528044572) (lf 15973679214) (lf 26939175837705)) (node (lf 134702591025317) (lf 711654507863588892) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 10402881584) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001689) (lf 1130531063778312272) (lf 17249001689) (lf 17249001689))) (node (node (lf 30238650343447) (lf 117653516083254) (lf 1062968272603676742) (lf 30238650343447)) (node (lf 1400987) (lf 7084324430306089467934) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1098963530625744908) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 972885280778911752) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 972885281181564942) (lf 9463472261)) (node (lf 1400995) (lf 92368640851984) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 15570526312) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143965709) (lf 3342711) (lf 135250937036836) (lf 42333143965709)) (node (lf 95119232770189) (lf 810740302104395800) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 117653516124214) (lf 5436416017) (lf 5436416017)) (node (lf 17248936169) (lf 129752774836272) (lf 17248936169) (lf 17248936169))) (node (node (lf 114358941237388) (lf 1144000075715338268) (lf 972886382169604132) (lf 114358941237388)) (node (lf 65424633159703) (lf 774704902646890524) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 1130494775062216712) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153056760913526968) (lf 1071984265065775208) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 963857191877664914) (lf 112163272884296) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 1008893184392478750) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 936833944174329870) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522833) (lf 1071975467697684488) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 135249863294996) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 810727101388193808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772246155) (lf 105564659515436) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 702640711203520528) (lf 107764488110136) (lf 112710479126669)) (node (lf 130854635782310) (lf 9371720692151699734552) (lf 130854635782310) (lf 130854635782310)) (node (lf 14430150867) (lf 7896125303430559924288) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 936856485035114564) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 10603749406) (lf 129756868476976) (lf 15944596496389)) (node (lf 12953526453) (lf 963856087936057372) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1071941932593037320) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 7674512142180183867400) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119307280507029) (lf 14228414548) (lf 119307280507029) (lf 119307280507029)) (node (lf 70922862583857) (lf 116558836432926) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214430691536) (lf 1130511268542185492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473695) (lf 107761535320076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3473755) (lf 1044953870738718740) (lf 1122313)) (node (lf 128104447402149) (lf 7822284257551779889168) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 1008905279020384308) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1153011674963247140) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961376916589078724614) (lf 878287699444989976) (lf 140750642741316) (lf 9961376916589078724614)) (node (lf 31339638579221) (lf 954846689523990552) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 17046683720) (lf 119311307530389) (lf 119311307530389)) (node (lf 1103514964915290292) (lf 1130517868967493702) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 9076689904751377694788) (lf 99516071190661)) (node (lf 1007679) (lf 9371864809538799108124) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 828747552983023628) (lf 1826971) (lf 1826971)) (node (lf 141304358772929) (lf 130851011411976) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1302683) (lf 17047249022) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 918833291304992820) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 882790749182656534) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 7305658327697637818380) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a2997c2350c9a09c2936c65324d94ade11a81cd066e4adc045532d913619a2995c3db115716e411648a391461fea40bc337060a205c45553298016006c318850708514c9e284818ea64b220c3fc53238af6122a951c6110cd5152e20492a28a9315242bc854aa64301ec91d531f89be151a3e2c3ff00ca110429286490f8a06aa98ec6310a0e4a928efc40723bd3fde19f88aa914720944518666908700bc0158ff68f8b1f1442146498c921494218531ba5e6016c450931981124c5e44187a6a62b078c03580a28877196c037843aa62700fc09892dca52308cc94848ab846a22aa988c00f001606ea987c00b037922ae320806304e110d620484348fef08d40a281cb066e09c40d587f70f8b22ac3e2530d851a0292985c07508714c2638881be866309540c5832d86620e24196521f80f6487a983c1b30b6e151a982c17d0b2a1452981c53708691c1e2f98707112a231445d5301991e4bfe1d483ab18954bf661b876f1875070e87281cf20b106fe0e18017037d4bee7ad8f81060e3dba97cc23b0092097a97bc3c70b424a1297ac01d01aa47923ffc8ad0ffd4bce31f866aa5e318d413352ef8a02162a976c0ad01d54bae0a381bca5d31e042ee52e7904a228a124c233006a0ae412452e5828e064a971c36925c31e0c05352df83120caa96ec0ad01dd47de0ff91f70b154b6e3c285dca5b30f4491a45df86d2029a2eec5df0ade177296bc34525ab233c408c8c11021085e0fe8216a5a70da41f852d18b66175a967c0ad01d94b3610181fd01d94b2e27086e69163231445852c9815a043a963c31103190a7611f829d004d4b1619c8270a5870f441f852c18802019c21852bf8fd622d645588b4a57b0e341cf82c6a577013c0c752b9847a196430652b784e24ad6449879e8a67053c29984eaa567021c3f3c7e7256323143d048bd913e201645e8804a55f19a413792ad9126226a400c8c310014aae00b801d021d4aa622884451a954a9e14d82dc9bdb3b5c1808dec90d3230443452a5880e4a8e0228428a54318343a986e10b154a7e1d683e888330ffc20c529d8fca20fe461883ea537000c06552998466092294bc06b013d1b763a986dca52b0ffc30a844b08314a4e3d787e88dbb1b742c552918602185c01c824a902f0d5c3f888c3102d4a3e9478123022a40ca947cfc9023a3f8a946c147031d4a2e22c847281eb16e41ed876881e303c400680f4a50b4a142e0528983f60f2c0cf8220a50f170c942c3eb25072234447882e845b07fc11652818b621d443bf83fb87aa1da21fcc52b045f1e5c3ee41978aee15bc11741918322003c0cb40a787f60e1c1fc40a5814e002c052527f809e10923c7c0090f1e1e3293ec68308c149ee057847901dd10f603c843ca4f31d4438587670af21b9a93bc5c30ebe49d64648884a4e722243e6c8c10f9910f620485410cb610f2938c3d90ed549be3138422a4db08f41418278a187016c08f90c321a149ae30b8248a4a3102492850c3823e0164029923b218549a631d866ca4cf1bec3a15265a4ae2062931c14703811dae3a8876a903722ac40d4437881210da930c40704760144013525f89be162a92ed25b0cd5372614d82c68f8323143e04dc79b92371c2c5525ba4ae227292cc63500a2109a41dc8831075495e46287e6a4ab0d3c55f44378a7210da929c6512495494629c843aa49f051c3f7c04d064a064a3cac7950fdd02ce10180b2a49b102421b524b881210e2924c657248f197c16f523b881248ea922d20d1b6948de18b86330dbe1bfa3cec7e30b861e7444847d9a46e1f62921c6a505c54906256923f8f321f7a91ec8850b8548ee32f8438a473051c0dd51c58b22471242cc859246f232c4424175830e05d4013418182e20604013523585360b8a10ac595042948ce2c98512a46305e4013522f8eda170a916c409087948ae204865f0879486e0fe921aa4530ee41fb522789be146241cc8390f5f22f43d7521983fa4862912c8cb10b11f0e45587c2914f22f445352238d3e31ca46cc8bd11b148864628836a43f197c13c486d919621b242ec7bd110d1e663cc885c90eb223c43a47978f2e21c290ec875111e204a90dc59724330ee410b52179076220c3f65215876e48028e3c597238d484e40588c10fa51d963a88764a42319ac907c837118a2272906c1ff0406043a905c29b05bd482605a86872401481e1db83f0a39b0d748e6520581ca085a901c23f04820e92900c29b059947fe03480a1001a043a8f1c3c523c547f63cc87bb02551f4641487bd918e1f423cdc82f02561e6c3de51fb849e0eec16351f9821a08ba8fbc14f045920264638808a3eb102c206858aa3e7135c29551f181ce096416751ef8812195c03c8438a3db0eb45ba51eb85360eec1d251e9877a479e0bd83eea3cb085c10983bd0325478e1798344a3c3060c0fa51df8c6210a28eec7e51127230c3f848318f3a20c23c5c78b112617ca8edc147004d47660ff822ea3af137c28a51d5904e474e46587d8a3a323443f0c88f0fc1232646588c8a39f0d6c8e6c3b507e1472e1dd82c8a39323244658826a38f07f407491c5877e085a8e1c1f9017a083409587d1118e1eda8e0c59d0b8508560fe817d04290fbe0fe821487db0fbc1b883eca37f07e41d6820aa37b07ec2d083c7044146ee1a983c507d946e6342839f0b15) (q (ReplayFast.packedGroup 6 0x4f8694893df8c2e49729eec06f01414f6e92b93d9913a199a3e1c7c30fd54f5e02280a0a7ab0d340f753d38a16064a9e8c17b279f0ef42cb83eea79b00f430b8669113a488492b84192532118c1539312a6f7185c33552ad807a106c12584ed26f5125632092ac891f123c2b98494a797193403393c9912609ba9e3c69f0d9d451e8a390988a0b227491084bb252913fe28284fea423185490853c58b824f0e4118886a7830a8c306446588ca21829dfc3d307ed20e630c80a9006e0adc065883908314ef62888192a7771ef48df53b98716085a908d21127114d1e0319346a76f0f441fa52ada55a4e4a9dac3db276716e48ec53b1914219b29d7c17702a54e2601b9388a75b187420d53ab834610c29d4c045274f189c21353a587720fba9d1c3d30451451e2929146a6f30bd40a9502b8abe10a2337d379205519b633785e10cd94e862d9822aa6f34e7c9bc90b88a1f143c8ef539f80de49329cec06f23f1292625e8a48a73716e4118539988ba02ca9cbce651cce162a956d2ad27214e569c8861500762274910841aa727017c9b753918c2a19a29c7c65724594e3644d8666a64b4c94997538b85560bfc3c4538988d64a529c2c7470db61d129bcc49b216d4d363168426a68319e4391872f0dce183298dc0cd004d4b1e2d991d8a55f1e14053528b8b22084a935c5790a29498e30a92f2a40b184433351f98ca248b236ed1f50db94796034924aa3c7112498d51c383fa47928dcc3b32385232e32092ae918f07fc9bc48c58eaa46e2461c4072709230603b9262915b01549b7489980b209ba44bc067268119262008648911f019c9a6488d82924b1a441c23324d5220625c928a841707e4105421d83f60872111c1fb044521fe2cb9204848f08cc123424d84660932122c2330489092e119824a841b07e4106420783f2081a104c1f90411105e1ff8416883b0ffc20e487d869e478a112c1fb044908860fd8220843f07ec10f426b846a09aa218c401086109b611a826c90670f5c8fc47618e961d823aec74b0eb91d6e3a5875a8ebf1d2c3af4815906620523f1c8330fc51f5e41987d68f7f20cc3df4825911e22323c9c8250f251ea641287a88f23220c3c84845910621123d8c8830f6121564568854909b22b442647bb915a1eea425c8c11095202e460880a9047231c4114789918e1e22428c8c710a121864658860901b232c4064821918a20823d6c8c50f59002646180088be722642f9487b912e17ca2b6c8810ad921e643e856c90c721fc2b6486190f215b2411c87b0ad9137643184dc9043218426e438590460e1240fc82107091e2640f838480131e2400447918f2200223c9c79300114d260fe9348a70f1644968530d83d24c32997c067265d4c2e204930aa5e308ec97852cb8ea64b2a124c61b049114ce2068532a4fb102c93e527f880e49fa903c3d1240d0fee3a883fa886f01e421b526f880e49ba928c07924a147160fe91c482a708040a946e78ea61b9a3b1c7510ec51d9e3a887668ed31d443b4446188161182108c1fd0421084e0fe8212843307f410c42678476099a132c23b04c9098611d826084c708ec1314425880e1092215c40708551a163aa868485f7090417d44eb881a13aa12fc23b04bd08ae0ff822a846307fc118422983fe08a2213c407084d108e2038422a4db01dc93640f58ea203d292cc40724b14e162408426a707137c2a148b9835a009a168c6db0e290b2e165838b05a11e360aa81ee8be3227444d88c511861e3445c80090be21c229c0c06f26ff195c925443b881214dc21d533d8c5a4cf29bec06d04f308f432c8278a6f70bf40c947fb904a1fea99cc5710a8506ae36b8525067e06aa957c235255d49de02293148ccb184c33252718b6a49c23e3c59f24ed06ae0d5870926721f1a9bcc3d704511f1619d87c4a5eb165c97a5363847a4d8a981c65b26054dde4438867918e219a9bac2fd02d54dce3e883e6a45701e491546dd8dba162c0a784eaa5df01ec915450d8a1a4bba20dc3ff083509c611a8270a68f08d43209346a6e3044c04348718ada21c4460887ca6df1904137536d815e162a9b5c07524594da630a863b0cd14d9e08f8086a6cb184c97953638cba09e29b0d20f25e54b9e3d492e70cd14d7e97387a8a6ab07949aa535da56a020a3d3c7a705d6220c403534380f24d0a27fc4ff0b151fde03187f6917f164c28a48958ca210e6204806f0871001e321867d0e1222ec45f88c5104a22543e385f3000e06aa452c8c511494d6e0228627254a157c05147b391861eca9acc2b70c3211bc9a247f18fe20baa400c23510014d5e0f393558082028a998c627266122de3fd86ef104a22da9a9c77b26a316c42ed53318a124cc240ec8cb103a0e129a7c3d50efa0fda137c23504dd4d3619b932ea43f079c020809e8a3708f490f45178a2e15c428d534b8206009a214c40708514d262ca8212900309bc17687f190021fc29a3c33704e14cf6203933c86370c6c18883a4811708d404553458cfa1a3a9a1c65124a1180e3018605004d4d06200833f0c924cbc992d32510894cfe2048623267b012c2448426a6771c2c3065339904a22fa962c8c5112a17ca046c23d04f1022e32592c48003022c000808ca66f0ffc018841aa66b07749315331880e4cc2999c7bd0fb54ac615183a4906f4ac441b5331809e) (ReplayFast.packedGroup 6 0x986101820124c2360c31d823d04c2009c20485fb1b0e098c22084a904fa19a46b48d29114200c402d9317010e56ce088920c84c3080c10092611b0600a4021804d1a5235ac22793950cd213d44508d9f262e18ccad881cf1afe09ec13055b1840607fc00094870222043c6b455af8342087a130c31f04c156b6063820cab570db433d81f1009a0a5aad4c6950d361832a52c4b9018e0834a52952aab4f18b43158510ab4b0f141a083e91057204441546838eaa1a0c2c555a3847e08f416e53f183164fc2ad0c1b70372009aacfc59f0e9607e4411559d864a5592acdc2a105c55666203840b0915565e2cd859f19dd56562db81b30455564e25695918f3221caac7c5b7036608b2ac6d1952b1721742e0558989821674ac3d1952b0b21742e1558381f21304ac0c2230fb21712abfc6310a1e10a4abec0e504310dd611182bd8fb2170215dc2bd06ea0aeaaadc5532ab546561d980bd041946162cf85a117a13ece8c28fb308864652abdc43f089a3e4aabcc44d08963f1aabbd1891f4a11448c85575816a03dc09f55738af61244246804f2a2d1a063408460aae31554a8a556f8b5e15542eb556d89ae13eaab5c55b0bb955a60bd832caacf026c0a155658c66099aab1c3d905cb1c442da876685c30b941c982e0aac305f49a45545877a5512aafc77b2abb1accaac555b82fa144aaacc3d90ed1555e2c891e8aaab233c3ae555381be084aaa8c7810bb10d761ea877f06b9553e1b392e0aa9b0f441dc836b0f0a0fd2aa5c36b2a6d0d761da835d07e955261e785ad0ebd551e2d885d8aa8b05ec10855438c5e098a8e6c3d1239955061548308a6a31dfc9a8524381ee490aa9fc35f07e954f61b98340aa7718bc13055398996163c9a954ab8b1a52aaa9bc3b907e954d606f921aaa6716c43bb85d887030e04154830aaa6318cc3a1523181360db40f9813903ea051c0388103246154be04d836d2a5b19ec14b552b88b211d2a94c5610bb1549e3bb85b12a4b13442ed55238d3a1a5c306552187921d72a8fc55b2a2954763c194ce8f1b06643c640cf81b2033aa8dc5612a29033e0678026aa3315ec24855178c5a10a296ad2d50eb954563c094ecaa271164238551183061452a87c591238a0fbc02380d302da009aa86c8110fb9542e3188426aa1316441f755078d660f6416f807305c554061df9500aa0b23243af550389c6054aa80c591293553fe1b583f0a9fb037410882cd058e05e4a7c54fb858e53e63178264a9ef093c19454f5876e532aa79c4df0a8953c63c194e2a9df0dac95754ed89a21772a75c5af0aae1762a74c459095d539e0398026a9cb024c14b54e386d6029aa70c78307ed528e14394a2a9bf1a7c07082cca9670f5ca5954dd8cb610d2a6dc5ab035210bc9208224a9b3058410554d787320b22a6ac785299d534e2d894b4a9a306241f754cf86be029aa66c5af0aaa1762a65c3d107ed53261e882e2a98f068c217852ca98b16a421787052987135c29354c18b224e92a5fc7050eb952f63c294b4a95716bca5554bba94a11caa5cc3af018e52de0b48206a96b156ca5854b382124b1aa58c58d0bb152be1b380a6a95b529410354ab8a9e1762a54c10905c5529e13482dea94b21543ea54a38086028aa50c87511a1527e32d8438a93b11842c5549b81ba085aa4cc7bd0f95525e027934ca92b013412f54938b224862a48c591042d523e03c924ca91b1eec3ef548b8c42504aa44c6290086098a932d42506064992a43c0550232020aa42c1cf28221f9c00053d3828e077c02393d2a3b701c48ed5483824a0002a40c64d04dd51fea09811f256505260a482fa8fdf142c3f7547d805e047c9599456a18702248618000a8f719049bd5479810e4c5c45092f2a8ef0f940538c18a8eb01d49bf502b8c52014481553ad89ea4eb2a39c03123c551c631a88c2a8df1904335546d87720fc2a35c05528d31e7c449936ea8cf0124131546588a219b2a31c3010489511631a9444a8c3187c18380830fce092a956c6212559517e2db91d8a8bb0504078435987ca0d62a2dc86f0a4d51660258424a8af185ca0954558c6a01442155453a7620002a28d3b1010d513e31f8449005e513630b9442a89700c404453b1a62e4ec2a24c6170c764974a0952e7a5ce4dc6015805526e1511e13d851aa88b01442145443a5ce021a298c5350a62162a3e1c7c30495510698b88a124d150fe30a9436a87b142493f543b8c42106494c8463054e4b72a1cc6271185143e027850e9187012c461543788361064a1ac4d7286711d4431c85510c550c613f93eca85f01ec929542586065092a16c07924a550ae23194298c421062a13c6512615509630f824aa847116c3425265a4ca0d5a3e1c7c302d55086323826ea83f021c95a826ea83b01dc9f6541b80da028aa0cc4450cd1505e0f19296a82b11ac6115413806a0acc94c541180760c04125540f80860a2c98a540d80c60cdc138540b8a724e7aa04c86910f1501e3198264a7eb00f422093f50495501617588bd0cd9500e2b78546a80317d492553ff877648029fec1af02a54fee03581e101454fe6145806d27d94fde3148262a7eb495c44e92f2a7e720f43ca824aa7e31bec28b480180be190440053efa4ba220a9f6c65301194fae31a8264a7d3066c00453e787260b329f2c63504c54f8e03581e10139))) (q (ReplayFast.packedGroup 6 0x16ca3f80830886111c76f8f29009e0cbc6f283071676310c05c81570011000e2c485770922186ca0987ed262e1fa43d788a70fca08cc08f82b700fe00a41c6839f059a000c0418469027a51d477e846d0d2511a601481fd14ae2864472846d08d202e4027800902ae3792001c00300aa032c23695b4ab8f1b0413055b38c36504c3f487af023e0adc01495b30196000ca3f86c1023e0adc03f838d073e0b342c485770922295c09e94750e5e570e78084471e3156cead9846d08c649bc28386c11e3156d66df94751df93c8613082b7128a0e341cf82cd0402080c79095b52b864984ae2c5770b12124cad98c68ab870adc03f838d073e0b342bb8585051e1cc4ae1846308de398c39d804f0a2a49baae1c6c10b1215dc2488c68ab7720dc04355b5856e09841c6839f059a16242bb95b50d82124485c846d17e556d615b8261071a0e7c1668589040215dc101926109262fccad9c6c108d13c8608f82b700fe09841c6839f059a3c8416c8a3b0d8204f2790c26104fe0b64130811f056e01fc3608f20907311bc41c4f21871a0e7c16685890aee124409e90b908da295a6ccc8a910761062403c4f5060e3112130c39f072a0b8c4a2838d059a080c0ff8261100e00a46cc8f211a5201140218d831af635d430c82eb25324d7e92b88029e430adc1758803114a495c9ac82491e4201440228d389e4335140218e629b3316242bb8d9d1abe0adc02284931de211bc5f9809714ad09861cf839505be0b8c4a2802904c235ec6cc861b25321fa440282eb073e0e54ad982e284c30e7c1ca82df05c625141c682cd0b1208042bb820303fe49842498261100f04440874261809a080c1009261005207fc79095b504c24d7c15b82eb1006201c452931726b2020c6ee81c7039256e69888dfea6bf360c221935e84c3080c1009261010e1e843d19221100a0bac15b8d831ad618649d68d8f1b3e09843978d92ab6b367477882b708de2fcc13f8f3f089e5012790c2030402498402d935f1e4239bc787535f9cde361a790c2b705d6200c45293591db639be32f930a9b3300a42c4857f0aee16146bd8d751cea047c6cc82eb1006201c452931726b2398c0278dd31d7e020c02d8e6e9d7f08040ff81c7039206ec6fa4e818b420dd2737d30b272d366631c865f0ca63994735805b0c221124a214d23a6be021a4c2c11505d52516721838d073e0b342bb8589040608044c29261092608ec0138d23048625141ca95b905bd26164a2838d073e0b341008395040626146bd82df047a26340134d7b9af656d46cc4d7b85660adc7374985928a0e341cf82cd0b1208041ca857704063afc6bd89850926101c0138d41847a0b7a4a2c38d073e0b342c482010aee080c4a28ebf1af6348c72d89850926101c013823d0c0a3a0492582491d664f2c3f249859cb60ae41008203130a11bc7578407004e17f42134d239af63afc1c6839f059a16241008577040608ec9308967004e124c757840908de3acc4df844108863aec1458d4092cf08041018966928b348c1c6839f059a3c842c482010aee080c4a282b5056e35d411d9261004e124c6c184091b0e56ec2348d8b2b7f10fc4df55bb856e10246c3820304020ad46ba92611b0635e479d80670c9a3a6c69480310886473e9068111283d3c2e95a808692cf098c11d85fb004d25161c6839f059a3c846918f0b0aee16242498f3b130a11a425a80f70d4a08041ca820303fe260cadd823b004e17ec4a2896704ce16ac22c91cf095e25fc42f83c70fc6088aaddc201040656fc01395bb12cd56fe4b295bb8d820a4a4c3c3c707d126161008203130a261c0134469ab7611b42348d82ab77362c2378ede930708041018e9b2b7e009c4c395bb130556fe4c289812b7712dc7194f3b873e0e5416e4f0b871a0e7c16682030402101c01385fd24c23c842c483950aee109c24889650d820a4c74d95a29ddb179c3334e9b826a4832691c38d073e0b347908589040215dc1018d991d36348c013823b0bfa18147378f3b1dda492c78584270922356c3f9925728ae56fa79dce9b047639bc6cc860529161f944498d5b24963c2a6adc64d00ce09ba691c38d073e0b347908e9b1b321a9420384091dda3c2c01b864d00ce348c73782b30c424a649e487e49a473a6c2048f0b00ce19342038eed006e17ec1318d231e760a2c6ad811f0886507a691ce9b08123c2c033864d080e3bb401b8d23073e07dc1ca84410c2a56ec41d8845083610649c4843108ce135c2d1882310b612bc07b82dcab77019c32687f904dd3c862c482010aee080c11e8027080e10242fd84932b7636647768f0b006e3c84737826304fa09fc6ad8f3b023e113cae0c05b0c7e56f630a94429e43101c77682b3130e11ac79095bd2b7f1b0479d55bd88123c2c2038eed0882260aaddc5770b12101c24984092b720ad430d89872b76360c6c3803d2b7a364c31f844127dd56f62bb8589080e124c15a89872b76360c23486c11b1556ee203803508de11b476f95bb0d823ba2addc2b50812101c76d861b0c7e4f6c44155b98bf6102420395b9056e261c2378e631db6098c13e827f1a8a3ba42248982ab7308040fe8d831b0e35d430c826304f609f413f8d7f1a52364c018844f00b618fc334889d1142488498b841b011213b40e381cf031e35aaadbc39f072a0b7aadac2b51ae9) (q (ReplayFast.packedGroup 6 0x318c4df8027009a09646f48c9302c205a40428837082d4d7e3d3805b088e00ac24c808728fe3cfc3d085e10f5a09846e291cf05b23a5a3d3c05b088e00ac100820308d63ba49308e6b05661e9c043535d8172494c71f53038d723672949c087256a508278cc6b900053b9602c935d28413536792844d1de1352605c92e71c7d351674f8e8b095236ca69ec02b0062360a69cce29088638ba696d293019534a678084431dc933d6017802b1ae917c6026959c8173000c2f886bd017123969bf8843089e112467a48439a9211046a240b9800617c433f80b91c3e0e7c100838d040635943169261058e210c6948d391a9a0acc01a9457088a1fa46a487af28ea34b413084630d45210e1c6839f0406080405c8d6524c20b1c2f88e1f03fe114422494411e32362c42190b91dfa08cc159945728ea4e3c3f287ed027a36fc29c931711ca28b405480551c0e4fa4a4345f18172080410185f11a7a49846b2cd65089e114476f4d659a9a112c6a24d3d8be202e470f8d3d1a5234e46a68d518566515c09195d49a7b1144a208d8b2bba42e22f8c0b91c3e000c2f88d3d089e11246a88d8f1aea360c6c3802f0c5a11fca4b8423248e35ac28395d71ad2367c02a9461038e0724aef4d519aa234c26afc2b328ae4d7c4c24d51873e0e54a3e4d318b1215fc2bb8585272e34c47874d3d8be2387c6948d5f1a7234c631d861727b6515a2f8c0b90402080c93095b11a52357c6a2863b088235246a892471a5a080c100823b0812009c0268d2f015249846a280370c2a0ffc9818437249a492c6b28d310a3a197c02e81451a7a199c19f85f0ab63080c1009261073e0e5422784491db651f61719247873e0e54923930a9e9b1e840414dc3895236e2691c05500ae370c9288da699eb4dfc76d40b99c3e34d40018d23288256c40158cf501723d3431f805b289e42e424c849b1cea36bc8e782d91cad3d362c4857f0aee16149cb947d2892016402a8f0f1e6b3a2c16c8dba9cd33b6ca278e62817300aca2086630b1208042bb820324c212347348edb1dbe126424d8ef11b720b6405c4e69805639a4ae08efc9cd308ec015820103fa080c9c4846b242220f44df8c2316e218fc3d4802704aa430c0268c9302c2378267acd350006387c69195b10056162410081fd0aee161410184091e9a3c6479a8e69047649840138ee5091a01349c4846b0a26379c41e8b7119ea058c3d490c29e6b51f4a24805900aa3cd474982d91b853d360018e1f1a6a348cad894412bba385469180031c3e34d4ad895e1288257742048201040608ec9308027009a3d347788ddd24d200ac44e88a124424c5c861846d038e5724af14f4d881200ac7a6889d1142488498b95e52712430c23681c72b92381a7a6d369272218e431e95cf1e995786a2093b12bc15796100820304764984013804d1bca4e246ee55e38402080c6fa8e0724c24e246ff55e18056430c9b88087038e016402b95c91bf20b646d355dd8566515caeac7e9100a0baaad8d4411b1e5754aee8d75005e4ec4ad88087038e015caef55ddabaa10241008203047618bc93080271b0600a40268d6b2bba56c423681c72bbf57246b655dd8f424c5c91088a1275a4da49c88d9f1b3a18f4320867f1b4635e436d92b8abab08041018d872bb618fc02d92611b0600c4ade5441824a047c6c54d239a6a387caea8d23023e35ba691c0030d7a387c2c4857f0aee161469195db28824e5ca248f0ea88300ac02d944f010e510473a55db9aea361ca27c05b289d348e00186bd0402080c93095db1b0636746c3803126d2016c69155db8406080493095dd1de23c3c31f95daabbb080c10092610c7638a4aedc02b2722228498b95d9810e016c71755d580061af4aea55d78232047c6b455d5873e0e54923924aaba7050c90655d180ce232aae7c5372459573602d8430ab9719fc95c55c9840207fc29c81bcab8f185430b8eaf00a2396aae2c259058d56d631695b388fe109a301c2010406180aa3cc5ff0d454b9e36380029e533acc24c8eb694af0c0419c8bf8928b1f9c04140038006387a248c12308d6295a001c0031c8511b602b81c90105000e0018e3884c302a408a80ca80070e341cf82cd128a09840018d3508da011471485770b1201142498041056e11bc248846f0aee1624249937f18c6378422095c51bd112469bf8c6309223c8671784411c7d319e5f98807812e295c0918e328923011402180410e5e07f45a0838d0aee0e6c2c2832f0a32310c0b48c6688db00a46948045008601046c18d7b1aea11b46c984910e5e363a248cd6b1aea360c1c68577073616146cf832f0a32201a236c6191106495c44e937f1b0e110497940039ade09844a28029023e000c236805b092220e46e282d91d2e193413791cf0fe6110c92b8ee904920144735483980b6184422494788923016c200811f056e00a4054849110723ba4028804f1cd637a411982490fca1fa43f680090f5e4c5c0648157010520e608f84431071124630884490c7e4b9a236c02926fe047c15b8f0508da200c175446d8c221624100857f0aee1614101922124ae09249cb92611db611bc227841881733ba405c8e8688d34ec49b840b980b219048e74003823e0adc130894500520e341cf82cd0b1207f42bb839b1e42090c119861b28261f943f693172b66571c24880030802) (ReplayFast.packedGroup 6 0x4b32959d20d24c704c40015247801600fc00147c38c3e0c1c3e1523b8e760caa72fce5f0f3d48460e68337290e4ad413551e5949e031c5324f43809612049664f2d873e0e340fe820301da03c402482c89e4304dc01f80a09d9f0804101823d00f6009a74dc621007a39fe95992989cbf08d43d9889304de09ac07f85eb034a00226f2c4510c8251326b5c5ad044535966b295bd1dbd352679294211d1d319e8ea83e894433aec2248eb2937b25fc4c0c49d09363c3a4bfc5890afe15dc2c28dbf1b8e12646dd4967840207f499348ebabb6364a3f8c7f12841201e44285be82b71c442a140b98006387c6b78115023e36ac0348d34810b00f431088eb2915000e05c8003073e02144b380430d7a12440ad8e1f072a0b8c16f9247050a201c71f8d6f1c2a51247234967800602e43638d6f040608044c080270812000c04280b90922056c70f838d072a259c35e86c92b6e0a0413e83f312fe3cb452a82b31cd6397c73f844107ca26aa4bfcd4912fd260e73a84a91b5d259e0018085017212440ad839f071a0b1c13e839f072a259a4c0c00301720e7c1ca823d12cf1af416f44918c5a0114ad9415b817202140ad8e9b072a568a0adc38d073e02144b38043058e12440ad8e1f130235bc71482b328ae1fa44028bf11e424dfc92389851b5526060218e1492cf080410180270812056c4b888079e4238a2248ce3f02b74b9c05cc0030172056c24886b91e3912460428981047a260c0ad8edf0402080c24888070086009c2048efd088225c2403c15b1b16387c4c080b905b236fc08a8085000642e4a2b87e9100a26f2248c085130208f44c1815b1dbe18546c585890aee123470f839f04020e34101828104fa0b1c8f290b92826495c44e8491004e102477e87a78882498a248d0b91d9e0e340fe839b0082025c6f28327100e0c0459d80bf149d056e2c48577010a260411e8983091a387c1cf8201071a07f41cd82031ade048c0ad8285050209f416387a70812009c020809701320c9c510849108963cb46ee8a19140e058452744919dd239ac15984908f4f1e9c7748e6b1e0a11ac01b82b30c424a6421f88eba42e10623d3c5890afe15dc2c288eb0f4e4e24908883d0c7e1e54a2b93968f4f3b6c731863f27be515a0adc085130208f44c1815b18ce1e9c475c44508963b6a3d3cc67130202e43528085047a260c13488eb1db6126c3d348eb840608044c0823d12ce009c70f80b905b235bc09185890aee02144c1848d08d604fc475496798ce387c0ad8981010a08f44c180b905b235bc1cf838d00860b1c4b39389107a1e54a2b8daf09363992633d37f0171259e0218f2d17e1056e00189810b1215dc042823d1306123405c86b905b2387c6b7839f04020e341018ee908d6056c204802700860b1c73582b318cd056e6e2849b1e0902e60428981047a260c70f820103fa3d0c0ad828104fa259c05c8d751b2636746c18d7f007a185c2259369113a488492b841b04964a4427682fd1ad601040ca40b99c3e02144c0823d13063d0c0ad827d12ce48ec05c930314a902e62c48e1f010a26042bb823d130612347a1815b071a0e7c13e82c712ce48ec05c49679b163b7c7928f1d2172522c31d861527b5056e7198085130208f4100820302b6010c01384091e75056e70f808513023d0c4b3823d13060e7c1c682c7247616242bb848d017302e40ad846b18c610fc2258f0482b7056c76d4967854e259c9ae91e492cf010c4b3535d847a260c796935d0896364c1598e6aa6bb08f44c18f2d0402080c9ae8a550812009c014804126be0acc7358e750c7648429afc1fd1aea364c6ce8d6b0c4218ec9ca9369113a495c125816916614d7621680b926070acc24c8e74a3cb362c15990b89e5b3cb46c14f43873e0e544c08653010a0b8c8f28f3b9c6638bc797c4991c8d3c660b18dce9a93394c1f28e22930356dc79d898128ea38ba52ac5890afe15dc2c28d8705664e5a4c1c2010406101c02280268c07180c925498193060e341cf8d49058e38cc0428e1f000616242bb93032b6e3c64797848d1302111421f8ee89303048c0fe89811442025ca0a8e2894432a1451080c714a9291650b8a45018e28ea4c0c201040626040134f2f8402080c02280271e5e26064c082b31c293cbe1c6839b088a545c7358f2f0a0e14241598f431bd20cbc183897aa60710b46bc8d751aae364c35c80b89aaf193403384451aae51ea4c1ce330006101c4c18d831af210fc033864d0932367435c8d932722355e9e4889a93073cec1c6839f1a920b1c2c48577080e12340098e33010a387c4c18d571e5b0acc7314d499c66080c10092610b1215dc246823b010a010c0138d491ade080c100823b0086009c9308e291aaf11acadf4d49881238ba4dec6bb05d60bb479682a705660f9485c8ecf00860a1c4b34945928a518a042cd49010a0e7c1ca95d305c502e64de8d86810b387c00180b91a924d7435c8084937b12646ce483789324c0a3d3cef11b720b6474344178d7256da0adc4991de102162c4820103fa15dc1018d931aae3c74782802b2882111c200805b0f4e02141598e6b047649842468ee916e226f44df80b7004e01346f4815b0f42021a0add2210f1e056c20b40859b26355c78e8f0528821e9c02d84470056162410081fd0aee080c9af8e6b047649842468ee916e2)))) (q (q (ReplayFast.packedGroup 6 0x16470d47e7a59a0444721820303fa03cc16284091d9e395c02c88ea8ccb11a420480ff00fe390c0fe8203005200c4017802d0cca3b3c0928795091203cc15394048f2b398c6ee862f13020b14133831d052911a607f8e4308d228843ca8029006200bc3f38d1d891238a23f3c1fd040603cc162933d1cc51e5672181fd0406349468e87e7022203b497380eb1ada0a9c162883d0f2a42e23f3cd1d1a4a390c3f3805b010e1e849108d691adb118c3d98cf49ad3016c04387a124ae390c0fe820301e60a9c16288830d7a42e23f3ce4303fa080c77e848525ce04cc0798dbb054e0b1402a8e65010e1f9c4414d1d9a4a049468e87a12bb1347609280b51c8616240fe857f0aee1614101922124ae35a4714929508c603cc15382c5110634749cb4d69a67a390a692ce430016012c02380491ada349423180db1ad248843d98edb19ea398c6bac125289d35b6024804700160a9c06c8d6924ae220c70a4d699ad208040ff87a11082021c0448119038e38bc31f84310a3a48340de8da50392369a6b4c05b00b2015479a4d258092011c02580b503fa07fc07881111a4a1e84043800100b6015c0e393111c05349673492210c2a34746f08e65290a4eb47658f110e663c0268ec61507fe07dc02d863f010e1e7c98b883f114210c46b6874d0e9e3474119878a9443390c0fe82031d66016c5108665010e1e8498b922124ae22846118d1f01e6571c9794d1f88c612142448eb7252a3aba611ce43054e0b144418e5a8ccb07f410186649443016c72181fd040604445108029006203b42448eae9443044472181fd0406288407692e701d6118c2448eb7054e0b1475792951cb620f43cac79511052886088863f1a3e02d40fb81fd00960124ae38eaf1cb6288407882a711061f943f6883f107610c420c84590b4612eca1f4a2180963abc31f8e43090a3adc282939088d303fc7218469022228847598ec300b634940148c229a4b3b0c9738f28984718fc68f80b51c8607dc0fe804b00923abc72d84991d6e121407882a711061f943f6883f107610c4252849f287d28860888e430b1215fc2bb8585023204945108c231b8e3c949738d1780164832611c63f1c8607f46118cf5259a03c4014804b00920a9c731861727dd308e31f805b016a07dc0ff803126d2185444e889b244220fc20c843108c6129424f92cd287e002c9648d169443390c0fe8f0f1dfa12149738f4301e200a40248edb054e39949b4925b110511a607f820103fe56dc11e8c2314423c3c31d846926d2228498b80870002014c02b81c70376380a234ce430402080c76d84070096009c23480532899288605a8e4303ee07f4101805b0c7e021c3d0879f262e488492b883f114210c46b48d251aea35b47788a210912220c6bcc2a701e535b62d1863f0c2a50646b684189aeb34942d1863f016a07dc02580491de239d430a9429283235b622c94369ad3390c254849926d2513c6b4804b009239a26b4ccf503fa080c4b580ed01e604cc698c2c5217133d624284891dbd308e11e8e43040207f41018029006200bc5108469095225ac0398027080e39a416280f3090a126476f44698b1207f42bf85770b0a080c9cb84691db528860fe82031de211a473a496b83fa080c6dc84691b5d19960148664912f04cc9064665806200bc7578e5b08d312240d3c2c501e503fe72180030172002c029938901fe01cc0d3866508d235e47458e9f005612640438e8f262e2284ada8e0688d3000c07f8073034e390c9c48665112e01c402980b90c8225ac0158d871ada11a4ae892b70c2635fc38d8d9e92d7000c02980b911d751a404348978006014c05c8d931d2e3cfc01592928ccb000c0058a210cca3ba47824665889225aa0d3ce430cfe000c07f807100e64e24029800b01721af444b88eb034e3c7405c800300a64e2407f807300e2069c6118d931af211a431f936f0db6224c6cf889b0cc9308e0018053017200ac043879f1126000c07f807300a638fc9b78e1a91d7000c07f80732712006400d80b900fe390c0fe95a90c1a18bc34e8a21052623ac5988bf1018e308a44bce430d7a195444b8f051b0e3a2c7018efd1e2a00ac2288f0b1fed225e7218469005633d47748e971c12225c7a24cf588925142234cd931ada35e46d18449112d069e7828d871dfa00ac228945081ff4e2407f81a71e0a36ec6c38e4312d611a252ac273148525ae2288efd089e4d7c76d41a7834e390c4b5802b1ad212a424d8d9d0d7a362a4b5c0030892014c05c94508f67185420c41a79b8a4d7472140ffa712000c02980b91c860e7c1ca81ff257a33d451080870f421e7c92b883f14aa100416e807704e603fc75d8e6b1b263714704823328fe0acc054878f0bc22e340d3843081ff100405c800300a633d4043879f0f6620fc31f84311a6236bc6ba8df5015203fc0d381a912d60022698c0b9289d29567828eb314aa220c7324a218006002c5108d311e3b1124774cee9088e3c72698cf051b0e114477e86bd1a613ba622484432b6a3ba272fc6bd1c85381e74b8e9f26d23a1a6b7cdbf1c0e362c7478d6f005602a472f4d6fa6e235ba9c4c003072a01d41cf807b05b94d7e23f9258a6bb12a424d8f3f0d7a3c72993c6bd1d6d2606024898092cf013c4b3530383b602724c0c62f058a098a4bfc97f130212a479252e7890a) (q (ReplayFast.packedGroup 6 0x390c1cd858501fe11a40d381f7094a105c11e86530d8e1e54203934d2a2e56a428387230dcd105e721841701fd129669495b52b8507de234839f072a102476781f7094a000a0fbc0ff284e390c07f86b9034e390c99e8d1f1a9a38cc226849d1b71069e72180ff0d8e069c71781f71c3e11a407f8e4308123b3c99f879f106e483408888eb1c52102476782030402009c11d87e703fa00c404387a10f46488440291cf0bc2106423180f3054e0baa3f3c7e71d0d20de20484691d9e20dc02c80551b6520de20484691d9e387c10182010f3e009c11d81f701fe390c99f86b9106d1f9e0fe82031cae225c5108e9a8f3f07dc07f8e43267e10242348ecf1c3e07f4101805300f201d43f386b9106e2604162828901e6118c4728031010e1e843cf9221112610646a485e104de36cc24e8e9e91cb37fc7438ef11d8e191c95b48378fce239441b8edf1a9200c478548e583fa080c73a8ef1005e3a6c04382a70f4203cc910942a906f07f41018837054e03cc231889728421fe498b8087093a00c46dc48979cae3a1c01795bb285120de3f88e571d363a1a0fbc469034e000c05c81f700a6006c77e8ecf00f201d46b741f78006006c234839f072a07dc76784a580ea0b720fbc00300a602e40d380ff1c86361c01580870f3e224c35c80531e1e508474580731379069e23480ff1c8607dc01581a7094a20dc6c544a583ee00bc70a8e4308d207dc01881fd04060b1468e80f2834f00bc01881fd040656d469e8e63090a069a0fbc05b08d2390c0fe820314aa225c0fb95b5090a4b9c09980f302220a9c16289831d3623920fbc89714aa10b423480ff2b6e25fc7218c23047a02d4100820303fe01cc96480270222101c797805b010e1e7c41f87a1244207dc7928d211dbe42e432294290c4210c422c84a5286d308e13f89808fcf04943f34a5580b602e4043879f1126000c07f807f1c861ae468f8c230172000c09e8a5519e9347e72186c701fd33d621694811a89308e0398e472842386a510c4631af123966e18ef0915b19940e793190fd911a672180ff08d2225c3638f3a912f03fc35c8e428f2b1e54221844d1df91e5676d84471dbd199631094108b1316245048163143516260b48165140111a6005925301ff01fc721839f072a03fc234933d1c7e1124228844f19ea3b6c2c4800b11ca51f22c4c4091c8607f41018ecf01e63a1c15382c50c82398c44c802f23ba220a2bbc23b0092009a234ce3f01fe01fc72181fd040611a420486650aee00a4018802f005a3b3c67a879501e6288469845778cca11a407f8e430b1222b42bb8d1f1c861024767804b0d7a3b7a2bbc0ff08d219942c488ad081215dc767804b008e01247578c23022204649068db88aef03fc23486650b1222b47218201040615dc9308a2121723a3c30b86da8aef3a1c2bb80591d5e36e408c8896944318b446148ad9c8633d4005805300f601d496688ad022256d40438e8728d636e22c4c66508d203fc721840f0b122884005805300ea22b435e92e70222225e44b8086915b3adc4568e8e944316243328e431442347e35e8e8f00b2347c3208e5f239e22b66df81191e1622b268fd3271c8528862c495b692d7046404348978f3e4c5c44988a126de381a36dc059119515de03f80f7241a15dc08881330c763a3c02c8d648b131994234840901fe01ec76780470db6044470f81190b1248346d24589912e04442048ecf0092197c03d8615023215dc2c4863b113a22849ca9257262e347c044920d1a45225e03d937e8fcf04646df46db88d2102476780ff008e012430a8d250cca01fc72181fd0db61e8491092571ada1f9c16c8e5f2172220c153945c8fcf01ec1cf839505c603dc2c446db88123b3c02380490c2a349432f807b010e015469182d90b134da42bbc5890afe15dc2c28dc7112e3c92332c46901fe19943f3800b0096011c024896b14421b6c16c8c230c2a19b4692c00b113a22849109257262e106c043800100ae071c68f8dcb2b92379a68fcd1f1d7d308e0ff8e631bba185c778863b0cd2228498b800108da071cadc46db8016012c5108049008e10247218c231cc637746dc861700aa021c3d0931724ae22841258669060e18f431d8ef31dee1b6c7784c23801628840248047096a102403f8e4303fa349494a8463028203c41538d690f424c5c92b88a111064da49c88dd30c7a4eb46114d69810e01546d54d2583fe20f43d480870002015402b81c72622369a68fc1650495308e73a8e7d1cf21b6e33f86db0c564ae2510c1ff0222049408d92c91b6925ae3f3800b12d60444092811b248925ae3f3800b0cca11a44b580870002016402b81c71bf25724749496b81fe1f9c0248047009600443328469262e22844b58a2100b23792510d31711421e8491084091c863a1c7038dd70cfe195c9d693911d4618f43158ea70db618324b5ce631cae1854a3747e78cca11a420480ff1c8608041018ecf0fce118c2448c231442347c04387a10f3e488444992951cc63a1c11d88ad004e01d44b54d1f8402080c0298059004e08ec72b4a2181fe19943f38c2308d210247678d251441308e72181fd0406044409280eb1846485c68f4d259c86122423187a1262e4884450929528f63a1a3f3c46908123b3c33280ff03fa080c07992cd054e04443f388830fda4c5c510c08711d7) (ReplayFast.packedGroup 6 0x1d82993c24f05954a4e94987d48a5f345466983c5264e1acca0a898324e255645f287011a22166478e80f903521f7c3ee87990f2e14bc67e5327a64e31cc17383ab29ae334c1e28d150eda0fac413882d23a61eec9b954d799a60f1468a8b89264e535c3ed8f1d29b335b45f254d798e61ef48ca53279a2a044499387751a29534635b86b5252952fe05a80c10432165c68354a581ee46e2a4dc6f904ae0cb2a4bc69f059525fe07a86ab12fd522e07c91fca6e751bc1ec93d10b72341c8ec80c101ee4dca9aed35d1379522699989bca90b0954193548184aa0cb2a3ec155041551ee05a820ca64f0a6ca0a86b32832541c9938f44a8df3c745f24d238776341c61b869f1a4551ae1d689bca8d3012c28951e780d201c40f648d39e02234a0cbc17b032e026412a81f52ad21cbc14b4197877a0f5c9e8954523ce4b740cb54638cf61b4aa30c82728bb474c78e544d885e23aaa24c3c71e3951068e88220a87f15c42c08492a86f1ef41739428a85719ec366542990520faaa0ec2412565506614d83d90d66260c92d865d2415505635980f4a8230eec1eb954523ce034c071856f0aea20cc9cb8026a48755249218d6aa80b15bca8c48b9836222e29fac06901414a3e074928ea7e710bc88053e98eea40ea9d9c3db01ee4eca8fed1fd0fbd14be9ef842f0ad214ba9f2c1ad2a054f7e25f842f09594f0633d824f05214eb60fa81ef00d602829cdc55309be4c129cbc20105ea47aa973c10d25cd4e560c2957ca7230a440368296a71309649675373897604aa9b8c173030a009a9b7c56f04314da62d59288a6bb1f441f5535b9bfe145a96fc3bd25bd4cfe8ea8222a677135c6945327a59247ea98cd5a104594bd61cc838b073e491a978c39907160ca2973c10b004d4b3617b86e6a57b00b40e791e2a56f0ca4195804d04c549e617b86f324f149c63889270a5670bd401352ad8df21cfa94ac3bb23d6480c17b860c824f03dc093529390aa3c2a947c5970431498e139810d05c149860b98026a4b70b7c92282e2a42f0fbc90b8216a48f480c9e083a4977f0f1c1e28bbea48b01cc0465217808e03ba908c21707de011c96e51cfa51e3f7486981172059430e0908fdc9e8b0f6491a4f4385ee0e92761cec3065d3cfe45387e89e77319c9444f35a3aa0f9a797c04b08553ca600e81c09e4b1b843064f1d81f216ac1114f15861e0e923b5c5b907b61daa788c18904313c3e35b860c9b8b16546e24f0b897654aa782c0c102550a7e14f94229e0320c41f44efd878e088a77bc0f723b108760cf821c9de71ad4a114ef18d661b32774c7e31a5138261de8e089dbf06a42d382209db7060c28b4ecf86a64332765c257052d3b1e14d91ca9d870e641674ebf9cb60e446cf4ebb896a01fc0974eb79d461b32759c3bd07dd3abe1dd825b1d4f0a6c1644ea38d5a1ac43064e9f8796536a74dc03928c11f1e3a587c69d2f01649084e938b3a560a747c3b329490e061d783809d1718849fa4e878c7e506273ec27f2839125622584949cf3016495b4e75801a4bd26d9c6311b6539ae2cd91f28c07187c3014e6989be556a732c4b92a55210e2d395ae88db00b423647958f2a210a731c3b129b1397e01590c29cb70eeca7b4e5780be09ba410c4051041137620284dc902f072c40b4e47876656b26dfc5ad1b7d36ee1e68dba9c8700f4a144e3f80f2572270fc03b2759386e1df949a9c131654a68464980ca1922703c3d3258d21fe0fe887e906707fc4194e03877208521bdc62f06f537fe02893e49bf30a2ca444df580a24bc26f2c3cf23a623246f24de787a6563a6f2c5ad1b7e088438081990a8d37861ec86b704ea482a6eed3732b59374e2d9855d0bb1372e92c8dc7a67a0b1a6e2c3ef042e02b40ba4dc3830e08626dfc3cf0eb936ee2d294be9b73163c26585d49b6b0eac17383e69b67108c2cb957e9b5f16b48e988c904420cec3ae4dab8ede167c2e04da7877e543a6d2c29b077e0b1c16480e301a6009c6d1c27305220a3c35c806905c1367e6c5860d0ea60bdc8f54d9d81ba55126c5c2750d62482a6c3c8850b810fee3be83fa9aff037cab0429d8cf60a726bcc19f237935be2cd85c09adb1acc6b4c77501e90fe61fc82209acb088ca46812c9a9b169c0d082209a9316cc3c385da9a8b170469ed2750eb934c62dc83db0ecd34a622c856c9a4b1beca884d23849e0b22690c2df05c602b4a734d1f8776535c1944d1d87760d8c12794d729ed33d61c983870d3e0b32611c7010695295638887409443165c10b49bd817e08324c1c3d90d661d924c0c70f267525fe1ed85b901ea1d9c357933a853b03741df824f06c647ec14b83990122025c19381730539121e127829688f70f6c9cd437b80920b14133434988f6121c2c5434786920dec1a3474f8b56490410f474d8e9a1d3c3c548eb8b46135cac9852891cb01649b74897a442495c956483780da0a149ad47e7807a188420d479f80d6051c0ed81c08aef080410185768f2b11242278eda8c070c1c12545e180d2498a252c621007a178207fc4a501fe01bc923860288d3027c05081e9052103fe07f8d3508d21e547178e3309364acc6d54795873e0e540d34469a48e390c1cf839508d2069c00145e1a75a0c1c9f944a581fe34d2234c13725cd105e01e8621253107de34f80ec834f01a403682dc81ff))) (q (ReplayFast.packedGroup 6 0xd44184568787a259e2b05c5a52c154d761d6935cad0b0d3c669568386aa575c731568184a2026414b55d5abaa1a3ab3fc23b047a0a42a7fc3d329fd59f622c84bb095d591e0b49646acf7094407382caacf30edc96956778346598ab3ac551263d59ce1e99671876e0fda43ec70110f959be0d081d48f371e6c1f6566d82d23f4aab2c2912aca0a52421c0f9108559ae9098206acd3194430656678eda177ab32c77d014d39d673a87d2aa830f146da480b8f9e1f4c40e880b2a8155960219564acc70f3438292d71b7559861e78f1cacab18bcb2a565f85365976900965b85920124b2cc62904c9595e37892caacab010c132482b905621f2b29c243059520ae41583e6aca30ec40b4820aac9f1ef4414964d878a0fa2921c3cf24853b7e1e58edeac971ef410553eb80a24faab24c7d310160c22a86c1a90b4e0d14a868220ac8f484c18656458dee1832b21c2cd0592501e0249406ac83007c00880ecac7f15ec8ec5293a526391ab1ec11b1ee13c3e35a8f0eaa3358cca8c80eeac77002c0c75639a51a5842b1bc32b009a0ca2b1ac2e305be01cc9645633802a002c077562d8042004c0754daf8b5a0f3c1104d6b879e36ba349c3cf1ad5049e3498126ac4b10840c592328fff0f5cb1646918b26124c2c08518824f5894678812716221ffc63982e70d2158c62179102ac5f1f5c43b562dab3a58ae086806b045158a6b088043064d589e1f491d51a4558961da92c2ac4715e41185621854203549cc561f878a0f9ab0ec6290c4a0cb2b0dc6a501ee0b8212ec25d0659586603b82e0ac2f234c3af4d41847e3502b0ac3bd1d9e0624a335613aa1a0d02b08c3272bf2098ab07c0692591583613a82e0ac171c143b052b18eaa4ac219ec8c9067a1a94aa4433d8e960f2c0fd91d3119235ac19e80f7103a0a641715609abfe01dc16e560787963c72b02c5932bc9580e134834a867b0f342d68dbf067a08827a1c7531e8558060238049065957fe171827905b9497e2c9925ea72b165c1de9394a90b0ef40c29484abfb0eac1f552618fba39d63e681d490ff38241de81fd0b2e4f4443f8e7524c23acaafdc6fb25bd57c637d85952be1519eafc9467064d57e61938633065557de3208666abeb01e40e055f390a2219c239856909ed3c1625d8f04abe30624af255ef865218bc95b55ed8fba1f340e855eb882213dc2b48470abd301040c7548182fe5202af3c071037557962a891d6abc701a404e55e18b6e08c2aefc5930915576e33d86d483071aac0c155d98ade144a9c8c0d32722009aaebc7d107d10fe626b85a707f15266a4c81d8abab229c44f55d3875a573e0b1820aab630eec18795b0ab9310aca2a95c780960b1aae1c3bb04b24dca8e8c3bb04b24742ae0c013004a063a1fac3d307e956fe05f8208ab7b15ec06980b2ab6756cc3ee55bb89ca1c3437992cca8830f3c2d694412a9156e6865833921d956de2ac8548ab6b11047d34d1f879e347aad9c7cd03ad56c616083a4ab5f068c84a41f783ee0b1aad6c22d00e24762ad1c3bb030a038c108559d813a560c0208210ab2715e41165583807e0272abfc06b037555f601f809eaad3169c1e78dbb0352510218ac3150749556e40687ceaa5705540f854d180d607023ffc7ff19e20d7ca6851d1807e0b1a68fc29b05ba482c07b86a523a235aa12dc25b1a3d546600781c0aa230f4c1f8550385c64df416e54e580da0232a68c7ff19e21e0c3ff80a719e152fe8058f8f022640f2a3ec041065947468e895489b4b0f64a6847ff8ffe07f41dd829b13e627dc7578c37049e0b2434b8d9f07220d8c6d28173064d51be1eb91ea9d5f1a74757537381c60b1a95fc1990461435e0cf83449e2306641164ecf8b2a3c42691c5ad251104b625f812c8fff0eec093829b162227cc4fb8b8919a630dc69183ad078a093c4de82c90f9e1a1c34e869723a603fc6cf83d907ae1ffc68a4ebf878a0d4c1f447ff97ca16b40cf82208ffb068c38283468d270d8c61b46919d9e334a2f1d2bf0ddd14be17a8147064d0aee34985e30d21065e35293c6824f044429781270ffe31cc17383bd02f652fc1b283ab13ee27cc1e48cd3186e526c15d876d0cf6065c5f2945d0f6a1ff4a81419786ca065a15dc3c907d6209c8e988c91b7634442ac82bb28dd1ffe3ff81269d77156415d47ff93ee27cc61b836502f60ef4127867b064e0a5ca72839905ea026401380d323f50aee0d981ee83071a54a1141279d7e14bc5c48c73017a0b9c1b283ad13ee27cc1e48183186e544433d949b070e0e2c8ca87cf0faa1ef446487bb0ffe20a41f5876d05761bcc1918ea3052e0b8c03f812685770d9419687470e7e090c2ac87010576344434385a526e61b320c1cb8918e602f41738365075a27dc4f9818328fa1f543de87bb10520fac3b68c370cf6435c3a386f90de60c9475182971d761b4a86bc1e721ae33f414b8f71089e5114867551198e602f41738365075a27dc4f98c370cf6526c8ca87d50f7a1eec3ff882907d61db4a81d5030de63a8c75b86d30d0e12d415d812f0486543e03f8296aa070cb4195824305ee0aec3438eb6a9ef37fc19654e78df6060c19654d7903a1f3c8ca4ebf86ca27dc4f994d70d0e1a5c07f8c37278209d475f54d785360eeca6b82c8a9b7195438a4ebf8d3a548c3798ebea9af093c61b53738d4a) (q (ReplayFast.packedGroup 6 0x5e4e02c8086a58319349604d9988de00dc6cc9358af230f6c11656efadde5482288c5810ae61442bc7c5af29e55e362bc85d49a7b167c69e578b8b261442bc4ca3b01022af2b1dc0172c755e0e2c69782af0f0824bc2c85d0b7d530e21794c2af071444bc0c5790bb15dfe9bb85bea6330f4c98c577d833e0f2c15e577b8b2208628ebc58d0a9e475a96dc56125b55de673193331a9959de1799676aeef0f5c2dc93b5045a06b4973577587b21d92bb9c65108695da61d8820a844b0f3c11253c186c64f02a40c3ad2ed14f961b0948087eb0ee41fa417182e24f92779c2a31de5374e2c68dd28c0700e4301569185f25a42bb8c39f01fe1a1c1c682cca87700f4a1d4d219a823482a7ec3bf29f94d0633993408357019c0d54ddd87663772ad5c0992b555dbe1de9371283a0cbaaebc3ad2bad5a2e100968aaa0b167ca8285c097232e44b84976d9f3e112c7dd576b87660832bb4c3b318bd2f465da8dbb17a15d9e2ac922ca9cf0d94a735765802a002c07955d7abae08329fec16f27f92f8e2cf85a10b362f8abb1c5092bbd5d862cf85a114715d7e1e38d4ca53f0f1c94f575d910e170abacc015001603aaba8d63d0b855c0e32f860c823b16843e787bd23a6221c111811d0b855b26b6497031eae047c7e454bf8096109a965d75922b53d66a5f97511eb2047c7e74f2f89123cba816d02d25963d5c0929032854b0a9434256edadda5d640928f58aeb70bdcb474ec39d861092bacd6ed20895cce5c89732aeaf167c94357339f3e5ccc7dd575580f208aab8fd71f0a315d4e2fa922caea3045408c8f54ae9f0ecc10556efadde234269ecd3d0b855416a828884ae9b2fd41738a4aae974a0c1f65749803a003c07757478296063ab9ac23b2e694e261dd82c927120b32ba2c3c90f8d5d0eb0092ceae830e6492d573f801e0bd40bb96109d9f0ef476753af89c64ebab9ec08103ad1bd617b86f4ae77113c8c14f3fa6e20fba346cf3f0d195ce605a9737875a08325c8cb912316110c8ce5735847e0b22b99c4411f512e46224844f22f52e365c88b8d14555cc6b0092dcadcb0ef49b8941d2dc95cbe34380fea7fb139c9fe572da4b2108c93f863106591896312862906515cae0c28424ae53189c21452d587562e8a1a5c3cd25aa0d2a761c0511d8535162cf8d44830b0ef40c2804b0421430eb7c90c2ae4f0ef4a0e832b065208ec9b8572583320af2b91c3c525095c867bc91132202513c85c570d84765c32b8fd25906595c7605f8b168f3b16843ce821eae37109c008860cae33036c01353af85ea4ebab8bc5fd0c121a8a9fec2f527f951e62fa9478ae2b0e641c59628ae2737fc28c56f3863a5bca965d02d023204747bc46f58dea4b2ab88cdff0a260c942884495a222431c88d9035092a43cab87ccbb1dbe33b2b86c23d051d5c2e3de8e46ae13464c8d484491f615c1e31684229e5f18b4797570580820cbab81c119022a3d4ab80c3ad07562d0a090c1212e023f8c0898f78ae03045c08d8f52adff01bc02180a0ac7b1f641104121a0663f240908f56a05b40b4b1e90d2857b168415e8220adfb030405e8b20adf7010c9fa4f1586323c52761c3bb0096013c76156f9adf23f8c08f8f78adf3048c0928f52adef0e641c5832ea187434c8618f70adeb012c1654b8d85ce2e32b79d259063e145a959c3bd03fa480e90192b307495bc60378140addf20942e156ed823204747d8513d80e201a40f84a2181be2882805d00b057244f2b75c5a1078e5602b74c0ad007e03ba1a1c3c506855b9e6338222adcb0864013857102a50dd62d083c706e95b8e1a98a3eadc30eac52d56df8b36149a794c0151e515b762ca8e1aadb759449998edeadb3005c0058194ac8b1bc4b2256d7813605025f3c3c9078e2f9a405c1f902d2202cb284c1f83fe307c118553b859a0134a7c52f99bfe54ec97c848eadab157c0c081f4ac9305a4b249650ada706849308d4c9bcb137c6f25495a5f2525410856d182fa0862b52c3cb2d4939a62ca8e68915b00c445656858c5e099a820c42f2081307eb6183a4980b304c602834f183d526eb428caca6e70d8ca4d425184a24dcab67c5950a255b36071817904215b2e1ed82e5038120ae1e2882aad933f747b8811320595b1e006800b021d3c968fa8f250b155b16133804d03e95b0e0a696c18dc60beab5fc2f32a1b0f2ca8654b7876252dab5ec36d03e55aee0a38228ad7318ac37f56b38b2e05e4b5956b7836a01a40f953198b6e4c62947c3bf251d370e2ca83bf01c6370ab05c3cd2c1548fe91f967cad6b16dc98f55edabda0882b23c2f32c8d0c361d4830cad67039410948c58d062312b58c37b052d5aa638696a8ad5f1c342728542ad5b1c343899522ad5758ccabe56a98e2656a2950c65b25415a9e262812ead4b1f7440890d6a77f0ee49df50d785e60d4486b56a386a20c32b50c00d003a064aa44d4891e393cd61a78f3490570d3c415569f86da5a7633d8294ac8f0ec4b239650aceb1c44b3a569b86a20d12b4cc0b5058d484e9098e62ad2f0ec40b096491cc55a563e791d32cc15a4e3b694f4ac4f0f3cb1356178792585ab48c4e90dcd4b5e1e6960b0e0a068c96b568f8e3e5a3aad2c2f32b490b463a282d10e8d5a3e39586e6ad1b144c28a86f7084d56961a795a4ad171d4c17c83a4a487474c4649242ad13) (ReplayFast.packedGroup 6 0x381232ac43b0a1a142498e84451b1e0e3c1ce832b0caa1d341cb871f0abe0fcc333889b112622dc7428ed51f92508245bc8b71d0637ec6ec8ea51d56072c18283e515c522de033888f2842383a286c74d0a1a11047008e891d924d1c449889b0e32200620d86668a1b1d3440041ab84da09ac12b828704fa360c3a6850d035622dc400cecd1d1a381476e8801268d22de2208e2c835715f42c1854d00860e3c1ce8635288a109c98e84ed0a120cac133928f03563b647548e131bde205c7a841ab871e0e74195874d116e3a146fe8ecd1bb63b5c19f8525028a06ac63e816116bd22de45b8dfb1d1a3764752833b0a4a0c1463e48b786723a547088dcd1c0a184c18286d7116e4cba74ace950a4a3b4678988171bc53a5619c8cd09c17184c3334d8380de09f41d0839726fe0b7a400c8930c2a4e32136c801086e360c400843d081209ac143827d05161d543a9823b0e8618cc30686391d2a3b4479c8ee706721854451826c9b070e844008c630cae010c31a84270a960a1c21e828b071e382c24888c3059a360a705d3c71b07499c133480184fa0a1c12b826b1002382c631857d0b06360c75ac7130a85360e0218e0b288a505c2848d829c1738b46d4c4411c61200602188010f3e14340f19417037e360c6d48dbd9b7a11142258edc9b7b3bfc2208ee09b5315f41cb813523b1360e02183a1071e0e7431a8427263a0caca6f82668a1b1d346c88e31088a3a547688f390a1a019c6c1808a9003200471e4d919e061104773480180860e841cb94171b223b3475a8e8d1002365e32a82de900304446318edd0e3e112c78b8eff07ca04d44008dbc9b231d4c3a88441088a1c5432a85f50086505c08883a1071e0e743cf871f0e320cac13382a71b1e36447588eb90922230c1664d918e9a199c44f880505de36441f28e549b233a1476a8fc90fe1363e308861308363cac2488f4884d70a2c72042578516095c6c7826b1e11363e12b828b1b1e224c13e8d5b1d3109ae145827d050e095c6c788931da63a641358e0b07420e5c16f843d1b2d09ae031833704d5095e6c78893050e095c7e5864127263f346c887530afa1d442c18dfd1b523f447098fcf1c0a15140338715284219547074fcf8cb64c2a7e6c6411f9a37f47e78e131fa30ce41364fcf8876356c7024fcd8c823646031826e84af09f4336889d2442364431c864104ae1d326c8cd8f1b224f247e5c27d1c39095e13e840900861d543a985750b0608ec631860d1d1218cc12b8ea51c3e37643cf81db028e14e49de4d919b2210f413e8e3100ce38727e4cecd00ce3a126c8c27d050e33046c88e1c9b2f0a1ca05840905161d543a9823b0cae54c43064d919c4a0ce47284d8f8516226c3368e4098c71d543a9823b080e18d4306474d8c7e1904746450d9e66124478d44a79e123bac2218d58883718543098ef485d3193472b91dd082d0186360806109a2132c6c740618a1a134426580f11ea6134426580f11fba1b0435e86c327020ba403080690e9a106c253901d2006405c30a95d0894f1844078841b094e3f6c07886410cd2226c9e59018894f1844078841b096a129cae88fe0894f01a407884a71fde010c2b0809e883701a43a6841b18c63ffc2208ffc98c7318c7f04d838c22228a631c6410c22228c6ad4b3f856a4a623a6d259008a109c21293d71b06027c318858d05220794bc085148837407422090171b064092030c2e92702134426580f11fba1af4030874d18c60114213841b0c1e4074801863f167d318e7f084411fbd106e308938108363ffc3208b3e883718fc2208fdf0836400459fc8a327251d367e684411f963f3c20dc0450ab61092030c4d1099603c425a80610c2e129c320841b0cd23f4444e82b524ae2cfa253c61720063ffc15a863f24ba2cfa030c4cb00c2400c7e88ffb0836496430a901680c318440308fff1f9a106e02f88ca80c33f24308806111963f6a174d38109a2132c0788fdd0d821af436182d91b2640541748fd90c7e100407884b50466185c334889d1136488492b883f0e9a2cfc15a8d971fa2018421884a1094e318c01e841b286a390a631cd9120492cfe6318b3f048e4a6420b8459076200e4a56847285d3364c80f901d1fea0ad43368bf1113e0a04402900d07ca0ba280ac06d1fc211046c89015008a109c9eb863105021d1a7fcc2b51ff1364e036804304fa02826c8cd91008a3f7a6c8c06d013e15742128fde9b07011404f855d0849143626884cb01e23f74bd684d1099603c436086bd0a1a016c6c18d911fd23f6c30888ca9b23132c26886c11b1f03c47f34d8388923f9a286c4d1099603c436097af1fc2195c9bf8435002a002c93e850d1b2a364c81185cd0a611436227850d0b9a153c2128d851b0614c2286c5af202a36446c78425084e14348ebc63123ad5ebe26884cb01e22a1c08c8fe128ea3f22bd6c4d1099603c49908fe1099613440788fdd0996134436080f11fce5eb408c82d91f915eb62248a86af571dbca9057a987720842bd3c1631cea573abd2c69f0da15e8e1e385a1250d36963a88da4af4303e426096eaaf3f16cc1e9822caf3b067c944835124c1093601c861f0499501e18f94068a7f14fca6e47f59cae09843d787f4a5374a6c041579ba84e5e6699082e0af2f1c8c38e9122a6cf01a404f402b80564d9abcac02f010d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fca5d4d598b9e17248fa4d558fa621a427c4d4f910e351a6a5c3b507ed351e2ce85c09a7f0f241f44d338fae34a2693c5d31ca6174c2e385cd1caa47d2692c44322ad16062c095de883b13d420e4d1ba2c2149484d4d19a04242e4159915a98c705940b08b34980330045958163157d27c60369354810f015408d8451010d211e02b8846916f224c41f93ab04e122be02d802f1cfd211e01781cd0111200626f95d929e51fee1dc94ca8fe316cc2ec478ba1aa3dec08c90348e9b0ee46e2408588d602123a4d11b222211148814707893640e2336c61b167d145e2af85168cb716342eb46558c9a111c0928e788c9307a405145f380d64c0a286c11f00b2507a282c51d0f3d127e97e8c208357016c01681cf011100ae0d5802b1851106e24f886087e704d4b7d423588b24f0a0d5c3f3035600ac9f5944508364cc471e41ab846a06ac27dce311a6e110c716441b871e15d41ce85830df648ec28a43f387e63902135c26b1a9611046a343f3835608d4192ce31089234da12bd2a91a9e112477f4235846a0e5c034806d07420b7211ac043035600ac1d0838f014608d420385fb04c6099412b8f21059a0c946c886c71e610c96051838f073a0c943978e411b52101c7164257871e0e7412b8dbd064a1cbc18fcf091dd610fc78f42358056010c05080a30742161c1c7839d046a106c27d83f3063e4faa27dc587074200ac02180a1046a106c00e80a303560e3c1ce823b04ae4d5c0f484fb019e519c12f44fb8056010c2c383a1014208d408180b288373c8409a80b2846b00ac02180a107420e5c1ce85830476009c11a83f3026a57fa1f9c02b0086028c0d585750b06095c9f58d252889095e7738f03087e3c6a11ad31526ae054a0d5c2351c5a06ac27d802b2dfe0e841c78256863f4c7419242579bfe537c92c41ab846a0c7c0d58eeb063e08ec31a82571d3200ac3f88dfe835708d422883f3081200ac3aa8587074615f42ba823b035637fc31a93eb18c64964a2282a704ae4a8417e86390cae118c276841b0a0a3cdc7a785071e961b5c37788af11263fdc21b8e0e8a0b318c31c866700b24964231802b1bfe0a9c44e889b114a224c9a2842d1b8215f4204823b0aea1d542c383a30c6a4a849af912d1e663fdc21b8e0c88371954750867d2baa48120d5c02b1dce06ac28d8e888357190402c86671136224c13884370356380419f8ef887e708d4216802b071e0e5c11d860f0c22095c32a85051dce106c45b87330e563b2477d83f31d620ce41f28c0a8a0b00ac9f594450df6381227dc235063e00ac6ac8d4727d6511427d86130df6358a27dc23b046a351c31a857d081215d43aa858707464a846b3831f1ab251142768c630c7200ac9f582fd1aaa141c6b186d70dde22c49ec4235847608d412b87530eaa1024306865708770e841cb82de864b4d5c0f4832a846b0c9422786330c5e18541ff940100a601e403d806f1a6634fc6aa8d5d1ac619046f78d610cfa08d40d58d66846b08d436b833f0be61fec13843259c820c7e11d86291b0509b633e870683571d4c3a8865b04d900ae0159321035638c212bc7550ea61024b8141ab835634dc12b802b04fe390212bc02b04ae09d463142578892016c015827b063e095c7568ec91dae141412a824f0f4e00c444e88a124424c5c3d9808708c6044408f81191b024b746db4257863e112431f8749087600c41928d2704ae073c27d43258c2a00c4282832523c600c4224863f0e92073c68c84fb8f4e227444d9221107e38443d995cd09ae13ec22c85a32811141631987530dfe13b43d3920f1c2110ee18f8ef50876071c0e781cd1dce377c700850b249d10ee18f8ef5089218fc02d843b108e21143d488a10112397c951802d1b0a3bbc6ef832506f510ee18f8ef50892016c21d8e011dce14146c2866d11424c5c044802d1bbe0c949e9450588924ec472f443b8c923b9c38c8ef8863f38b4015827b063e112431f805b080200c470887b309de4d9444d88a1107e4c5cae6843b010e1414712802b04f609fc71081cd023e046468d84590b46184c374874910f221844118797109e221442d91f308ea16fcb3e87010dae19f439f878b0f0227c218fc61308924d82015ce1d035634dc6ec8dfd1126226c01584491bf500ae6fe889311361fcc9108dd90e9a00ac400831f081e3c6c286845124d120066d0831f90021d4c18f86330dfe13b47738e118c2a113c99b4da1abee18449af8f32805737f4449889b0ff24c5c6ec86410e9a1ccc708866700b218443098e051d8a3d24228802b267a3682708c74d0e6637f4449889b1bb2200632088009b834e4ca108f271dfe51d46e04e058c22184c7a4935f1e5537f64728dd89bf719b46ec4def87420e5ca3a82dc9bb31d341448e408fe30a9c631863500b23af432b8f411bb236544618f1f024a1fc26eccc630cae3d0415380591d7a373608f87f09b2f051c2f887430a72077cafa4d8fa64a4b026c1c7550ea61024b344c7d828e077c0e048b78eaa161c1d1857d0aea3be476e840925411d360d5969c8cab3a44744935f1d3914367818ee71e6e195c631443b889e512a136c5370e2909ae224844f1db9095e30a9472835709f4143825704d609b40d5949f08760e5c1d087530afa1d442c185451b2e1c5221dc43b0a1a318ca22931d0a1219547668e8d1da2) (q (ReplayFast.packedGroup 6 0x474c2aa8f3892e324c47e489f70996173c35d80a70d720da44b850a58ab63a224b8c94d12e141060d0842f211121c643891f293a33f24a5989f6937f00ac16349319f9227dc74485550ab63762488d5c1081224c44e889bf122210bc82a50279f9227dc812c5611d1123a62e488e8a04748fc78e4fef9fde403280fc7830ff5405e04d969e935b0daca3649ab935a26aa80ac76f2e8940360ad8fcea00f056c4ff50038b3e1d6a800c88723813ffe1e687c6939f273c7314ffd8bbe25e24ebc9d713fe24f44c6859f2f0a391a7fdc5bb09a53fbeb3389789fbf09941644fc992f2056c7e496671f9d3f6e3b687fa9f933f240ad86a513fe1f1c1e689a69e973e947a58fae9fa304246ac4fcf93fe1dbc4db4fc9897a272a7cec0b5027d3d2e2208fc69ddf55e4abb4eeb82aa02d41044d398812101c69c4ed782c656fa253c26b094d3ac6ac28e469d530ecc15b820c9b4300ac1d0838f05912cfe08493b4938b3aa48df4957aebe47544c3494d9b22102420390f1220211048894949875a5e8a484d7852ca124162038eb121fd240e1df8eee91e311247ce48dd8812101c88090f108863de2285c0f92081056e482850b11ba056c6b6859d11e2142c00d8021021e25844e58409085e40c407c88f6846b135c11a48dd8a162414012801b1dd635b40de88dd12922424481877513061c9c4a68353167e4212484cd6d0042006c0878eeb004a06f44ab81a1035224224abc4092112409c25486b3212125262858d6d0b3a241477588f191e2255c260894381f20f1c78d822291bb3bac70289c51dd6142c6b68961004a006c0de8021021e423481a81a101f22372285cfcf0eea009400d8fc91dae142c49e47c5892e208a285cfcf123a3b5c7e78eeb0a1657043e24921ab9e058ca4c47c593c6058c6d0450b9f9e3bac76b8775004a006c2ce8e891286272c399872f0e321bec28584bd1a6206f43e284cf1e9625244908f1f12051f1620484072202422c871911321e2445c82b814503961f124a1ced7139624f43ba8fcf1dd624142ce84bd0b7e221444392250f7a46fc0aa8f091e9627ac4eb8961085e11644a180f49f9f3f3c2af8e889f9f056c3ba89eb13c6272c2cd842f09ae12f42df888510da149c7a0c70113053b5e7a08ed702b715640ad4ed79dae3ba46ec4fcd8b7e3f2e42a888a9bb3102420389eb139610bc6ec90ee9e833bac7a04fc98b725b2cbc84eeb8eea3baa7a0cee9004a006c7a081c11e965e444b04f4b8b423d2a7a0c5b91e8224127a8c42f09553d2e4eb891d097224144f58f499e365d7a7a0cee912c2275c2cc84b90b7e22148e98f39923a5d7c4f54ee187b23b8279bd28307d13cceb8588869e6312e42e14d399a7234d2795c5bf1e2f2174ae749738f7a573a4b6d1bf123a05844cb49698ade14624a1c6a5095524961ed82e4920b26dc3be83d505ca3c5c914892506be0da44a187271a6224124a1ce0512e12496b3289b6920b250c492896d120a25cc1e5977912d13c9e0b2979c9e3f16fc42e8e629e371f642df4f1786d65992789c3b9269d3c26203840d1e07164c28c4eff8e4a1b5277dc1a32f4d3be61da877d07aa54fa77ac4b9097a26fa76dc6fb0abe3b6a777c0dd24013b5e0be855f1dad3bae17283db0812009400d840d0b6a1c440dd854c9dd3102c2038597099e037c2464ee7804a006c1a98705034607048524ee18d660b8a76ec3b506be544276cc5ab03f6135c774975e86b70d6c0534ed7880e1034b674ed58b2e554a769c7bd28f53b468708f730892439a762c4431ef91f463e8820a9a9f1ef46a74ebd87a654fa758c409221e001c220912a9d5b0d8c127832c939f21742e24911939e058c4884eab910e2144a894ea993c6058c48e4ea5acfa48943e74ea18eda538a74ec4c70b853a660cc91bc9d2b058cbc34e918332072411880f702513a3614582649d1338144e54e858dfe1d1a68dcd1b22ad3a0e2d785449cff0f4ca2f4e79a2b244ec15c90069cbf0f449534e3987ca4342719d0df07ca433a717c5b31c5316442ec4e0592f219ec7024e13856a105a707c3d72b1d26b64d68411136138362b783ee9c0b101c8798e050882446a702c409220538061db934e9bfb0acc8124d259a4a454a6fdd37709f12cfe0cf81a312ad1a3630c803d056a1a3459f4def876e4eda6ecc9e30822275a0adc5b502b53706879910308863dea6dbc559260d36a62d083cb2ea136864f5891d004a006c4b081bd0342412a6acc3d723b124be24c91308b9f163cacc45cb83fa24ba2e4c4091ab2172c2e48e391c5e10fc69345cb881238c4220843f000e39022e4cda91ab2102c20685cb1b4217242e7858a9b4310246d080070e91172e205840d0b9617442c54da99b0a349c8914d59880e38b487f8e291ab243ca003c409000e4404365910e800f36a41fe801b0026110c6db911922463e14bcb872f0e7644e489b90ed0c3a1b5c6e086c10d8e02840519315226644bc09a81c7212e40ec02e833b0a4a001a6e0d0ed05160a1486090cb2b7200f499791dd284936de39a86cb222136a620390ff0d9643c26d0c43f2205364620484071b2243bc22290f49b2310fc22591049b0b102420390ff087e443a6c1c44f2b69360611b82390f11359e3ba96ca89e313c44304d279a4e38cc71a8d592231358e1eb822c82b71024206815a9ac3) (ReplayFast.packedGroup 6 0x24741cb838f00560e7471e872b06520e84192894d0a12013c21485f524b50c964ab832517f90c7e003839712da0e7471e8e550e5608f41d0858300da4d5c9be82e3063e49dc02281532696028218fc38f0aea01b471e9357123a2534015839d065239544ab93210cc6160c28c88ff0d920c7a47fc38f0aea255c331802b0742161c16486cf1e4223fc2498c451882310c2088e2c916f198c01583a1071e1aec36182c90c6e095c45b8bf092db001c72a891d12ae38f413987530eaa08f413a860d0e3e26ac4cb83a1072e0b8c4d8802b073a0e3c395832912da001c4ab93210ea61d5411e860d0cc61b3c316831f863e32624d8c66300560a5c3958911071e15d409a921f129a0fbc36486670c6e3a9c44e804524ae4bb447f82471c3126ae99082d91caa1b0c7188e35093636b24d3c0450849265e31e863b1e9d25b64b68e18912f051c0ed8041112d263648e802b12ae198c1488c2892f320c44b8c34f2c9925b671283031c91255e72089571ca925861a9962692af0e5c1d086bf0cf619c492d494d805625347308e7b060a37524a6cded06060c1c6ed48ff805623fc72e8d7d05723b024a0c06d050a4d5a49ec653050a539249bc1cb15c22ac40d48ae692631b0c21d492b80b25e52494c09f0082086248ece550e7238f2488c02b0c2e184c73d46498502192218fcdbd063d243e32093da9217185cae849058c7e4dea457c447115d23de13a8292916f00ac45b933d0d7623dc85c8e67093239da47bc2b31b2a36346958d751b1122de01589051216049445b8e731e7a513c78648b7800e242c09288ff009600ac15a8e6d1cce11443088e870c7e016c41c889b11421264016931711ee126c6ea80011b6202b416c82931cb225bc45b91db1bed242e0158d3b056a3572482c9e31e4523fe015890511fe39ca482c2b50566366a30cc619007a0ad49f748ff856e35da47bc02b1cee0ad47a348e9826e55f246ec04100d6076c04f48db8982470208ec3c7075a08343de811d2851214e1aa89568413058c10445fb87320e2c19345cb800e0344b8c45c9800e035c98d4577a10a3dcc0e4905089f7318c600415b800e15dc0014013801e4c3a003c01313ee056c003441b8ade47a2003c0071395102e25193c4800f004c4fb80071c0a1564205440d85ce57f2205cffd1f9e27fc4f785c1110a23244f58dbb134d00864348852803716943a584d70b7a2214464886d0eba1d6c293837d0835004e81280079ffa102c003900d13ed001e003801b002600842ba857d013e13ec4e540219d12001c00d8013004210342c6858f0b9a16442aa89cb013e244425b88dc80433a24003801b0042171c2d9810f12e1103600391f503fa409c85284fb1262270c2e58f19121d102e20589f71d12349c206840b13ee001c474440d897e272a205cffd136e401c00388f70792102c4c682e72bfa20bc41285c50992272a205cdab12f224744488831134e0f24003801b00260d4c1f483a90cf6265c1b1809f090d10266d592831a7d101e9dd888687fb04241eb923484db0ea41aa83e884cf0f5ca5440258b6e3f42003cdd9139617244fb8e0504ce158c2fd8ee91dea3fbc28e815b081610241fe8407004a236c4f289db0822241400390ef21f243c438f872b21ea191436490fd21f6184c87b86d704d9009648e89cb0b9227dc70282670ac617ec7748ef51fde167c2de888511925eac38091d308121034012856f0a9a3f440cc91bd12c100964e585c913ee381413385fb1dd23bd47f78007129a241439c80250812004c8e181371da20d4c4d345fb921624f2133c5c913ee056c7fe8fcf139624144e58e050aa223fcb6e85951c12101c206872b0a3205546ec85c913ee272c70287351b22171444487cd0e72004c2fd8267123a24a40ec8355132d24a603f829712f123fe48585c913ee056c4e58e051ffa24ac4a0893711fe241439c871f1dce24a2485c5c913ee056c4e58e05040a242c2a889ef1fde24142e0872b0e6a221c4a68d910f7a37648df83ad02aa083478480b513ae25b436493fe921708144e58ffd081200940098407031e271448589b102c6414c82a89ab087e133c82b49c58b9227dc0ad8ffd1f9e17244e58e0513ee241439a8d910b8a221c3de89c49bb33ff44db45c99ffa26dc4e58e050aaa156c2e48dd91d72171c4a6873b0812006c00984070cf6028c71988dd089a10fc7bb4eb98b921db4a924dd98b1e37626c2c5b10ec524166c289049a7f0eb469f49719d72102c4b8512f8aea15f42ed511587a2482a7fec7831ff9432e06e82c6a083067c6d44e9d8b3e3a7281bc3b32b9d40ce41291c0a0630f3c6a650278036004c04f43f58f060fd24f7c59f0b3627ba7e4d24324793ce61ea876492e325c488a84a920653ae620589710932126c81b4d998c32366269cc783277d278e01590b9056a3ae24e8c44508a23e6a4b8c40b08124404818849d221113ee204840709f634e48fa49319d12009400985610ab6063a2e7c55b0325129e3c085da88173f244fb8e890aaa1e048138409004a006c48e89cb13d6102c2d98961037a4102205c9cb1f9227dc205859103fa47d42ed8fc913ee102400d8013080e1b04268809f094d102e7e489f71d1215844b889311f9227dc26585cf0d3e24f4a4084070816163c246962d13a23a2485289b7123a278c4b095cf0f9e))) (q (ReplayFast.packedGroup 6 0x3c228adc34f05e60c328acc7bd2023221c46d4949875a0f1c2d0894907d6045c99f49d3847a08fc4e9498f87a2263a7a3c3c91e8d3fce1d889bc9e8f1dbcbab4db989d652724f3c6bd05c1274e1ec8f4693131ef44438d6e92471dd469848e393e610ae4f385551246238c4f385af12720f74008823b003e10ac0c783bb22b243e44c4915b0eda36e44e980f32e2e031c4d183532022377415a8ff2a2b723cc4ba515991c6246287cc3c51345248e1ee842b06c625d2471c9e71246279c1ee842b06ca155c2d795150f0217746dc964111c6006400f810f047a0b82471c6c10d7a4ffcb3f88e300c1248e0d990f891c7248c471432f865e1ccc19351479e22075289dc3ad047e08ecb4c820c93cf3f644f350b5869a42d24f3c9e707ba10ac1b290b493cf18143058715004600640e089a313ce27ec48c87052b5d3fa62d9822c855f07e44138829103a1ef4157976a9fb316c4aaf4f3f904e474c46490669e331e046dc48f3a1b223ca4bdcf3f1e7a3fa2479c8f306c63f3a479c97b1e3223cc17389889e333c6411e8011003208ec86e8737209925ee304842b12f63c8c48c89f31346593441391d31af2271e4e3895c9e7b3cf47ec82b51fb9427e2d09288a0cf1a4cb0d9548a0c7066429450518b5e153c2ea49c7847a08fc1eb89c692f70ea41d5897aa04f1dbc4fd4207817a081a7eac3bd2ef537968318fd50572419a690c3691f9d18263c1860893bf058448c49c782120b724c7c23f04820edcb9a972f074925be21587850c13177c4ba41f783ee5cd2266c5af1bc910ae30488f312de547c01190f7002206347918993123224e40b090510c1223cc4ef842b204e163c2668e8d0e724b424b7d0f70022008ca8a855b03263b54215c9d3132643dc48c85fd002210ac4ef816520a610444e346098bfa004487b86090ab610a401181930c161bfc0888019013e271c4b78081123125be11d8f751eb64bec7c084f5131d182608880110032027c3c086090c0a17f430585dd0996427c6908dc112de08f411d867b052543e62d98d62a05f43e487784a9205d43de4ba90d986da3f3a6e2c36d1b8942f61b6809b2e1942e62c69532a16b3f3c4ba50a58e0a543284fc6050032492a84dc7051e1d413604f8292a04f246449c89932ca21f3c8e9895d26d2268a812c5a703423762806c08103b1401e88191210a4a42327fed147227d3fbe22c94329f9f19ecb3f4f4f87625a0a194c5b52ce9063e0088023048208ec19483270df6063a7a3c6b305bd3cfe79e90bd0566436279ec2b9056e42d2791c91913260d544d94f198022006404f970c9247259405e89229e1f0bccb4d4f0d869e5afa784c34f2c8d3bd606080bf16893ba67748f69213e073c8264ee99dd23d7c0e6906c9dd3072c0e48f949dcf0b8c4c682dc9db312e451a4d4185c635044ed4ed1802a002c0764c6798ce0882760cedb24b2539a75cc5a11e3d3ade13e94e49c9300540058e489d4b02fcaeb4ea388e615a427c4e8d8b6635da744c3d7258d3a1e75289bc896310bc2584e7b9e3a1304a454e7789921712739c4c72f4539b60d082bc9ccf0f5c08482289cc3051c1f74e5d8e1e1adcbba4ded87ae37b272cc7770ac20fe2724c5b3117204141154e3dacc21f6446d4e358202001a718d1d92b5a26c2712c4e7036e151a466c01d002e31023adc1a12135125e3a584970932208c466875a9c43534400794169c3b0eb405e94372ed538663b7826c9b7b1dbc6de4e0b86ca07ba3bfc42f0a511d9e2d8877f07aa1d9a3e8c3ad0fa234fa702d1d3237937de2da87629bdb16cc96380070459376e3a58ed89bb30f1c6ead2610441371604d81f49b7b0f246a243f98b22551a161c1a107f10b0616082c3074924de18089369b630adc0654dad815a011c0034da7a3b20e1c10b4da59bfe1a42351c67f0d4525ae02a896a9b3f01d49264d9ba7264ad4a434d95a22e40e408d8f829b231e04a314d8d8ea20f6c8fb4d8989ae166c294474f81f2116425d874e9afb16bc9c14d778b1e13342ed4d75a96a156c9354d5d8b4258f42df413382664b7269dc4472905001e00391da8e9b001c3a64d2b800e5dda693c00726313486003971a98c7001c79f4c41800e5c9a600c0072edd2fc6003941c95cf001cb724ae1800e5b52558c0072405295e00392b293ff001c9b849f7800e591245cc007117127be00396a893d7001cb5649e5800e3c3a43fc00710fd278e003939093b7001c97349d7800e36924e5c0072529271600392469387001c97a49b7800e50424bfc00712fd26c60038dc49357001c6904997800e367a4c0c0071301263600395ca853b001c14e496d800e369a4abc0072a4525360038ea29263001c75b491d800e56820c0c0070301244600395a882eb001c0ba40cf800e033a47fc007246122de00393408c1b001c3064027800e009a21dc057039a020a192c5b50e221d8a18fc13527e909ae31e8e0a84af010c746408ba866106202fce3d1caa1c7c02f831f123a255c1358e3d0cc600ac1c7839d0522022c70e825700d24d5c1938dd11c32389452b8e5084af095ca3a843a81173954135893080bf24744ab826b1c7a395439589110e3e38747128dad1ca2190402f88a301150c7e4c6826b800e38f472a872b12ae4c843aa875312da0c7c13592b9116e3882135c957064a09ac61443259caa) (q (ReplayFast.packedGroup 6 0x44340339121288a141c89a90db08d20a2c1448f8321d600b419b83050106445c1ac8d3a81070cdca1c8feb023e020c1acc7a510361cd41ac913888d3091485f80512242436ca1890c924a6443403393f7054e11a4898892f222e50e418f8feb1b9a3e0a234d0db00a21afc815873b2272028c87580a71f060cdc1f28ac2848b417c13790c921b6091488b9439284e3fac8869121056600e441b8f83023e016c9f6828321d60cdc4a24245a0be09bc86490db0072189c2349121106e3e0c09293ed050643ac19b8301090a141c211842908c6012c7f582b3048a1fa43f687af262e4a6a242d05f21d60c047c18243226a0cb474d8a0900b607ac9a1910c88d3448408884b521b620dc7c18143267a50bc896910d0c360ad44574035806a43aa19bc1cf22424cc482f426f800a436a042c5531b3d0016002910d04de3e0c44a9129066e40e40428111026257747f54085810a43f41378f83000a443444a804500de090c1348469224102161378f83066e40e40429117026a1212042c33720720014886808528ea44c2042c337207209bc7c186470a0a02147f5803f02624f3429191288a0b0014886826f1f0601bc2258504890b0cdc81c803d04de3e0c002910d284e4e04894848511061f944498ff70c9b4254a059120890b0a9c15a82b3225a3fac24296e88a0b494c894433784de3e0c07b8005221a09a415dd38105c109be13782bb225109be19b826f21f90cde02c8005221a0aec894833728424e4c898947520710cde01787f324ae515c3368feb267a44b2177d42722190aee002910d05760ba6a13903885774484002910d0ca200bc92890951d2e0a3639d90ea84df190422782ba806b1cec8904005906a00d40028f83005e111c221911721fa4484a1c93311fd6417c08f873b1f0643ac0e786c11dca44c2002c035106a1934033800521fa00f421f911722420ba498690eb04de1fcc138d257284a09263979134800b20d43268067008a4ea4313842908c613b4124811122424c74998913520be00e430187e50fd2224c3d788051cae09c481c813100d23fac15980cb000a1f0c0e380a3051a43ac1a982ee849320d43138045085213b48909417261a4c74998909521d644d482f8039028a072c3e14035906a019c3fa8f83006a445c19b90fd092250e48968feb049221043f24337906a1fd47c18035222e0ba42168505066d1fd63fa888f222d1fd6017883509320494898892b0f42495c3fa488f805e20d444787e5112f19b4363912c911f019c420c89328421b048984835a252242c894864d048609a4224844508823e0c88b90fd22420ba441a804508d2515c03487e52072224c72b4835a252090c1348feb121611242208f8321fa4484174803f090211a4768963328b216541df850907dd0aee15d889311c90aee30b932c806b00d46ab9128806b126c81c8069006a3fac01f93cb02621f9441a943b21fa4cf49eb912d051a186c33682b521d600e4123905f0606143c89a4035893244c404282b321fa4ea423180350fd2229c35c82bb225900d601a87f58cda1ae489642e98c9a04dc09a8feb20720acc01a8e570fea0ba43f9846321fa495c9d4888322511416282905f094a44d439791208a0b225c42085052581148e44a8337282e448219bd10d066e4c348904337a12a18847258e4f21d6223c19b87f31b1e29bc91092570a3e148c7218e13282612ec7f7523f893248ee929910ca45718ec09284510932510c8868057212a48ac29c9120a463417c44b889ca41f002c926520589964ba223ec427085211f423b84fd0b15480e007800b038147de021941a987308040679770986b1dbc57d4c0998122ce461c8c3515a247d64c48e62a3bb0b2c8edd3eb091d435e1d69284a1970d3c3e84d9d9b3a53f2160c02b058136362dc8d8c90a70ea44294ebd876a3af285ac1ff28dd107601d841ca0a318449a24d838896360a808c3512ced3cde31d92049c4b163482845f3808217ca6bec54f1af927c62db8e24919b003c4664965850227c2126c307049908962d682248c530e4c4b242578c52095a14fc699053d202e1d9880a93c7038c4f149979d5e265a78acf292a313b0eb838ec298c70ef46314e5587225d02415c3a9105538d61d495a49aa300acad849c78b464f7a4e1c03528fd26e6704972a931f00ac78a497f8796435a4b2c3a1138523e63ba897e91c722148e9884291570f1c206460b87aa1de41724605915638d49da45fd9e6e1702215c787277d09063c3967283ef0384a4b401f803e26cc4b2823d222a263c4e38da0831f274c4dc401f92ca43dc85a8241040a063c008823f0476007c215838703ed10ae1208205031e08f411f82df0bfa081421583ad0476274c34f82cb016a27ccaeb820d07921ef480888f88bfb08ecb2082cb0d721aec35e912b21823fb46a89118848318142fe823d047e182c120893903fa0efcb9a88e305be27144e3c6bb1ca9238e4e9823d07ae257486583a913264f044ba418f847e08ec4be8939047608fc4be83ad031e271c4c3882f104a238c791c5a10b81063e11d823f12fa0f74791834d0776063a8e0c3d90749432e11e8f3f13f525f61df90ca92cb25f44b24f3f9e7e261a4bec60911e625f24b7c36312dd4496224937f221d34b601a8d2d25313fde031942122623fdc8924f35878e3cd476f51618dd2) (ReplayFast.packedGroup 6 0x15484a405380a6443402d942d2129016e029910d0076432400090fd0062509c02ad0db1d2e40e2029c03b1ab64322028c0510077000487e803b050a09fc1418f83217e436c875803100a6110c88691212686509c84a9039039a521c13887a080a7014c82f800121fa00ec13f90bf0c420a147c18031050643ac86d823d00aa443402d89c31fd602143d092570cda020c89691170d7224ba042c00121fa00c44b588470109020e00090fd007609fc85f90db050a3e0c018889680ab000487e803b050a3e0c018828321d6436c13f90bf00aa1e843d19257100a509489a872922720f940b5803b21b60a1412282ec80ab000487e803b050a3e0c01890db12d60ba2029c00121fa00ec1428f8300620a0c87590db04fe42fc0e786650fda4c5ca43903905de110c0d5403ba1b6015485f803b01063e0c00090fd00a6417c08c9039284e4434221805b115a129409a90ea80ab00ec0418f8321b6046481c8073286100ee08b80831f06000487e805320be00ec86d82492072015441e87a9290d01560418f83049240e402a811700a6417c00090fd22421cbc89a8e1f1d36110c85f910d00f650c2124c6532489091688b8f83024a436a08bc0831f06014c82f81cf039243ac93690948107014c82f93f9217e020c7f582452072092486d90391fd6445c08b800121fa11ac0548621056634b2124c6c7225a436c15c800121fa11bc01d82610f6244843f6872f049a44d2122c0831fd6000487e93f9217e1884036805320be0b6486d9131247e445c363912d08de4d64454912110761cbc20e9134810701b4790803f00da445c122923b00da448432480a327f242fc029905f03de020c124424580da09140f19120848b00fc0514083800243f421f84a480cf019c81c405380a63e0c00090fd01061474977910d088630a20b5c00121fa1b1c86d8e13225904d639891348107000487e80531f0604d404191171b2a11340a08a42810704d481c8083051104d60298f83000243f403982d92862436c89890bf026a445ca1386c7221a44b4221805b0c8a384c94e8430826b0b6489884990511014e4a09120805f0a2c0294001800200bc89493312241021e02793a6810b42546d69038805f4484000850f226a00bc309804f0a1249fca22951721b6118c85f912d056a0c0c12387e924ae229c44e8eed0d1d014e13790be805f000401790bf288a1424890402fa1d6000428791350c26013c029808504de432414090db1f0600bc890850924fe545c231912d0cda0ad43f49257114e227434785e70cd102160298051050202147c1405380a63e0c13790c918520216224828880a700044b2805184de4322000c00121b500b699090c8800300b48868001048a42fc02880872072014c894905f22424c7489a8135222e11140424135863e04d4143827d282e43ac86488172129021602991290002448498e91350c2600b4886863f0cd2091485f86350002448495284ed010e40e4034805120be227444d87c1010a099405180a124ee0bf40e38131212a3fac0a2803302d502160008245217e00b4886827d27964322016c001048a42fc043903920be448431a84390cbe43242a5863900d201440428d9f0146147429c8287212a1fdc8754001848a42fc043903900a644a482f8e4d1ca23e0c0168001057644341468451288a496488b91210a0611dc2988d9e851b43247c19129051a3e0c8648059066e44a215dcf830002432402c80532252417c016844905760cde88b812528a10aee029912920be00b412290bf26be44b441c811f05750a36320805900a2232c28686111fd644b424482c502650006029912920be00b412290bf000244b4146910d1072049408f9117057751c47f5428d810e39bc81c4001810e40e400082d9226100060299129048a42fc000931711424d7ca3291168003014c8948245217e417c000935f222d000622881250932000488681cf288e43aa122c0872072014c894905f0072001430b90c9048a3e0c15d912d0c5a0a3444e925728ae220c7f582a70096122409986a3222e48ac898428d9f0644a419b828d22190cde0028e6f21910aee7c18005219244a401c866d24ae22741468e6f22190a362248904848b00148649129051a495c44e8e6f048a4432146d457110619b47f582a7225a122498942458c2e18fc3334087810e42fc029912920be00e400290c91abe3fac1228289a6424432122c63f0c2e4cf489693db0cd9021e07b905f0c6a021c019802d1fd63e0c14482bb221a126c4619116810f021c7c18245051309f4036851b051109160438f830c6a03dc029912921924e4c3f987ad0576443424d911709224964461912d08c63fac08a80a91b61021e31a805100a644a482f8e4d1ca2046412281cf039243ac84a9121051a43249c987f9262e021cbc99117089211f48868535291d0a3613d944700ee0a26046910d0cb2019a122cd9b2192046492c9321221a20e424d912d08fe445a029d05f00a640e486d8245221a22547c1802d023250bc8648005217e0144929944500f213b484a81c9028a3a5c23690eb0f420a243e093752cb109160299039048a020c88b424580a61c1a041c6c100cf12a48984053a0be019c038806900ea01cc84a8f83221a432486d805322424ca489a828d005a448418286550106445a033d05f048a42fca1890c924a6)))) (q (q (ReplayFast.packedGroup 6 0x4bc23183ff25165164879412f9fb204bc4fe47f18c8a516a3e1c91f0f8624023f7c4c50e991fa63578d848fcf246c4f487e912bd1f963c087a2825f156c09747b3a81213e2097c555025e118c3c083ff0802443c3f390fe825f1fbc3b685610ab604bc4af87e511ea13443d1412f8fde1db42ad85550ac21d2c23183ff080a100420187b3025e272448d87e513d2262c04085a5238a114ca2c88491c4e21823d9c4b5098a253c48689c10f461ecc496412f81820b9c48d89c901020ffc200812f08a6212c3dc47ef8ac2155448d87e913d11fb6022806f013d1fa62d3866b045e5d7a3f3d20f08491f9649d89e10f66246a3e1c7b312a51f060d1882a8f670ffc20287b182c63554ae947af8c8a21bc29447a992c610ac49f47a78f0e59c23d2c58f00cd1e8e2d985910bb51d361ff84031ac251aa383c401080616ac92082228d73218c23946a383f61014201856d0fc60882347c7bd2ba519fe3ee87970cd519de0b184f88cdb169c33588770fc607ec322837f1a9919ae2028401034214a2334c4b50bb919962db94f28cb3094c33b82968cab0ba411842bf9d9e06241de9615057e0c9a328c1271529193632691910886469a326c44f08924602323ce632ab63c3a322c403080a208a31fc45904461f6c3ef88510f761e642398129088612b231cc07523f1188628293b9016518760b685048c37184c95e447f88fe5c1a30cc69f242918561d58f468c230134b2c460d877e085a304c7791e7118163bb8d848bcf15843f845e38bc6179c551816915fd179e0b0816516e5178e5a58ae502c63252125d25d0495172e18385e3049504c6098958287e70a2c1f945c984fa47da008c011187115fe00886048a6b00446d6452380223922286c0111bd9141e0088e308a0b00442e445038022172a003c011000d13be008874c894b0044695449b8022349a24cc01118c512160088c0088db0044573446980223c92218c01115c1107600889fe883300444fb4417802222e21acc01113dd0cde00889ea863f00444f24303802221fa177c01113c50ba600889da858300444db42bb802223e2146c01113610a26008899684e300444c0426f8022255a130c011129909360088930848b004448e41818022060211fc011122105d60088174819f0044067423d802223fa11dc01112d9063e00888b6810b004430640278022009a02dc2c104c5008e1088213070e007e2b7822c80330ea47a34011847e007c11d801112fa063c01189751a4242f400c8085265500662dd805b11e626ca008c975047a004400c823b21b219ec826418f92ea09144f9402393a625d46908fcf12de0db41b1805b136627ec4d1895d132624641d48960803f182449c824d136625d40c790f70022008c130818d1326007c4ef904e84c30eb400f83eb10521ef447983bb2275007e00f82a711e509364ba824513a6016a124c5b31ba61574365865a848b25bc7e7418fa1f218244cc83cd031d06ae1de8a2082d74a248ea91ba826b0ea479a4117872a15fc3b4408baaee3bbc8d9844f1f7102262d785551e31016e02d89f2810b00640118d66810714cc2c540678b66019626584a680c7137c2a7854680b7409c4d9405584a63a9a029c9bd232a31a2028cd09137a2e2a01ec76f152d00c6369867f0da900be3c094cc805b09645f84005852a010c1484001805e44a400090fd00621104886803d0c2a228c0179129000243f4018844f1f0611048868005217e4e04890802d0a7242547fb90c90cbe3ada016c02f2252000487e8031089e3e0c220939f2219001602890eb0062000487e802f22521104886803d2242113c7c1800503c6079c84a905f25221f94449940d00590016018800121fa00bc894844b222e1104886844f1f0601bc4748feb21b600bc894800121fa00c4220910d0c2a0012028c02f2252000487e8031089e3e0c22591170882443403791210c2a07a447490db1fd6528c85f8005a826001415987e92192201432f8985261640e201dce0d045900c602890db11424c5c44d889300a6443400090fd00763e0c018802f225225ac81c930b0cbe23948644053800243f401d8f83006200bc89486151c96393c31f91e30f4e227444d9221107e38443d995cd08b2168c26b88790f2e47cc0d18cc080a3000487e802f22521854979866b221a00f601791290c8200b201dd12100764324036803d26ae417c86d8051221a00bc894800121fa1e9c44e92211c3e44d4399872b21d651dc89c403da1b600bc8948051221a18fc01d90c9000243f413e8281217e43ac01e87a727c248c201ec27d217e4254032802f225218fc00090fd0c3200f430a8e4b1c9e1e9c44e889b2442495c41f8e430fce515c20b843108c6116426b8feb054e168c989870701150146016803b805e44a400090fd0c2a00ecae8910c807700bc894800121fa185446580630c9900d60f18e20805f00d40178c28806b00bc0289120805f00d47c1803b005e4322028c0351f06014485f804300a6443403786512ece028a029c0351f06014485f8043000243f421f91170d820c7c0334035806a00ec8648059000243f40188e4b1c9e014485f805500a61fcc3fc9221262e21140449121038e073c0e6905f212a051c9a187ef221a44d4960861d0b46106499b845909de21c202ac00121fa00c401d90c9088644348909343284e) (q (ReplayFast.packedGroup 6 0x166c2948797111217022f7ce09132917b620084050b3614a443b87e303f608841bf87ae82eb05d49a4454b87720f4c283435d86ba0fe603389f486bb0fe41ae854b09da14743f8454b8b4a1d2c276851d0bde0ffc20285e50bda100c33f87070f5e219427c84f702ca07249e287590dda22cc453868b0fee019c20085630a96467c7d48805808a545a2a5c54b1f7e3ef49c7800b2a2d152e03797530a951fde03383ff0802158c8c6917b1f3e01bc9c747f180ce158c71b435d87f212e41ae47ed87a6007c9d2435d8b4a0ffc201835d0f5302d47e6847286bb0d742d283ff080a10042df8885110e2244436867f10ce20c4294837d06ee13e40e589b50ecf1dbc1f4435d8b4a0d743b385bd0eda4efc49d47678b4a0ffc2028401110a221c43688672dbe14a427c870503320554011892686bb0d744af466d80ce12e44ac43f986ba0fe2335c859095912ce9d984b28cd310f488743f980ce101420089f513fa257c2cd83f90b822214436852903324caa1fcc06713ea0ffc20284010eda34c438096df10de219c27c815502ca265415d937312ed0d76202840303f6169c0d0866b10ee1e5c3f1822106fe21e2033c7ed0cd220dc402835d00ce27b449a83f90ece0f54336406786ba201440b87ed00ce100c3f889cd127e1ea42c89493274a0ee405a81550fee276451088fb01f23a7c4d447f787fe101420180208fe3205c3f887ec8cdb1c9ca9b43f986ba201441b866913da0fe449a435d8cd227a440287f713fa169c03387ed07fe101420087670e02149c43788670cda246c27c835d02d226523fbc805102e1fb441a88170fda019c20084031c0e1fdcbcf483592c61fc694087f10ecd20163f6874b1072169440281f9107620d438381990e0a5e7c4a5483b907216943a5880503f219143ed883b1dbe266a41dc805079e20e42d2874b00ce07e432287db1a9a19fc4328849102e1fb41ff84050802114c41a84f900fe06640d48155120e0dac0f54805907216943a588370fda20f441d883f0436201426592da907f24b43f68403123e20fc7038e8d10e603dc46f8799138d20ee41e858f107216943f6842b107520f641c8817107920fe3f684050802247c831979e907b1fb41ff840313aa24eca49842b016a257c23981fb0cfe213a41cc66913d120de3c287ec902f1fb43c289c9096a1fb441c935113fa12d441c85db0b6620dc40b483b8fda019c1ff8405080220ea41bc74b0bb616cc2cc87ed00ce0ffc202840125b620dc402883ba74a055427c886510da19fc29381fb0e0a252a402c91f11fa07ec402483780ce1d2c1ff8405080607e443c870710d21c1427c8163120d205e25a87ed0cd2255441b88169073163c25b89d4902f4b6c48a47f18d4a1c043f847f7833203dc475467f880a100c3a585a510c1019e03387f7135e156c3fb80670cfe26ec85c89ae8fef19fc4f087f713f920160d087ae8fef16c4a5e47f1880a100420185a3095656442934707880a10043f8467f8fda19fc3c287070b6610aca5a89328e0f20e433f8817080a10043838953123e382470189471202252c0d183cd2136487429447078f0a1c1c96d87f707a2552a3fbc4b50cfe205c3a5840108061fdc25680f910091fde0fd864510b51c1e38388390cfe1fdc0d083cf102e1e142ee855b0cd6267443b8815213654744c847f78f0a55ac4894707896a0f3c38387f690731e1433f8669126a2774215855b12aa17741e784b50e0e53b447748178cd216942d689350856255233fc67f29de1fb233fc7ed03f21d2c334881713ba244c2d2867f12a65e7c0cc87ae8cff16941e7867f1a99205e3c2855b296a16cc4af85dd096a205c1e787ee8bcf1e042f34837879e16b43a586a3033e267a41ac74b0b4a1eba334c5550cd10086239802109f120aeaa487f9893a1a4a334c6690fdb019c4da46698ff216bc3b68e290cd21fb43b688178fee1772402c4d111bd1fde26888f48fdb182c3b6881707fe100c08887f71c0e379c07b94ab0fda02fc23988570f7e1f5c09495bf100a246a3f6c11107fe100449688fd01021fb23fbc9fd0e9616a441587f7123d20ae1ff8405080607e405f86b8902f16bc3fc876d0bb2163c4ea4805900a020446f816311d92016496816313811fe63c291228fef0f3c38347e98b2255423d7c40508021eba031c5af00c51f9e0c080270842144a117c1a91dbe08bc294412f8b22134406f8ed50f0255cc6bb4067825e27542c780670fd215543f485610fcd1fa63fb87810fd2132c2ee47f7825e16bc78c89d48feb017c2c547e987fe100488190f30f8710d492685f50016109a3bdc079249504be7ec812e8e9b1dec21a94dd0fd104be3a6812f0fea1e042ee84b509a21f0c47d47f5825e0f2497484b509a21fbc47a478d869a1e323f7c70712bd1f0e4b183c70e0d1d362d9874d0b1a04bcaa8474d825e1f0c3f787812a2a1d34473450d877e471406983ef01c614323f7c7c3025e1e04a8a8e2f11ea1fbc49d47ed9ef643cc3f691028fe74c1c2a2871326151d360978e2f0bba24b425a874c8f8727f41e4812f0f86254c4e087f311da1314383c0f90e0d1fce4e084d1096e44423e1c9fd0e9604bc20284030fe61f0c0fd85ad10461f6ca8a966111e91f0e48f87c3129e1fbca8d88e08fe7257c4fe874b07fe101420181fb0b5a218443284f902aa) (ReplayFast.packedGroup 6 0x1f8e3c194f48f532e1c6898c712d2a46523b9d3331cc519b60cf8d5c8cd30da4619464587ae3a2411681ad05d118ae1de94910b22484478a93a08bdb5a9494445eb8b22179a2f2c55b1e3114a63c294f489df163c2658d48829b053427744f78efa4efa277c0770381100e13082e288030a6c1ec86b31306482cb1a86e30cba09bc90043ff9c8e0fe642e8f3086c31e1c3fd42f5a3a62324294422f877e093c753829b2b8647ec0bd8361065a0c9c1c882f505ee18ac68f898d1355008e20189fd00464cac3ba822f1a610aee127952e8047008c4af422f85761004334402385760fe42d085c1110a474c011891b25122692011c3f905761fb4011855f1c75008e01183f905761fb41bc85a10b82221c3de820d016a0dfc74080f713c2573c48d822f250a045447a83ff1316391c4ea8977099e101604d813c87ff008c1fc82bb0fda0de42d085c1110e1ef4105815513c2205c4ca8867080a0ffc27b86e9045e13bc1a6832d049e25da117c3f90b4217944d2822f0fc5179620189fc8967026c0f8447b8c62108a201c3f90b3e0aec011840508061d2c0fc93c485770aec4fe847b0eda53c425987d70046246c73194cf132912ce01183f903f21014201874b0b3e15b223dc5ed13690aee1fc859d057617b43d442bb8bda269415d89e9045e257a15dc7570eda008c0fc84010806249469880f505761c3c352867508f61794322885b096517962f585e508021dcc46c889f0cce3c1a23dd22d087a01d423d45ed87f21dbc3f8876d07f219b44f4859b134a08bc4af80f50d4a272425e85ec902f008cb2881690fa621a440b47f98eda260a31ac55f06ca3b6ca7386fb0c6a1d043a382711d8219ec355829f1bfd1fc625289fc8fdf1c4c38680848e0f133c09f454b875a06a42d38c66851b0f4c2db87ef1cfd083e1df80dd0431061e10781870a9614d414680750cc91a8e2db82450461039606a80e5004d17be0bd93fd2a8a14140da808f03d9152e2db84df0b2a07f411591d91b4e09141cb936c8a531fe43af4023804627a449d88370e0e0fe42cf874b0a96257c38383cf0a52246c1fc859f0e961a8c0cf89a48a970ffc2db83d30fe2152c73f822d02aa278429a85ef243649fc71348378a521c1c1fc859f136a246c3b784ef06a6269241ac4cf0279205e1ff840509f114a640b876d0a52538c4da481780461c1c1fc85290e9627a43f6895f1bce26d2294c70707f21dbc2cf874b1276008c4f488170a5213bc4af834d1d75205e3b7859f02aa05f44f083ff080a37ec2e047f78f0648a23f8c5b707fe100473f83d32f5202b4116849b009643cc29c90ee8fdf14d4116470780461c1c4fe47ed880a100c0fd85a127891f8e4f487a98c1626d2383c9e9094b16d41bec7752ab90d7638889228573139c0db817326f105c6357832480cf1674256402392760d741be802300ce0ffc20288f513aa27d4263859b02e205540be89e12efe13e20b8c06713ea166c26383ff080605c42df888710a211cc060898b077e08420b8c06713ea166c26383ff08061ea2011c35d00460854ab08389070e035c066817100ce27d4383895e82e305c42bf84170451008e1ae837d0572019c1ff84050802008c0aa817902da257c4fa89e10afe13e49da89a510ca27f443687052dbd008e4f0806713ea257c4ea802301ae033420b8e668047100420182130422008c2b783870332476407b84b911d50ae61be835d0b4e07ec1ff82b913160efc06e821113c205540bc84a50bdd0ae61be83f90b4e0ae444289d50f6712e42df42b98b4e07ec202840310c21ecc1ff8e2b1ae2515470b9707057239123d9c3ff01ae12962128e2a86fb0d740338597094a54d406f82171daa5acc1c389f50e0e0df22bfc1050202009a1bec95f136a15fc4fe866d0e960df438289a48e0f166c11789a4894b0d74383821b094a380c1fc88f5136a0f1c26087ee8e0f12944af866b82fa0854b598706894b0fe42cd866b12be278447a93d1238e5acc4ca898b075e26943d989b505ce0f1494284a50cd91eceb59859707fe10142008403274a48640aa80d509f2105c26088652746489407b84ac8cd70fe433588f4845f1014200822e8cd707ec2cd87b306fe19aca2e88848f67166c20284031046221c2df84c913911ebe17383c728c257f2383d561071203540b88417004e0e1c2af91e704511bb61eb82e9045119fe17381348cd713042df45ef87fe101420187b286bb0d7448d45ed8802100c25588590b7d14a6202840303f64f121bec59b080a1004b6f87070f2e0df4aaa435d86ba24ea277c405080617042f6888506f20ddc430435d87f214a41ae84ef136a27840d081990bde257c995866c8bdf166c33585ee8cdb1dbc4fe466b87520d542f6c405080617f41be837f278913be1dc81a1033213bc1f785950fda254a277c1a10cfe166c1ff84030cd654d4277895312a2165490c80b50cda1bb2277c19903464e8c2f684ef133919ae0cc81a10cfe068c2cd866b2746257a376c5c11f9611ca335c401080603dc2f684ef11da130433585c48bdb01d44ce83ff080217b233fc76d0dd917b68778509220514a61fc85ed127619fc3b685290ddb4efc4af468b8eda4efa294c67f06ba0fe449d85ed0eda1004202859b0a5221dc40a89b50ede27844af89fd1c1234c44ca887d134919fe1fc8401080a))) (q (ReplayFast.packedGroup 6 0x19ec3ba8ef10eca1c2c13748178cf60db49c28747108a1d12277c4cb09dd1f6613980932d3d048e33d836d2d010476091811c8bd70f5c14d83bf0f3600ec37682e9082e56f48ec403b835a05b401d418382d61f64a7787d9030631c40b58a9319da17ac5f088171a2621ec5c380bd01f2225c25f8cfa90f70f1c6389557195659848e988271b6a0d3c66845eb830631c43ec816b152617ac5c385610f02177474484b52949205e7ec87d982d653c4688818318e22a4c67687d9102e344a3ecca93030631c40b587d9170e46543e791d31ada51245f047d987561f645f083c70f5e1db44c1870f0e16334478e8e7b23a603044138d031b6a08fc1a78ef3195630cc138817b26e51f6626094150eda1f6241bc3c5250d060e0c1816b0ac243520c1c16b0c56060a160c3b10419060e688816b152633b41608be10306344c3b788371d3a340c8e38b871292047241bc76f0b42221444891d3119220c48de952107da0cec66841839a222a4c0b58ced05822f842d083c705363b8407b82230fb6474c3de8827110a20dc5c383ad28d60fac681876d0d3e060c4c18ef10cea09c241bc3d90ea22f842d0829b152607f48e383bf1a060e94263922f08010b06260859d1ada344c3b783c9106e340c9ae9287170e0ea41608caa906f471c5c383ad0fb3167446f92868f733b4496447a7882211ca3cdc3bf2d990fd61b583f48f230ee42f2462b876e17961b592c28bab1e4443d45b18d660f6414d963527fd0d1e33a86cc840f236c3ec960682d72a4c3d4816b068e132c1038ced05ce31c461984ef8d3e0f7e3c095da840f2c3c7ec8d1309960d843c384ef170e2f84b3087db0f7a54744568cab18e205841d88206868f2a4c3d48b0f0b6233b47ec8d1307920f7c5f080f9068e3c721efc5b119da2a4c3d48b0f02d6132c2c785b307ae18ac3b687a30baa2e1c2ad85e507be33ec68587d3010204b40b187cd01ee4afc0e9462b8f522c3c0b585b119da18ac7ec8d1307920fac41487bd0bcb16cc26587810bca1e8c68595d3170d18ae1d683ab170e471c63845b195261ea4587816b1fb213bc6898be101f20d1cb3043df8f6e1ef4ae985e51a150d1e3ef87bb025a33ea0b5cb0f0f522a4c681816b0eda1e6c67685b105ce0f941ef8c7118663f64689867b0c562f842d680f92cc21f7c3ee8799102259f43ac8cd1033e0d1c7878269278232aa315cfd91a2630cc1738c7103fe14341eb8b8728d602fc2d487cf0faa1f4c91288550f9a3c2c34386cd0d4a1ab4b3e8289023232ac0b081d88b632c3c549879b19da05ac3b68d030f5218ac5f083c70b62344c2d684bb01f235940408cfa8b6316c4aac86a501f216ac811462b961e2a4c3cd8ced1a0618ac5c3946b017e1f543dd88a119f518ae1eb87a90b662c3c549879b19da05ac3b68d030a1a1e8c744822d18e218ac25a80f703320304655812b06aa1ee43e6973d19f51e6e0b586698eda19a405343e1897603e444b416b961e1ea43d38ced0f362f840b58c331fb2344c41b8cd1037e0ea41f0819f0f0232ac1b190a682d71e9c676879b17c21ea47ec8d13161e16b40b58cd08f372c3c54987a719da340c3d4879b05ce31c47ec850d1a262e1c1e4883d1d491e6e54987a719da340c3cd8b8726ba237e1e28cd08f372a4c3d48b0f1a061e9c676850d1d1231c431580f7018232ac25d83550f351e9e68187a915260f441b08b87017e1e1c3d380f11fd9236604084bf0251232e2d496169077054c013463f81f212ec31f4793878e20ea286c5910a1904b6040812c8047008c3c940098046002243dc02310f522e601192c48f23008c3c8478f80461e3a45bcd1d014922ce31c86d2915f05840b18ca2915b54741e883b70d3e0a6c30c96792cb61b52454c727014d229e1eb81ff0d3e0eec14d8eaf27fe3d0c6d080e704c24e5c6a048a181025a9a44fc693113752340944897a3fa1a4a145c28b0da921fea2c927f25151ea63d48d1090fb0d54601485785360efc1eb81ff1d5e3d0cae1826105c63504086810b10fa4e5a427c2e92c41212605a840f08e51ea63d48a93109e21246768b0f10fe215a447c6a51ad1220e2dc876d2ab921fe26083d707921dbc43c8c710536471c6818e9d2e8a2244352883124160b8c70c8073021632acae18a5710fb15d424c487987921dbc438c2e72bfa218e819882e90b34e5c0e0484f90921ea46768b871526213c42bcd6d1a25213e58781ff0ede0f2470e8f4f18e232ac1dd83d705363abc7a18261241630cc13a824f04de3a9a424c8491a21212e3c18d4a90931ea442485b90efa5572424ca93161e1ea44248d39170d21262608d132a3a32ac423c59f1e3d2116ab2865d0e291ea63d48d1090835184136483f86a63cea41dc3c5177920e61738817898218523d4c7a915262f846768839078e1684587883b0f5e31c414d8ee101ee088c8e98827110a205c1f4883d86a6334241dc6b307b21d441e385a10eda045c4c187011e3a33443ee91d306a6067c2f68811104e0d146558db505e247ac638483997c21ea45498d1319da1dbc2d08b0f107231c441b8817110a474c6bc8cd0907333b43b78b0f075620de4b08cd0902f0eb45c391c71a06131c2df47f1823a2524091c11502465baa3d4c7a90fdb0f44359877d2eea4d3c053838b2a0e0b7c1b493628f532f84549901f0f52) (q (ReplayFast.packedGroup 6 0x2a1a2dac6830cc90b9625e8a6281db0064534859d0b862244418890714ed006626080190aa216ec24380ed054e065c194896d05c90ca63f98cf285cb065c4b197a10b3e170c44387bd202a1a94592946b12ca2f6a0cbc55109be16d438883290eea37dc8f785428033130424380ed0e9215641728197127e171444387bd12c640544ba80190d4a5e842dd84d30d3e2c94b9b80b5023e0b2ca22829b24020e1c171920b1226364c7c286cb12b1065e2ac893f22321cd43b18963032e40524b1d7a117d11d8e88c873921c615640c890570b8a221c3de888523a625bc84581cb0bc75e8455c42e5890e15640c885bb00be16d4388877505ca394c4b1876320c20e1c1c984d30d7a1b042f182c9059a44aca228479090643fc2988441221d25b626984630d3e26424b2c69f12da0a6c9e3867b13165964b1a82ca8e930a9c3a484630d3e2644888493f92f21fce71e8bce8e9316ec49f40ed898203b2332c55112365ad2076c9650aa203b426f85b703fe0f5c8ec89130a86267c2dd84d319b65e5c3a440ed92ca137c2db81ff090e15444ce81b30fe64c1c3328713293e492c00a800b133e16ec26980ed0241267626f855106ba16dc0ff83d723b2244c2a18337133a267e2c98683123526762dd84d322321c8438e90e30d9e248c352901492371544389891a933705a43e84997995e343cb288b8a9327167cb774965898216ec4b284d30d3e16dc24389930ab2265c66d829b07ae23f48ec967b01ce244c05282cb288a266a4cbc5590b76134c34f835d0b6e0a6c1eb88fd23b259ec0738913014a0b2ca228997133725644ccc6710d82496a4cbc1910bc633fc82e904f20a63f4c6cc901480333d1c00c83ad16a52656a2282ca932716ec4b284d30d3e118c1538991a246229688e86cb0d86446c88f9051114a227479b4965890e25942ac819112c6415c39a85e313220f5c489896b11f926462db8d5892cb121c707896493171a7c1c983870cf619d44b68fde930b335c5b2965119091fce0d985b70fe5260637f873c92c7064488c896320c125e657e8c91139e2dba4bbc3ad171525d65eb87f116e925c6a358bda92df066447f8daf164a2f3c55c946b12162eb247fc8ff17d125b6073967b23b925ae88091130882112487880451ef125960c890592222258e26485e292bf16842e18da9110a3814536495992b225764ae84411d892576882844f1eed256687790f508923dd24abc3a92ca20d3cb274955a236440c2248f7a8b1316245128a0f02c2299a4a9d4452a2e0b3a4a8c751053647024a7c3bf004e08bc0bc821891d723ac51e494d89722a2a243c4a5090d251e1df83ee925f1684ac04927833e3762058c0b108c123ee12791ca890f121c54b8927090e471c4a3892f0b3e2a2c51b8a69150e0ea447d8a7712970f2444288911ad620c43b3492f928e0f242cf8927090e471c5458a8711f622446de88310e02239c4974947890e2a0249fc4d32221249e24391c72be2249c4a3893f0b76134c4a2ca8f15162a1c20889449293284451b977d14ed24fe2dd84d3127d251e8e395f1124e121c53f8a7b14fa104426185bb09a643c24a2c4c3230524fe2ac8a11151e2a2c5438a770822130c1a991890e72459249dc82512733cc4545493589722832499c49d0b8524c61df81fd05360e92497ca1104da29a2482c3c512091a863508e68925b15c4a0146a1aa164e6a34cc6a10d320212495c3c91c31249e1df8db31d851c5e38b872106550c56015831491e33ecc6c188f122f1091606982449247247c57a834f15d519561eb865489cb13942a3491f86a60d54641464d8c9a3d2a48ed2530e791a0e341829e9237137c20c87ef1233107cbc5424581c6091248ac5730165094614d825092274c84a3a920a922316dc085891105d1007600e891189ce5272128c3bf04a1243606981ae920f0ea44b841af836a06ba117c0d3045d23febd08cf291e710b42a64487890e5e8467984872f42121c1e791c71e3a474c4428e9d19c1121e48388f311fe2fa455c890b1762568c5cb867b27820d8c2438273013d242e1e4859f07522402483c8ff179d24162ce83530bf924061aa85fc91ff0efc47e80e3042201346e448fd8b6e0f5c8ec822d036e0ba2479d1c711e617ac5e78bdb17d23a74448883117620f241d48767069e2f0247dc4c30b7906be0d7802691f312e454648f5835e05b40f748f3ab4605ec9fe954501a6009c0da88ef8ab2382a476c7570079061e1df85950aa218340c383ee807b00f454048eb869e28fa473c5590f3656540d995b713e24c1c03a8571004e02b430648e58ab21e6caca81b30b6e0db475d81f32d6e05b401380ad0c1a15c4470c545293e151a46fc3b129111abe00b800b0325182613886af0c1105360a682dc90f750c417046e184e25dd2117c0e3004d060e0b281d482d71b840a784ea823b05aca78818302d62a4c67682e718e230cc08e8fd91a260f242b087810cf60db43ec93850e8a08eca6d8715170e36446c583ad09960f5c681948917c104766688d1119da21ec689876f03062a4c61982e718e205ac46f8be1045e04745c3422f8ede471c11748df87921dbc2f58b87075a236c44388910f7a20c44de87671a060d3c4538caa845f340c1178e9d195622864488897875225e243dcced1526060c61982e718e221166f086b307b2) (ReplayFast.packedGroup 6 0x12f467b49c186a6331a4ddc3ad16f923e626088f8936f0eb42fe49b5875217f24c8c353132126ce5e789b1aefa32ea45cc4b919c11a262ce85be8bab190c3a5885103f6116407d86a710461b6438484131176544c34488b8882b0eb48df81cb130d104e20a84130ba926be2d085c3110a474c57d89a9a51232ea3d5caf7251232ca064c7ab0191269658e8e631751268e6708cf316da317c2cf8eb0933f391c7318c3e933b0eac75f4991875a59324c5c163191124963b6876f124a2c4a4bcc4b914f924568ec8393122a369a22fd5bb0df20212152c45f054903b6b8080ed260125d639087390a9125c614882950086027a48dc0ff12365dc24b6ca1314725df453c4965808601042fd91d092bf10643a146618e2619824a4d2591b960b2208dd03d02363e3a4a2c59d29d1250e939973c92470d9c14a491d85360edc96c8e5f0d7609ec164491b8d0e3cb2488c98f058d239e2b7932291cb2c245ee977d199122de16c8294914b137c3b185b5013d1d8e02280410a2516d6035806f29e5094e1298292803300642da94f48a87150c2a346c58ae215bc75a468f8fde10643a0430b8e8a0c2c3a34683853e10622a1d42d0a8518ce0e68f5a8b6b1e0c00c453185360edca7d92148387070c7bd44f1849e4bc48fd44879da255f2241c4d320590e569c28e84861b1c94366430b8c661fba03cc2cd0c5e0b1a00cc07900321db4ab1803c81db0ec45b6407980f20c2c260859f061a03b4453807900320c2c076876d191e0e5426f8551238e2db42438afb09e22f3cb3087db0f7a5da40aa8483117d13c62c984df03fe16dc0d985b4890f1304423439580f2323c18584c10b3e33a41ca890916d9120e37b86f104c22522238c36d093d0e568e380ec86530f3c46f40ed865201e4076918519c2131c185830d979e3c6cb30424588b22204904847081db006403c8ce1098e03b412283bb0616167c5b680bf1c1e30d474a8ce90aa20a6c47e82592b8e4fc2185c079065233ca122c0ed00f20ca467084c7191e33cc2cf8b6d2f0a3fca0c3c2f302c25a8a076c857030e006403c8329191e130412288e519e6167c61a8ce90b7e22243e680ed19b5091603c8c2081db05948068351197501e600c876f0eda0ca4076869f048a2e2c1d6807906162fa4a2487db0f7a083405a932718750c2e00c876f06521db40768245114e01e65c583ad0b3a130434f8caf061a137c2a8807917d251243ed87bd1012083410580b502aa22fc3748cd5069e0bccb29830a80f315442c984df195e07fc2db86830cca246c0d9807924262c4a186d785132d09168e380ed80321dbc19480ed17d2342426385a1128503b600c83290ede34243b682452b76215c5c5946b017e1f5442a8f0b0d0e3abc076424580321dbc194859d1a12131c65783a9048a5e140284079995e137c66a82f30b6e01e46db85431626248c48e81610dd20c32122c3d7077e00643b783290b6e07fc684876d072a0cdc386829b24020b246d08245003e038c60f89110bee099433d824c872b16740c380190ede0ca465788e716260d542db84c71a1e05942df88890f9a451a194c0190eda558a076c26110f500664a280191d5e03b426f95bb0df6154413087630eea006407684f1090e0e541948a80872b154414d85b707ae476447e896d271103b62788a8109e2006407688a70d3e368414d868f27fe3abcadd8261053e58d404283950ce21b3c214848308f21b1445b853112b2336a362c0ed09821a7c23182a7114903b627884c100320a6c75783bb2b921dd424385bb00be134c66d85c5110a221c3de885101da1b1488890f10ab21ce44b2895f1ad6438a362c4d31d5e56ec130829b07ae4e5c1718d4112264e24362896a92df16dc0d9865481db33ac5b780ed19c52296452911092cb32d465984111961257e5e48b1d156a3b5c5e3487b85360eec9ff82c927121b34768887a89e313c44a2c0192b763abc130894512931a7c14f86cd0ce202124a2d5bb1d5e09847fd86d30da219c4137468f877647c2278c0191d5e1dd424384f12b760984347869f114e0a7c9ff9761010a02d433893c7096a170c44387bd2e6e289a347c77509e2121c4a285510ab21a3c54b494589e2259400c8eaf05360eec4a4836512be0cdc36486c524ce57244a2495f80323abcadd82610536121c27883bb27fe23ec16493891da20b8404694310a361c4c36795b7096a06644af8a3692932594278894892db0eec12c8dc727e1259624380191d5e56ec130829b09e20eec2db83d711fa4764905825923a24e2416386c90d8a09bc025865f12b25c8425c8a84916f156439588b68d1f36ac4438a11151e1a3c51349638df219d43a34919a23643cc74591028fe729bc2618a708847108c3188ec28fe31bf448c407989be150c03c931e8ec71a7cbc5829f27fe021424086710d9d13c63b184f100321fc434f87f327fd1fc63f888db110e1ef44b8493f87920f145e147f3816a4564b9b476389e2236c44387bd2e6e02d414d80190776571447e44f18032121c278876307761a7c14d82c9049e5e8458a476389e2229c00c44f1890e5e8459280192b76121c46d888710a20eec14d83d71d5e098417188fd271209643438dc9016a39945be43798b3a116425c84ac81db07e42ce89bd017e1164adf837909e2220200cc019150200640768749897a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16fc443888910a21f34785973d0d0e218a479c76d0b76391c3e792251cfe03dc74783210d0e1a9466b486389a620deaed8c2886f304543b68cb50032558c63a8cb5001204543b693bf0b3e00645a1951d1e3e312a0c1c3510305045608a8cb514f600241ae8cb5022a0de443183ab0b3a23cc5098af505ce20da479c8791421218e65a8019022a2b721bcc11515f6002408a8cb500322b7469c859d1871045608a800924e21a949da80f706ef16744f98f30822b12e44d1811506ee0eac2984377822a32d457241159a3e268c43c8d1f1346002465a88631d3a224441888890f9a222c3dd8885244a22b438090150d4a167c3a580190b6e34841bb92ff18ae0d4c8dd845917ea218433d84d519d6047c08a81d706f206644794d2180321d9c1a98c569a3f268c65a8019152e5b842cf85c3112220c43b3835314ed218e4d18cb50032218cb8085311d3a3d1c443889105ce1ef441889bd0ece0d4c59e4863934632d400c88632e023afc53b49a3897232d400489a31a72347c6798d390b3e170c5408887197603044288fff0d4a308433d8d2099d70ae41b18ceb01ee0ba409482552a1d349e8068cda9a4316ec732868709a61b3a68fcd390032317a68ec255052d33ae1eb82e32b360e64a4286a2934732d400c80f113461e0ca8e8ceb20021ef47238b53144e2d841a880c120260da459b4ceb996a2b94a8e80190b3e170c44387bd177a2d0a66bc4d30da132d60128008992b314cae98b3c8a6316747988cd511220f141a98f0081932284798400981922ae425280c9162600240648531186a12e42d0876d07a248a4642c5bf110e1ef45a5cadd1c8e2aa2298cc350eda16841e89229076e2aa4a8e92d309722ba42df83d10536221444391d30f7a1a4c16080f7016a57fc005853092070b9c1d58e72801303245a58009003229ec2d085c315f622444188a1111562b72004cb4b0192002458941a58952443a004c0c9097216842e1800915f62b7457983ab129500262d085c3079e24bc44291d31b5e01746428205110e214408882a712061a1c48b8af3034a0022642cafb15e62aa41d6894a9697032458983d10f0648a42d08b4b15ba12e461cc5c3110e5c2c5544b4b87a2168414d8b4a983f16ec24f4b998ede317a4d4c6b12c1926862c481911fa525f69698b96917728540638a2c904328740608b3c819330e406447f78ede3352384d1d30c8716844d440c98192264a122c27705c1066e14d897c819303240cd8c1f097212944488831127e09b412285d597820d4c96a964c848b221c42883bf176257c41228bdf08222f5a0cec0f7173103260cd87f7179d00de0818107004d002607d8e652a2600dc00480c88337307c3fb8c850b423cc425285a1110a474c9448cd5110a474c8de819b033a0f1c448883104da16841119289110e214446481fb0a3a1d2caa48dbf0c86116425c80fb0d4e218436c8709117620844d08c810baa104c1de824518ad32162d08c851e6132461378902983f307c61cc76d2ac61fdc61c8c89979e1dbc5f4499f933e2db261cc5a10eda558c644876f0f66168461c8884991316843d98c858b4222148e989a8983f1fdc2528c1f1326320e4488bcf106224fc63383e9075a2c92633c3531781307e2d08f31082b168444288871122474c3de8831251232ec8de841516c1211e1d58b168fef0f443fb884695ef1b0c1704847983e2c9460f8af707a21db46a5860b17d22ec425c8846983f2bdc3b6860b183e2e2c2d083d11a96182c6578e630f9e30e68e9928919a9307e1e78c1f1871318e2d08f2698732d840cf8aa316e9307e1e88af70eda352c2d087b31807221444391d30f7a4a247318c80977b398c7238c4a96e71ef45b94af7977a2c942ce951d15ee2ec25dec60b177a2e2ca8e85a10c1632bcac58e62977b2ef4600d77d16c12ef62d0951d17660a6c7988aeb910e5c2c5754bb38b420f445a549df910a221c8e987bd2512277a5ccc6a506412dce7318e4717352d2e92188851e612c567318e4718992c26442888723a61ef49448e6319052bde1fc8e6295d7221444391d30f7a4a247318c3c922302d44884ae79c8e130cbc24ae5803231d2542ce4718e90e4e91483932a3a2a12570d3bf0bbe2e62542c5df15092afe25c9784957712e478f4ab583f2535a555c19f198d2a8e2618d5c950b0ee406e897d2a765ea253dc4c71269298e26184c7150d2896263894c941f398c6214a0993ee3fb24ffd2e5042127f62e288870f7a27ee7238a2693ef0304b8e49f58b3a0fe24f9c885244a0c821bdc37b0d9d27864f08aba93df104487949ed962627aebbe8cd48dfb2d8cbbe8aaa84bb1bf40c5825c93d3025c09e49e59762273c59249e395362b240b48abe93c32c9c4e78bb293bf2d8c7238c5893bb3bd451480c714b9264e2ce8f3092f30eac63444078396101a4a2c4c112f122b63b789928ecf0f243b3462f8f0622b22a5c3cb0a95016e317805a864312e44a241878762061a18ac3210629276e2c895288c1317fc30446358eea18d215fc399057d1926036864893a70f344e944098ede102249fc3c7127d276600c811c82e31dd40b8413180d204c2488d20705360f44bb883b712210abe1d982ae892f16a424b49d5878e319a177c2c505dd274e0d1909a939b0f5c6a049c98b1a35d227dc1c709f5271e2d38f489387) (q (ReplayFast.packedGroup 6 0x212428c419b907a08241068009033614c4689859b0b822214444889123a621b43e688312ebe1bf448f8a5d133a29e248fc3d7021208a48ec8e09033215bc759815503aa0d4c6678d89085e330a37ecba5133a2f0a298c53104570eac1d48c4c8337066c54b83bf01ba1bf4ad18e1b042215bc0b9857f0455066e0cd891f13d5066e1e183c5127e29e414d810901ba283416e819b04fa04e24f5cd130b3617f41d48cae907b0824106883d098e171444387bd28d62e2a41ec209171608241068009107a344c2cd85c1110e1ef41048a84907b344c2cd85c1110a22448e9880d10625d7c41e8a29164e2d8c14d83d702120d4c1e281a305ba5934134953c907b0eb441e89bf878a335241ec5c1112220c41f484f186a6335220ac3bb053626fc85a4209841a002420a82090222131c08e88ad10f21c1441e8c57098e044408e88ad0e0a271c278483d841a08240888e9d110e1ef4a358009023a131c24cc8ad0e0a2d82104c20d107a36ac4ef820d107a0f24a8286a51b7a1c144bc8209082a27ac5e08c1524c60f5c0848fd12b3615bc24c49eb9b56221c3de8dbd0e0a25e44f58e4716c127ae6d588911062221c3de83c92a0a1a9464a8b3d173a1bec69f91bf069a055413389e187320e2c195483d84120834004859f12da31c41d5883d0ecd082620a820d001227846de870512f20824278c857178108266d588870f7a36f43828b61182a08241b184f10df633324f0c59f12da2784668977d10ae2f824f0c83d1a7e2e1a4b6c82f104a3cc220ac20d001210546d58891106224ac6de87051901105625c859f0b862244418892b195508361068cf300121054106811d12da3a744cfc885119236ec65d496d882a0834540484b94a6391c50f44678b82221c3de899e841b1054233820d0772212c1e992d31875212e4f58be8841b083407889dd0f063fb2106c3b7001216ec10683d310964b4c604420d92da27642cd84c72a3a08344f0496d80122a4c5148d6f110e1ef47318a6b1dba25b2233c41508ce27f24efc885119236ec53b44679a72277a104c8670f7a135c0b182092b3e119c27c49fd882a2aac2cf85c1110e27f42638a270f7a391c52d49fd882a27b42cf85c1110a23246dd8aab13fa2d842cf85c1110a23246dd958718ad27f64fe8a5a95570edc4ef83d329c127b6004811c93bf002408e859f0b8222144648dbb12f22f02488cbcb208232da278c24f09e23bac19646fd93da2fa2106c5c1110e1ef473686fd13be2c241b88911041908ae115879f027119261dc92c3299604247e88e670ade4e943cf86492669299625c87050035283608496091ccd10560048415203e565c50685c1110a232465d8dbb19e5283680f8cec93cb158c891464980ee2bdc0a04415801210545b6800907a21e0c4f2810904f24e8ca6580a71e52480c1c580f305ba448c324813893cb2e1c5068b8a882b2794acb841514ca35bc4438aa58f7a391c62f4a6587fe317220ac41502120f5c0ff829b246a33b46b788870f7a398c5328c8e882b33b420a8d6e93cb0f443c189e50212399c2ef94cb071658224f2c9e517c654744c98a7b910e2bac5b949e597c6547414d8a7b1ade300c25c89e494f7344c5d98be094cb3abc1dd891d9e86098213cce6702120f5cb3992071cbe48d448e807704f128365928979879e39b23b9c7831d7a59cc58a400980122c1c0048a0d094a002453280190ee625e453d8aa5151a31ac173859d25092a96552835314e220e46284aa58b3e17f253dc3c9078a3322431c35510c529960128009144b331cbbe8bda94470f141e38bb8907f0f1c41f4a0faefa32ca506c76d2ac61dcc4f9c76f1a11101e1d685a1078e17042fe84070579218e1a98c788ee700241548ce0882b105464142a980122c1c80f88630c160aa44f9860b00120aa45bf951d1942398c3e791d317ba16849448cc88553547400482a90ee527ce01288f890c7002458388630eda0f4400489f32452182ca8e8ca10b762dfc75c8bdd004a00640788a8d199231ac05e8351185e0da4269900e93e75474431876d001227cc9df82a9804a0064078874b15162df46348cc7193e0ecc05e83cd06a20bcc6168ab52d2e0da4154900493e7218c3b687fb0ee754740048b7d17b62aac64f87731b5d218e1e8878324520024583951d0c1627cc012801910c62a345bf958918d5218e305951d13e6009400c859f0b86221c3de8863141a561c5be4a0d9446398c53249f393e62f745bf8ca10b42561473149f38b3e170c442888723a61ef44929289134731e47318b5a924b2c847318bac90c7283c5a0411595ae2834ac38aa48013002408a85b71fa22892095c5410a721cf208ac1150eda558c004812b10c630d44928afc90c704ac65a811500121db49df80192ac62c4c2cf8c84825704543b69563025632d401e801906f2218c3448891106233cc66a83532a81218e08a812b0b3e32d42df876d2ac600f400c8379018216ec44388511cca1a1c24f867b09a61b521bccb9918e904ae004811506f204ac3b69563277e218c5c548f38aa21d1a431ce470f7a221c344412b86f232d400481150b3e1db49df83d72a3a23cc5138b53134603dc9df8b6105e60d441d780c10b6e16fc43188871116202442887bb1e1604ac74882b50611268e9df8b612a3a2d4c1a883d72bc20664431c0c10b76) (ReplayFast.packedGroup 6 0x55040eb803d00fe042497e81390cf626a405a84351102257467f419d8ede344c2cd85bf09e22214406922510ae0f5c14d8caf19aa0bcc1e281a3068209a416f819d05b90d6e0c1819b0eda00241ad941509aa141c29684b90b36271c298c5bf1e662e8a283c5070a5b2c94295c4b9138d141e25c859b138e16fc78f888717621ef48df95d302aa2f7c37d8ead172d13565f083c7097235740cf8cd086b71dbc1ee8d131716166c1ad840188020de21adc76f1716166c1ad8d0f157e574a1adc4b90b3616ec3b785bf1e3e221c65787bd0df646fc0aa8ead25f90bb60d083cf1ab907560b08e748337066c0c1876d282a00240ea82ed023a16ec0cd81830eda260c4a293090706134c84542ed833607541768fdb03050bb677c8009023a060c3b682ed037e4234454898285db166c0d181a116362aec5d341d58012060c0cd81d51e260d6c1c1859b0eda260c38088b90b7e22148e9886d0a5a0bb476f842f17890bb62178cb083ab00240c1876d0336075477c81bf06b60e0c84681110d66260c84887190e46420c849908f0c76184c17688bd0ccd0d6e5e58cb7033e0f2c5518cd883ab00240cd818303aa0d6a1c1c1a303422ed21adc76d19da166c4c18701041a22e41ad85be83ab00240c1876d03aa166c70089830e021ecc1adc88514f6474c436835b1636531c58f435b83424a24296842f16b107563b6859d1c02260c283870103aa130c2df41d5997e325c2f68bd48337060c004819b03aa16c4acb835b19da0e0c01e84c70b7e2214443886d10a233cc1de8cbb03461c14735852b19d215a426a86fb031214c21c1c009033607542d8835b19e633b47048ce909ae565c3a58cbb03460f343828e6b10de21dc3cb8815119e582c35284590212208c1c1960305c115ae1de9637119a3104282857f042e15bc48a435b8012066c0ea85b12b2e060c1ad856b023918f60d1870523e515ae647803d098e16fc442880d108633ca1adc35b033607542d881830012565c1bc8ced191e33cc1d7874b1976068c1a889d305e60f34382881310224b5c43a86a50a5615ac40f829904cd16c6345818284970f3c67941d58012060c1ad819b03aa1df467641d5aa3a00240c1866917c607540df83b90eda48a42ef80a7078652541a685b103422a8c8468dd521021c9c39d87330072000484790930c7a184c183824a8b631db457041d58cd21db405381bf107a0d343e481d502aa4e942ca85b10e0a068c0008727211916c6640816519990756b3785b103a9066e1ad81830012066c3b995970c8d1dce0c1876d00123af42ef8c330b36211459c8abf0ee521162cd84b90b7e2214443880d0f7a2ef45a987a993a62d82323c37916da100655f8e4686b7191c0c1835b080233ca323c00903060d6c2008ced2b2e191c3d48857191d1ea63d488ed098e16fc442880d1087274c65d47a981ba18342b78fd08c8f16ec5b68abb191e191c54084c70b7e02fc4438e950f7a33a4adf86fb02aa3ab424f46478f6622144648cbb2c161a941fe44018eda59ca1c9c1a30c8d0d6e0048be303061db42dd819b08021df43b6839306b62fa466a8a9703420f2c2638d5c86b71db43d48a37098e16fc442883d06b62e5a3d4c1a1079e298c6ae44018f520e4c676419b8012060c200819b0efb322467981a1079e2a8c66d419b80122f8c0cd951d0efa20f68e9880d20622f044e98bb083372fa40d084b903351df644287b28bab1f84468960a88032f8c6768b8717c2334494487db0f7a398ca8e8caa833735741e783cb19a9060e004819b030610046b684670efa35bc44291d32ebe17523becc7107563afc66845b183462f02233c59d12d91006106819a86e300442d8420d8eea2114a0c4183833635b40c1820d022227b4263859b0b7e22148e98843179d08360888009023a131c2cd85bf110a474c106819b07aa1df41b883b925a62e5c263859b11c616fa1b8c11101e2210c504432188022542104c3711379060e0c1819b00120c84104883d19da119c1de8ced0b36170444292250b720f6c54093b52b5a116425c80f7020212bc20e86a504221dac07a80d717e21c5a41ec2091365119e2cd85c1110e2a945b6437783460684518420984120c860cd800906ee119c41e8ced0b3617044429225276a03dc190483d86ee119c25c89af179d119e789819a86ef060c004883d08ce0ddc0cd43fb8e4e448a1bbd3b501ee16e41fd86a506ed119e676859b08cd20f60c18009107921264578b5102ca2e0241ec83d0b36170453d8b612efa2c9241ec59d1326141e4428a7b23a62c8c84f8b5e8643223c1904183830608240cd87510012141c536977d14660f6c2dc932b2b5a2162283c19b00231d441ec939705360eec77095070206004406795c51561082677c819a8307066c004820d04120efc41e859b0b8222243e6884914da29840d1977d030628cc53f83db0b72141a424c849136520f61048a93107a212606e83bf26565b7490189fe907b12e44884209909208242cd85c1110e1ef441e977d134a1acc1fe4849823a287c8fa8a60907b31dc7318b5684f709eca7c420d9c02066a104c9f516d2398c645419b841a08240cd84c70b8a2244418883d09e20fb41738c74907b08340cd80090222047426389c7107a0824424885717d1212626385c5112220c465786fd920e3352298c5950432))) (q (ReplayFast.packedGroup 6 0x3d3238cc16f02fe009a21dc1992a5508e63c787a1087508de11b8239103914a62c8802e895b116425b87a6895719c4137965c893b19d413043df8d66260c387925a876b168c22c84b71ea10ca60fc94b909ae34ca186cb1107be14a41ef8b11061a4abc1b48ac6861b1f24a8e8361076a03c4334830d153a281c255832915a50c361b083b50cd21f240788aa9093a0c32209c5b329790c361b084131572381c07b830c893b0ecc1e7948914210c363c38fed255e391c3ea8855076616a47438f0b0d4a1d64343830d00010ed61b0878729da532c1da85df0ab6155456394b31fb22c4c3a5849d157216b4256449d953a2b4c56c849d15b512b60fd8a9b1c8e1f5c40f44ab953a2abc2d98edd297a06443be4413940616cc76e94bd13410f7e58883df15f62c1c20984ad159e1f241e4878114222ae425d84590b5214345548af3017e51ac3e787d51192489442a8f0b08e61a1ca1586a51606582c25587610822047421687011afa2c2a256c4130f9216b43c08a1115e603e4a24845909761f7c3cc967d095a1a942168b031d3e04742d785552d5e2b3c354c67b285609bc13a86608d4f4954560441388262b3a2eac5d51dbd104ea808aa929662ae47ec8b130f02134434e867b1b2200c41308af30d4e2ba41a784128d4f0a6c1dd91fb0ee64f02209c813161e15543f784128d3b19d434e86d48827389439e916116150f7e5888b0707be2bea1f0c38b0542485a1efcadd08261a9c50883e1159e03041ef868725262aa2353c2e7142115b62aa870502390f862098a11018216443c087c907c22ae42d983d7299a3f7478a822c87bf1e041ef80612855136eb63936688272c1c57d841315b9136638c8434893b3f6456f94b3155e16b40fd874b09ae34ccb2844138ed61f241e4874b29662aa448b8ab903f2391c06385ad0f9e1f543eb91d3119221546d78693033201742b685710ade16345858d2908b203ec26b84db09b22c3c2aa85470e021d8435486a7093a104a2b6c0f729662ae42d68aa903f21d2c268802f161e11642b684d70a42147c58587610ab61a9424e919325de0b8240fcacb26762b22409c2f321491f267ec8b128ed7164426887810bb616bc5878b03096e10bc8808d9f0cae1daa3e2d45912f51ece3828f0c8827104c23947ab91a654823becad32cda2b622a5c34f0a950b3ea2a82ce8ef35a2c4e64773853609cc16b968b019d1dae925930b2de11c666cf86568e2f2a8457c816915c5195e32b979888d745ac809846b22e919a633480c1017e2a72334ca01018e281a323cedf152518ee11791c48b732c3c2d8cb132ad22bca27bc0f50eda0d14a0a8009030613dc681859b03aa2f6c0df868b03f616c43ed87dd23a61e5c44285b9193e38246f98d010b7e135c3e28d888b73060c07a84f717b6331c0048d030b3616c43ee88110eda0d147a0897e89ef0d1478981d58c8e075400481bf0306340c5ed859b0d1613dc2d8d75f0f5513de3ee91d30f9a22142df84f7210a270445c44f7a11a0d3439d81d7211e114467b41d581ea1db40ea8ebd03aa0d1499583d50b7203d43b695ad03065b2c0a385df1a62029c3939059166605845ff41d5868a0f5407a876d1a9600240c18d0303aa068c27b8b210796357425e8b7089ef327c1edc351033907560048183068a03d4681859b0eda31e45ad8f1f096a303c3599462833b075473140f589ee0d140c18009033a28941de875107b616e499595ad276a3ca49018bf114ae107416a80f50e2e1daa0cec19d0b62060c6b78891106218ec5be899119c118ee0c18cc68b6313dc77c834489ef002431d818309ee327c08e859b198e0d4467083a9078a17f227bc5b1068a13dc004863b023a0d140c181bf0d16327c3bc8cc706a2429c1b4977d172516c62d886479ada0d1231dc345167e18ea2e5c61f0b9518ee00481bf068a060c6818c9f0d1618ec3238a2310c619a2345c1a303422ee2334c59b1369191e5078bc68c771de484b45b1830600246818d6f110e1ef4492977d134515a6173974a8a5b5d24b1981bc82c7058c5a6816516f1058e0b08163193513561e687051a890d160c18d0909aa1dbc3b6834503063384a8e93bf0306327c0048d0317b640c43ee88110a5913560c18d0909aa060c0048d031b7a1c1466344d58306135467183450f064efc0c188e489ab0d140c180091a0635bc44288c91b7625e46598d3917710d161a2818313e60d140c180091a0626ec6b7889110623afc663434589aa0d140c1856919c21db475e4569833a060c5be8d09193e398c3e7880d0a5b274c66344d5868a060c26a8edd19c114ae53880bd18a1141e6349195151513560ce8d6f110e1ef444288c9030613545bf8dbb16b513567318ca11b7631e21adc2a1004d0d160c18bdb033a0d140c18d090eda0bb481884b50fc2331c468960b0d4a518c6164345833a060c6b78345110a221c8e987bd1cc60d6c5ed8d6f110a474c818951d19c50d6e492903119410d165bf89791641067600481831a05066e1a989268307060c0ce8883033a0d6c0c1819b0eda002425c84d50b36271c2df8885101a21b463389830e022f041e281a31e1e47cc1a28bb117be0bc45cb83632bf5067625c818303360f74004835b0ede344c2958be9033a0de42cd85bf112220c444487cd110e214466a83530ede344c0d185bb07ba) (q (ReplayFast.packedGroup 6 0x142b184d904aa2c8404f801700d61bb212ac3630cf60bf437c86f304c2498c4b8809f04ea3adc0228918800b0d8c33d83d70b6e56ec47e91d9000a2c8416c82d304ea117c11f9422803754742dd805f02360d8c33d88a71ada0f5c0ff8ecb052e0a5412a944504ea4c8447e8959023a158c440859b06461d0c38084c10b86006c580888686471bcc191891c8f17130453b471f919a213c62045fb914e1c7c39585fb05d20b64b48823f0d9d17ee1eb822923b23ca44e281c101d60e2cb488ee72809046e2fd811b0b7627922fdc11b114e547415c80a521ba3e1452485c5110e1ef42fd8ac501025e241738ac28a733f0c7b585251f51046e29c83bd114e046c33a86710e6e1afc3948e55256d046e29c878b0e721cb4052811a910329bc26a8a8882370ae408e859b1ada170444093950b2e0ae41de88a71ada255406a896b0236043458f84850d3600ac5b886ce82375bb408d92ca92d7120426c97330ffd25561de82191eb205cc17447ff981a1354615478b8a721ffc9ca88a713fa0ae408e859b1ada16ec2e0878b11032c2444247ff877a1ffa3c5c5630f1520ce47391d88bf728ec5238a17206e281229cc8a707ae14e433887370d7e1ca4598925a8a7302946b68539023a166c2e0888511922bdca8e88a70bf620cc39c878b21aa4bb456396f8906735b429c811d0b3616ec2e0888511922bdca8e88a715d64bb48618563158d17ee08e859b0b76170444387bd2a3a158c26c8a49158a2b1c4b5453987ae56ec29c86750ce21afc314925a8a7354741eb85b7045a23f445385fb0e72029452485c51ef6444444386c90f7a447456285392f1237fc0258f3c8bf70294a8e85b710660f5c11688fd114e29242e288870f7a2b145b985391bfe22042fd832d24b61cac92489548a73256429c8f7b2236113c8794b738d864dfc4b54b7187ae07fc085810d05aa2ac25b2c72f06592d061eb960904512bae1eb91d9045216dcb04838b15d51a8e0219704836f04241eb95e1037206dc3518adb8a062b6a04bc0971a392cf656992b707320bdca6d82e293fb0ef4085810d083a27f2598c39907161892582c399071658da580cb750f7a5204ae78cf88c4b189495b4aff8aee2bfc319c1cb0c652bfe849908f21123d8c30d904a95fb12f4478401b96022bfc00d8b0495bf2b546dd8ade9383270457e4b2184aa51f258fc10b021a3104242836304c527160a68c7d0655247691b89c48cd30f5c0ff829b1d5e0eec48e83fc822b03c408a86691fc52a6e3de8a9a86b70d6caff42458d62091258ac39928cd24d62608934813b01b404e4b0991922bda563c4b50d96171426c80a52236221c8818f7b08921ef45624a9b95362b1c7238abc958b2b1460c8c252ba62cc257cc39905ee0c7c16f4af7947e36ec5264aeba40658e40a6c399029929262dd84c11492290a572c45d0d452b8e086810b07ae07fc14b829505a609545584ae185360eecae24adb85424e6256bc4df2c490ae61eb82b9272a0ba4b1086a295a717e42fa8714959713045084ac9ae260cb255fc5790316108428c4abb978213545f44aab837e158c8464aa59a9a1f743e687db10ce0b0c380851d0b7659bcab6834d0dd22a8e2b18740954306fc1c19096953b13dc58749fb8f9e27ea4f5cd0f13d62e2a542c53503e5298e51b8a63174529ee33d874694e31b443698a6d8ce208fa531d5891649295e4d7837894ab12f42df4a298cf622de45b86d2944b19d439e41718eea05c2423d28521ae211a511c1b50e31283e26485be8d570f2c192c1a91ab905c61b28171141e0c94355845e8817135c1ba840b2a09283e2ac8a548bdf15642f74a0d8e3207d217ac5a105e92826290840a892f36ec38288cf0f2e125a372c85d23290bee37282fa940f02fc05e8c4294070a5400294169233246485d4a01885e464a148c291000a5a124ffc7232cae158a172c4c105c927f65f8961093eb3c5c2e044a1894236224cfc2d90d9d149e25e8b64892f07e426b801b092e149a154c99f0b790a361548597274a0a3410b49ed897a336a4f5d03718e927066dd8aec937b268459549b5899e0384ab383668307327c0c18ae89367158c3a3414fa75e05dc0a788be935f0aec24f49a5897230b24d1c4f71625268626796d6933b0d9476d94e70abe478404d8dfe90c71564431817f10c606cc04a81ec92db1c146dd94a11cd525763828d3c924f1dbc1e48e1c924b2e2c63a9195152d248e3b78cae923f1becb02468989821a2248bc1992e7919e646d8a7886cf133c070869f23b607da147c36712460a3c33c87352d8924560a08139099e03ca488c4cf01be04fa476c7750d661b4a472cf7321ce437c22794528be317c43a148e383ea17c43a347e78b261f9a469c3d30f060fdc1c58a0c917b133c97c483b812a079441d48af8712054a454c00f001607120a4c14902fa0f041d2488faeda3ec23b4c04f084d1d963b487650af215bc38d85149103051c95d42cfae0e0b3a43ac8510959218eaca93fd0afd18f62d2863c90b349fc8794845aeca03cc0c09468907b040cacd481f80fe050a3ebc39905ee3b9a3e4c18103d91e9e14d87a71b39033e14d80ce8f4f0efc3cd80dd04221dcc0b68036842705e410947a185364804163965502711df60b781ea819f399c1eb8109035a06c450680cf0ee7026c09c476b8f1e) (ReplayFast.packedGroup 6 0x35b40798379007a16742608177290246e479582e719d105de5c5876f16d9053e75e809682371dbc68740f3986a2c4a003c0050eda0f5c6a58007012f13dc61a8d6d1345001e002876d07ae352c2dd800706c635b424f4091a7ee098c5698832800f00143b683d70b76001c1de82b91ada024404b80eb8cf626ca04bcb3d154502463b68d4b0b761be4379826105c618a44d4849e800f00143b683d71a964ed411491d9007a16dc9018f2901d64a5cb644005800a001c0798669001207fc1dd829b0df60f5c048810b021a025c4c782c70236370c242411ba59e062c901804b045a15e44b44097821a042c04b8dc31881025e1dd829b2e86571404b409181220d8c396409180121bec04840f3914e001a04bc3bb05360f5c0ff8091021604341748ab1275e00ac297409185360f5c1148b41029a396a003c00706c6046a003c005000e03d437d85bb01220424b98859d126a3b3c26980968123001c0028e0912aa54746b683d7012208c42bc856f0b3603d437d85c12e3e2214443815511921ef44e091bf1551024608d89a90cf6001437d8331000e024470489550b3600246b683d71e52053435f80f305ba0b8c03b86a50d5a07040bb832d26e609f4042813d2cae12d4380856a8237001c0028e0912d502461eb8229000a001c351867b001204742cd80f50df60f5c0a68f150d7e4b7c24982e30e8e24d4361809680b7164c2718177029e279428c4007800a164c2318d6d0df60f5c0ff800706c6024408881090d22133c4b8805b03124ebc118835b0af215f412282270a2a046c3f88311063618a4b2b87250e42122409e866f061e1ffa113c7390e4e1cec36a86f5047d06260ff83d70df60d8c084869112e2133c02d8e092c123ca4b7b879f1229046e2c9978b0a220afc2454091800e00142c986fb07ae07fc048811b05d24ebc2718177029e089c28c87390e76017c20f847d06921b5208dc5930842062c91385192406564a048c3d70452001437d800706c6024412a811d1ada0f5cb0482a127c6046c2b1818926b65bda2b1c0eb2d9228fc26a8a4c8237001437d800706c6024412a93e309b20f5cb0482a11ada07fc39c873b02360624b7b8dff0ac5046e07590dd207644ac4e28fed1abe4302048c5930842062c913811a800f001437d8007066209542fd810909b201f638f93af0c4a0244139807c8e3f042433d86fb07ae3ca40a686bf05ba01dc0e081771c120cc4196827d12291afe37d838b06561e7c35f45fb800a1bec003833104aa19ec2c981ff0e3e042c08682e918824ebc2718177029e089c9b98519006a280c02f847d0ce617ec45b471f87ae08a400286fb000e0cc412a867b07ae3ca40a692df01d647642bc8493029e22fca6886bf91820a52249c3d7000a1bec0a691d90af2047433d8d6d006a280c76588cd2d9201dc171888104c25a3c7c291252255001e00285931ada1bec1eb800702121a442678493046215e448c971125e213641719503061e1c7c35f91ac8e3f5c2438f49198b760014003810907ae1bec08a8493275e0d6c12282310af2133c3488d6d09b2138434d9543047e1f5c19692f12d1e27fc28495030ac7193438f44e18af6239cbb194f68927001400383d70df604246b68691099e0534b04838b16624bc4b9f832b167a37fc6cb94d115fa1c7a15fc4e1047d001e2c986fb07ae001c0c49395057e27f419696091bfe2462003c5930df60f5c5058007275e08b455f86ec800f164c1eb92031e52158c075839907164bc4b0895ef1bfe001cb1f84929417154456b88fc834b069489949e59bfe14241964581ac96221a187c4bd0e3d016e2c9830f063a016c6ff85810a312716187831d00b636924b8c5930842062c9018919ac4614623ffd045235246ac68c90210152184c696471f8ffe309a312cadb004d09761c58624822b164c210818b04ba2c1408a851909c23b9a348c55115ae06da312d2b70c4a2b4c956456396820ba427181771591095637d83d703fe16dc2a8814f00be0ba4572925e822b10840c596010d21025e07a8114800b24646b68005001216ec2ce809704ce1a9435881a70e3e0d8c2b1870104aa17022b1c67b0ac61d0a2b5c5c304ab221446490031345025e48c8109000a00241eb839907161c7c1b1867b1352069c1958097045215ac3cf82730529025e48c871f06c604244d481a707320e2c195867b012e0952390c7211dfd25ae07a859d0b822a6c443495580122a7248eceb7027924661eb81ff0e3e2464144c29b11f61a5c1444919800a0024a8e811d0b3635b407a89350b86221446489c115be268c6dd8879141523361c5839906562c1415083a107ae0a5457182732d76009a339c2750ce60a52419c5630e791cb614d8b408e3f0014351c0f5159d046e1eb9203045100161eb85bb1ada001408484cf023619ec1b189a9012e06dc2b181a70e8e1d0c569871508520bdc35182670d7620ca351c09703560e2c1958255a51a399a0d3c6f90de618a41308266823700140d584cf0212229c1eb811b034e0954a81839907161a8c9fd8e66834f1c7c051963b2e2a069a38fc4cf01b604fa169c4472339095637c86f30e5a1cc413086d28237001400dc109099e0502002c3d7023619ec02f8005272a006cb15809e80374e541b183d703fe3b2c14b829504ea09cc191871e800b046c1b185bb0036)))) (q (q (ReplayFast.packedGroup 6 0x77e4fb96fd1741069e1038c4e830b16842e0889110625d341f6417fa89229da0b7c1a913a901f628d807d01190436038961881170234170401f800a07fc1eb801f1cce06c404a8365133a022c08681f50e320a8418a952e821b00141eb8e670362563c1b280950ce648b40d681090ee6140c08881c703be51649b9867b034e239415c8f8520c2443c895861b226d022e002801f012a0d9473381b1035a0f5c084808b03ea05fc1ad408b800a007c04a83651cce0f5c08481df2c120e2c04540959cce06c40d6810907ae025404d835a8117582458a8138803f35b400f404982160434506401f87ae0bf4002808b27a255140bd91e92b1e15bc00f91d925ba4c4c024818506ca5cc40fa872b0e5e43fc860912b291e3a2c887408b87ae00141b2808b04b205bc0f781ad059a026420b82e905424dcc16e840304fa1bcc196416f82de05fc0ed86ec84b3022c00283d72b1e091408e859d03ce078c114822d0b82042c086857904b2026413186ec811700141eb836503fe0b3404581f503e605fc20b82a1062a54b2045c2cd000a0d9404593e5057e077c21b8303226e43b47c29061221e19ec30d912a8607077c9b982b8857f1df437642b9a7ca0d941eb81ad03be0ba44f082bf23b1022e00283d72b1e091408e82cd06ca167437c86f305721cbc045824d0ce608fa166c00507ae563c122811d0b3a09642e042b98df61be41eb81ff0e5219cc14b802b0645022e37d85bb0e561cbc2e084d32e5a2214443808b11920b3415c8a86859b23e42608dbb0fe50afe20185792eb50ae63de892518ca21e466d4259912220c444387bd110a232457b825917e909de6668dbb1a1d098e5f8815284b7212c53e4259a32a09648ca82e7165d09665968b2f16522ce41e695fc848b4734002405b817e14aa002c05b01d6092c002951d002203ca002c24b00b60044002829b0776537c00480eb0489092e12580eb00b65a4c10680f2849703ac02d820d0032092a0a6d08b0a4a4402075c4f7029a16ec02d80eb0536083434f88fb093d0536075876d29ea016a075c05b01ea053407591c704b103ae3a883d9272e0eec07080eb2ee2254212cc00500b600640df89d92a3a05343a883d9272e03d41dd829b04b202d407389ab0d6e098c0d08df1212e42347a189d70e561ce434c825a84c735bc44387bd179e5cdc592425987b20eec14d977123f60b3403c82c712a23d0c34c8d510fae2be412c8317062a4924af1827728622bfa075c3bb053603840598ae1059a01e40758026829b03d402d83bb05360014a8e94df13b205344d8893f1cd9053602d829b01ea0eeca6f89d9000a2aea02dc00500b6002427b951d157205345878b0715e612e4192425d96962c1a125c005048b16e455c41d38b3a170444291d315722bcc76f8009161d06265778a9f1c8e2b5202dd51d00b606243b6824501e506260c487750489066e0fd85c1110a474c1e795051a8a1a4c5048dae8313016c002951d15722b7457d8b1315e60eac4a58daa8237046c674405b83121db4002951d04ba38249e78155048a322402d819b0ede0f1c6878aa50605066e002951d1c124f3c0aa876d048a322402d8ce919da092c552405b8b4256ec02d876f0336335202dc5a12a3a1db42dd8cbb0796067c84f805b1baa1f7425a834d0f9a127c0e9867b00fe29c436a82951d96263212ed51d03121db412e85a104c60ae41228177057e1dbc1e383031a9a06844e387db0fba12d43de87cd124a5cdc27880b5103e075a15fd51d031209742d08263057233b40a78cf3097a0bb215cc197123e05dc1bc8155029e5d3c25e978484c709740c4876d04c60ae43b78303138e5d7c25a87db0f7a0afc4f54303823a344c26782bf87b21acc93c8a708573062412e82630b76001415c81a115550ae6a8e8cec84c7547428e84a506f2098c3b789eb0f9e474c84f825484c75474252817719d240dc38487ce84bb0014a8e81890eda3224122c3d90d66260c93c870f047e3bcc1a386e0846332f42528cb6831306241188245078e5df4736825599aa12946684245831208c412293cf078e5df41ba950501ee1a94b10841d05c209cc60a4245880e5c044b08b6084630624a8e89b0844f170444387bd2b1a5dac54080b50e0d0626a8e8005179e2e8c1d5818883831dd493c84cf14e1062e1e783cb15e906264828bc0829b0f1c1e58aec822b2adc54c8e47155d02ce150810308ba034405940eb820e1f5a04bcb871dbe2d8203ec65d0a91016e1e5866c800f1a4c60b4005800a001ca8e8d6d114e006a003c005000e1bec04b81092a3a35b407983450d22016c1b189a9066210d403e405b800a001c6b680972a3a03cc1a2805b0312399a02dc0050eda001c6b680972a3a03cc1a286910b3a133c704817702121bec1eb811500b60d6c12280eb0462062c0a68a7083171bec08a94810bf2098c196815504161ef44438a55029f336c3b78cfe829b1beca6d823f09c21d02075c14d04ba582204bc005000e35b4a8e803d06f2167426080911c1205da048c6e50b7d001e002951d000e025a00dc4f701e5001e00380050eda16ec2678025029e006c1b180ea80370014003810907ae0244a81801a812316ec3b681ab099e00940a78d6d1cce480c94680912ded053e37c86f304c229c2003c0050eda053c003810d0606001400380f72a3a) (q (ReplayFast.packedGroup 6 0x864547427184720864138958918d90a86ac48c5a84e309c410c80c9054109c6064811d0472086400f8271051e249c622823118a50a3eac48c6e84e30864064801f1522299c1188a7284732e0c10cc0c904320a3c11c96510f7a221c6b7811d1bce236c5404239847209c400f8de705eb2984ac48c3e84e3007c13882f52b12311a17ac59f003e563424b8c3c84e309c45494239803e08e43de888705ea379c46d8a8285eb007c11c87bd110e35bc08e428f84320324147811d05ea167c181965102d21ef43e88887069e1e2c2e14303879206cc00f830f1c3a130445687010ab227c41818bea861f007c2ac81b3081236f4475870113e20c0ead5896e85eb007c11c87bd1052221c17a89070cf10bd600f8a6b2b123132147c01f0b3635bc442888711921ef4b288239079236ec86b8a5f05ce30f211cd65114d6465462642199c1e16742e0888511920862064cb3f019108c66dd91c9120d0326064801f1c1e025473381090b3a06641188239051e050409c84b5016a170c42e82c0851f31ec6548ca319360f3438284b91a7908c65a78b8516ba2e0417987052cc60d2c1a7826916ce2cd414794ae81930254084859d019208c411c8315062e0c7a118c0c91cce06b40d88e0f0b3a042404a801f04620c4418182f5061e0fe4b28430f803e0ffc623430385ea341464e8cc502d2432a17acd6f110e1ef4b9c813881930c3c73381ad0362383c2ce8109012a007c11882f506062da45af80c916f50c7e00f8de719550c562ce8315012a042418bc141027212d405a85bd10ba52da18ac4d70b3a007c04a8e67021206640a084b50b7a221c18a896d2b3e116463c4315803e32ba188c311062a167c00f83171c1e337c62e83f929710c5e7078c8a862b0c447078cee862333cc00f83110e96166c733819912da32cc1948c4e8623166c24b8c76861f399c0cc830f1bce2e1a187cb8b12da2d82181c59d028204e425a80b50b7a221444388c910a20c0c6dd8b5b095a2d62181cb7f095a2dda17acb4d16aa383c5a88a65168d0a86a788a7e84e3166c535849714bd086610c8b6084c71304513425989ce36da11cc0951cce04240d881ad0463140c41a4219970e36ec5c540d58c521a12061c875110d01760d4896c803f007c002805d018603548f485ef0ade0df45f185c103d72214464818597822fa46dd8be081ab007c061800500ba03540c281eb023a35bc1ee8891106208640728b8d2bfa089e1e28bc081cb0d940bd87d901c908664488831110a23241318a391b7628c20f5c005003e017406180d5030a05ec15081eb11b628da0f5c8911062098c51b4185803e030c5d140d5803e030c00294f1179d030e002805d02f60ef406191cd2a8a033406b83650bde0b341e380d50136023c5f8962881ab5c940f540c3800a01741138219018604740c280d484330014a7880c304320472113c775083655720c2c185075616842e092f705ce277c53c4185878e061210cccbb079606160d482bc81cb0ef43ba82712aba4b249b740c3800a017411380d5003e030c0c280e5046229da072c55906ca4ff40bd83bd272a165cb08821907220e6407281b5227a540c0f84231830a0354113800500ba05ec15083ab0b422a5c4a58938830b017406a8227000a05ec455882723a646f40cc88ee818700140bd82a10ab256ec1b285a1018606148e98827110a098c49c4185800a0d941e385a102f60ef48de81850445089e002851d29e22a0474983cf079608c20c2c0f70332069c0f840d5830a047406a83c7057a06a4bd08a5081ab0014a7880d4830b0174add80050ab205ec15094f101aa0f1c00283650b4205ec1de85c106ea0af444280f7033207c40d3818518ae35ac5fb41a7a6e626a4314826108060b841c88eb7064d03560d38a5281874ff40bd83bd272a165c10c80d501ca06bc04981f0812f16844a585c3078e0bd202ec01f00ba2e8c02e80051686473462f9481012e030c63a41c1897231a2061c5a10b82252c62b409780ba00148e68b432902168400285c1110a221c8e987bd0416315c0aa8edf054231c202ec01f00ba2c941d981f900ba096400f8005146e47345e780c317d21d2c6d58dbd08120f2404b8885110e1ef4bb582ab17820cd440e40c387b21acc2ce85c1110e1ef472381c117b5025e2cf83c9108d017602e8096816f1acc3ba86d0812f16842e0888523a600148e68b6d0756025c5b0894b094a2e2a02ec5a10b82221c3de974f02aa5dac05b80c3076622148e981fb04b20bf400281c7061e0d9411383c725ee0dd44db91bd055603dc02e814504e208e41ab88190f1e27e43a58d80847322148e991bd078e07ec4a58edf066627e461d8d13103a08e404d85591aa509c63ba8ee113060e641c582a32bf209c2113c005239a16842e088870f7a391c44291d319c20c0c67982270d250c0e2528302844f03dc113430f8b42170444387bd2e9e055444291d304b20014a8e8a81237a0664477864714ed0c0e00291cd059b16842e0888523a65c3a15fcedf19750a861b295bb0ab21c4493886b70d6a0c7c22f961d0e85096612c82a12a3a5e8462f42a184b21684ac682a104b216842e08891106222acac6888523a60444a8e84a516ae3b7c08e42b99c7a3182150d51d04fb5e8471e8b6e84c70b9c49f95fc84b3007c5929589003e2e8a103c2e71651) (ReplayFast.packedGroup 6 0x7c192c4bd19310c0e25e84b917a508e611c859d06060c5641788250b810c0e4838095178109f604b833101ee16841e3822323a6209c00f832516a509c63ba84cf0d66260c3858a70835b559c16c8302812f025404b81ad04e209f40768315150109f650f8315163909c60d6809704fa09c419a97a114ee152c1bdc4a502390cd6bd0801f14d109c613e8097063e025419a958904e10cd600f958917350c7e04a8a3684fb06b404b827d144e0c5607c93e884fb5c0404a8097142a13042ce8b1705ce4a1c1e28b1a835b025404b81ad04fa03b415cca812b120ae2154c7cf0f7a0c54bae427d943e09f458e41ad812a025c0d682a92f42296a154c01f173628b4138c31f11b506b613882a9012e007cbd085a106460cd43a481ac866b5e8454b4323af4229a20d6c1f90b86221c44887bd106246fc0d69736855309c4ac48095012e28da138c095012e09c450c8b171c7a2d12138c09704e21ebc04b8a2684e3025450a8839164d03b65cf95891465025e04b82a901d9025e04b8271064602548c28c5f1172170c44387bd1c8e3382191c09716d909c604b827118be133c04a918513da170c44387bd064509c619a809716de0f3c00f8097099e149c59782710f8d0cd604b834a863f2244418890717390c3e6fa952e812f03b404b82a99dc20a8c0d9c6b30abe0df43ba85790ade1b8433a95a70d99025e0d982a9061e0c7c04b8c690653264c4488831120e315a04bc5a107fe342404b8cc6863f007c62585a1003e0cd2187c1b306520aa604a801f05522ec45d1859d061e12f45eb430f8b86221c44888310f7a5cdc8df81f91c8e06b45ee41b3899e0dec0d942718d4a0c7a0d9c1b3061e16842678270862f12f49f9430f8366133c2d0801f0b8222144488831061e0c5c59d4399897a28020d9c4cf012a007c2ce82a903661ef441488870b8612f45d58907176d0d2645085c28553025400f82a916310c7e181840481db0c7c674831f01da007c1a585a10b82221c3de834916d903b618f834b0b42170444387bd003e2db4b288c3f2ed602d400f84cf080a22f418f8c3f069616842e088870f7a03b468c84bd13090d2e04a8bce86930d241a54097875a241c04b882686f73b8415180b78d6623b43ba80b70c461b82199c5a12b1659420b7c34f02dd0ca62d0832906650c3e46483c7120e2cb404d8b63027a0c3c3af4317875622144488831130e2cac5a38d6b16aa19ec4764239812a0c5a076c095003e08e418f837b01da16841adc5c1110e1ef41ad40ed975203b43de88870ab235bc5e5437b863e2db21adc34918b60d2eb288c3e8693391cba78cdd02d2321a18fc239063e16842e0888711221ef44188349120e2d84b288ccc86530ca42e043498b42007c1998335068f007c62543358b82221c3de8e47193d0cce00f8b52863f025418b831f066302545924317803e2ec211cc01f062e133c2ce85c1110e1ef4198823916d90cc65a48c3f06473e74bb54317862e0c8c2d084cf04e23c8c194c89110620c964838b6086470c5c04a8b25063f351c44388910f7a20c4b28890717750c5e18b85a1099e09c400f89bc862f025400f8b19099e16741384315a3a62324415430f8d4a0c0ea97867b06f50aa61d48095164e167c1e485fd069e2c6a138c5c1110e1ef40d942399f3a0b02115cdf511e106ce7ce973681db2c74b288bc8815b50fc91940959ada02b404a8270819306cc0ff859309be16dc332869508b62312056c2a9015a08ac0768239060603247018095062a08c462b43038192380c00f84c1187e22b43828c3c855303b411580ad09820324701859b10f20aa2056c239015a03b2150c2f3069e598a056c0c9012a14742dd855f2ac258cc10a838702fa134c926828f0af24764056931325ba10c4025836d0a2e1cc45c88a42851f157c0be8595260a144c37b94be845708e406480ed1c06166c04a801f051e31341158c610b86224444b8c58851f03b40648239051e025410a83a71c06166c47c8cf305ce26fc943428f812a2a5a11cc0c90cd603b2115ca5d098e31aa076c0ed098208ac2cd85c3110a232463a8dbb18ad08aea7880ed098203b4115859b2b0e2db41e488708457166cac38b8a81db03b404a8a5a83632a041188a76835b0ebc3a583c90c2a4e2c3b340eda9e20254540801f012a2a5c07681ad012a007c53482310f1506b6540859b0b86224441888870f7a2214464874b079218543b381ad03f25d3cbb582ab0f120bfc53441ad9b762872059c9dd1519025606480b307ae3f447338109042602542bc856f036206b42af814102722114006883d06b61ac435686c30d820db420c8746816703242af8fd11cce02cc2bc81b1035a1f9a064cd6d051e08ac11c80c91c1e04741eb82a106060c3c4d683158b3e0c464a282a8861f167c00f83c925fe08c494282e718ad0c0e0648e0f023a0f5c2cf84c10b7a221444888c9106236ec4d6801f191e007c1e4840d18790a864a6859f13be16f2147c0c900775acc01d81ad109e105a01dc3d70dda08b40b6803b0af222ba138ce0f023908ae11c80c904560fd4679422b8b3a007c1158c75152e335417397228473084c064421984d2405a109cfd11cce04242b7857b036206b428286210426009a064cd6d04e2379c11c821901920a3c150801f124e311446d88911062241c62940c98192))) (q (ReplayFast.packedGroup 6 0x1b1c3268cf719fe33ec11a8cf882030c3c2d081010b8504160198219019e041425a82e50abe0f1c18783ad134a026c15e42ff862a261a172c3c7061e0eb42d0834d2dce55d4aeb41058abe168418785c3110a221c44891d30f7a20c48de91bf0f1a4a7a010c459061e07e401982ff24120082067c033019e08640828bce84331a7c07084cf05ca405c33d899f0809041601980cf0b3a0c3c18185c3110e224441882190f7a5cdc05a8bdb17ae04145ef93ff0d0e0bfa10ccec1020b00cc0678219176103662af80d88203221c44887bd106259444838ccc81b305040a18101020a036420b87c8866b2244418890718290cc6b0481ec857b025421d82bc81fb33446f38bc0815302a43b540fb8b3e3f22011c4a301fa03ec43080230a421b6426e430f80661e9c1874329a642256218fcec108450c3e0198b3701360aec80b812306da196433d89b52642109c4ac8b748043130c2de84110042221caf984f30d710bfe26185bd08223aaa172c69f03ee0b9407093fe85f70db48b7405b8222016a17ac3b12c910b3ea2c82ce85d70f1c1f3428d87720a32172c36711790b3606c8ae0857f071c27b42b98bea1822075c1c701d505460a882fa8557071c1a240f5838e03d20eac1c703a909f62a8868e803b080400e425b8ede252a11ec0390b9508e65d18a5b2cc231d2113ce7d0be107ae263958481db20845ad40cb8196402c15b8ff8819745146fe915e806753c401940ab950a07d204ac5a10b02170202ecca7195632bc02e8c80806702ac62f80ab019600cc04a823919d200cc06580950472156407680ab003e336c2618411222243cc89186c91bea1f1204ac0ab012a0b345e74181a3a60afa076c0ab01963382055c0ed030202ac0658c690652007cbd08a4e815707ac1138559030203b463285a10986170c44291d3237a06640558bf4844f03b463880ed03020d1c00f92ff0b4205bc62b41eb81da032c6344181812a2e8c076c25b01da240c2d08181019607ac49d882e83d703b40f589070302096c4818a7683d703b40c0825b003e240c53440ed8302096c04a80ed08ce0862076c095003e03b4517418184b607ac0658033003e06041558559044e0db405588f5036a141411e42278ab20eac2d082b904fa30c41e385a11852104442c8226857306644ea834f18290aae2ac85a10972170c4428c0723a63a64055427d82fa154c26f8215269207bc0f68389019a023c41d418183d602540c0855901562e5a0c0c25b003e02545d8819913260254442880d17820f14179834f03020d020e0c59f03810086261841104fa221c2de85670aca008213ec85110ce3a8a12dc1eb094a032c04a8bdb1a1216841d585c11296331a11cc17d1cd24d2402586a083d708e40f5877513061acc3879133086a443c25483748473032c04a8bdb17c2025400f84b90b36170c4488bb1106208664838bc083d707ac04a80cb0f5e2fa41e4840d105e209474e8bda83d707ac11c811c83d707ac10c8095006624fc0be8be30abe0eac113c2bd0bfa06649ea4219812a007c10c41eb812a2f8c06581eb044e344c1d585c112963342113c22704b655a466682358e9607ec11a8d6e84b70f1c1d5801f195e17f41a78cd4844f34241138d0083d7025406581eb1ade264c5ec421997d22f845d881851782233c179834f0e0a20441a1818184322e5a065c25b11b606040658a8084b7096c25280cb023a22148e9827d03020afa13ec1810695096e04a8181230a032c540825b0982170a12dca81110a474c6799661179d060613e825b030239dc632427d84b6060404a888523a651245d1425b8302032c52d418183021ebc0c0801f019629a41e385a1075617f41a78a768473007c54b81b114d1089e3a583c70b4207ec20541c1879217f20c0c09501960c7c26082e707561674113928681db0b9c1d5859d09824a1c1e28ba6819700cc04bca2107163b540b696b301be00dc9cc8027011e04e2019c0cb0066025c07b80950b3a07040c080ed128a24bc2e183cb110e1ef412d9587189d06061558239012e007c3ba855f06fa040c08383d90d66260c2bc856f030206cc387851305460c3c92d4239838200cc2ce80cb003e0d6a0e0c095012e007c17292ab038209f41e083d90eea260c72996c1256206ca0e0c2e5012e0254b6392ed0066032c0e092ab003e065413e87751fda41840b4823884fb0b9401980cb057209f2172c2710557025c019827d01ee33cc1e789ed125d09f6019834a847329fc05e8c5a8383007c17a40cb80662db2055c09b2d7900ce04b80f704fa00cc05585a1078e088c3ed87bd0382391c0658506838302ac2d0809701ee0f1c11191d3104e5e84019801f149e241c52840cb81560254019827d0b42025c07b83c70446474c413929f0fb61ef48df9737075a0facb7581f9003e3aa415582b3016a12d4b6382e505fe1e241f696851c2d02ae04a8a63006709f404b82390066168407b83c70446474c41387db2dd607043de801f1c8e02ac4838cc6815712f4649403388c6168407b83c704461f6c3de91bf23a6209c94f973700660eb41f587e1022207e41988347120e0bfc17588030f5a032c055833486630f1c1d685a101ee088c8e9882707d64a7c3ed87bd237e5cdc3f096eb03f20aac198890705fe0cd61c2874b06690fb62478df51ce10cd61388cd48663) (q (ReplayFast.packedGroup 6 0x1dbc689409780b21db4ab18271153a1db41ec80b7096a0164ab182712aba15bc6b6859d041a1d5c04b879304aa31c46818cfb022e0454573834f170e47a46554117aaba15e41388137022d04561d58d0b0b7e1044443889110a220c42569513056e0f9a082ccbb19d2318c57d409799da016604b951d012e53c402c876d020a0454b39813f03aa2bcc55c83cb035204cc25a8d5c82672bcc55c876d159e19ec36986a50baa268a08ac09729e201642cd8115099e07545838aa915ba2b9c5814115812e4b8c0998115012e08d40828149195e2ec419282ec8293398c3e791d3187640c45cb4133822a01640828097046a2c940d0876d16c20f2c59b867b0da61a942ea813316ed045604b94f1020a2ba411a8ab900b22aa43b6811515e6062c76f81a92db60bcc3ee8b0b10222b3c1b4867b2996576c36983890d360a4413082691846595a08ac1d515e62ae476f87db0f7a0972082c1051c02025a082c76d012e0f54a7880590b3608d413880b703aa12d42df8885110e474c3de8105022902de47680b7054619ec1ef41398e2e02ec4c540d9a49a523c03a8228818b06b4b6b4097812e036400280c50203248c64740c58b36025c02c817701b203cc0628f1e81b316ec04b80d9135e040206cc09700b205dc09c83ad0ede1db40be8149027e03646848c89029e0f1c3b784c31aba06a466a41498b76025c09c876f0a3a05240ae8d0882fb04e43b78097195e01640bb876d0236265c26b81690fa621a427c8101027e3424208814e8203025c09c876f0b761db40a481011a1104e604b814f0272133c28e84d9062d05760a784bd0eda04fc267849f0136405ca97867b25de08aa09cc09700b205dc2dd8ce102ba04e47238a5682731ef444380970b3604e20aec09700b205dc647815d0236157c04b851d029e1364b18415d83f2166c26b965102d21f3c3e987bd10d2221c67984f90b7e1d2c2324149812e01640bb859b080104e62df84c3029d0406080849e81b3025c2af805902ee166c28e80d9096a053c21785bf2206221c769813881b3157c28e80d9273e0e640a740bb82c205945b34097812e01640a4821b017609c40ae4149812e05220aec1d515f505263b6941504e20afc55c413d83460f6a04bc271012d0406267809b13420db4514409780b21db409e89830e02045c04b810102f9045e359811713061c2c10683d90ea2157c31a81b307820a8c958814907be5b0c3b284b2812f04f445c8096827b1db4a0a820d060601642cd8b250a622f6a09cd39f249a01d409c4133897a3572062c4bd029d025e2cd8181100d016609980970036016405dc76d13061c0413882bf15e62ae47868005030501663b680970d6655742b7857b027a47a43d3857913061c04099801b022204040e3813702fa2ec45d18bdf17b6256c5eb8bc109ae10bc208834f05e65b7c437887310ee2144433884d102a12b427c84530686031405d815d00b21daa0bec59b078e16fc6ae8885035221b466694c3198104f606f84cf1afe5acc24695170da104ce04b876d00361fec1388132826f0a3cab041339172166c2df888503022f3a04bc097027a1db43fd851d0b7603cc26c814f085e38e4870836d25f9025e09e876d0ff603cc04b876d0ff6147409e80f3029e13643d3801b191207ec0fb811b042a157c0be9561070e0e2c1cc8dc501ae04dc099833083ef338467984d708b2166c3a5882310b621bc26b83b5085e1d64b6f413d827a07dc109c76d0ff608160758c8e83ef04f400d876d0ff6322467990310fba2044421413d81d6248c15580df00361db43fd83550ede0aac2cd876d0b7632240d0975f099e1f7c3ee87990f9a075c97e807f0cf604f43698cff01ee1a9425e84b080371db43fd8213167e074c00d40cf8432033c10281f701d62ec44bc8cae85172d4c2038bb083ef2cfc07d820503ee007c13cccaf09aa3202102c219019e03ec13c953503a6081407d82792a6a135465d890b019d09e606791f5171613545b0420599e6214c5f440cf81f609c4067805d040a08d697188d2819f01740028ae9019e086613880fa819f033c02e82058b622ae20fbc10907ae133c1fe829b01c207dc358891d05b9074e0848910819f017428e8b3f019e399a0c4c05d15f5033e0cc80ce827f133c070869f03ee0d9c145814281f703ec02e80f50436074a082cedf031103ee02e80f51572041409f805d000a060c7338199167e03ea0d2c05d157104fe02e80f51571041602e827900121924733810924063ca448a806b25c6028a07dc05d01ea0024067caf316262bec1508b0e80bb53c4010c0330432017445c8033041a041414d80cf0b4233a46798ce119b61d2c07d8387004104160198219019e1684187805d1172170c44387bd110a3b042af80331192474c14d820d19e6323c92190671b5e5da41c3970f264206640aa894910010176019820d0066086408280cf00ba040625c89c280bb168418796eb0b8603dc44387bd2e6e02d409f830f0b42170c4488831253e0d3444387bd237e0554b9b80b5110a474c8de81992dd603dc019805d013607bc2ac84d902024ffc36486bd034904062d0830f0b86221c3de8033053608143d08997070e03ea02ec30f0b42170c4488831253e0d3444387bd237e0554b9b80b5110a474c8de8199006607c42ac84d9020201749ff831f0d92) (ReplayFast.packedGroup 6 0x1c068824b014e04740a883cb13b20de42ac95bb06ca168404885bf1aba05dc4428199077a05ec8e981f1044603dc0d3849e81a3023c02980070079023e04784c1000e03441258171023a029e2d0821b00a61aac2df80a711090346003837b011e130400486ab1901023e0038749000e03441258171023a18d40bf84d7011e16840fd85bf1aba22141bf91d310da2184250821e811f06a404740598b3602445d14053848a03b4004876d01a23a8457482ab00b203cc0ff83d31a722d4c260859d00a6312c6f786192cf2045405a8e95194d014e004805901e6034469c805316a5016606880091d422ba410d85a100b232648e984c9100d03ce0048bb081a300240038a688187030c507407d9cca3f2c344400981a2002403e811b022e001c01e868911121f3406880f302ca001c01e814f201a0d440a8411780fa0344004811b029e045c00385bb026632241eb803b2b1e03642698317023904ce00380d100fa00f4344888523a65124b308cf2822f001c068803d099205240bb407d8eda177c03e40ad81f2226cb03407d80121db4a78807d277e2b3c6188b9718c6305203ed4f100122cdc2ce800700fa292478f400981a2001c0048595022e00f409980f3029e0204056811d09be15440ae85b7114a3dea0aec0f3029e001c01e8081191203e47bd90350ec64d9a056c11701a204cc079814f000e00f40a88351034602b20a8c7f7197504ce08b80090b2a05441df91c70266034c147815d09c61f644a7415d8b76034424f415180120bf4003876d02ba0474734939b1bea18c4378826102a219ec1b6829728561244369415d81a2157c17e876d0a3a205c0a8c0d1022e307a09ec9f319c1045e7ed8008815b250c344400981a2001c05683dd007a05dc00489d9022e001c4ec855f000e00642dd83dd029e1364217915707ca0bec24f40ad81a2001c00489d92d2600f40bb80ad022f045c07940ad81a2001c01e855f015a33840d68ff2815b0344003803d13b2006434f814f09821364217868922ae221c44587bd109a0b04bb480b5023e0554229840f015904561db83d10536186434f85930c5e039c2408da12c860e940a8888d0a3104260848176801303440048177000e00f4084c37900a706b48ca4009800e1db408a811d00a60024084813d166d0426084818b0f7a221c3448108827b15441b4867b027904260be859d02b9014e003811d1bce06740298a27164a16845b083cb16fa2d0c5ba80fd818218fa029c0d1000e04740ce80f10aa6379c1e885bb076217941b5838b0212036c0c080530f9e474c2698239017a40243a583b12cc203f45ed82f3079a3a3c1568ab48303001c06d874b076207e4078876d03022a2c52d8a3714ee474c06383cf1d1e0bcc349881d01ee0ab415882e320123fc435686c106150426003811d1bce034454b81b3174a31ac0848c58836746543e791d317d2581c12a419d8eda154c1e885e506d60e2c09e86750cf619c413e86ad24b504f63a38745270a1bdc1ac824c822b53c409e8115000e098c554859b0b7e221440687a8822b06cc0038a2702fa1d2408a413d827a06740d9c1ad031504f60688007144e284c09e8a76812f0d3c04b41ad90ba1a220cec0d11715062e8ca8e6315b905760ae8f1e8307134c3694181800e2a2c4fd8a5a82ff001c547415d897a05720bec007142105760038a8682671654b684117898204562cd8f1e82130f2c46f40d181a203b615c83d50eda1acc9a7838b0bbe496a02dc05b01d903462dd876d000e034405bc3d913061acc72e942b0e1608fc26980b681a3129406840db89822532068c007023a1db4a0a876d13061c0460a8b971e1a3082053d1d317820604003817e812f0ea4b0f408f800e29da00dc4d32299001e00d92e3000d01f65548b0300fa2c2a02ccc81213e2ec2003c01b29e20014603801b0eda029c1a6805929e20024a9a808f166e2b3c73187d30f9a1f3c8e98161099e06740ec807f0282050c07b80d101b6126c5cb819f000d016600d94f1011e016458782ab2a6a2e1c0028cab1cc61f3c8e9809717c62f849448cd0812f08d400d408f84e2023c00d8f1303aa006c3058059161d023ea78801a80fb12f4484401b82121dbc04b80590eda045403e800901e6133c002859d0202045c33d95db06b2095400d873d0aa2053c08d84bd18c63c7c64481d31715006e084876f00b2025c08a807d0012133c3b681172bb61a6c33d86d304aa0984079800502021ba4378811b1e12318c5c5801b191101f602c8097022a04243b7876d0ab209541e2859d026632bc2f795bb10c60d940bb8c8912c609840a784bd1aba16fc0cc8885110e474c3de8223237e03dc0aa82e103e2026c047807c8293167448441338212025c3b78059022a09541a785590b7611c487241098212025c080814900090426099809700b233b40bb8149001203cc2678e630f9e474c08b8cbb213e32240db810901b627a20a4c05919da1db42ac8149099e045c1b6952f0cf600c41854149812e01646768559022e405ca97867b0136053c99092592e6504ce04b805919da04cc10981010bde03ca099c01b012e01643b68ced191204cc00480f3099e045c33d95db19761b4c34d835918c6098408d85510de21cf2099c09700b233b43b685bb0ab21e9c24f836d2a5e19ec04d88e2822f025c60f411599da))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9414c826701e5019e003805d1566033c0128af080b300cc01e80070032002402c806709aa01f40128b2480fb002411a8b2280cf002411a8b1a80b3001c00c805d0066167c0338009022e170201ec0070032002401e805918020164003805d00cf002455440598b4207ec00383b1066602542e0816702b2008c442403d800e006402e8009004203b41d8809502c22c4a011c8c923a61d2c1e786931b5e55246df8237004500ce0038019012200cc003813c8067353c7314019800e01f400c80330b3e00f42e088870f7a398c2cf80070b8222144648a1115e656346dd89d915b900f6019807d003200240038aa9144e2d8426a811d011e00242a88351079a167c00388851112474c46487cd213e1d74592870116ea245cb5a403380fa006406880908033008400380330236006414d8d6f110a232402c803d07a2019a01ec0070236030c6b78885119201646dd88870f7a0b0405a859b006600240d8803d19760f242048dbd066a1d7c1a687010cf633d4352855f0e86362c3414059800e046c6b788851192474c0198019004203941db8cd51dbe0162072c007023635bc44888310042001c37e8cf281870244072800700660edca7f80c281cb024408d8009000e2db41188b6081a300840038b13152e13044e740c38012001c5138e3d1649023e13185c480fb0084003807d0b3e1704442888711921ef4061808f2ca209da061c00900fa2d845c18009000e167c2e08885119236ec08d88890f9a221c3de8115144e05941a8900d16e901f601080910186024403e859d011d030e08d81011a1d024600480ec811f276408d8009000e170444387bd1cc65da4b2885892b1a2b6203ec021000e47d40808b0c80cf0edc9218059a9fe0612004c067011e001c075805900fa0024061930101a207041a98c80811f01f4004809080fb0344047802100ce0aac8e3805901d601f441c8c4a811f023c69c8090811f019c0758059176203441e7808f00f9034602c806701d60084657409180b20814033407d80ce01640758a6880b3008403382ab0122074c03e91c7000e242c1aa80590b3a00840038c750ad21702048c0e500fa019c068859f07920242072c07d000e019c2d0835507520bfa03ec0e507720f4407a807d021225f203ec0f501ca019c004807d000e04748088d39178103d603e83cf011e039400480f51a7228da07ac0e500ce008415591c70012296c1d783d100fa1d2c00381fb079e29dc1a882f3213e067c3ed87dd28821e2440886a50532529c1a040c38186019a072c07d0042019c15581fd000e039402f8cdb01ea33b425e85c5110a22248e987cd020a2a04b308bcf0b6e497c65d845b06a2245c3324105800e019c01082ab19b612f42e2888523a6074c3218bce81eb019c03e8007202232ea072c02100ce0aac03e859f038e001c65d8ce9020a0d440b285c1179e22240e987cd1a4e2a0203ec07d01ea008466a80e51a722fa2072c0670042001c84f91d3110a39dc67f407d804201640048cf280cf019c0028ae900ce04cc0888acb000e039403e859f00ce0d2457940e580ce04cc0888afb1596019c0998111027e04740848ab907a22bcc03e859f000e039456e83af067a48f209fc06715e601f400395691a722ae2072c07d079a04cc088800712ba276203ec0e500cf04cc033813f00fa052400380330bd6046c0a684c717b505361e480071a7a1c145e04149800e00cc8e38007006617ac08d862b0042001c5e38bd124ea3a7209fc067000e00cc2f580d080cf01f409980071c7a07ec08d800700423a4c26080f911b60dfc1e5879d110a019c22c8cc880cf48942cd88610a3e019a099c133000e017409f80fb03a62ae209fc007026601740028ae9000e04cc02e80fb027e052400291c725fe2bcc1e4859f000e0d3c12d961712665b9a0a4c007026600240c4413f800e04cc09ec05d01c904ce5088007006617ac51b811b00b21d2c2cd80070335046e003803300ba276208bc88711221ef44188e6312562db208acaa92ca22c2a080c007020104266f3828c82032624b2840f5804233ca079c007034903b60108b8a81230ea404840e580422c4a068c02117d1030e01091c7055502460038900811f001c7494059952e00866b6800700b2007c3f68005004227642cd801907761d441ec86b3272e0dc4757829b24161a7c34b95071e8a246c97789cb038a03dc190865d0d9200042e0888523a605340478efd128901666b680591762030c003809101f6017402c87ed0b421dd409f930115d220fc640409180b20244061c0590fda323a048c0911761029e003828b15d10246003832280b31dd4003805901220d544c183fb21d902463ba800700b203d40e387ed04e212946b68aa1023901666b6800704321fb402c8007041a00ca047c4c11db101f600391c7006501660038afb0bc62842029d589189500f65b08ff3198d0026003953501f5001e02c8053012204f40048101000e023c64483d703fe00f43b680a707760a6c75788571e8605dc13080bf00fa21ea053c05300b216740048101000e092c0488ec1023600f409e83790182030c0a7409180a6002402c8101000e092c0478c89007a229c01d810880fb1a1c03e40599106023c0048007176228dc1258171023a08342608059164a03945cb408f811e1304068408f80a6023c00481010b76) (q (ReplayFast.packedGroup 6 0xd7c906800b2eb2097c0c680b9142e28ec5028a3d02c235ec6f2417b86d60e34961417785e60584b4441758c4e18b436a4171859604162659258813b0a0404e4091820a06a4048416f8856037a002c0050619059e0028c0482bf00145df415d800a488a0acc00514e9055e0028d0682a300145c4414f800a1dc20a6c00518fd05260028cb8827f0014669413d800a339a09dc0051a1904de0028d10826b00145d74133800a2f32093c0051891046e0028ca4822f00146464115800a2c42085c00518a904260028acc820b00146094101800a2daa07ec5ad078e0d4c0cf896125120dccb0940fb9da23c8206fc59123d2019a06dc00519e2042408280050216338467880fd179e042466d84d101f62bec2ad8ce901be219443680db020206649958cf28217001467880fd0f4a2f3a07ec0fb15f6001465d80fd19e61c141e5810919e20b0c08540df99b633a406f84d7082219dc5b6410b8ab633a2084c0052a2a33c206fc10b000a33c406f81090b220454a8b9405094d04560028cf10b22037c246857b094d042e0028cf10b223384674952719e60404ab78cec8213336c084810b022a2a04676800b179e5b1c92684bf0a150456002810b179e0424676800b001e003467885910a0a05d49458ce9008205e409d8afb01ee06849a98cf3044a1f743cb80da8213001467885910b5e04242eb410b800a1f946784109800a155467841058aaa33b2080c00519e20404a598bce8203001426b845908c616943a58cf103f6208c437951b061a068406d8cda81fb00147ec8cf081f70014a8d8cf081eb1d4c3aa808481e703cc59480c1166503ce05e80bf17e5016e088805a81db1db411840eb870e4f9a072c69f2cf503860028d1481b7168c26b877e81a7164475940c5818a405a068c005195a01444098cd280cf006c08e855900ce00140618cf0803f006c08e9595003e563a061c01b023a156403380c30eea006c08e95630187006c08e8e0f00a6030a067c00517c9030e0028be700a202b46da882723a651245f240b7815e03ba056c00518e5029e2409458812b223c04a91a9089a462a04ac4512e7502460028b9480f308bc1634053803604742ac80670036047414d879b238e0efc10a855900a60cdc90082c901a6515403c84d30e4101e600d811d035e23d40f9802709a6364c04993f504ae1252029c01b023a471c1df855900f202440b681dd03ca00644968217045e014c24140918f360efc1f78211121a24b203cc01b023a1e6c14d83bf042a156447a809101a61834108892d03b60064900807921861b243638394812315640d780272b6e07cc2198438811f0db403ec005186d019e2d787e880bb001467e4053836a01d4adb4051800a526a00dc01b2aae008a00dc01b2a9a006c2b0920500363964028859100ce014c2f3878113b616645348c9f195e312c5d88c99079203f2029c01b1cb2014428691c5016a1e044ed8599127e29a45d88c9f0c7e3262028c01b2a9a006c72c85610b22179c3c089db0bba15e42cc84cb026e21fc028806700ba177425a805300fa023c5ef87b31999023e3a584d7011e2e8c5ed84590822030477186b8811f1ecc4f78cc680fb31945eb867f1981017628e805314ee01745438a8f151628dc38281a90a7e523c20890ac80cf006c3c089db0af215842ee84cb026e12d42c885e7197633846748a81179e336c22c81a901f25132028c01b0f02276c2bc85610bba132c09b887f0a3a136403385610f0208ec3ec851d0b2213648e280b513b615e42ee84cb026e21fc25a85990bce3964028874b00fa1ecc5cb405d950e2a3c02e8a8a80fb331c6608ccd1782116420884d703f61ae2028cbe900a2335454b807f0159019e6708ce919b60176217841122f5014e54b8c7505ce014a02cc5b30c89014e66a813517d101466e08cfe803700146568791003500f63ba80b680770db453d401b800a00f40048a9519a60d3c3d98be50bd600ec6398d0705ce12ec61b803b06da006a01ec00500123454a6c8033800a0ea42d38cd31e1a05bc38087f8805b00140934023800a1942010c0051959007e1c392108033001454a4009800a33c2003c387045900160038019003e00141dd829b00ba046c2cd802303fe0f5c7a18eaf114e098490582e300e6042c0198009004202d4b9b80db2b09008614d83bb082a00b41634009806600840048019000a046c01e84c1093100f600c80070012001402e8a268067008400c8023000e007c453800500ba046c2cd91cd0621008600480190046001c00f88a7000a017408d859b004200f44bb8032807b00640028021239a33ca011c023000e006400291cd00ba046c01e8bcf146e05342648bd6807b0064002811b000e01748e6956919765e8453b4023800e0064002805d239a008447f8a9680330144033823500a2001c07d806700a600f40fc805d003200845d88caf15d2312c2d083b300b20aa4105815f02ae008c6c3406780a2019c00c8025000e033c65540678032001c028805d0012029c03380190409019e0038051003201745744059800e27d2029c0e10c31014601e80590032001c029805080b30064010800704f22762028c01914d100f600c800916a500ce0048021000e342454b81eb00a100660038019007a00cc3a5859f00b207e41d885c1110a221c3de8e6300ce0f341799505103a) (ReplayFast.packedGroup 6 0x38650391e481a310d430085ff01a103760ef88bb146903469268015002e36e2067c195000901ce2bb863300e503260d0819f182103162bd85d8818733dc5eb9489150d02b6a808053aaae014a04dc42723ae1092038c8a3268d014633d84aa807b09040788fd2805b155c0f64021a65601c49da40118266045c08096db0279002604d8011022a01f4aa7802d02220024061815100a204fc1e280cf004200f407081b1018a02b41738ddd02fe055c09d855f019204dc0768816818b03841eb867b06da04fc091829b1b1616a4068876d018a04dc168855f02760174b28962f298903461d4818104620754380813704b22732067c02d004219ec1b6813f0222033c1e592e30012030c02883a902a200f407090cd0f6616b41738137015a1564062876d1d4a060479f899b03aa055c380827502760a7c4af40c58ab219ec1b6803b0e8a4e1437483371e12093437b813a81370064008811500fa0314a9782bb0cf6405c1b6809b133a034403d865f2ece37140f9843d044d034602e944512b1031600c8011022a01f4a97867b202e026c06284cf24b20ca402e40b381d60b72018c11705ce049a012c14905ce042a008c033002204fc00480cf004a0064011802101a204dc2db835d07ae3bdc0048353004600841d483d700621db40ea80dd015a02cc90540dd8032008c01083a90eda3afc41687bb05ce0372018c00906a6006401880ad05ce040caa0403180fa039401886a50cf6060a018c07d0b6e00240118021075219ec07284d3020e1a7401887ee81cb039447e410780ba0f5c6c5867b01c216a400c815709a659f474395db0d3a217c0a8826f01ea24c43df82510dbe5a4446c873d05d2195405a94170241040e41687bb01bb04b402e40d181a235b407040d185e60d4c382901113a64b5c3e0876d101e1a9417387bd00fa02b41eb942b1b160a6c0ae813902ae51ac0a84025806600440678025027e04dc02e800906a62cfc26c80e10e0a10bc00090e10e4e440a012c011004a033a019c7830065025690981868023025400880338bbe01f2008c0950436071c01980db027e0d4c0cf801101a201f41b184a506fa260c09b81bf0a7e0174217909c81a3036c09f80e101a2348c3ee87970fb61ef40cf83530436127c33d836301ba040c08381370c7a429409d82f12bf5041e1b1867b214656ecaf8813b020e1cfc3a3853702620174224909c820f19ec4338851020d040e1b1867b10ce21440e381bf2b7657c4081813b020f1ba437c8261049a1b4c343805d096a133caf5815682071cfc29d874681bb04fc1a981c702a2574c842813b037e1bec47940d19a46474c4138353078a0fa44c883ab02a202b414e807c802300cc06d8021027e02540688757020603740a7801082070d4c0b2813b032e04dc7a096be81bb235444988d711620084179819f06a60f1406e87cb101e07444bf83410c96226206ec02107520bcc1a9880922b60c2430f80dd2ac604da06ec353017a5afc38186ea81a3036c01083a9027e0bcc1a983c503f603840d88d2301a21f6c8e9813710121e2441382eb020605540b0816502a204ec2ca95e5041e1ba41c080ac8067025409f83cb033e002400c802306a6008401980e11a461f6c8e987bd104e36d405680dd02ae51ac0a883bf020605540b283ef0b2a04ea081c5ad2f39037607085ad238e054402e8161010257b2019c0090042558c0198136812b086c3b68783012a03740a4815902be00b4420814c81bb1db4004802300420ea40d340958f061db40e380db027e067c3ba80e112c203f4ab49441074e0eb41d483ab04d204dc3528151004202b4add95f101ba0a74648920105c20b3433886610d92545c081810708da017421b80a3012900460d383a90756008400880ac8387195c21c41af838600120d6d709035a06bc7d441dda112072482a419d833a1a2c66241d9832213fca5841c38322070a0eac6a50d66232c07040b38eda16dc011802104d20f5c059413987ae0efc128877904dd02ce7888e34806f0a9c01b80b2817704e405d8b4883a702fcadf87d510aa11cc23a840f0d0e18da0e2d3390bb107068b2916d08863e520dbc67b014906ce338867501e9030605f80c1168506c63a580e0835f11147dd41ad88a20b4a0d3c5ab107d06260c488f11b062742073ce3f01cd069684781c920b50676345819f17b1066e60d8353181d065682c8f7b039242320c5d253285a005c00581f303da0d940ca418991e20624226843f1f5506267d0844722f906163bb94d283030f243d5404980b23a2404c804882ff0d3c17982f510160abc04b417d89be139c0c9417b9a4a3e3a0bccf8f22ae11248ae41778a4616cc2c8861d02f215fc6d3415bae0e2652098c5ad079e56cc11040bd86aa059481240b982c259ac0bb40738aee3d8c0e7904a806f277405e8b7e8007000c01b80b900e61e1c00c4073871a532a01bc0370006345c10081fd0406009cb439758808f132c36a400382f608040ff8002806f05ec10081ff00e6000e01b81070bc2000c0238503000a579c073cdcf1a6a07246f84073871a0f441f880ff0d0e05ec1cf838d02fa246cbb882c90262501c0ad807300ea5474bb880e701fe1a1c1cf838d059208040fe85852cbe4fac132818d1e06183c0bf84fb13c505fe6eb8de91a5e1e5436d417d81fe1a1c0bd820103fa))) (q (ReplayFast.packedGroup 6 0x158401c4091a1f6442c0bc9126807300e408881e903c60164048855902390246088802302ce02448424011869e004201cc1110ab20474049924d025a1584088802300ce07a40f181e700b2071c82a908921c215642af811d007243bc08d910f07ca040409e8169022d00e698e9445221642dc1828039026a06a4932411b804607a40f3855f0e564154870910b060a13d408d40d99ef6047c7f24059841e00241eb958f02ca044408e8561240a016406c811101e203cc0968fe080b31e042b085dd240a0f5cac78059053604c4108815b13320742108c5b30aba09246e9865b1e32074436492592de9083e00483d72b1e016404c8fd90ac21e0433d836d0ce60b42106cf630a4a3dda105c07f0cf60a5ca22820b21ea05ec882420b8306066487741459fc2060c7f3410b97de04b40854113825a3ea2054c47908c1015e0a28057022602a2104c5f508710816005842883f743a47bf81cd212107e67da91af0306465a0fbd0a122de14948bb4109810204220f8c591003653ac08e41ed838e02940408f5282bb1ab40ae40eb81d648d20f2c6ad0d62098420c8a2483bf176436185d6811f023c0f081e903ca545490281de83d724b4a7541d183a2446a0efc781038a4e7c08e90070e361c944e481d5a236269c0e841d3808a026a0e8d10302f243ca0e2d4eb038315c4496949f1d0506c605f80f9097604a43da87b723a61ef41048f1c835b16bc2a289750ae217620d5c58d2d1903162b980c4807b115401e41a788ae00f20ccc44f0079065e262803c832b12dc01e4189889a00f20c3c44b0079060e224803c8303111c01e417f888a00f20bdc443007905e6220803c82ef10fc01e416f88a200f209fc13f233900de4ee80368263492409840718c8201c20b6c29b07c102ee05d871682b751640ad416b82da05da0b2c11102dd037e08880de80cf044403341618a7a05aa0afc627254903d607a846882bb03d44e5415986aa0d4c5fc41578d4e2b0a0a8c591251601048e1414f807a05ec9378178829b511402e41498e1a139209fd0b30a4a46da09dc5af03890206040803c827312fc01e4037806e31aa072c05d28ea1b4a070c0e101c904de5f9813385ce306a067c1ed019d028e00780170145041e083803c82634bbc9b582dc825b10bc01e40bb838e02ea065c0cb17dd042e73c810b1fea0ad480e410b85660adc8a14107838255ec7c8844722c5040e0d6803c81fb05d421440f792b200f2061d4b3001101760c4803c80935ccc01e4047882200f6023805d1932030c01e80491cc62dd2061d4f116050176a6a805c807b547402e8785007a177c5fe40bd8a861d1201ec7cf23a60174a788cc1160600f42098fd917ae348c67f403da9e22c0c1a8804916ea05841d882fd00ba33e40c88efb19f6022467b94f1160601743c3804916ea155430594ed19fe2a1c69180bf007a2f5a04bc3cb2911011e0238cda80c71e04265956a8093011c66d836100b9011e0238cff1fb20172023c09723a6209c05e8a8700c631941e48db5069a025c3f088d10fbe1eec0248bd70b5a30a433d805d0f0202f4543806318ca0b9c1e480f91e0a33dc26580471b221a6c35282610ec24e142b68cc0812f01245eb80bd2cc22a1a024cc2900ba02f4543806318ca0b9c1e480c31b6a0d346608353012e2c0c64c85610091030e02e80bd150e018c63282e7105a1eec3d28cf71e0a03dc7444063817a01740318c9901862f5c614824f06c619ec9e0829700da259402c809e818716b403180fd19321db408580bd00ba33040618b75015a471c5818cf706a6067c69181070fbe12ec07c84590e9e04743cc84af085a56ec35286a91851030e10d80bd079201741d68c2909de030a07ec12d17ae03f48f68b75017a0f2402e8cc112c255a4581811d0ac216bc78c80c281fb04b45eb8063193201740568b031982040c07e412d83fe018c64c8c2907ae0a2205cc36f1ee5025634f804680c7025408583dd00ba02f403180df16ea04b45eb8781017104b604a810b07ba017405e806301be2dd466080bd00ba0d3c2a58907133604744138cf90ac2133205cc05d1ba633044ab8cf8812b042c1ee805d017a018c06f8b750eda158404a8bd71ba6330467c8f090dd200ec6144095821659841ee876d0216017405e806301be2dd43ed87bd28d604dc67b4063812a02e45eb85ad1606018c5ba810b238e33dca2480f90fbe1e64b3e87590bda330205cc06316ea025408583c9017209b441391d32cc22f5a05cd1c70009018e04a80b9075202f402e8bd71606018c1aa899b19f102e604a805d0eda04dc1d480bd0792030a04ac3a9021602f41e4805d025a1db4581813116ea058409c8cf7017e330405c80950266090c374811d1852155433d873d0e1a0cdc25d845903a6093209cc05d026f132c34f883682671c141c941318a1a0172096c0bd00ba2c0c0968b75198208c4294811c825b0f247a7410b817a2a1a031c3c904da209c46483550b5a214c6df806313a902f605e957100b902f602e9515025a01741e4855b026233ec67c8b03017a353408587db16ea47b44b9413197ae52cc02e412daa360172093c5551301018e0cc870100c60472085cc991c1206ac67b8cfb1bb633e2083c3cf1a9a474c4138db518ca1f744088c9919821ff4081c269278230a2076c5712f19039650d80c11699) (q (ReplayFast.packedGroup 6 0x4aac26d9321031a3d4c7f08fd3028a05ec0e493a724da421a00cc7e30066132ca7880050f0e035c2c883b92982006490b92af07ee0554b50834d078652acb698a92818f02d40638003876e00cc3c3821b01ae4edc90086bd0005034e0699782818f00cc26580d7016a524c5458a27018e296a09bcfd90011035e2688008819b3dcc39d8f7a81870a6c48982dc815b422403ed08f02f2421a00fd57d12510066a6a8018800f01f43d280c300fa02b42d98591003e05ac94583ef01ae033420b8006826b5b8c52040c3800a030c03e8081022204d469c80231ee1030e0618a4a826b04d403585f32b064a2a09ac5b3274208b403483872b3904be09790f0826704cc8a84095812a4622099cf8d02f64552098c76d0ba21fd2097cf7902f64402092c4d12a3e04bc43f8d031a16048e023819521e1047e33d809682370d4c60841199eea061c7be41159ec205fc7ae410b822a042c0c481871f3104568b28f95033245ca085cf9102de459a084c18921e9041685881892155040e02390f081db1cec5b240d980924d3406c40e581ca05dc0c08fa481cb3ebc0c4918081b346d48cf81831f79034e0c2873d13922b4c3b440cb9f0a43fc0bd910e806300c47bc40bda1fe44640bb910e812f025c05e90f502ee441205ec18702fe43ba05cc56f0ae202f2059d0e121be05e487340afa2e645940bc916c812f44048788179222502567dc817b2335000e1e8829b076e4b6488a963500065b1c90082c7131e09ea049cb13022a54e40024075a2ba454c0bc915680cb30841738bf480c7412481485252085008e0088075015e018c00280811ee6008c0cb80648047008c0088063000a02040578ce1012626ec4908b3280cb004403a806500c600140408f788127024c618402380220dbc011807500ca40b40318005012a164404090c31ef2034cab781970a6a06747b14095a70e1ce43d140238022044401140938022044404a80238126008c1b7409580ea00440318005010202bc05c855b00ea00440318005010202bc7cb86fb05fa156c27680632de601940088063000a020403a8fb1032e04cc04b406580ea004403180050126019404a836f1842156cb7986fb09da0bf404082e7012f3f047c3861f048e1fac92b88b5113a1bbc2f486d70cce3f0c3928fba812b0044049836f00ca018c0028081015e01d4618809505ce1e047c283e3124202cc616809708462fd2059c2fd0e761c9c39985cd00023e047be861304d6227492b82471ede0c6492c831d01660fbc59940958022024c618836f00c6001404080750222025408e84d90196029c21192592e0e042a065c12d1f36011c60d409580ca00446188063000a020403a8555012a056c04b8c1a812b020409b8097014e4964b8380ca812702bc0088063000a020403a8f7280cb018c08884d280c702bc03a80110222018c08480230171018e03a84cb205a018ca3a8781011222ca031c0630222022408e8075012a132c81687810126019405780df00ea40b43a987810d0e03fc057801106de0bdc37980d90da6017416a82db1e5e3d0c18d8fd5074e039460e8ac318163bec59740e585ce30c41038bed1df62af206cc73b0e4a03b4373406580ea132c088902d0f021b543d296c700ca239c0319728812b01d4265902d015e004406c836f0f02022404a863901bd03663c080d881bf438487181811ee5036626597a50d4a02543278075205a004408880890d3a047406c80811a6a0b6c0ae40d995823f644538ad10baa2ab2057c011015e2b0c03a800901b2004408880df0aaa047404080af00ca16cc0df83831ec5024e538849d012501962c7806481bf0364902800881b3004403a80d9000a02047bd40d9802200140cd8081015e02ac004834d00ea156cb968c1d0167011c7ba40af802202ac004811105ce0f940578005157a2b047ec8089114e2b4408e9569155902be1f2800900ea02043c08f848157055c0ac815718160d445fd409381ca1b4c0ba826080eb044405280118022024c03a8059022247fc8e7409381260046008807501b1025e0238f9e8127044402c91ff00220024a7880df00ea024c04b80b3038602ba04bc11100b247fc03a80970d7a046408891ff1b26279a04bc11100b247fc1658d930155024e088809323fe040a049c4cb01263f6404b4093820a132c08882cb01264d3208ccdc9070e48d2081c11109224f5c036817101670b8426580f300c102be49e81d08157279c14d80b2812f04445c680ab165e302c60d9481012d02ae173893f040e5c04a448bf280eb0024a7880df00b2044405787b90012132c00480110bba02bc0888011023202ac05780590222004408c92c900ea1cdc0814119807e4fd2057c00929e2037c0088111015e00fc05092051da1045e81f904302f2411a057c0af002204647bd4101825a0472057c00929e2037c00881111eae049482284cb1da202bc81f819902f6411c9299042815f50e446185f52496411c0c19042802353c4008401b80360472008c561002102a67d181771f59019e8c3919902f63eda01cc0af015100c6889819921e1009614a829725de0532008c011020200e41b6969f0ab2157c32c867b02464bbc214820b1eea3df40bc8f768023016408881010046019c01c803106da5a7c2ac855f25de0474105802500223dca080c56100f9024eb6396c88073) (ReplayFast.packedGroup 6 0x28402081ef0086071c0ed851b0a82225485d905922360c0494887eb1036431c0fb800083b7055c88140a182ae01e4050407182ba055c03c80710b6a4f5a038d44502ae01e410590b700e2055c03c820b011e4382038c15f02ae01e4105910502ae01e4022808f275a185c0ab80790416076c9eb806d211201c4862420b808a4f72103c71d0a9107de19c835683e3055c0f5c143022106ae02390f2803307ac26f81db0355002600c8008826304c400440d381a60022092c125001100b6016800883bf077c00441d383a600220e0c1c1001107160e28008835b06b400441ebaf1e00220f4c1eb0011079e7418008835706ac004415182a20022093c127001102260448008818b0314004413b8276002204dc09b001107660ec800883c73fa400441d790fe00220d9c9db001106c6302800883531e8c00441938e9a00220c8c7a5001100be0178008831f092400441859e3200220bece89001105d6717800880c3018400441739ba600220b8d491001105aea66800882d352ac0044167a96a00220b2d28b001105762d7800882b7171c00441598a9e00220abc5570011054e2aa8008829b163400441458b66002209ec4cb001104462ee800881eb176c00440e98bb20022071c5d3001103662e680088183164400440a78b1e002204ec561001102362ad800880f71e140044079aa2a002203bc07700f23edc0c38fc480f306640c491b080ef463c7d1816f230d01a60bf81831f6d014e004857d0aea00ac2ec85870746160c098402b80a601a403c802b001215842ad81910aaa132c0d984d1134e4e7c2c48deb1bbe05e46f1402b801201e403480530ac2156c0c8802b074204442658005090e0b1c6e8807702c501e600480790ac2132c00280811a6d01e6004806900a615842ad819109a216246e84077818235ca034c00900a600ac1ce832f09a200242b0855b2c76002490f8555099606cca1e807880a700241d08575042e0fbc02995571c1205cc2aa80a7099606cc268807700d258ccb558079a49a03da03bc0092aae02947168d3703323902034c36305de23ea02ac0550011014e004855b001215d41f785d301ae07c43578555249a00242ba8217014e0e5c1f785d301ae07c4357921f07ee014c07b405589960012029c755073a160c39d818f015601e2028c00900be1db48974039801216441df83ef0012540401c80530fc60dbc004950100a600e43f180ab0012540401c83bf00a601a4ace805500a20a6c03b80e925de023432980f680f33b346a1817b1d9101de004850d00aa5404029806925d600e408e805125de4d8c0fb4069a38e0024a808053000a0024a80805302b21abc3f1803900a20dbc03680770ab6051202ac009077e16441f7800900a254040298055001601ec03b86af02fa153c7414055801218ec01c8051002e139c0a3808d001216bc32e865f0a9900e61df803900d200243c0867b066e1c3402a824c80d3002401c805104e60944a808053077e14342c8806907de00242d7923901c501a60048555007300248e2800900a200e4286950100a606fc8e3800504ea09cc12883bf053608bc0348079028a0a0c4a4813c80f300247ec8275013a0a140ad406984e60a6c03c84e905f201a490f815280f309d41378ea704fe01540048261049a174c367406989d20be4373968b0e560b5ca15867b0e665ac201cc009238e3f6413a827304a2540402983bf053616440fe871515a61e0433d86070ea61b8c97783a505ae50ac6c88687013e03642e38217007203d2028c0090a52471c004850d2a02014c0df807900a201a4002814d0012540402980050a1a1f8c08e8051034606841c18ba706aa43920a6c0e51ed501e6004950100a61f8c1b7805100d201e2071c17d0a8d01e61df829b238e252400485290cf613640244051801201a43f1950100a60efc286859100a2174c8e3821707de038c2ad92e5032601e41b787270e661cec12982932d220b1412640798012155408e800500f25a74055407980f20ddc842407981023dca028c00905360564074855b2a02014c357855500d20efc26c805d0e461cbc33d80510c225a4403c40e98012156c1df814d009e03a44a940698012540402980a500120944034950100a60efc2c8809f07de002400b82512a02014c2e7406980120efca80829b0a1a164410b960f05ba0f64004850d2a020efc2c882172c1e0b840ae81571d4e0a1c03441578012279c35d85dc80d300240ae83bf0b22085c071950100a6055c04f80690cf626a40ad415d8012540402980a482b700243c082d082af00240ab950100a616bc0ac804102fa23820acc009077e54220abc0092a02014c1df850d0b223984abf414d8012156c167414581ca3dea0a1c781001104f6916804882533dec881817b21e503e609690ae80b7011402d40e5a1ca073484640e189ae1ec2063d6d9249502560728094816b4b8c525405b8096050a01bd63b243d00662ab81c48007006407c800280675324170838b05024eda001d01f0066132ca7880050032020409b84b50006227c09487b523a6031c1e5821c8007407c01984cb29e2001400c8081026e035c05a8003006e1a4c3ee87cd00b6067ca8e80e106a2075a063cb630362332200cc0330f0e533c06387e30066006403080d7099603c43c392af29e2001410d83d107ee0e2ca6482df2d8e)))) (q (q (ReplayFast.packedGroup 6 0x5c01e801502a6001c04e800500420234a6e819d0082086c0128076808304740d0837717be065c081403f8056014201ec437000d00de0a9800723f24e7404e800525c2023406080d92c7602642bb80831dd100560a980152ee6001a00bc0c9000d0056003802102a6023400a810502b603640158df101a100560038153273d001e00a8007004207bc00b87350e46005404e80050042054c0468037007a011c01f804d023a019c03f806d033e0104b1d867b26ad01061d68041012a072c83a83e520c902568a48921067e332a036c0210e6a054c08e8067013a02342e48285128203b4424887d0179019e083809507ca04ca026c08d03422f7c0708b24807f011c01b8017013a001401f87350042054c719867b023645aa023c153009a023468580471a05013604e8005011a06840d1803f03ee2f7a01fc01725c2008404e8005002a1c8c39a8037007e041c04a8067039a0f94292813301063e9a01fc017013a00f4391872f000e4b84046867b0146078caf480010722149410f80ab21c100f600b8735002a02740028153011a06a401f81a117be00f40238bda807b005c39a8015035202740028153007e06845ed80210e46054c01f804d02aa1cd40d4808d03422f7c26b866309f221ac426803d00fe06540d3404d808214948b181cb20dd01068b481cb20e500f60838067039a149401e403f824a047201bc01500424b840a9808d006e337c0918ce4806f02749708005034632ea00bc0150042025a00ac007013a0014010803f01ee02cc00a8179039602b200ac0d7013a0294046921f006e010400a801700da1abc05d8150807f035c9708153023a038c003809d000a008439186c10cf606c405281fb019600043ac812d21c238e467940078042054c04e808d007e035c08e80a9015e051c07b86c10d8e19ec08681bd000e4a3402681da81774f0407740af815e02740108005007e02a406b81c9039e04047bb40af804200fc05480f721be43840bd80cc8153038c06b8153013a505c052800d002607fc05480af24fa1a04a1540af805603640ad80e302a602340b081308153027406b81b6807f027401080db007e047c052403f81b6054c3cf80db013a001401092e1011a02a40578735281e00fc0768165017a02ec0b190e108d638cc0bb90e2817b41b4834817720d502a606d80fd21a60084970809d011a025c82b8735281e00fc05e80ed02ca02a207ec0db00424b8404e808d012e087439a940f007e02f4076816507ca02ec82a817720a500fe01f867b2629036e010805d0e6a025408392e101b60504010812e81b704cc1f280da81530f9405d40838cf6066c0cb813480e706241bb40218452054c04e808d0152052c0108083027a00144d38072810700ac06c815b002610a421285f908ee020a010c0a902b6054c04e808d00420484b944021813a02a40ad8153024202a406c80e302a60274046842923be109439f847715a6363499580212d9502a604e81530152051407e8121a406358a07ec08d044a02a206fc04b009e0592054c115011a5114970809d0152057c99880ed0cf602ac06f40a9845608b404e811501fa012c022804f01525b1c0908a1081fb050c04680fc845b054c04e8013011a5ca4113422b811a016c0a180fc84530234a228153013a259c0ff81bf071a0e6c1938df11b9e385449b8e22822b054c04681148193054cbb940778216041403b80c906762e3a10cc4f504790726829905502f63d6a0c4c12d01023dda0bfc1851ef902a6054817f1dd207240e78181213905fe05481891dd2072c7b6817f1ecd02a6054821920f6060483e41618dba058439f4219815208640b7907680d301a48d88fc503024692113c15303ce023404e9203037e08960c8842483cf10dc04b410583ce04140cc816f21510426018816f021102de0a681fd2692251c2c5804b016d088e7be817f1eed085e1128217044606047e34225a366466c0c18fb8844705fc10b41899f2a3e4c0bf8f98830f051407a40af830e02ba099c0d7031204ca10ec0d721a643440bb90ce843701bc10d4187843a05dc0c391708443437c0bb90e0843f0cac19683bb1bf1009606b8024843b459c0bf91628437035c9ce8205a71e1b4a0c4c20502ee06247c542059f1206048a7414b805603640ad943d009e1424240847708fa04c42fc82050296055c275410182a60402102c04f0296470cba34115a49a10d42fa8204815304547af406980d23eb40b7919880cf019c0548189030245fa10cc18302fe3d7a10bd1a702de3eba10acab9042a2c3a0cfcaa7033e2d7a10ac5d515e5084e0a6815b09fa04c2108d32108720a4a107c533026105e60bc905a84170b6414940c3a642030a0bcd05502f2414a104c15d029a137c09842079ef6446c0cc90f283b704b40ed41318262162c074802b871e00aa0f7d08b03de42220cfc1a3033e2c8a0fbc047177107be0bb908681cf039c00241e79ed23d940c38f6c838b004c06741859ef6060c88141418272065454540d582ba05344524099a73a18e40a040718a1e07d200cc15d02ae061406a80710132055c21384250412006206ac07101aa0db40ab8143038a1d142a081d083b743bc88490d1216e441c33e868c81ab19ec03840a1810a098406a4071814201c40ab815d00d601bc0f3857101d2081c0e840a1811e055c8728157011e) (q (ReplayFast.packedGroup 6 0xd2005c00b03fa004c09e800701ae037c0eb89b9084e00e42fb800d001e140400d815d0412007493d8170803b0e3c1c380d7027a03040b681fd03be162c05882e28037004c005813d001a037c9d3801a801f037c04d81650a5a033a006c13d03ae035c015815b287a13f405b400b802604f40078687269a11fc07f800d00161a04109400f81ae001c09e92590026001400f8021001e1094213814d011a17dc00d815d013605a43b6805f003a063476380f1004e25ec0f68a3a80371f0c00d400f80260004005c04f0016003c003813d0376033a010c13d000e1b2c9378087274e02340b481c4803f19ec009813d24b223dc10880010037061488d4019800e035c05286c10049004e00380d709b602940e180010cf6007c00c801b0026008c04f806b0041008e00380d709b60294000867b003e00640e1801b00264c44010c1c1005d004e00380d709b6070c010813d000a04740d08023013e23a402180131fae42646af90b2804701ac07c4019800e035c0528143000204dc09e8491134e011400c8427285617e456981e48043001c09e800501ae01d40228019013e0474035875a803f001c06b80a50cf6000426d81c3026e04f4010801f00ea011400c8427013e04740358ad31a35008600380d7014a19ec0a1800109b6070c09e848703a24964248942b0596005a00fc0d7003e2e8c06b8a3705ce2f3a00fc0c1000e029414d8039077e0d8c12788fb1b46007a00dc0010cf6045a00cc9a702b20352004c6010ef60522003c001000e035c004811d000e008c09e801b274e003406b926f031e002c087867b0d820064045401b804653c433d90d5000e008c36086c70012035c00d813d005203ec01680290012001c06b801b027a03ec01197730d821b1c545803123fe0082018c007027a035c54580290012006c07d80230d821b1c0c7817d07ae24f41f9920b12f606ac52c402d80b201948ff80ea8053002401197730251008e0048143004600a43a2874729ba01c402440298046002400380d7023a050c00d813d069a0dac1b2836d00520124a6e8193086a1cf430085f50dfe05cc0188a2b147e28f44098a4c8053008c004800701ae04740a1801b027a1f0c014802d01a61092016c73d24b20db41b2800b0096013c9b1812d005a468489f90792296184c4878602805b41ec8a0901b23460c1c5ff8a3d017e2caa014c7c324b2035c0e3871b0a1e18c423d88c3084e05cc01496c71152018c09f8ffd005a060c29c402d84663ea483c901900ae42ba011c08f0286001c09e874700460114a85402380124e7c0e840198ca60b82004c15d0286059c00481430112055c03c801908f600ec52540198032050c0ab816b004600b40f9402382ae008c00c8049028606d401e40198046055c00c842d03a1008e0f8814302ae057433886750d8e008c44a80c5006b5abc050402382ba050c0d9815700461c940c5813a8047055c87281f129e21b0436386750ce219ec004815700f2008cadd8085054a07cc51181f4804723ac5204011828619ec3a2843d0092496414b400980460024044814302ae05740b3816b002200ec33d836d08f602e421e8048802300440a1816b02ba059c0118009036a055c01a8037007b492c21e86010bea02e41b28126806f008c0ae81570286059c044814e806b055c0a1815d02ce06cc044818b029d008e004815d028602240ab80790032078446e842d02d6044406292e103a65abc3628035004600dc33a86c7014100de2168074806b10b433d81d08013050c004815703e6050c0164031984224fc018402d86ca05740d9815702ce06b40f4802d0e26031a018cc2d166e2e5c46f8c06804f03cc5224021825a40bc7f0846f220d005e09e80dd00c100560008110800f07ac000c15300420004003873b0e72005400b806f04090056003873b002a008600080070e721cec046803100420454111818102de4412010c001000e1cec08a808d0e7200c404e802101261c9c03482170eb207e40a99445004e2b3c10588c70429008604680070e761ce400080210063201436a40218002001c39c873b00421b52013c001000e1cec11340218002001c39d8227011a545c00597070002054c02d908b032204749268072802f00c40848118802b025c000c153013a02340ad80d9005600049cf813d249a002c068820303fa0804073963b004d000606b80070e760274000801501ee259c0a54015800e027404680a506c6005a000c0070e4e000406b87330e76054c04e808d002a00840528287023a04f44d3809102f21b5c01a852500f900d685b821921dd008600a80070e4e000406b873b02a6027408e820d00aa07740c181a4802b035c003873b02a60274046802101ee03640ad9203037e10a421281ff0bf211dc1074007800e04f400a4025850a136c170402182a600d200bc6af243d005600380150e6a054cbb987230e5e029c01092e1013a03d42bc88e70cf629b496680ab0442438a00ac021002a017421b8105007e054c010801500ba4bbc14a809d0042005400b80310272281200bc1530042005404e808d004a079c567803f020900560108153273e025a003c02102a602740028007007a005400b80d9006e4e7c01fc10b039a04647bc4017800e054c9cf801702b600fc01e8015000e02740028153011a034471181cd1a69005e0a181870286) (ReplayFast.packedGroup 3 0x50c001814502ce05ac006813d0012003c009812b0d9a06e421e96b9249602e4a3c83132169004e00181451ac5003e001814528ea5d549bf400d871e014a005c0010d96031400586c70019002e000800701ae0474bb9867b014a044a001c007027a001406b800b00f6407c001801300020064040800f014a136c24380330d7a485400b400f87a2003c14d83b701862524024400f81e2003a00cc00b01ae02d2009c0010016000c80f813d01ae1b1c360801b016a001c00280810032004a00dc7b925b203c2009d215001f03747aa400b8002002c009800f0d825e6c094400f8002081a006c15d00021b04bcd86750ce2))) (q (ReplayFast.packedGroup 2 0x3140ec81af0b12033c007873108f641fc0cc9070801f050c525867b20fe1cf40c1843d20f1002e0008003028605d2004c001027a002c004800f273e1f0c103400f827a035c004811d001600040018145001e05340a180e8801f07540894009801600040018145027a050c0b3800903aa0004005817f0013) (q (ReplayFast.packedGroup 1 0x406b813d0012000c0038005010201fc00580e50022292a005c08106c6292a001c003028a00340058007027a0014004808100fe07fc06b814302ce) (ReplayFast.packedGroup 0 0x143002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39702 : (runProg 6 (evenMask 217) (s39702,get4 s39702 0) p39702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h87 h88 h91 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z6964 u44 44),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4733,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5345 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,Z3741,(R (R Z7293 u16 16) u80 80),Z159⟩,⟨Z1023,(R (R Z4857 u62 62) u126 126),Z1023,Z1023⟩,⟨Z1963,(R (R (R Z5596 u62 62) u91 91) u126 126),Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R Z6402 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4055,(R (R Z7453 u16 16) u80 80),Z328⟩,⟨Z1321,(R Z5015 u100 100),Z1321,Z1321⟩,⟨Z2171,(R (R Z5800 u62 62) u126 126),Z2171,Z2171⟩,⟨Z2999,(R Z6574 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z500,(R Z4330 u100 100),Z7740,Z500⟩,⟨(R u29 Z1477 29),Z5172,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6060,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z6790 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7009 u44 44),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R Z4758 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1756,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3799,(R Z7346 u44 44),(R Z190 u100 100)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4910,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1990 39),Z5624,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2779,Z6436,Z2779,Z2779⟩⟩,⟨⟨Z366,Z4124,(R (R (R Z7472 u16 16) u44 44) u80 80),Z366⟩,⟨Z1350,Z5064,Z1350,Z1350⟩,⟨Z2205,Z5923,Z2205,Z2205⟩,⟨(R u124 Z3085 124),Z6610,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z519,(R (R (R Z4505 u62 62) u91 91) u126 126),(R Z7779 u44 44),Z519⟩,⟨(R u93 Z1497 93),Z5213,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7137,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4788 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1821,(R Z5433 u100 100),Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z3861,(R (R Z7410 u16 16) u80 80),Z263⟩,⟨Z1128,(R (R Z4940 u20 20) u91 91),Z1128,Z1128⟩,⟨(R u39 Z2039 39),(R (R (R (R Z5670 u62 62) u91 91) u100 100) u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2872 120),(R Z6476 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4188,Z7533,(R (R Z404 u80 80) u88 88)⟩,⟨Z1381,Z5093,Z1381,Z1381⟩,⟨Z2235,(R Z5982 u88 88),Z2235,Z2235⟩,⟨(R u124 Z3101 124),Z6660,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4563 u100 100),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R Z1552 u126 126),(R (R (R Z5256 u62 62) u91 91) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6140,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3413,(R Z6866 u44 44),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R (R Z7201 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z931,Z4827,Z931,Z931⟩,⟨(R Z1920 u103 103),Z5463,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,Z6360,Z2626,Z2626⟩⟩,⟨⟨Z289,Z3983,(R (R Z7435 u16 16) u80 80),Z289⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4979 u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5723 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),Z6540,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,(R (R Z4248 u62 62) u126 126),(R (R Z7671 u44 44) u88 88),Z471⟩,⟨Z1453,(R (R (R Z5136 u62 62) u91 91) u126 126),Z1453,Z1453⟩,⟨(R u124 Z2287 124),Z6016,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3237,Z6758,Z3237,Z3237⟩⟩,⟨⟨Z599,(R (R Z4667 u62 62) u126 126),Z599,Z599⟩,⟨Z1617,(R (R Z5301 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,(R (R Z6937 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z6974 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4738,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5351 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3760,(R (R Z7298 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1030,(R Z4867 u100 100),Z1030,Z1030⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨Z2753,Z6412,Z2753,Z2753⟩⟩,⟨⟨(R u87 Z334 87),(R Z4076 u91 91),(R (R Z7457 u16 16) u80 80),(R u87 Z334 87)⟩,⟨Z1328,Z5028,Z1328,Z1328⟩,⟨Z2177,(R (R Z5816 u62 62) u126 126),Z2177,Z2177⟩,⟨(R Z3023 u60 60),Z6580,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4362 u62 62) u126 126),Z7747,Z504⟩,⟨(R u93 Z1485 93),(R (R Z5185 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6068,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z6819 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7061 u44 44),Z35⟩,⟨(R Z771 u80 80),Z4767,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2552 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,Z7354,(R u1 Z195 1)⟩,⟨Z1096,(R (R Z4919 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u39 Z1996 39),Z5637,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2804 39),Z6444,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4144 u91 91),(R (R Z7477 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1355,(R Z5073 u20 20),Z1355,Z1355⟩,⟨(R Z2211 u44 44),Z5954,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3089 124),Z6618,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z531,(R Z4511 u91 91),(R Z7797 u44 44),Z531⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6108,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3359,(R Z6849 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R Z7156 u44 44),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),(R Z4794 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z268,Z3880,(R (R Z7421 u16 16) u80 80),Z268⟩,⟨(R Z1143 u88 88),(R Z4945 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,(R Z5679 u91 91),Z2048,Z2048⟩,⟨(R u120 Z2880 120),Z6496,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,Z7578,(R u65 Z440 65)⟩,⟨Z1385,Z5116,Z1385,Z1385⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3105,Z6680,Z3105,Z3105⟩⟩,⟨⟨Z567,(R (R (R Z4583 u62 62) u100 100) u126 126),Z567,Z567⟩,⟨(R u29 Z1557 29),Z5261,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2467,Z6156,Z2467,Z2467⟩,⟨Z3432,(R (R Z6886 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7238,(R u65 Z115 65)⟩,⟨Z936,(R (R Z4836 u62 62) u126 126),Z936,Z936⟩,⟨Z1936,(R (R Z5479 u62 62) u126 126),Z1936,Z1936⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6374 u44 44),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z293,(R Z4012 u100 100),(R (R Z7440 u16 16) u80 80),Z293⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R Z4989 u62 62) u126 126),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨(R u109 Z2128 109),(R (R Z5736 u62 62) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z6546,Z2946,Z2946⟩⟩,⟨⟨Z478,(R Z4264 u20 20),Z7695,Z478⟩,⟨(R u124 Z1457 124),Z5142,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),Z6030,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,Z6771,Z3261,Z3261⟩⟩,⟨⟨Z611,(R (R Z4687 u62 62) u126 126),Z611,Z611⟩,⟨(R Z1629 u16 16),(R (R Z5312 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2496 49),Z6210,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,(R (R Z6941 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,Z6987,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),(R (R Z4749 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,(R (R Z5357 u20 20) u91 91),Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z3764,(R (R Z7303 u16 16) u80 80),Z173⟩,⟨(R Z1037 u88 88),Z4888,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1974,Z5607,Z1974,Z1974⟩,⟨(R (R Z2758 u56 56) u62 62),Z6420,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z353,Z4088,(R (R (R Z7461 u16 16) u44 44) u80 80),Z353⟩,⟨Z1336,(R (R Z5049 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2183,(R (R Z5855 u62 62) u126 126),Z2183,Z2183⟩,⟨(R u124 Z3031 124),Z6590,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z508,Z4443,Z7758,Z508⟩,⟨(R u93 Z1489 93),(R Z5197 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R Z6076 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z6829,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R (R Z7073 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z776,(R Z4772 u91 91),Z776,Z776⟩,⟨Z1789,(R (R (R Z5401 u20 20) u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,Z7371,(R u65 Z233 65)⟩,⟨Z1102,Z4924,Z1102,Z1102⟩,⟨(R u39 Z2002 39),(R (R Z5653 u91 91) u100 100),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6456 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z380,Z4156,(R (R Z7484 u16 16) u80 80),Z380⟩,⟨Z1359,(R (R Z5078 u20 20) u100 100),Z1359,Z1359⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨(R u124 Z3093 124),(R Z6632 u44 44),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z543,Z4528,Z7806,Z543⟩,⟨(R u29 Z1506 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),Z6116,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3378,(R Z6856 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R (R Z7191 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z921,(R Z4801 u91 91),Z921,Z921⟩,⟨Z1837,(R Z5445 u91 91),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,Z3885,(R (R (R Z7425 u16 16) u80 80) u88 88),Z277⟩,⟨(R Z1147 u88 88),(R Z4951 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2076 120),(R (R (R Z5696 u62 62) u91 91) u126 126),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6508 u44 44),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4219,(R Z7644 u88 88),(R u65 Z452 65)⟩,⟨Z1416,Z5121,Z1416,Z1416⟩,⟨(R u124 Z2271 124),(R Z6002 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4600,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5267,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨Z2475,(R (R Z6176 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3452,Z6896,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R Z7250 u44 44),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),(R Z4840 u91 91),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1945 u46 46),(R (R Z5497 u62 62) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6383,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z297,Z4028,(R (R Z7445 u16 16) u80 80),Z297⟩,⟨Z1254,(R Z4996 u91 91),Z1254,Z1254⟩,⟨Z2145,(R (R Z5745 u62 62) u126 126),Z2145,Z2145⟩,⟨(R u124 Z2975 124),Z6554,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,(R (R Z4276 u20 20) u100 100),Z7699,Z489⟩,⟨(R u29 Z1468 29),(R Z5148 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z6043 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z615,(R (R Z4701 u62 62) u126 126),Z615,Z615⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5317 u20 20) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2503 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3498,(R Z6947 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R Z7002 u44 44),(R u65 Z26 65)⟩,⟨Z722,Z4753,Z722,Z722⟩,⟨Z1735,(R (R Z5363 u20 20) u100 100),Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3774,(R Z7313 u44 44),Z181⟩,⟨Z1042,Z4904,Z1042,Z1042⟩,⟨(R u39 Z1983 39),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2770,Z6428,Z2770,Z2770⟩⟩,⟨⟨Z359,(R (R Z4114 u62 62) u126 126),(R (R Z7467 u16 16) u80 80),Z359⟩,⟨Z1344,Z5060,Z1344,Z1344⟩,⟨Z2187,Z5886,Z2187,Z2187⟩,⟨(R u124 Z3081 124),(R Z6602 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z512,(R Z4470 u91 91),Z7774,Z512⟩,⟨(R u93 Z1493 93),(R Z5207 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6082,Z2382,Z2382⟩,⟨Z3335,Z6833,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R (R Z7080 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4783,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5411 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2575,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z256,Z3850,(R (R Z7403 u16 16) u80 80),Z256⟩,⟨Z1114,(R (R Z4935 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u39 Z2032 39),(R Z5658 u91 91),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2867 120),(R Z6464 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4182 u62 62) u126 126),(R (R Z7488 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1369,(R Z5087 u20 20),Z1369,Z1369⟩,⟨Z2224,Z5974,Z2224,Z2224⟩,⟨(R u124 Z3097 124),(R Z6648 u44 44),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z556,Z4550,Z556,Z556⟩,⟨(R u93 Z1529 93),(R Z5249 u91 91),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z6130,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3394,Z6862,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z91 1)⟩,⟨Z926,Z4806,Z926,Z926⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5453 u91 91),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3889,(R (R (R Z7429 u16 16) u80 80) u88 88),Z285⟩,⟨(R u87 Z1193 87),Z4959,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z2089 45),(R Z5711 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2907 49),Z6528,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z465,Z4235,(R Z7655 u88 88),Z465⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5128 u91 91) u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2278 124),Z6008,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3216,(R Z6741 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4619,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5279,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R Z2484 u80 80),Z6184,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3460,(R (R Z6932 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7258 u44 44),(R u65 Z129 65)⟩,⟨(R Z986 u91 91),(R Z4848 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1954,(R Z5589 u91 91),Z1954,Z1954⟩,⟨(R u124 Z2669 124),Z6390,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u39 Z309 39),Z4046,(R (R Z7449 u16 16) u80 80),(R u39 Z309 39)⟩,⟨(R u93 Z1299 93),Z5005,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R (R Z5772 u62 62) u100 100) u126 126),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z2987 124),Z6564,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z496,(R (R (R Z4308 u20 20) u62 62) u126 126),Z7733,Z496⟩,⟨(R u29 Z1472 29),Z5158,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6050,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3297 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4729 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5340 u20 20) u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6242,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R Z6952 u44 44),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z6966,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4734,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5346 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6258,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3756,(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z162 u20 20)⟩,⟨Z1024,Z4858,Z1024,Z1024⟩,⟨Z1965,(R Z5597 u91 91),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z6404 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4056,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u87 Z329 87)⟩,⟨Z1322,(R (R (R Z5019 u62 62) u100 100) u126 126),Z1322,Z1322⟩,⟨Z2173,(R (R Z5805 u62 62) u126 126),Z2173,Z2173⟩,⟨Z3015,(R Z6576 u44 44),Z3015,Z3015⟩⟩,⟨⟨Z501,(R Z4332 u100 100),(R Z7741 u44 44),Z501⟩,⟨(R u29 Z1478 29),(R (R Z5176 u62 62) u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7016 u44 44),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4759,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1759 u100 100),(R (R Z5373 u20 20) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2549 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3800,Z7347,(R Z191 u100 100)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4911 u100 100),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1993 39),Z5632,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2785 u126 126),Z6438,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z369,(R Z4126 u20 20),(R (R (R Z7473 u16 16) u44 44) u80 80),Z369⟩,⟨Z1351,Z5067,Z1351,Z1351⟩,⟨Z2207,Z5935,Z2207,Z2207⟩,⟨(R u124 Z3086 124),Z6612,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z522,(R (R (R Z4506 u62 62) u91 91) u126 126),Z7784,Z522⟩,⟨(R u93 Z1498 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6094,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3353,Z6846,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R Z7138 u44 44),(R u65 Z64 65)⟩,⟨Z883,(R (R Z4789 u20 20) u100 100),Z883,Z883⟩,⟨Z1822,Z5434,Z1822,Z1822⟩,⟨(R u49 Z2586 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z264,Z3866,(R (R (R Z7411 u16 16) u80 80) u88 88),Z264⟩,⟨Z1139,(R Z4941 u20 20),Z1139,Z1139⟩,⟨Z2041,(R (R Z5671 u91 91) u100 100),Z2041,Z2041⟩,⟨(R u120 Z2874 120),(R Z6478 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4192 u20 20),Z7534,(R (R Z405 u80 80) u88 88)⟩,⟨Z1382,(R (R Z5100 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2236,Z5988,Z2236,Z2236⟩,⟨(R u124 Z3102 124),Z6662,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4564 u100 100),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1553,(R Z5257 u91 91),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u46 46),(R Z6142 u44 44),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3417,(R Z6867 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R Z7203 u88 88),(R u1 Z102 1)⟩,⟨Z932,(R Z4828 u100 100),Z932,Z932⟩,⟨Z1924,(R Z5464 u100 100),Z1924,Z1924⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨Z290,(R Z3986 u20 20),(R (R Z7436 u16 16) u80 80),Z290⟩,⟨(R (R u87 Z1198 87) u88 88),Z4980,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 Z2116 109),Z5724,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R Z6541 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4251,Z7688,Z472⟩,⟨(R u124 Z1454 124),(R Z5137 u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2290 u100 100),Z6020,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3258,(R (R Z6764 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z600,(R (R Z4668 u62 62) u126 126),Z600,Z600⟩,⟨Z1621,Z5302,Z1621,Z1621⟩,⟨(R u49 Z2491 49),Z6200,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,(R (R Z6938 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R (R Z6975 u44 44) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4739 u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5352 u20 20) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3761,(R (R Z7299 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1031,(R (R Z4874 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨(R (R Z2755 u56 56) u62 62),Z6414,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z4080,(R (R Z7458 u16 16) u80 80),(R u87 Z340 87)⟩,⟨Z1329,(R (R Z5040 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2178,(R (R Z5841 u62 62) u126 126),Z2178,Z2178⟩,⟨(R u124 Z3026 124),Z6582,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z505,(R (R Z4363 u62 62) u126 126),(R Z7748 u44 44),Z505⟩,⟨(R u93 Z1486 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z6820 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z7068 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),(R Z4768 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1763,(R (R Z5381 u20 20) u100 100),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,Z7356,(R u1 Z200 1)⟩,⟨Z1098,Z4920,Z1098,Z1098⟩,⟨(R u39 Z1998 39),(R (R Z5641 u62 62) u126 126),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2815 120),Z6448,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4148,(R (R Z7478 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1356,(R Z5075 u20 20),Z1356,Z1356⟩,⟨(R Z2212 u44 44),Z5956,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3090 124),Z6620,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z536,(R Z4516 u100 100),(R Z7800 u44 44),Z536⟩,⟨(R u29 Z1502 29),(R Z5237 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6110 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3372,Z6850,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R (R Z7173 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),(R (R (R Z4797 u20 20) u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1830,(R (R Z5441 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z270,Z3881,(R (R Z7422 u16 16) u80 80),Z270⟩,⟨(R Z1144 u88 88),(R Z4946 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2070 120),(R Z5687 u91 91),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2883 120),Z6498,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4207 u91 91),(R Z7598 u44 44),(R u65 Z441 65)⟩,⟨Z1386,(R Z5117 u100 100),Z1386,Z1386⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6692,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z568,(R (R (R Z4584 u62 62) u100 100) u126 126),Z568,Z568⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,Z6170,Z2469,Z2469⟩,⟨Z3433,Z6891,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,Z7239,(R u65 Z116 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4837,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1937,Z5480,Z1937,Z1937⟩,⟨(R (R Z2652 u20 20) u60 60),Z6378,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z294,Z4016,(R (R Z7442 u16 16) u80 80),Z294⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),Z4990,(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2133,Z5737,Z2133,Z2133⟩,⟨(R (R Z2967 u60 60) u62 62),Z6548,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z483,(R (R Z4265 u20 20) u91 91),Z7696,Z483⟩,⟨(R u124 Z1458 124),Z5143,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6034,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,(R Z6772 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4688 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1630 u16 16),(R Z5314 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2497 49),Z6212,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,(R (R Z6944 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z6991,(R u65 Z23 65)⟩,⟨(R Z719 u80 80),Z4750,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1729,(R (R Z5358 u20 20) u91 91),Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3765,(R (R Z7304 u16 16) u80 80),Z175⟩,⟨(R Z1038 u88 88),(R (R Z4892 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R Z5608 u100 100),Z1975,Z1975⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6422 u44 44),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z354,Z4095,(R (R Z7462 u16 16) u80 80),Z354⟩,⟨Z1337,(R (R Z5056 u62 62) u126 126),Z1337,Z1337⟩,⟨Z2184,(R (R Z5862 u62 62) u126 126),Z2184,Z2184⟩,⟨(R u124 Z3033 124),Z6592,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z509,(R (R Z4462 u62 62) u126 126),(R Z7769 u44 44),Z509⟩,⟨(R u93 Z1490 93),(R Z5199 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6078,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z6830,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R (R Z7074 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1811,(R (R (R Z5406 u20 20) u62 62) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3845,(R Z7377 u44 44),Z244⟩,⟨Z1107,(R Z4925 u91 91),Z1107,Z1107⟩,⟨(R u39 Z2003 39),(R Z5654 u91 91),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z6458 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z383,Z4163,(R (R Z7485 u16 16) u80 80),Z383⟩,⟨Z1363,(R Z5079 u20 20),Z1363,Z1363⟩,⟨Z2219,Z5968,Z2219,Z2219⟩,⟨(R u124 Z3094 124),(R Z6636 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z545,(R (R Z4546 u62 62) u126 126),Z7807,Z545⟩,⟨(R u29 Z1508 29),Z5246,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6118,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R (R Z7192 u16 16) u80 80),Z88⟩,⟨Z922,Z4802,Z922,Z922⟩,⟨(R Z1840 u44 44),(R Z5447 u91 91),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2605 113),(R (R Z6346 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3886,(R (R (R Z7426 u16 16) u80 80) u88 88),Z281⟩,⟨(R u87 Z1186 87),Z4953,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z5700 u62 62) u91 91) u126 126),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6512,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z455,Z4227,(R (R Z7645 u44 44) u88 88),Z455⟩,⟨Z1419,(R (R Z5125 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2272,(R Z6003 u44 44),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4614 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),(R Z5268 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,Z6178,Z2478,Z2478⟩,⟨Z3454,(R (R Z6902 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z7255,(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R Z4842 u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1946 u46 46),(R (R Z5501 u62 62) u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2663 124),Z6384,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z298,(R (R Z4042 u62 62) u126 126),(R (R (R Z7446 u16 16) u44 44) u80 80),Z298⟩,⟨(R u29 Z1255 29),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,(R (R Z5752 u62 62) u126 126),Z2146,Z2146⟩,⟨(R u124 Z2976 124),Z6558,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z491,(R Z4292 u20 20),Z7706,Z491⟩,⟨(R u29 Z1469 29),(R Z5150 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z6782 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4702 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5318 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z6948,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,Z7003,(R u65 Z27 65)⟩,⟨Z724,Z4755,Z724,Z724⟩,⟨Z1736,(R Z5364 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z184,Z3793,(R (R Z7336 u44 44) u88 88),Z184⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4905 u20 20),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u39 Z1984 39),Z5618,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2772 120),Z6430,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z360,(R (R Z4115 u62 62) u126 126),(R (R (R Z7468 u16 16) u44 44) u80 80),Z360⟩,⟨Z1345,(R Z5061 u91 91),Z1345,Z1345⟩,⟨Z2188,(R (R Z5894 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3082 124),(R Z6604 u44 44),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z513,(R (R Z4475 u91 91) u100 100),Z7775,Z513⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,Z6839,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z7081 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4784 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1815 u100 100),(R (R (R Z5417 u20 20) u62 62) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2576 49),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z257,Z3852,(R (R (R Z7404 u16 16) u44 44) u80 80),Z257⟩,⟨Z1118,Z4936,Z1118,Z1118⟩,⟨(R u39 Z2034 39),(R (R (R Z5661 u62 62) u91 91) u126 126),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2868 120),(R Z6470 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4183 u62 62) u126 126),(R Z7503 u88 88),(R Z401 u80 80)⟩,⟨Z1370,Z5089,Z1370,Z1370⟩,⟨Z2225,Z5976,Z2225,Z2225⟩,⟨(R u124 Z3098 124),Z6654,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4551,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1531 93),(R Z5251 u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3395,(R Z6863 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R (R Z7196 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z927,(R (R Z4811 u62 62) u126 126),Z927,Z927⟩,⟨(R u109 Z1905 109),Z5457,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R Z6354 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3970,(R (R (R Z7432 u16 16) u80 80) u88 88),Z286⟩,⟨(R u87 Z1194 87),Z4960,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2090 45),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),Z6534,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,(R (R Z4245 u62 62) u126 126),(R (R Z7660 u44 44) u88 88),Z466⟩,⟨Z1450,(R Z5129 u91 91),Z1450,Z1450⟩,⟨(R u124 Z2280 124),Z6010,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3232,(R (R Z6749 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨Z593,Z4620,Z593,Z593⟩,⟨(R u93 Z1595 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2485 u80 80),Z6192,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3462,(R (R Z6933 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7259,(R u65 Z130 65)⟩,⟨Z1017,(R Z4849 u100 100),Z1017,Z1017⟩,⟨Z1956,(R Z5591 u91 91),Z1956,Z1956⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6392,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4047,(R (R Z7450 u16 16) u80 80),(R u39 Z315 39)⟩,⟨(R Z1304 u91 91),(R (R Z5010 u62 62) u126 126),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z5777 u62 62) u100 100) u126 126),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z2988 124),Z6568,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z497,Z4318,(R Z7734 u44 44),Z497⟩,⟨(R u29 Z1473 29),Z5159,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6054 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3298 120),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4730 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5341 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z6954,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R Z6971 u88 88),(R u1 Z12 1)⟩,⟨Z671,(R Z4735 u20 20),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5347 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6260,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z163,Z3758,(R (R Z7296 u16 16) u80 80),Z163⟩,⟨Z1025,(R Z4859 u100 100),Z1025,Z1025⟩,⟨Z1966,(R Z5598 u100 100),Z1966,Z1966⟩,⟨Z2731,Z6408,Z2731,Z2731⟩⟩,⟨⟨Z331,(R Z4060 u20 20),(R (R Z7455 u16 16) u80 80),Z331⟩,⟨Z1323,(R Z5020 u100 100),Z1323,Z1323⟩,⟨Z2175,Z5806,Z2175,Z2175⟩,⟨Z3018,Z6578,Z3018,Z3018⟩⟩,⟨⟨Z502,Z4334,Z7742,Z502⟩,⟨(R u29 Z1483 29),Z5177,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6064,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3309 124),(R (R Z6792 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7017 u44 44),(R u65 Z32 65)⟩,⟨Z750,Z4761,Z750,Z750⟩,⟨(R Z1760 u100 100),(R (R Z5375 u20 20) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2550 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3811,Z7351,(R Z192 u100 100)⟩,⟨(R u93 Z1088 93),Z4912,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1994 39),Z5633,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩⟩,⟨⟨Z372,(R Z4128 u20 20),(R (R Z7475 u16 16) u80 80),Z372⟩,⟨Z1353,(R (R Z5071 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2209,Z5939,Z2209,Z2209⟩,⟨(R u124 Z3087 124),Z6614,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z524,(R (R (R Z4507 u62 62) u91 91) u126 126),Z7785,Z524⟩,⟨(R u93 Z1499 93),Z5221,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6102,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,Z6847,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z7145 u44 44),(R u65 Z65 65)⟩,⟨(R Z904 u20 20),(R Z4790 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1824,Z5436,Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z6331 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z266,Z3868,(R (R Z7414 u16 16) u80 80),Z266⟩,⟨Z1140,(R (R Z4942 u20 20) u100 100),Z1140,Z1140⟩,⟨Z2043,(R Z5674 u91 91),Z2043,Z2043⟩,⟨(R u120 Z2877 120),(R Z6484 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4196,(R Z7547 u44 44),(R u1 Z408 1)⟩,⟨Z1383,Z5101,Z1383,Z1383⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u124 Z3103 124),Z6666,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4568 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1554 29),(R Z5258 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z6146,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3427,Z6872,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,(R Z7228 u88 88),(R u1 Z103 1)⟩,⟨Z933,Z4829,Z933,Z933⟩,⟨Z1925,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1925,Z1925⟩,⟨(R (R Z2649 u56 56) u60 60),Z6366,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z291,Z3991,(R (R (R Z7437 u16 16) u44 44) u80 80),Z291⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4981 u100 100),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 Z2121 109),Z5732,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R Z6542 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z475,(R Z4254 u20 20),Z7689,Z475⟩,⟨(R u124 Z1455 124),(R Z5138 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2302 45),Z6022,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3259,Z6769,Z3259,Z3259⟩⟩,⟨⟨Z605,Z4672,Z605,Z605⟩,⟨Z1624,(R (R Z5305 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2493 49),Z6202,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6983,(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4742,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5353 u20 20) u91 91) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6276,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3762,(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z167 u20 20)⟩,⟨Z1035,Z4875,Z1035,Z1035⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R (R Z2756 u56 56) u62 62),Z6416,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4083 u100 100),(R (R Z7459 u16 16) u80 80),(R u87 Z343 87)⟩,⟨Z1330,Z5041,Z1330,Z1330⟩,⟨Z2180,(R (R Z5845 u62 62) u126 126),Z2180,Z2180⟩,⟨(R u124 Z3028 124),Z6584,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R (R Z4364 u62 62) u126 126),(R Z7750 u44 44),Z506⟩,⟨(R u93 Z1487 93),(R Z5193 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z6072,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R Z6821 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4769,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,(R (R (R Z5388 u20 20) u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7360,(R u65 Z221 65)⟩,⟨Z1099,(R Z4921 u20 20),Z1099,Z1099⟩,⟨(R u39 Z1999 39),(R (R Z5645 u62 62) u126 126),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6452 u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4151 u100 100),(R (R Z7481 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1357,(R (R Z5076 u20 20) u91 91),Z1357,Z1357⟩,⟨(R Z2214 u44 44),Z5958,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3091 124),Z6626,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z539,Z4520,(R Z7802 u44 44),Z539⟩,⟨(R u29 Z1503 29),Z5238,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2398 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,Z6854,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7180,(R u65 Z69 65)⟩,⟨Z908,(R Z4798 u20 20),Z908,Z908⟩,⟨Z1831,Z5442,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3882,(R (R (R Z7423 u16 16) u80 80) u88 88),Z275⟩,⟨(R Z1145 u88 88),(R Z4947 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2071,(R (R (R Z5691 u62 62) u91 91) u126 126),Z2071,Z2071⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6500,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4208 u91 91),(R Z7635 u88 88),(R u65 Z446 65)⟩,⟨Z1413,Z5118,Z1413,Z1413⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6694,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z573,(R Z4587 u100 100),Z573,Z573⟩,⟨(R u29 Z1566 29),Z5263,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2472,Z6172,Z2472,Z2472⟩,⟨Z3434,Z6892,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7240,(R u65 Z117 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4838 u91 91),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1940,(R (R Z5492 u62 62) u126 126),Z1940,Z1940⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6380,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z295,Z4023,(R (R Z7443 u16 16) u80 80),Z295⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R Z4991 u91 91),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2136,(R (R Z5741 u62 62) u126 126),Z2136,Z2136⟩,⟨(R (R Z2968 u60 60) u62 62),Z6550,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z486,(R (R Z4268 u20 20) u91 91),Z7697,Z486⟩,⟨(R u124 Z1459 124),(R (R Z5146 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6038,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3264,Z6773,Z3264,Z3264⟩⟩,⟨⟨(R Z613 u80 80),Z4691,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z5315 u20 20) u91 91),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2500 49),Z6224,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3495,(R (R Z6945 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z6994 u44 44),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z4751,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1730,(R (R (R (R Z5361 u20 20) u62 62) u91 91) u126 126),Z1730,Z1730⟩,⟨(R u49 Z2525 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3767,(R (R Z7305 u16 16) u80 80),Z178⟩,⟨(R Z1040 u88 88),(R (R Z4896 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,(R Z5610 u100 100),Z1976,Z1976⟩,⟨(R u120 Z2763 120),(R Z6424 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z356,Z4099,(R (R Z7464 u16 16) u80 80),Z356⟩,⟨Z1341,(R Z5057 u20 20),Z1341,Z1341⟩,⟨Z2185,(R (R Z5868 u62 62) u126 126),Z2185,Z2185⟩,⟨(R Z3051 u91 91),Z6594,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z510,(R (R Z4463 u62 62) u126 126),Z7770,Z510⟩,⟨(R u93 Z1491 93),(R Z5203 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6080,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,Z6831,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4775,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5407 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3847,(R (R (R Z7399 u16 16) u80 80) u88 88),Z247⟩,⟨Z1108,Z4926,Z1108,Z1108⟩,⟨Z2030,(R Z5656 u91 91),Z2030,Z2030⟩,⟨(R u87 Z2828 87),(R Z6460 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4167,(R (R Z7486 u16 16) u80 80),Z386⟩,⟨Z1364,(R Z5081 u20 20),Z1364,Z1364⟩,⟨Z2220,(R (R Z5970 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3095 124),(R Z6638 u44 44),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z547,(R (R Z4547 u62 62) u126 126),(R Z7818 u44 44),Z547⟩,⟨(R u93 Z1527 93),(R Z5247 u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),(R Z6122 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3392,Z6859,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7193 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z923,(R Z4803 u100 100),Z923,Z923⟩,⟨(R Z1842 u44 44),(R Z5449 u91 91),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2612 113),(R (R Z6348 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3887,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z282⟩,⟨(R u87 Z1190 87),(R Z4954 u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,(R (R (R Z5707 u62 62) u91 91) u126 126),Z2083,Z2083⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6520,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z459,Z4231,(R Z7652 u88 88),Z459⟩,⟨Z1425,Z5126,Z1425,Z1425⟩,⟨(R u124 Z2274 124),(R Z6004 u44 44),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6724 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4615 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1583 93),(R Z5271 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2482,Z6180,Z2482,Z2482⟩,⟨Z3455,(R Z6905 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7256,(R u65 Z127 65)⟩,⟨(R u87 Z969 87),(R Z4844 u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1948 u46 46),(R (R Z5508 u62 62) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6386,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z299,(R (R Z4043 u62 62) u126 126),(R (R Z7447 u16 16) u80 80),Z299⟩,⟨(R u93 Z1286 93),(R Z5001 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5754 u100 100),Z2156,Z2156⟩,⟨Z2982,Z6560,Z2982,Z2982⟩⟩,⟨⟨Z492,(R (R (R Z4306 u20 20) u62 62) u126 126),Z7711,Z492⟩,⟨(R u29 Z1470 29),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4703 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5325 u20 20) u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3501,Z6950,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,Z7004,(R u65 Z28 65)⟩,⟨(R Z745 u16 16),(R Z4756 u91 91),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1737,(R Z5366 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z3794,Z7344,Z188⟩,⟨(R u93 Z1076 93),Z4906,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1987 39),Z5619,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2773 120),Z6432,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z363,(R (R Z4116 u62 62) u126 126),(R (R (R Z7469 u16 16) u44 44) u80 80),Z363⟩,⟨Z1347,Z5062,Z1347,Z1347⟩,⟨Z2189,Z5899,Z2189,Z2189⟩,⟨(R u124 Z3083 124),Z6606,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z517,(R Z4487 u91 91),(R Z7776 u44 44),Z517⟩,⟨(R u93 Z1495 93),(R Z5210 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6086,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3339,Z6840,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R (R Z7111 u44 44) u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4786 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5431 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z261,Z3854,(R (R Z7406 u16 16) u80 80),Z261⟩,⟨Z1121,(R Z4937 u20 20),Z1121,Z1121⟩,⟨(R u39 Z2035 39),(R Z5662 u91 91),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2869 120),(R Z6472 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4184 u62 62) u126 126),(R (R Z7505 u44 44) u88 88),(R Z402 u88 88)⟩,⟨Z1376,(R Z5090 u91 91),Z1376,Z1376⟩,⟨Z2231,Z5978,Z2231,Z2231⟩,⟨(R u124 Z3099 124),Z6656,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z560,(R Z4553 u100 100),Z560,Z560⟩,⟨(R u93 Z1532 93),(R Z5252 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2456 u44 44) u46 46),Z6136,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3397,(R Z6864 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R (R Z7197 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z929,Z4812,Z929,Z929⟩,⟨(R u109 Z1906 109),Z5458,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R Z6356 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3976,(R (R (R Z7433 u16 16) u80 80) u88 88),Z287⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4964 u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2107,Z5718,Z2107,Z2107⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z469,(R (R Z4246 u62 62) u126 126),(R (R Z7667 u44 44) u88 88),Z469⟩,⟨Z1451,(R Z5131 u91 91),Z1451,Z1451⟩,⟨Z2281,Z6012,Z2281,Z2281⟩,⟨Z3234,Z6755,Z3234,Z3234⟩⟩,⟨⟨Z594,Z4651,Z594,Z594⟩,⟨Z1606,Z5284,Z1606,Z1606⟩,⟨(R Z2486 u80 80),Z6194,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3463,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3737,Z7266,Z139⟩,⟨Z1018,Z4850,Z1018,Z1018⟩,⟨Z1961,(R Z5592 u91 91),Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6394,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z318 39),Z4051,(R (R Z7451 u16 16) u80 80),(R u39 Z318 39)⟩,⟨Z1307,Z5011,Z1307,Z1307⟩,⟨Z2164,(R (R (R Z5781 u62 62) u100 100) u126 126),Z2164,Z2164⟩,⟨Z2992,Z6570,Z2992,Z2992⟩⟩,⟨⟨Z498,Z4326,Z7735,Z498⟩,⟨(R u29 Z1475 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z6056 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3299 120),(R (R Z6787 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4731 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1659,(R (R Z5342 u20 20) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,Z6961,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z6973 u88 88),(R u1 Z15 1)⟩,⟨(R Z692 u16 16),Z4736,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6262,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3759,(R (R Z7297 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1029,(R (R (R Z4866 u62 62) u100 100) u126 126),Z1029,Z1029⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z332 87),(R Z4075 u91 91),(R (R Z7456 u16 16) u80 80),(R u87 Z332 87)⟩,⟨Z1327,(R (R Z5027 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2176,(R (R Z5809 u62 62) u126 126),Z2176,Z2176⟩,⟨(R Z3020 u60 60),Z6579,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z503,Z4336,Z7746,Z503⟩,⟨(R u93 Z1484 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3310 120),(R Z6799 u44 44),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7053 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z768,(R (R Z4766 u62 62) u126 126),Z768,Z768⟩,⟨(R Z1761 u100 100),(R (R Z5376 u20 20) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2551 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3813,Z7352,(R Z193 u100 100)⟩,⟨Z1095,Z4915,Z1095,Z1095⟩,⟨(R u39 Z1995 39),(R (R Z5636 u62 62) u126 126),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u39 Z2801 39),Z6442,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4143 u91 91),(R (R Z7476 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1354,Z5072,Z1354,Z1354⟩,⟨(R Z2210 u44 44),Z5942,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3088 124),Z6616,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z525,(R (R (R Z4508 u62 62) u91 91) u126 126),Z7786,Z525⟩,⟨Z1500,(R Z5235 u91 91),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6106,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,Z6848,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z7152 u44 44),(R u65 Z66 65)⟩,⟨(R Z905 u20 20),(R Z4792 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1825,Z5437,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z267,Z3875,(R (R (R Z7416 u16 16) u44 44) u80 80),Z267⟩,⟨(R Z1142 u88 88),(R Z4943 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2045,(R (R (R Z5678 u62 62) u91 91) u126 126),Z2045,Z2045⟩,⟨(R u120 Z2878 120),Z6494,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4203,(R Z7550 u44 44),(R u65 Z434 65)⟩,⟨Z1384,(R Z5115 u91 91),Z1384,Z1384⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨(R u124 Z3104 124),Z6676,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z565,(R (R (R Z4582 u62 62) u100 100) u126 126),Z565,Z565⟩,⟨(R u29 Z1556 29),Z5259,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2466,Z6154,Z2466,Z2466⟩,⟨Z3430,Z6873,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R Z7233 u88 88),(R u1 Z104 1)⟩,⟨Z934,Z4831,Z934,Z934⟩,⟨Z1931,Z5474,Z1931,Z1931⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6368,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z292,(R Z4011 u100 100),(R (R Z7438 u16 16) u80 80),Z292⟩,⟨Z1215,Z4985,Z1215,Z1215⟩,⟨(R u109 Z2122 109),Z5733,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z6544 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z476,(R Z4256 u20 20),Z7691,Z476⟩,⟨Z1456,Z5141,Z1456,Z1456⟩,⟨(R u45 Z2303 45),Z6024,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3260,Z6770,Z3260,Z3260⟩⟩,⟨⟨Z606,(R (R Z4686 u62 62) u126 126),Z606,Z606⟩,⟨(R Z1627 u16 16),Z5306,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),(R Z6206 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R (R Z6940 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z6984,(R u65 Z21 65)⟩,⟨Z714,Z4744,Z714,Z714⟩,⟨Z1712,(R (R Z5354 u20 20) u91 91),Z1712,Z1712⟩,⟨Z2522,Z6280,Z2522,Z2522⟩⟩,⟨⟨Z172,Z3763,(R (R Z7301 u16 16) u80 80),Z172⟩,⟨(R Z1036 u88 88),(R (R Z4887 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,(R (R Z5606 u62 62) u126 126),Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6418,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4084 u100 100),(R (R Z7460 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1335,(R (R Z5045 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2182,(R (R Z5852 u62 62) u126 126),Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z6586,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z507,Z4442,Z7757,Z507⟩,⟨(R u93 Z1488 93),(R (R Z5196 u20 20) u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),(R Z6074 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R (R Z6822 u44 44) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R (R Z7072 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4771,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u39 Z1770 39),(R Z5389 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R Z7363 u44 44),(R u65 Z227 65)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨(R u39 Z2001 39),(R (R Z5652 u62 62) u126 126),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2818 120),(R Z6454 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4152 u100 100),(R (R Z7482 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1358,(R Z5077 u20 20),Z1358,Z1358⟩,⟨Z2215,Z5962,Z2215,Z2215⟩,⟨(R u124 Z3092 124),(R Z6630 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z542,Z4527,Z7804,Z542⟩,⟨(R u29 Z1505 29),Z5242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6114,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,Z6855,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z920,Z4800,Z920,Z920⟩,⟨Z1834,(R Z5443 u91 91),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3883,(R (R (R Z7424 u16 16) u80 80) u88 88),Z276⟩,⟨Z1146,(R (R (R Z4950 u20 20) u62 62) u126 126),Z1146,Z1146⟩,⟨(R u120 Z2072 120),(R Z5692 u91 91),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6502,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4215 u100 100),(R Z7643 u88 88),(R u65 Z447 65)⟩,⟨Z1414,Z5120,Z1414,Z1414⟩,⟨Z2269,Z6000,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6696,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨(R u29 Z1569 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2473,(R (R Z6174 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3451,(R Z6894 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,Z7248,(R u65 Z118 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4839 u91 91) u100 100),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6382,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z296,Z4027,(R (R Z7444 u16 16) u80 80),Z296⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4993 u91 91),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2144,Z5742,Z2144,Z2144⟩,⟨(R Z2970 u60 60),Z6552,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z488,(R (R Z4274 u20 20) u100 100),(R Z7698 u44 44),Z488⟩,⟨(R Z1460 u91 91),Z5147,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2313 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3274,(R (R Z6779 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R Z614 u80 80),Z4692,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1632 u16 16),(R Z5316 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2502 49),Z6228,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3496,Z6946,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,Z6996,(R u65 Z25 65)⟩,⟨(R Z721 u80 80),(R Z4752 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1734,(R (R Z5362 u20 20) u91 91),Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z179,Z3773,(R (R Z7306 u16 16) u80 80),Z179⟩,⟨(R Z1041 u88 88),(R (R Z4903 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u39 Z1978 39),(R Z5611 u100 100),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2764 120),Z6426,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z357,(R (R Z4113 u62 62) u126 126),(R (R Z7466 u16 16) u80 80),Z357⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨Z2186,Z5883,Z2186,Z2186⟩,⟨(R u124 Z3079 124),Z6600,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z511,(R (R Z4464 u62 62) u126 126),Z7772,Z511⟩,⟨(R u93 Z1492 93),(R (R (R Z5206 u20 20) u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),Z6081,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,(R Z6832 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z7078 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4782 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5410 u20 20) u62 62) u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2574,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z255,Z3849,(R (R Z7402 u16 16) u80 80),Z255⟩,⟨Z1111,Z4928,Z1111,Z1111⟩,⟨(R u39 Z2031 39),(R Z5657 u91 91),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u87 Z2831 87),(R Z6462 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z392,Z4168,(R (R Z7487 u16 16) u80 80),Z392⟩,⟨Z1368,(R (R (R Z5086 u20 20) u62 62) u126 126),Z1368,Z1368⟩,⟨Z2223,(R (R Z5972 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3096 124),(R Z6640 u44 44),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z551,(R (R Z4548 u62 62) u126 126),(R Z7821 u44 44),Z551⟩,⟨(R u93 Z1528 93),(R (R Z5248 u91 91) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6128,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,Z6861,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R (R Z7194 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z924,Z4804,Z924,Z924⟩,⟨(R Z1844 u44 44),(R (R (R Z5452 u62 62) u91 91) u126 126),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z284,Z3888,(R (R (R Z7428 u16 16) u80 80) u88 88),Z284⟩,⟨(R u87 Z1192 87),Z4957,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z2084 45),(R Z5710 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6524,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z460,Z4232,(R (R Z7653 u44 44) u88 88),Z460⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5127 u91 91),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2275,Z6006,Z2275,Z2275⟩,⟨Z3211,(R (R Z6733 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4616 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R Z2483 u80 80),Z6182,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3458,(R Z6925 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7257,(R u65 Z128 65)⟩,⟨(R u87 Z981 87),(R (R (R Z4847 u62 62) u91 91) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1951,(R Z5587 u91 91),Z1951,Z1951⟩,⟨(R u120 Z2667 120),Z6388,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z300,(R (R Z4044 u62 62) u126 126),(R (R Z7448 u16 16) u80 80),Z300⟩,⟨(R u93 Z1287 93),Z5003,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z5759 u62 62) u100 100) u126 126),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z2986 124),Z6562,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,(R (R (R Z4307 u20 20) u62 62) u126 126),(R Z7716 u44 44),Z495⟩,⟨(R u29 Z1471 29),(R Z5156 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6048,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3296 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z618,(R (R Z4704 u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5326 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),Z6240,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,Z6951,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,Z7008,(R u65 Z29 65)⟩,⟨(R Z746 u16 16),Z4757,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,(R Z5368 u20 20),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3795,Z7345,(R Z189 u100 100)⟩,⟨(R u93 Z1077 93),(R Z4909 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1989 39),(R (R Z5623 u62 62) u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2776 120),Z6434,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z365,Z4123,(R (R (R Z7470 u16 16) u44 44) u80 80),Z365⟩,⟨Z1348,(R Z5063 u100 100),Z1348,Z1348⟩,⟨Z2204,(R Z5907 u88 88),Z2204,Z2204⟩,⟨(R u124 Z3084 124),Z6608,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z518,(R Z4491 u91 91),(R Z7777 u44 44),Z518⟩,⟨(R u93 Z1496 93),Z5211,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6090,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,(R Z6841 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7130 u44 44),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4787 u20 20) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z262,Z3857,(R (R Z7409 u16 16) u80 80),Z262⟩,⟨Z1127,(R Z4939 u20 20),Z1127,Z1127⟩,⟨(R u39 Z2037 39),(R (R Z5666 u91 91) u100 100),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2871 120),(R Z6474 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4187,(R Z7532 u44 44),(R (R Z403 u80 80) u88 88)⟩,⟨Z1380,(R Z5092 u100 100),Z1380,Z1380⟩,⟨Z2232,Z5980,Z2232,Z2232⟩,⟨(R u124 Z3100 124),Z6658,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4556 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1534 93),(R Z5253 u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6138,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3399,(R Z6865 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z930,(R Z4826 u91 91),Z930,Z930⟩,⟨(R u109 Z1917 109),(R (R Z5462 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z3979,(R (R Z7434 u16 16) u80 80),Z288⟩,⟨(R (R u87 Z1196 87) u88 88),Z4965,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 Z2110 109),Z5719,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z6538,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z470,(R (R Z4247 u62 62) u126 126),(R (R Z7668 u44 44) u88 88),Z470⟩,⟨(R u124 Z1452 124),(R Z5132 u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2284 124),Z6014,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3235,Z6756,Z3235,Z3235⟩⟩,⟨⟨Z595,(R (R Z4666 u62 62) u126 126),Z595,Z595⟩,⟨Z1615,(R (R Z5296 u62 62) u126 126),Z1615,Z1615⟩,⟨(R Z2487 u80 80),Z6196,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3464,(R (R Z6936 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R Z7272 u44 44),Z141⟩,⟨Z1019,Z4852,Z1019,Z1019⟩,⟨Z1962,(R Z5593 u91 91),Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6398,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4052,(R (R Z7452 u16 16) u80 80),(R Z321 u23 23)⟩,⟨Z1310,(R Z5014 u100 100),Z1310,Z1310⟩,⟨Z2166,(R (R (R Z5788 u62 62) u100 100) u126 126),Z2166,Z2166⟩,⟨(R Z2997 u126 126),Z6572,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z499,Z4328,Z7739,Z499⟩,⟨(R u29 Z1476 29),Z5164,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6058,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3300,(R (R Z6789 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4732 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5343 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6254,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z6962,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39702 ok39702)
