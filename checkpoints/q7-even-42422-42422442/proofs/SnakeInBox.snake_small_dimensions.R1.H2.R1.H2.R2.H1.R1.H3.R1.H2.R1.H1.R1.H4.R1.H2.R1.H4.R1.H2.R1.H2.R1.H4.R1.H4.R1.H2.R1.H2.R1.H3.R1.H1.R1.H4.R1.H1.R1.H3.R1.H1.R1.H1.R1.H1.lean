import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s24689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130480481410842632) (lf 57349) (lf 57349)) (node (lf 103916265447589) (lf 1130537662458789992) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386013) (lf 1153035867104346182) (lf 16980386013) (lf 16980386013)) (lf 3547567)) (node (node (lf 24740957888523) (lf 1107970729880502284) (lf 24740957888523) (lf 24740957888523)) (node (lf 8389140541) (lf 9002947931467330224136) (lf 8389140541) (lf 8389140541)) (lf 7047274535) (lf 3359067)) (node (node (lf 963870385950048390) (lf 1071946881670430756) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259986953) (lf 891795194289373206) (lf 57729259986953) (lf 57729259986953)) (lf 139654017663206) (lf 105563585773596)) (node (node (lf 127555698237604) (lf 138004682702958) (lf 127555698237604) (lf 127555698237604)) (node (lf 16443400341) (lf 127557845188646) (lf 16443400341) (lf 16443400341)) (lf 141303956300009) (lf 109962437656616))) (node (node (node (lf 2483134469) (lf 137997836648456) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 140754334629998) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 1153051260938453072) (lf 1843297) (lf 1843297)) (lf 3490077)) (node (node (lf 112711552835717) (lf 1130517865209397262) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1062950676525318156) (lf 1564735) (lf 1564735)) (lf 13282196222757368004648) (lf 3228009)) (node (node (lf 10537312397) (lf 16846094374) (lf 10537312397) (lf 10537312397)) (node (lf 1044953874766045382) (lf 140748494520356) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 13724936101522781798452) (lf 1409068)) (node (node (lf 90673421238059478307651596) (lf 138005084799044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110881991) (lf 140751447654448) (lf 122610110881991) (lf 122610110881991)) (lf 1024123) (lf 7527082324569524437036))) (node (node (node (lf 1543626759) (lf 1130538755527983112) (lf 1543626759) (lf 1543626759)) (node (lf 136902151184553) (lf 1153011673687425032) (lf 136902151184553) (lf 136902151184553)) (lf 9445746397716005191888) (lf 3359023)) (node (node (lf 1155209) (lf 1130512368053829652) (lf 1155209) (lf 1155209)) (node (lf 175926223028284) (lf 7674584203072756809742) (lf 175926223028284) (lf 175926223028284)) (lf 1117020815994978472) (lf 3187075)) (node (node (lf 125906229502117) (lf 16844881968) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472298815690) (lf 972886382169604132) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 2023543) (lf 138550545711156)) (node (node (lf 34637770711055) (lf 1130537660177088582) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101272265) (lf 1044949475108126800) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902398014) (lf 117659421818926))) (node (node (node (lf 4899282953) (lf 85221546950668) (lf 4899282953) (lf 4899282953)) (node (lf 1548443) (lf 936823494653018120) (lf 1548443) (lf 1548443)) (lf 7852630117) (lf 3522881)) (node (node (lf 99516339626131) (lf 1062934734277804054) (lf 99516339626131) (lf 99516339626131)) (node (lf 12027736550504451858438) (lf 1071975468100337678) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 139104127590605) (lf 98966515908636)) (node (node (lf 26940786663461) (lf 138005219033136) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223433) (lf 12348424230) (lf 6510223433) (lf 6510223433)) (lf 140204310323415) (lf 2080894)) (node (node (lf 1466419) (lf 140754334384208) (lf 1466419) (lf 1466419)) (node (lf 2056415) (lf 1098992666072973380) (lf 2056415) (lf 2056415)) (lf 141304224555201) (lf 112163608428616)))) (node (node (node (node (lf 1138821) (lf 1130484879457419272) (lf 1138821) (lf 1138821)) (node (lf 103915996881045) (lf 140754334580840) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 1108004268877463622) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 9887652997285959254020) (lf 738675560569667598) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094009373) (lf 1062968268442927112) (lf 4094009373) (lf 4094009373)) (lf 7986798631) (lf 3408225)) (node (node (lf 153933104447496) (lf 140754334023716) (lf 153933104447496) (lf 153933104447496)) (node (lf 57729796874249) (lf 140747555078166) (lf 57729796874249) (lf 57729796874249)) (lf 139654017630382) (lf 117658213859356)) (node (node (lf 3154485291) (lf 138001997414468) (lf 3154485291) (lf 3154485291)) (node (lf 134155184308434) (lf 140753461166118) (lf 134155184308434) (lf 134155184308434)) (lf 136905775325369) (lf 112161460944936))) (node (node (node (lf 9463472261) (lf 1130517864806744072) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651925142) (lf 1152999579059339272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 140753059381352) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 3154239499) (lf 1062934733740933134) (lf 3154239499) (lf 3154239499)) (node (lf 4228309039) (lf 1153030365653811212) (lf 4228309039) (lf 4228309039)) (lf 13282196222757233557544) (lf 3244397)) (node (node (lf 1843393) (lf 138004547862566) (lf 1843393) (lf 1843393)) (node (lf 1044953874766045320) (lf 118758262046756) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104664576181) (lf 100067235512366)) (node (node (lf 130303739076749) (lf 17181925444) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164807) (lf 1108015258624950320) (lf 135804116164807) (lf 135804116164807)) (lf 2056435) (lf 9150503889449974857772))) (node (node (node (lf 4764917767) (lf 1130481581190922252) (lf 4764917767) (lf 4764917767)) (node (lf 1116998273120764072) (lf 118756382916616) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1892581) (lf 3391797)) (node (node (lf 114358739894408) (lf 1062934734143586324) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953559225) (lf 936826793187655694) (lf 12953559225) (lf 12953559225)) (lf 15906726059) (lf 3441021)) (node (node (lf 1026915284316102788) (lf 138002668585008) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1062970472097464460) (lf 8560226089090658467876) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826975260759) (lf 138550679928886)) (node (node (lf 104465350082702) (lf 140754334302278) (lf 104465350082702) (lf 104465350082702)) (node (lf 778333) (lf 140753059119208) (lf 778333) (lf 778333)) (lf 9445881521099734106334) (lf 139649654702126))) (node (node (node (lf 11342520453) (lf 936833944040112140) (lf 11342520453) (lf 11342520453)) (node (lf 1564827) (lf 1098953083654275080) (lf 1564827) (lf 1564827)) (lf 7852564517) (lf 3227973)) (node (node (lf 10537312389) (lf 140754333909014) (lf 10537312389) (lf 10537312389)) (node (lf 127008023044231) (lf 1153052356020912142) (lf 127008023044231) (lf 127008023044231)) (lf 1135037413930598572) (lf 139648446742556)) (node (node (lf 57727649128487) (lf 16845832260) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206733) (lf 114361557975078) (lf 15101206733) (lf 15101206733)) (lf 9372063017957968363702) (lf 9297933724652820332584)) (node (node (lf 16308936883) (lf 138004548747372) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 129756868476996) (lf 1728667) (lf 1728667)) (lf 1157564759124213952) (lf 9372062992111659581512)))) (node (node (node (node (lf 1204363) (lf 1130493675550572552) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759956) (lf 1130537662727225452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338135) (lf 1153051260267364422) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 13758472331) (lf 137998239137806) (lf 13758472331) (lf 13758472331)) (node (lf 12953559213) (lf 9076861008551869251592) (lf 12953559213) (lf 12953559213)) (lf 15638257863) (lf 3514795)) (node (node (lf 1269787) (lf 16845832230) (lf 1269787) (lf 1269787)) (node (lf 114912455614601) (lf 972891878788300822) (lf 114912455614601) (lf 114912455614601)) (lf 16577880275) (lf 98967321215016)) (node (node (lf 11745452171) (lf 16846094404) (lf 11745452171) (lf 11745452171)) (node (lf 134155184259220) (lf 127555697705008) (lf 134155184259220) (lf 134155184259220)) (lf 136905641238745) (lf 9150593959243499175976))) (node (node (node (lf 11074117765) (lf 1130531058946473992) (lf 11074117765) (lf 11074117765)) (node (lf 106115288719541) (lf 675614713446580232) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321425) (lf 9076870070726705397868) (lf 15101321425) (lf 15101321425)) (lf 3162407)) (node (node (lf 11745222791) (lf 1130493676355878932) (lf 11745222791) (lf 11745222791)) (node (lf 12953575599) (lf 1108004264985149452) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3285391)) (node (node (lf 10773348927599102173188) (lf 138005084799014) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 128656552321162) (lf 1044936279626416164) (lf 128656552321162) (lf 128656552321162)) (lf 139104933028021) (lf 136351119769646)) (node (node (lf 1062952877763674252) (lf 138003206422598) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061571222) (lf 114361557975108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050138345532) (lf 7896026214343152943150))) (node (node (node (lf 13355786375) (lf 738675560435449868) (lf 13355786375) (lf 13355786375)) (node (lf 1007677) (lf 936823494652854280) (lf 1007677) (lf 1007677)) (lf 1990887) (lf 3359035)) (node (node (lf 10134659219) (lf 85222217875478) (lf 10134659219) (lf 10134659219)) (node (lf 42336097181701) (lf 936849887092932622) (lf 42336097181701) (lf 42336097181701)) (lf 9224444023324234301610) (lf 3383707)) (node (node (lf 30239724199943) (lf 138004279394352) (lf 30239724199943) (lf 30239724199943)) (node (lf 7449747471) (lf 9076734923155465437220) (lf 7449747471) (lf 7449747471)) (lf 140204444672243) (lf 1671244)) (node (node (lf 130854635823246) (lf 1130531063778312272) (lf 130854635823246) (lf 130854635823246)) (node (lf 104576584825608356753915930) (lf 1044943972181000260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054) (lf 117659824472116))) (node (node (node (lf 900812293645844612) (lf 1044920335097200652) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056371) (lf 8560181037701221892104) (lf 2056371) (lf 2056371)) (lf 15638241445) (lf 3211591)) (node (node (lf 1237015) (lf 90170355908644) (lf 1237015) (lf 1237015)) (node (lf 1035945575462789254) (lf 118759605043220) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1135037413527748780) (lf 9297915703657241051164)) (node (node (lf 57727112224777) (lf 138002669437008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1761491) (lf 14496071718) (lf 1761491) (lf 1761491)) (lf 9372058511608756486326) (lf 95668786282536)) (node (node (lf 1089971177462849682) (lf 138005219836022) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6510321741) (lf 1108015258624950340) (lf 6510321741) (lf 6510321741)) (lf 3187075) (lf 9372081008709192351820)))) (node (node (node (node (lf 1409359877) (lf 137997836484616) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 1099009161364930670) (lf 1499191) (lf 1499191)) (node (lf 1040479) (lf 1108004269548552272) (lf 1040479) (lf 1040479)) (lf 3408153)) (node (node (lf 13758603405) (lf 137998239301646) (lf 13758603405) (lf 13758603405)) (node (lf 16980091061) (lf 7305649320498383061004) (lf 16980091061) (lf 16980091061)) (lf 1108016365787996358) (lf 3309923)) (node (node (lf 1269899) (lf 138001997414438) (lf 1269899) (lf 1269899)) (node (lf 128107668971721) (lf 891802890870767652) (lf 128107668971721) (lf 128107668971721)) (lf 68727597867123) (lf 138549740404776)) (node (node (lf 26941055082509) (lf 138004547862596) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 118760543928368) (lf 65426780905495) (lf 65426780905495)) (lf 141303956185273) (lf 139649252048936))) (node (node (node (lf 1006706695) (lf 1130534357481406472) (lf 1006706695) (lf 1006706695)) (node (lf 136902151184567) (lf 7305649318299359805448) (lf 136902151184567) (lf 136902151184567)) (lf 141302345441489) (lf 3326247)) (node (node (lf 14026924173) (lf 138001058529300) (lf 14026924173) (lf 14026924173)) (node (lf 17114325167) (lf 738668407435853838) (lf 17114325167) (lf 17114325167)) (lf 1117020816129425576) (lf 3252619)) (node (node (lf 125905692598437) (lf 17181925414) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162573) (lf 118758262210596) (lf 59928820162573) (lf 59928820162573)) (lf 139104664461493) (lf 112162266251316)) (node (node (lf 26941189316623) (lf 1130533262130511942) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711885015) (lf 936857586492899398) (lf 16711885015) (lf 16711885015)) (lf 9445872513900345000124) (lf 109962840309806))) (node (node (node (lf 891795199122014343) (lf 85221546786828) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 94905178124558540946620442) (lf 118759604944904) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7315726437) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 891797948437413910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1459221259681832964) (lf 972891878251429902) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 68726792233005) (lf 3539327)) (node (node (lf 10847144907794660253702) (lf 138004682096688) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12322920488879407054862) (lf 140751985213476) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 140204444672183) (lf 139652339056726)) (node (node (lf 35737416605737) (lf 1130534362313244752) (lf 35737416605737) (lf 35737416605737)) (node (lf 2056413) (lf 118761215098948) (lf 2056413) (lf 2056413)) (lf 141304358969569) (lf 139650191573046))) (node (node (node (lf 13624270987) (lf 1071941932861472780) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150015983770) (lf 972891877848776712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892455) (lf 3359055)) (node (node (lf 118209782145159) (lf 118758262923300) (lf 118209782145159) (lf 118209782145159)) (node (lf 57729259987013) (lf 972891878654083092) (lf 57729259987013) (lf 57729259987013)) (lf 8523735087) (lf 7895990175650529263644)) (node (node (lf 128105521160357) (lf 138004280049768) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 118761215098918) (lf 14430134419) (lf 14430134419)) (lf 206716307161192) (lf 100066832859176)) (node (node (lf 11363716799950764785684) (lf 1130533264412213352) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6241755165) (lf 8707800060372300988486) (lf 6241755165) (lf 6241755165)) (lf 3318163) (lf 139654620758136))))) (node (node (node (node (node (lf 90119) (lf 698136016694919176) (lf 90119) (lf 90119)) (node (lf 101716973625493) (lf 1108013062084804712) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810637) (lf 1044953874094161990) (lf 1810637) (lf 1810637)) (lf 3178761)) (node (node (lf 42333143932939) (lf 1130538755796418572) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094074925) (lf 9076734907762302648328) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3391835)) (node (node (lf 117659959222406) (lf 1130534359360454692) (lf 117659959222406) (lf 117659959222406)) (node (lf 57729796874309) (lf 140747554996246) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983726) (lf 7527172387765978988572)) (node (node (lf 127554691563656) (lf 138005219573878) (lf 127554691563656) (lf 127554691563656)) (node (lf 16443482329) (lf 17181638694) (lf 16443482329) (lf 16443482329)) (lf 141303956299993) (lf 9150485872852442087464))) (node (node (node (lf 4630618117) (lf 891797947497889800) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418967) (lf 140754334679156) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348688) (lf 1153052360450097232) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522845)) (node (node (lf 112711552966797) (lf 118757658837006) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362592311) (lf 118756651597836) (lf 4362592311) (lf 4362592311)) (lf 13282128667113555558440) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 127553751547942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 972891882211819656) (lf 101166076002340) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104933028083) (lf 136350985551916)) (node (node (lf 95119232770189) (lf 135250333057092) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 127557845188656) (lf 135804250415303) (lf 135804250415303)) (lf 1040507) (lf 7527172396562072010796))) (node (node (node (lf 2617368583) (lf 140747891343368) (lf 2617368583) (lf 2617368583)) (node (lf 1116998273120780468) (lf 101164196872200) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 843877) (lf 3178801)) (node (node (lf 14026907785) (lf 936833944576983060) (lf 14026907785) (lf 14026907785)) (node (lf 1441187619047702576) (lf 972867688995258382) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449976939) (lf 3219847)) (node (node (lf 125906229436549) (lf 108862053597232) (lf 125906229436549) (lf 125906229436549)) (node (lf 990906280989769868) (lf 8560181053094384680996) (lf 990906280989769868) (lf 990906280989769868)) (lf 69827109511255) (lf 139650057355316)) (node (node (lf 61026049777679) (lf 1107994370387132486) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950553) (lf 1062963873617641552) (lf 16711950553) (lf 16711950553)) (lf 14093884496544365527102) (lf 9150548926545760272430))) (node (node (node (lf 9740205152082650513412) (lf 137998105083916) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056381) (lf 118756383162376) (lf 2056381) (lf 2056381)) (lf 7315693637) (lf 3547567)) (node (node (lf 10537312403) (lf 1071941933532561430) (lf 10537312403) (lf 10537312403)) (node (lf 127008023060679) (lf 140751985033230) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 112160655638556)) (node (node (lf 22542605918217) (lf 17181138992) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791060552) (lf 114354578391078) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140204310323383) (lf 6420241649148895789096)) (node (node (lf 3691421747) (lf 127557845606504) (lf 3691421747) (lf 3691421747)) (node (lf 1826971) (lf 1107999865461932100) (lf 1826971) (lf 1826971)) (lf 1157564759124410592) (lf 117661166649416)))) (node (node (node (node (lf 1204357) (lf 698140414741495816) (lf 1204357) (lf 1204357)) (node (lf 134702322458773) (lf 1071986464089030764) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 140751985492038) (lf 14832738461) (lf 14832738461)) (lf 3326217)) (node (node (lf 9887797112474035109892) (lf 85221680922638) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8389107757) (lf 140751984984072) (lf 8389107757) (lf 8389107757)) (lf 6912794663) (lf 3440993)) (node (node (lf 18790662164) (lf 10402267174) (lf 18790662164) (lf 18790662164)) (node (lf 12101532530700077006856) (lf 936849887629803542) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1144045712696983726) (lf 136349911810076)) (node (node (lf 11745468587) (lf 114359611818052) (lf 11745468587) (lf 11745468587)) (node (lf 120960776290452) (lf 140753998102566) (lf 120960776290452) (lf 120960776290452)) (lf 141303956283625) (lf 9150503887250951602216))) (node (node (node (lf 10000343173) (lf 118757658787848) (lf 10000343173) (lf 10000343173)) (node (lf 1107986675685277846) (lf 666607516205088776) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 193520556818512) (lf 1108015265201700972) (lf 193520556818512) (lf 193520556818512)) (lf 3260709)) (node (node (lf 3154239495) (lf 1130533258372415502) (lf 3154239495) (lf 3154239495)) (node (lf 8523341879) (lf 972891878117212172) (lf 8523341879) (lf 8523341879)) (lf 136904835915977) (lf 3309933)) (node (node (lf 15033958556) (lf 130852286480422) (lf 15033958556) (lf 15033958556)) (node (lf 630859) (lf 140748494602276) (lf 630859) (lf 630859)) (lf 16443662517) (lf 112161863598126)) (node (node (lf 846771849111306380) (lf 936857584546742342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804653068487) (lf 140753461166128) (lf 135804653068487) (lf 135804653068487)) (lf 2056427) (lf 9298077842039919706156))) (node (node (node (lf 4765048839) (lf 698139315498287116) (lf 4765048839) (lf 4765048839)) (node (lf 516157) (lf 1062924286098194440) (lf 516157) (lf 516157)) (lf 1925349) (lf 3359031)) (node (node (lf 1543675923) (lf 1071941933398343700) (lf 1543675923) (lf 1543675923)) (node (lf 141300197728441) (lf 140747018125326) (lf 141300197728441) (lf 141300197728441)) (lf 16040943819) (lf 3506557)) (node (node (lf 1026919682362613892) (lf 14496784432) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1062970472298815628) (lf 8707800041680603316260) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 65428660084791) (lf 139650191573046)) (node (node (lf 130854635823274) (lf 118761215713360) (lf 130854635823274) (lf 130854635823274)) (node (lf 761939) (lf 1108015263054217324) (lf 761939) (lf 761939)) (lf 9445881521099734106302) (lf 9372062977818008420398))) (node (node (node (lf 13490004101) (lf 1130517865075179532) (lf 13490004101) (lf 13490004101)) (node (lf 2056383) (lf 140746615717896) (lf 2056383) (lf 2056383)) (lf 6778560549) (lf 3293509)) (node (node (lf 12147990677) (lf 90170355662884) (lf 12147990677) (lf 12147990677)) (node (lf 126458200129735) (lf 7674584206371291693076) (lf 126458200129735) (lf 126458200129735)) (lf 1067481769849749676) (lf 7527028272577902870556)) (node (node (lf 57727112241161) (lf 108864000450630) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 127555697704998) (lf 15101206729) (lf 15101206729)) (lf 9372063017957968232630) (lf 6715398561528040243240)) (node (node (lf 12282388627) (lf 130856380489838) (lf 12282388627) (lf 12282388627)) (node (lf 2056395) (lf 130856380121156) (lf 2056395) (lf 2056395)) (lf 1157564758855778496) (lf 117661435084876)))) (node (node (node (node (lf 80273610948740) (lf 85221278269448) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002839869819446395028) (lf 1108015261108060268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794719) (lf 1044953874765250640) (lf 794719) (lf 794719)) (lf 3162383)) (node (node (lf 11610988677) (lf 101165472792590) (lf 11610988677) (lf 11610988677)) (node (lf 16980123837) (lf 1153051256106614792) (lf 16980123837) (lf 16980123837)) (lf 16577847527) (lf 3539297)) (node (node (lf 237595) (lf 10402431014) (lf 237595) (lf 237595)) (node (lf 128107668906183) (lf 140751985098774) (lf 128107668906183) (lf 128107668906183)) (lf 16309182643) (lf 109962437656616)) (node (node (lf 15772016811) (lf 127553751547972) (lf 15772016811) (lf 15772016811)) (node (lf 134155184308372) (lf 114354578554928) (lf 134155184308372) (lf 134155184308372)) (lf 136905641238713) (lf 9371954888128416448552))) (node (node (node (lf 11074183301) (lf 1062934733338279944) (lf 11074183301) (lf 11074183301)) (node (lf 101717107974313) (lf 7305586267904576503816) (lf 101717107974313) (lf 101717107974313)) (node (lf 17248821471) (lf 9076897092324469669996) (lf 17248821471) (lf 17248821471)) (lf 3211559)) (node (node (lf 95667109314694) (lf 85222083575828) (lf 95667109314694) (lf 95667109314694)) (node (lf 17114341567) (lf 140751985016844) (lf 17114341567) (lf 17114341567)) (lf 128108474212521) (lf 3482023)) (node (node (lf 10773348927599370608644) (lf 135250333057062) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1679437) (lf 140749837729828) (lf 1679437) (lf 1679437)) (lf 16712114405) (lf 138550143057966)) (node (node (lf 8707709974640019669132) (lf 1044943975603830854) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798001593970114710) (lf 14497022020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719085) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 1130493675819008012) (lf 10134610055) (lf 10134610055)) (node (lf 516147) (lf 118756382998536) (lf 516147) (lf 516147)) (lf 1990891) (lf 3391803)) (node (node (lf 12013707411) (lf 101165472858134) (lf 12013707411) (lf 12013707411)) (node (lf 1459221259950293061) (lf 118756785815566) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1941613) (lf 3408255)) (node (node (lf 56628540203047) (lf 129752774836272) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375923727) (lf 1153035864822644772) (lf 6375923727) (lf 6375923727)) (lf 136905775538391) (lf 138552156323916)) (node (node (lf 1071961176664260750) (lf 1062963871671484496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827037) (lf 1062958370958917700) (lf 1827037) (lf 1827037)) (lf 141304359002361) (lf 105565330604086))) (node (node (node (lf 1006739467) (lf 1130531059214909452) (lf 1006739467) (lf 1006739467)) (node (lf 1400987) (lf 8707754990291166740488) (lf 1400987) (lf 1400987)) (lf 16443613413) (lf 3293511)) (node (node (lf 5838921751) (lf 137999715696676) (lf 5838921751) (lf 5838921751)) (node (lf 126458200121478) (lf 891794094777991188) (lf 126458200121478) (lf 126458200121478)) (lf 1957999) (lf 7527046286976412385308)) (node (node (lf 57727649128457) (lf 14497022107) (lf 57727649128457) (lf 57727649128457)) (node (lf 1990867) (lf 17180426278) (lf 1990867) (lf 1990867)) (lf 2039929) (lf 7527082322370501181480)) (node (node (lf 1482805) (lf 17181638811) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 140753326932036) (lf 8389402717) (lf 8389402717)) (lf 3195139) (lf 136353804124246)))) (node (node (node (node (lf 2483101701) (lf 101165472743432) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 1130537662861443182) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321431) (lf 140751985573968) (lf 15101321431) (lf 15101321431)) (lf 3424537)) (node (node (lf 13758734477) (lf 891797947900542990) (lf 13758734477) (lf 13758734477)) (node (lf 12684992669) (lf 7674584201973245181964) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 3342691)) (node (node (lf 10478020865789331144716) (lf 114359611818022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119311039013001) (lf 936838887815561252) (lf 119311039013001) (lf 119311039013001)) (lf 68727597867109) (lf 98967589650476)) (node (node (lf 59926672416805) (lf 130852286480452) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248672278) (lf 118761215098928) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141303956054201) (lf 9372080988917983051816))) (node (node (node (lf 1543577607) (lf 1098963530357309448) (lf 1543577607) (lf 1543577607)) (node (lf 136901614297257) (lf 7674584199774221926408) (lf 136901614297257) (lf 136901614297257)) (lf 15101272273) (lf 3457321)) (node (node (lf 1171593) (lf 85222083821588) (lf 1171593) (lf 1171593)) (node (lf 1581121) (lf 828752500919402510) (lf 1581121) (lf 1581121)) (lf 1049465172316979368) (lf 3342711)) (node (node (lf 99517145063557) (lf 12349300784) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551661581) (lf 1044925280483311652) (lf 59928551661581) (lf 59928551661581)) (lf 16980549813) (lf 117659824472116)) (node (node (lf 61026184060967) (lf 1071965573368102982) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709622509769) (lf 118760544862278) (lf 123709622509769) (lf 123709622509769)) (lf 9445872513899808129212) (lf 112161863598126))) (node (node (node (lf 1122313) (lf 137998104920076) (lf 1122313) (lf 1122313)) (node (lf 1564861) (lf 1044936277747367944) (lf 1564861) (lf 1564861)) (lf 7852597349) (lf 3440961)) (node (node (lf 1220629) (lf 936833944711200790) (lf 1220629) (lf 1220629)) (node (lf 1459221259950268420) (lf 8781587005880947834894) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 13429720636300764741676) (lf 92369446043676)) (node (node (lf 10847144912192706764806) (lf 134150821412912) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1712209) (lf 1153049058962374692) (lf 1712209) (lf 1712209)) (lf 140204310421719) (lf 1835104)) (node (node (lf 11215908654132681343016) (lf 1130537660848177232) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1810587) (lf 1044949469739221060) (lf 1810587) (lf 1810587)) (lf 141304358969537) (lf 117660629778496))) (node (node (node (lf 13624500363) (lf 1130534357749841932) (lf 13624500363) (lf 13624500363)) (node (lf 4362575925) (lf 8560226073697495678984) (lf 4362575925) (lf 4362575925)) (lf 7449944167) (lf 3244369)) (node (node (lf 100065692762246) (lf 1044925283906158628) (lf 100065692762246) (lf 100065692762246)) (node (lf 40136939708425) (lf 140751985082388) (lf 40136939708425) (lf 40136939708425)) (lf 13503584176538450182190) (lf 95667980976156)) (node (node (lf 128104447385737) (lf 129754721378412) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309182611) (lf 1044949469739221030) (lf 16309182611) (lf 16309182611)) (lf 206716307144808) (lf 7527172394363048755240)) (node (node (lf 11363716799950764670996) (lf 1071984265065775208) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8389369885) (lf 8781587036667273412678) (lf 8389369885) (lf 8389369885)) (lf 3350935) (lf 10402881604))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130481580922486792) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702591025317) (lf 1130538761970434152) (lf 134702591025317) (lf 134702591025317)) (node (lf 2072797) (lf 1062968272603676742) (lf 2072797) (lf 2072797)) (lf 3211529)) (node (node (lf 42333143932933) (lf 140754333827084) (lf 42333143932933) (lf 42333143932933)) (node (lf 4094074909) (lf 1153035862943596552) (lf 4094074909) (lf 4094074909)) (lf 7449927719) (lf 3318163)) (node (node (lf 1543675913) (lf 1098968479434702884) (lf 1543675913) (lf 1543675913)) (node (lf 44535120437257) (lf 101165136478230) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877742) (lf 112160655638556)) (node (node (lf 127555698237576) (lf 17181925560) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832836757) (lf 140753058463782) (lf 14832836757) (lf 14832836757)) (lf 136905775456473) (lf 9371846801737359360040))) (node (node (node (lf 4630683653) (lf 1130512367248523272) (lf 4630683653) (lf 4630683653)) (node (lf 855785096552530070) (lf 140754334695542) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1585320401457348688) (lf 1062977069904658536) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178789)) (node (node (lf 7527046286980775231620) (lf 1044920335231418382) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362592303) (lf 140746884153356) (lf 4362592303) (lf 4362592303)) (lf 108807751456828358694338600) (lf 3342697)) (node (node (lf 1581213) (lf 138004279394342) (lf 1581213) (lf 1581213)) (node (lf 1044949476249747592) (lf 891802890870849572) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16712114419) (lf 138550008840236)) (node (node (lf 130303739125925) (lf 138005219033156) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441649815) (lf 17181638704) (lf 119311441649815) (lf 119311441649815)) (lf 2072827) (lf 109962706092076))) (node (node (node (lf 4764852231) (lf 140754333794312) (lf 4764852231) (lf 4764852231)) (node (lf 1116994424628740264) (lf 891787497707978760) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 876647) (lf 3211569)) (node (node (lf 1712269) (lf 138003206012948) (lf 1712269) (lf 1712269)) (node (lf 175926223028272) (lf 8560027918612425900046) (lf 175926223028272) (lf 175926223028272)) (lf 16040960235) (lf 3391869)) (node (node (lf 810742502202318980) (lf 138001997414448) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1062963875027697804) (lf 1153030367264423972) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 69827109511223) (lf 109963377180726)) (node (node (lf 91276186993368266130636814) (lf 1130538759688732742) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16711885001) (lf 127557845844072) (lf 16711885001) (lf 16711885001)) (lf 141304358953199) (lf 9298122879135705120814))) (node (node (node (lf 11342520455) (lf 891797947766325260) (lf 11342520455) (lf 11342520455)) (node (lf 1564851) (lf 1044909887320522760) (lf 1564851) (lf 1564851)) (lf 7315693605) (lf 3178821)) (node (node (lf 12147925139) (lf 1107970730551590934) (lf 12147925139) (lf 12147925139)) (node (lf 118210990497927) (lf 1153049057485979662) (lf 118210990497927) (lf 118210990497927)) (lf 139104127393965) (lf 1277980)) (node (node (lf 57727112241189) (lf 17181925424) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556937) (lf 14495907878) (lf 123709085556937) (lf 123709085556937)) (lf 140204310192311) (lf 7527046293573482151976)) (node (node (lf 12282405043) (lf 138004280311912) (lf 12282405043) (lf 12282405043)) (node (lf 1728715) (lf 140751447654468) (lf 1728715) (lf 1728715)) (lf 1157564759124410560) (lf 136352864600136)))) (node (node (node (node (lf 1138823) (lf 1130485978969063432) (lf 1138823) (lf 1138823)) (node (lf 6936804533563976614036) (lf 1130534364192292972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980353181) (lf 1153049061244076102) (lf 16980353181) (lf 16980353181)) (lf 3178765)) (node (node (lf 9887797121270128132100) (lf 137998239055886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8389107741) (lf 1153049057083326472) (lf 8389107741) (lf 8389107741)) (lf 16040927463) (lf 3473761)) (node (node (lf 18790662152) (lf 16844718118) (lf 18790662152) (lf 18790662152)) (node (lf 119311039013063) (lf 118759605059606) (lf 119311039013063) (lf 119311039013063)) (lf 7986913395) (lf 139648446742556)) (node (node (lf 11611234443) (lf 138002668585028) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269854691476) (lf 114361557975088) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141303956283609) (lf 9371864816135868874792))) (node (node (node (lf 11074084997) (lf 138003205914632) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974287310998) (lf 7305577260705321746440) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 193520556802128) (lf 9076861061328427384936) (lf 193520556802128) (lf 193520556802128)) (lf 3309861)) (node (node (lf 1215997189164187654) (lf 1071941932995690510) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8523341871) (lf 1153035863212032012) (lf 8523341871) (lf 8523341871)) (lf 128108608430249) (lf 3342701)) (node (node (lf 1351717) (lf 138004682096678) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 891813892295540772) (lf 15772262603) (lf 15772262603)) (lf 139104933028069) (lf 117659421818926)) (node (node (lf 1062952877763674276) (lf 1130517868967493702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9076798002144061571270) (lf 140753998102576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701) (lf 9371864818334892130348))) (node (node (node (lf 9597689991) (lf 1130484879725854732) (lf 9597689991) (lf 9597689991)) (node (lf 499763) (lf 140746615472136) (lf 499763) (lf 499763)) (lf 1990885) (lf 3424567)) (node (node (lf 3422724115) (lf 738675561106538518) (lf 3422724115) (lf 3422724115)) (node (lf 17248559289) (lf 936826793187737614) (lf 17248559289) (lf 17248559289)) (lf 16040943787) (lf 3539325)) (node (node (lf 1026919682631049348) (lf 16846094384) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7449747527) (lf 8781587017975575740452) (lf 7449747527) (lf 7449747527)) (lf 69826975031351) (lf 1572928)) (node (node (lf 130853629149326) (lf 138003206504528) (lf 130853629149326) (lf 130853629149326)) (node (lf 1007709) (lf 936857579513495620) (lf 1007709) (lf 1007709)) (lf 9445881521099733975230) (lf 7527172400960118521908))) (node (node (node (lf 110512261111941) (lf 118757658820620) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466539) (lf 7674737322161552801800) (lf 1466539) (lf 1466539)) (lf 15906709733) (lf 3342661)) (node (node (lf 12147925125) (lf 137999715450916) (lf 12147925125) (lf 12147925125)) (node (lf 117661167575174) (lf 936830091722620948) (lf 117661167575174) (lf 117661167575174)) (lf 1135037413930401964) (lf 92369446043676)) (node (node (lf 26940786647049) (lf 138001998348358) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159329734856) (lf 17181376550) (lf 123159329734856) (lf 123159329734856)) (lf 9150697582724241866934) (lf 7379481348182792060968)) (node (node (lf 16308953267) (lf 138004682965102) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 17181638724) (lf 1663131) (lf 1663131)) (lf 1157563659344150720) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 137997836402696) (lf 1089541) (lf 1089541)) (node (lf 9002857884217955877012) (lf 1130538762238869612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523620447) (lf 1062968273274765392) (lf 8523620447) (lf 8523620447)) (lf 3211535)) (node (node (lf 13758472325) (lf 138001058480142) (lf 13758472325) (lf 13758472325)) (node (lf 12685058221) (lf 6051171644292049518604) (lf 12685058221) (lf 12685058221)) (lf 16040911047) (lf 3162467)) (node (node (lf 1286299) (lf 16844881958) (lf 1286299) (lf 1286299)) (node (lf 119310502125705) (lf 9076861016248450646038) (lf 119310502125705) (lf 119310502125705)) (lf 9224480056519836713138) (lf 112161460944936)) (node (node (lf 1053937981860438154) (lf 138004279394372) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1761367) (lf 14496071728) (lf 1761367) (lf 1761367)) (lf 136905641107641) (lf 136350717116456))) (node (node (node (lf 738671712145571973) (lf 1130533257969762312) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 136901614297269) (lf 738665108229881864) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305041) (lf 1153056760375722092) (lf 15101305041) (lf 15101305041)) (lf 3227943)) (node (node (lf 9597722761) (lf 85222083657748) (lf 9597722761) (lf 9597722761)) (node (lf 12819292335) (lf 9076861010750892507148) (lf 12819292335) (lf 12819292335)) (lf 136904835670185) (lf 3277173)) (node (node (lf 99517413531813) (lf 138005219033126) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 891802890871013412) (lf 59928820162629) (lf 59928820162629)) (lf 16712114357) (lf 139649654702126)) (node (node (lf 1062952877763625100) (lf 1130531063107223622) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101272279) (lf 127555697705028) (lf 15101272279) (lf 15101272279)) (lf 141304224653533) (lf 9371765740242601426990))) (node (node (node (lf 13355835527) (lf 85221546704908) (lf 13355835527) (lf 13355835527)) (node (lf 516123) (lf 140746615554056) (lf 516123) (lf 516123)) (lf 133056612319460) (lf 3350935)) (node (node (lf 14161191059) (lf 85222218039318) (lf 14161191059) (lf 14161191059)) (node (lf 1459208065542299652) (lf 140747018371086) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 68726792478797) (lf 3441023)) (node (node (lf 10846928735012546469894) (lf 138004547862576) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7449665551) (lf 1044953871812460580) (lf 7449665551) (lf 7449665551)) (lf 140204444672231) (lf 1753174)) (node (node (lf 35737416622125) (lf 1130533262801600592) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810643) (lf 1098987168514752580) (lf 1810643) (lf 1810643)) (lf 141304359002337) (lf 117659958689846))) (node (node (node (lf 9597722763) (lf 1062934733606715404) (lf 9597722763) (lf 9597722763)) (node (lf 2056363) (lf 9002902895471056437256) (lf 2056363) (lf 2056363)) (lf 15906676901) (lf 3342663)) (node (node (lf 47832446984211) (lf 891802896575283236) (lf 47832446984211) (lf 47832446984211)) (node (lf 1646665) (lf 936830091722784788) (lf 1646665) (lf 1646665)) (lf 8523735147) (lf 94568469331996)) (node (node (lf 10920940888539839889416) (lf 16846094520) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728659) (lf 936857579513495590) (lf 1728659) (lf 1728659)) (lf 66528440393833) (lf 9150395800859894513704)) (node (node (lf 64324987297813) (lf 17181925592) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 972891882009526342) (lf 6510321693) (lf 6510321693)) (lf 3219847) (lf 138552827412566)))) (node (node (node (node (lf 4630585349) (lf 138001058430984) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 1108016360619688046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17114603743) (lf 1153049061915164752) (lf 17114603743) (lf 17114603743)) (lf 3391773)) (node (node (lf 95118293049477) (lf 1130512367651176462) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091053) (lf 101164465553420) (lf 16980091053) (lf 16980091053)) (lf 66527500509225) (lf 3178857)) (node (node (lf 10478164998020038606868) (lf 138002668584998) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035209) (lf 118758261964836) (lf 128107132035209) (lf 128107132035209)) (lf 68727597867061) (lf 100067101294636)) (node (node (lf 59926672416781) (lf 138004682096708) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248573974) (lf 1044949469739221040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136904835801273) (lf 7527055302971760164908))) (node (node (node (lf 2617319431) (lf 1130537656016338952) (lf 2617319431) (lf 2617319431)) (node (lf 106115288703145) (lf 972867688592605192) (lf 106115288703145) (lf 106115288703145)) (lf 17248821465) (lf 3375405)) (node (node (lf 14026924169) (lf 137998641954836) (lf 14026924169) (lf 14026924169)) (node (lf 1441187619047702576) (lf 738668408778031118) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9150634525732254580904) (lf 3424633)) (node (node (lf 125906229469349) (lf 16845832240) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886871693) (lf 140748494766116) (lf 130305886871693) (lf 130305886871693)) (lf 16443547829) (lf 1474612)) (node (node (lf 61026184060943) (lf 1130534361642156102) (lf 61026184060943) (lf 61026184060943)) (node (lf 136904298930391) (lf 1044943977549987910) (lf 136904298930391) (lf 136904298930391)) (lf 9335178535360133824700) (lf 9298077843139431333934))) (node (node (node (lf 2751537159) (lf 101165472776204) (lf 2751537159) (lf 2751537159)) (node (lf 1548467) (lf 140749837500424) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3473729)) (node (node (lf 1946329107) (lf 1044920335768289302) (lf 1946329107) (lf 1946329107)) (node (lf 1630279) (lf 1153035863346249742) (lf 1630279) (lf 1630279)) (lf 139104127639757) (lf 94568469331996)) (node (node (lf 10847144912193109417990) (lf 138005084799024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448841) (lf 9076861023945032040484) (lf 5436448841) (lf 5436448841)) (lf 140204310421687) (lf 2031736)) (node (node (lf 1369121227842879528) (lf 1130538760359821392) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1827027) (lf 1062963868517138500) (lf 1827027) (lf 1827027)) (lf 141304224751841) (lf 138551351017536))) (node (node (node (lf 7453250302387237781643) (lf 1098963530625744908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575917) (lf 8707800026287440527368) (lf 4362575917) (lf 4362575917)) (lf 7986815079) (lf 3359063)) (node (node (lf 117657878806662) (lf 1062939682415673380) (lf 117657878806662) (lf 117657878806662)) (node (lf 57729796874311) (lf 9076861015148939018260) (lf 57729796874311) (lf 57729796874311)) (lf 140203773485231) (lf 9150368772665060474908)) (node (node (lf 128105521160329) (lf 138004548485228) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443449555) (lf 1071971067906097190) (lf 16443449555) (lf 16443449555)) (lf 136905775554793) (lf 7896107275837910876200)) (node (node (lf 101716973740197) (lf 1130534363923857512) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843421) (lf 9002947965552190685254) (lf 1843421) (lf 1843421)) (lf 3449251) (lf 130852286586990))))) (node (node (node (node (node (lf 1106053) (lf 698139315229851656) (lf 1106053) (lf 1106053)) (node (lf 134702591025301) (lf 140753058881640) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810589) (lf 1071975471858434118) (lf 1810589) (lf 1810589)) (lf 3227913)) (node (node (lf 42334217805837) (lf 698140415144149006) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 1044953869933412360) (lf 8389107765) (lf 8389107765)) (lf 7986798663) (lf 3375457)) (node (node (lf 153933104447496) (lf 140748495478820) (lf 153933104447496) (lf 153933104447496)) (node (lf 57729259970569) (lf 936831191234248726) (lf 57729259970569) (lf 57729259970569)) (lf 139654017663150) (lf 9371864809538799108124)) (node (node (lf 1044936279962452104) (lf 108862053597252) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16443449493) (lf 1108015258624950310) (lf 16443449493) (lf 16443449493)) (lf 136905775456441) (lf 7896125290236420390952))) (node (node (node (lf 4630814725) (lf 936833943771676680) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287311026) (lf 972855593964519432) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 193520556818524) (lf 1071984269159415912) (lf 193520556818524) (lf 193520556818524)) (lf 3195173)) (node (node (lf 1171471) (lf 1130531059349127182) (lf 1171471) (lf 1171471)) (node (lf 8523358271) (lf 972886380558991372) (lf 8523358271) (lf 8523358271)) (lf 13282196222757367775272) (lf 3195245)) (node (node (lf 1843357) (lf 129752774836262) (lf 1843357) (lf 1843357)) (node (lf 1044953874296258696) (lf 936838887815643172) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16980549875) (lf 98967723868206)) (node (node (lf 130304812884133) (lf 17181139012) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804250415255) (lf 140753058463792) (lf 135804250415255) (lf 135804250415255)) (lf 2089211) (lf 112161729380396))) (node (node (node (lf 2617434119) (lf 698136016963354636) (lf 2617434119) (lf 2617434119)) (node (lf 1116998273120780456) (lf 936823494652772360) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1594336947366314084) (lf 3244337)) (node (node (lf 1712265) (lf 1044920335634071572) (lf 1712265) (lf 1712265)) (node (lf 175926223011888) (lf 1153011674090078222) (lf 175926223011888) (lf 175926223011888)) (lf 15906726091) (lf 3416479)) (node (node (lf 1026919682631073957) (lf 114359611818032) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8707854109071898132620) (lf 972891879727824932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528440148023) (lf 1490998)) (node (node (lf 91277957943850287122169894) (lf 140750777180230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1117015867454570696) (lf 130856380727406) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 141304358887615) (lf 136351119769646))) (node (node (node (lf 13490004103) (lf 1130512367516958732) (lf 13490004103) (lf 13490004103)) (node (lf 1564843) (lf 1062924286098440200) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3195205)) (node (node (lf 99516339626117) (lf 1130538756467507222) (lf 99516339626117) (lf 99516339626117)) (node (lf 127007083520135) (lf 9076861011850404134926) (lf 127007083520135) (lf 127007083520135)) (lf 1135037413930598604) (lf 138548935098396)) (node (node (lf 26940786663433) (lf 12349300804) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432137) (lf 17180262438) (lf 14027432137) (lf 14027432137)) (lf 9372063017957968363734) (lf 94569274638376)) (node (node (lf 12148170899) (lf 129756868862060) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 127557845188676) (lf 2056403) (lf 2056403)) (lf 9482770506747171569856) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 738675560167014408) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 1099008061853302892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 9076861042636729712710) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 11610988683) (lf 85221681004558) (lf 11610988683) (lf 11610988683)) (node (lf 12953559221) (lf 8781713103371979554824) (lf 12953559221) (lf 12953559221)) (lf 16577798375) (lf 3490145)) (node (node (lf 18790645768) (lf 12349300774) (lf 18790645768) (lf 18790645768)) (node (lf 128107132035271) (lf 1044936278686892054) (lf 128107132035271) (lf 128107132035271)) (lf 16577896691) (lf 95668786282536)) (node (node (lf 15772000427) (lf 14496784452) (lf 15772000427) (lf 15772000427)) (node (lf 134154915823764) (lf 14497022000) (lf 134154915823764) (lf 134154915823764)) (lf 141303956283577) (lf 8265105207707556298792))) (node (node (node (lf 10000375941) (lf 1044920334828765192) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 7674512142180183867400) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321433) (lf 1153052362060709992) (lf 15101321433) (lf 15101321433)) (lf 3326245)) (node (node (lf 11745222795) (lf 1130534357884059662) (lf 11745222795) (lf 11745222795)) (node (lf 12953575607) (lf 1062968268711362572) (lf 12953575607) (lf 12953575607)) (lf 136904835899593) (lf 3162479)) (node (node (lf 10773348923201055662084) (lf 134150821412902) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 13758980235) (lf 936849888569327652) (lf 13758980235) (lf 13758980235)) (lf 16980582645) (lf 1425454)) (node (node (lf 1062944631225090188) (lf 118760544624710) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 108863999754308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675216444) (lf 98967723868206))) (node (node (node (lf 10134560903) (lf 698140415009931276) (lf 10134560903) (lf 10134560903)) (node (lf 499739) (lf 101164196954120) (lf 499739) (lf 499739)) (lf 1925351) (lf 3506487)) (node (node (lf 5570207763) (lf 85222217793558) (lf 5570207763) (lf 5570207763)) (node (lf 1153027620231151800) (lf 140747018207246) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15772246187) (lf 3359103)) (node (node (lf 30239724216359) (lf 127553751547952) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399631) (lf 9002947946860493013028) (lf 5436399631) (lf 5436399631)) (lf 113039213249465437307715638) (lf 1638472)) (node (node (lf 1071961176664260750) (lf 1044949473161969744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761883) (lf 118760543928388) (lf 761883) (lf 761883)) (lf 9445881521099197104318) (lf 9371864822732938641460))) (node (node (node (lf 13490266249) (lf 138003205947404) (lf 13490266249) (lf 13490266249)) (node (lf 1466523) (lf 972886380290555912) (lf 1466523) (lf 1466523)) (lf 16443580645) (lf 3162439)) (node (node (lf 810733704834072708) (lf 90170355744804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 126457260597382) (lf 936849887495585812) (lf 126457260597382) (lf 126457260597382)) (lf 9298226494919463764140) (lf 9150341751067296202780)) (node (node (lf 57727649128485) (lf 114361558589520) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 114354578554918) (lf 1728595) (lf 1728595)) (lf 9372063017957162926262) (lf 7527055300772736909352)) (node (node (lf 16308920467) (lf 138005085618292) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956932425629850) (lf 140753058463812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162371) (lf 139651667968076)))) (node (node (node (node (lf 872488965) (lf 85221278351368) (lf 872488965) (lf 872488965)) (node (lf 9002857885867424645268) (lf 140754334613612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 1071975472529522768) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 11611119757) (lf 85221681168398) (lf 11611119757) (lf 11611119757)) (node (lf 12685058205) (lf 1152999579327774732) (lf 12685058205) (lf 12685058205)) (lf 16577781959) (lf 3195235)) (node (node (lf 1269907) (lf 108862053597222) (lf 1269907) (lf 1269907)) (node (lf 128106595147913) (lf 101166075920420) (lf 128106595147913) (lf 128106595147913)) (lf 2007157) (lf 1376296)) (node (node (lf 1417261) (lf 129752774836292) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 936857579513495600) (lf 47834326425623) (lf 47834326425623)) (lf 141303956185305) (lf 138549740404776))) (node (node (node (lf 1105927) (lf 1071941932593037320) (lf 1105927) (lf 1105927)) (node (lf 106115288719529) (lf 828752500516749320) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821469) (lf 1153056760509939822) (lf 17248821469) (lf 17248821469)) (lf 3309863)) (node (node (lf 1171597) (lf 101165472841748) (lf 1171597) (lf 1171597)) (node (lf 17114325175) (lf 738668406764765198) (lf 17114325175) (lf 17114325175)) (lf 1117020816129425608) (lf 3309941)) (node (node (lf 95119098552453) (lf 17181138982) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 936838887815807012) (lf 44535388872717) (lf 44535388872717)) (lf 16980549861) (lf 100067638165556)) (node (node (lf 1433647) (lf 1062958374113345606) (lf 1433647) (lf 1433647)) (node (lf 14564384969) (lf 129754720993348) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345131228) (lf 105564793733166))) (node (node (node (lf 13355901063) (lf 137998104838156) (lf 13355901063) (lf 13355901063)) (node (lf 1007679) (lf 936849886690279432) (lf 1007679) (lf 1007679)) (lf 1876069) (lf 3375425)) (node (node (lf 12013723795) (lf 137998776172566) (lf 12013723795) (lf 12013723795)) (node (lf 11953940561512800755716) (lf 972886380693209102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 68726792478765) (lf 3506559)) (node (node (lf 10847144912193109426215) (lf 130852286480432) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12322920488879407054918) (lf 1071975469576732708) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 140204444672215) (lf 138552827412566)) (node (node (lf 35737416622121) (lf 1071971070926241872) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810635) (lf 140750776483908) (lf 1810635) (lf 1810635)) (lf 141304359002305) (lf 136351656640566))) (node (node (node (lf 13624254603) (lf 1130533258238197772) (lf 13624254603) (lf 13624254603)) (node (lf 2056347) (lf 1153030365385375752) (lf 2056347) (lf 2056347)) (lf 16443547813) (lf 3457353)) (node (node (lf 118209782145171) (lf 1130512369127571492) (lf 118209782145171) (lf 118209782145171)) (node (lf 44535120453701) (lf 7674737328758622568468) (lf 44535120453701) (lf 44535120453701)) (lf 7449927727) (lf 6641611578635998052380)) (node (node (lf 101716168319113) (lf 127555698122856) (lf 101716168319113) (lf 101716168319113)) (node (lf 16309215443) (lf 118760543928358) (lf 16309215443) (lf 16309215443)) (lf 206716307161204) (lf 7379517376979811090472)) (node (node (lf 11363464594523139899412) (lf 1062977065811017832) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8389369933) (lf 8560226107782356140102) (lf 8389369933) (lf 8389369933)) (lf 3293443) (lf 139652339056726)))) (node (node (node (node (lf 1409392645) (lf 85221278515208) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091735) (lf 1130538762373087342) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587351) (lf 9076861048134287851600) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 112710479093893) (lf 936833944174329870) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980091037) (lf 936849886958714892) (lf 16980091037) (lf 16980091037)) (lf 13282196222757368004680) (lf 3211625)) (node (node (lf 10478164998020038606860) (lf 14496784422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107668906121) (lf 1071946878649942052) (lf 128107668906121) (lf 128107668906121)) (lf 13724918087124272316468) (lf 117659287601196)) (node (node (lf 59926403915789) (lf 134150821412932) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748167) (lf 1071971067906097200) (lf 119311441748167) (lf 119311441748167)) (lf 9187586568371679461560) (lf 95669054717996))) (node (node (node (lf 4764803079) (lf 1107970729612066824) (lf 4764803079) (lf 4764803079)) (node (lf 136902151184565) (lf 8781388844198808289288) (lf 136902151184565) (lf 136902151184565)) (lf 17248821457) (lf 3391789)) (node (node (lf 1712271) (lf 891797948303196180) (lf 1712271) (lf 1712271)) (node (lf 1441187619047702576) (lf 7305649321597894688782) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1117020816129196200) (lf 3449251)) (node (node (lf 99517413499013) (lf 10402431024) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323533) (lf 7674737337554715590692) (lf 130306155323533) (lf 130306155323533)) (lf 9298276040563618513076) (lf 136351522422836)) (node (node (lf 25841409253391) (lf 1098987171132375110) (lf 25841409253391) (lf 25841409253391)) (node (lf 136903762043081) (lf 118761215950928) (lf 136903762043081) (lf 136903762043081)) (lf 2089087) (lf 8265105211006091182126))) (node (node (node (lf 4899020807) (lf 138001058463756) (lf 4899020807) (lf 4899020807)) (node (lf 1548459) (lf 891787497708224520) (lf 1548459) (lf 1548459)) (lf 7047258149) (lf 3506497)) (node (node (lf 3557007381) (lf 1130531059885998102) (lf 3557007381) (lf 3557007381)) (node (lf 5839069255) (lf 1044953870336065550) (lf 5839069255) (lf 5839069255)) (lf 139104127639725) (lf 95667980976156)) (node (node (lf 1384489) (lf 135250333057072) (lf 1384489) (lf 1384489)) (node (lf 6510223437) (lf 1153056755543883812) (lf 6510223437) (lf 6510223437)) (lf 135805995245751) (lf 2064508)) (node (node (lf 1369129474381430824) (lf 140751448268880) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1827019) (lf 1071971067906097220) (lf 1827019) (lf 1827019)) (lf 141304224751809) (lf 139650862661696))) (node (node (node (lf 1155085) (lf 1130537656284774412) (lf 1155085) (lf 1155085)) (node (lf 4362575901) (lf 8781587002582412951560) (lf 4362575901) (lf 4362575901)) (lf 7047274567) (lf 3490135)) (node (node (lf 117659959222418) (lf 1130533259848810532) (lf 117659959222418) (lf 117659959222418)) (node (lf 44535120453641) (lf 7674584207470803320854) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463) (lf 9297942725255005323292)) (node (node (lf 101166412497032) (lf 130854233006190) (lf 101166412497032) (lf 101166412497032)) (node (lf 14564352149) (lf 140751447654438) (lf 14564352149) (lf 14564352149)) (lf 136905775554745) (lf 8265042157312772997160)) (node (node (lf 99517816152213) (lf 1099005862830047336) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 9076734941847163109446) (lf 15101305037) (lf 15101305037)) (lf 3514795) (lf 698134917183275016))))))
set_option maxRecDepth 524288 in
private def p24689 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59c69786090d0a18dc6b5848902062d42333c39316922cfc5978d311a7e2d1c58d804d15822c9c0dc8037009e2bfc245817d01822a6c30a8aeb1ab2199c0ae8219048e0b345a946158196007c30a4d3187262cfc58d848b147635a45938053158200dc0b38d6b1a6218c26b5c1671a6935a651d8aff1a5a2cfc58d80371aa6018c245860b0c12195434286750c6e359e17080f31a75350e28785669a7311b46a543939a8628ec5a483931a3f124418b82ee87272d246a88d1e871f0e3c1ea83929a3f2cfc6a18a3b16922cbc6b38d3915fe2c6c0be8071166e00540be848b0096341405d8219164e2b040dc815d1aaa115c25e848d1a3d34e669c8d67863e2d1a69cc17d00e20054015802915d62a6c06580bb164e2b0458d8615809601cc0dc8d090be61b0c30a80ac8ccf18cc36186671a72008c59b4d65889614126b1c26d0391358605d8ac083bf05640ef8cd999b218c26afc25f039135661c38d589abb08841234d5b8986136a683c4910626341a6abc21b1a1a34ec694cd290ce50ea61d483ee9aab18cc6a2c6c30cce0b626a1cb491a8a35546a14d4d8aa211526a1c4431aae35346a14d4f8b6617926a6cb1b007a353a6a1c443167e00fc6a6848d16362d3469680630c121a1431b8d4302b1353659f803f1aae34b40318b1b164e110c30486850c6e05640db8d4c9ab32d3c2338b369aaf2d2c2318b369a8b35546a2466b8d861a5c22345f98bf219aa6aacb1b1aa7059c5934d519a7e2cba6a7cd2f0c121a1431b8159036e12445938d4d837635245a64d4b898a13aa6a4c4c50a09351e1ca82190201351658d803d1a5e181436186671a822cda6a1c1bb164d350600e82d89a7f16645a94ce199c2199a69ec49106260bba69dc48b02b5346668c8b4c9a730b6459b44fb898613ea69bc48d0a0934d60dc81589a6706dc0594d318d82180c697c0631a5b007459b4d2b887a0f1a691cd23078d34a634286369a4f166c5a94d2587be0d02691c43d16a534860ad8d1302b208645a881b70926171467984530a15347e1aa8b4c9a3b06ec0ac4d1b88ce0b6268cc5c516a5345e2b484fd08a934561b883b09a27086c6804d1185ea1294687c45d166d3436243839905c10bc6342860884cb013c038422d892e0144178422b845609941164d0b88de164425e4d09808201cc00246178372056405686350d72185a683c3a505e13416005800701f5340e00380fc9a031204023815a99ff143c2bf856c842f01541774213842e0974109410387460baa07fc103001e03fa67ec031028913c606880ee89db13c422584ec99f711fc2524cf9856a089267bc0d101f933d61bd83ee8dab195435246bf8042067c097456f8b4e16942f3456b8ad611442b7464d843a1b5435f864c99e7124c2e2856899e30dcc28a4cef831a004a676c1b70a0933ae02582e08d6b18ac358c6b10d6933a60f2827899cf098413981aa99cb14243014cd785fe335a671c0630c4f189c670c6c30c09191e35c864699bf128c66ec15919b7142434e4cd98d82190a66bccd100c61b043014cd586120bf44124cd383160722288c4550b5214441f74cd18c6219bc0ad854705c1333e24684b8857f0a9415f46bd8d12109a2fec5fd0d793336360866e99970f6c1f68342999307242824cc7891a12da662c45d06060b5a661c6110c51330629d85b8997f100c1a142c3854a0b0a65ec5370a4e1152145c28b09b216c265dc68f0d22197a65cc4c5196932de15985ce8b7710242dd4cb58b4a16e42dd850f08e61152659c02d08ee08140bb814a8beb00142fa85f29963132c1984caf8b4e15442e683dd0a2932b621485c319571b3c343461b8d7e186a654c2b90ba1329e23d84a6994b117c0974ca388de12e2643c001190d167e29a859e99430c3c64fc49105e132760f2822685870a041614c9b8d821a7264cc0d1020117462d385d0992f0dc41f746b7831606aa357c6c10d5d17e62fc86b6992b22bc45683ee99271a143354c918d86189a647c3a5061a0bb2646c30f191712441774c89874a0c34178462f81a609e22fdc5fb0c5d01f608c807c990f11742528c8598ce0b62641c4c50a01320658482cd160931fe06880fa98fb03a4071801298f7100c1c54c7998d610a263bc371072131d633486118d72184233cc6d10cf11aa635c86a898e70ffc1a14c718b4a16ea637c6c30ccd19f6368867c98db1874344463f8d8e18fa635c6c50d1119fe348867e8c9f19fc348864e98d319ac342862c8b97169c2e54c678cce1b0c34f42878a3a0a1c2d74c65898a13a2631c18b0395318624784b6898311242b444bf897e11242604c5f88a2114c2804c5d8892112c2804c5b858a1b2a62cc07f09a6314a62bc4930ad1313e1428c4e98ab08bc13681d298a7062c0d84c518b4a0a7427285bc8d2b168434a4c4f8b420fec28e85ae989b30ec1604c4b8cb21876363861c989304d414a81aa988f1964324c6c70c91311606d85170719310e02b82ee9883079461fc18b052a09e261ec11307f6047261dc6c50cb11a561fd85ae8cc31894284c6c10c61141e283844f0a11180630086608be317c434a84468c831b443204c3986e20e32362c6c70d891b3e36886ce8c4301fc0d845ff852a06b2163c6cf0da2195a162c5ff0c41092e163824b058910b608983f504fe0472215c32d06810f2621683c90855) (q (ReplayFast.packedGroup 6 0x5a45914cf188860b5a64fc38b0d370f941a1467b8cf619a2254c69b00a2327c59c830316a9129e2548443094d337602882ec99b7014464f4cd7865e01f247bc8f511ee0fba62ac2b518a93346136822e998331bc16a4cb7866e0b5a653c46d0975323e06e85f499132d0c58c816916493216633839296a7336c1c946d18da22d4a30bc48100e6185a628c39308ba00946424b5396860c0c59a4b51808606e42408158969f2b141818abc968f04a41e34b3f9a522b0259dc597078d2c9e59383c70b2e2d12593c43d16892c6e23684b695ff0cdc66246d185fa0bdc59d46c7896216142c8851508a91b0e62f85668d83317466346b998be1822359c2190ae11a6e5a082f716711a6610c80fe8d23122466b468f8926345a30bc0430c2d1a162408b528d0712046534681807235ea331c03d1ad516860258d5685171684145411d8b4a3302089c1130239047e089811e8237044c08d45c18b461702143c5a1050d16be2d085ae8b6316842d845c38b46170a311c6630c451956348868e8c17195430545f78d0a17da339c6850ce519de35986768c771acc31d45ef8d8e17ba12cc6c704b10f4636883d08c971b44325467b8d7219ea307c6c30c1d00163608004888f1a6c22346538d32111a1e8c68107a117be34183d084b3194c12c40058bde00122fbc5f700092bae24a82ea9583012c69d4a9b8b5233c235fc4650d7d16ee2d285ba8d2b169c65b463980ae323a318c0571911036608b80d88a2b16a428a45c98b4e17222e6c5a70b99173e2d385ce8247045409144d18b5613422dcc5a50b7116de2d285b68b7b16942de45f3851a1a520dac40918a104061368267044d01160808b3f0c6201140da422d86e20eb2080c101045a0c545a3422d820208b402782ed074a2d1a0dacd27158106be0d7825f036908b657f8b1b045a2d1a1c9c45d094508b60808d6102020e4c0238631045a2d44240821b164e05a468086390caa1a946688575169e18cc36185f315360e1c5754cd19a4212841c94a9b8202032c0608d0915352d4e0b48d10966f0144597c49505dd08b618a83a3045918c61c98b3f166e2d1c59386311a420e4c59f847f165e2d4458d816919a21b0434e8d2a969b13142734b2f9a422cbc5a686310ae60e4c59f847f074e088458d856b02d2344468c4b4d964e2cfc1c98b3715fe0e4c58d8d0f167e18c42b98b4d16a5326e23f8cdd193633ea684c01f1a1118c61c98b3f166e2c9c0808d2116360e4c59f847f02d233ec34e86c10c6205640dc8d608cdf11fc67d869d0d8218c43378d6698830ad46204b3785f22cda690cd0f07252d361c9847f02d234445a68d211a4634b632a86389a5705a42514cdd8c6219bc0ad8d4705c1329e0b48ca703763372693c0bb0201182624986089a470e4c23f86a5094534460dd8cde9a0f107c6544cff804a35525a4c59b1a55040e24b8102947716cc29f46d588ba0b62080c101164d18262e28566859304840774101968e04046938b2e820328ec1c98101060e2cda080cb49168e28ec3048aeb02020e94697410194762d1c6a88b490c122bac5978d7f00320e4c0b9810515fe348c0808b5100c61b54305410180ae125c6ae8221059209140808cff01ae085236ac6550d4a1b52304cb49168e354451d839302e62cbc30483a3074a2d4457f847d007634b43c18d071a2134b61c98575169e2d4c10382cd049118265a38b2f1692354451d839302e6182457f805701a2040410c822116362d44240803d02b618e432a86a50daa1e0c1c38575169d1b561c981730da918261c9817300762c6c3048497092a0e1c5a88b4d169e15d46898cdb194d18261c981731a5a18240314d079a0e2cda304c3930902182434286371ab235d26bfc03d163535ee2408d6a9ab301541794d3f88ba11ec2514b49968e28ec1c98173167e0c045a48b2f0b1216545a88b4f1ade1a8c34286091a7e15cc6ac4d759ad62b026acc03f07260c040b98d59166e341c67d4d6f88b615d467d4b49967e28ec01f8b489aa713142e285009a7f34fc5754d518726126c0c14d3f807e0e4c18081730032018a683c01d072605cc621c6a316971a14304806296930e4c24d83251a4634b41c98b3f08fe0c041ca82e10cde1b04301817300c51b561c98b3708ba0bd423e84a28d7716cc273454f8c161b5425143ab8daa182a1c9cb2f169234fc5a48d5109220e4c17a83ab1af228ea1d5cb1b1aa62d246a8849107260bd4621854f1636086c6ba8b5087530eac1d446978c72111c32a869a8b7f015c683454f87262d245938d7b08da2d2c2378b4f08ae2c6c01e8d5109220bd46b78055158206e40aa86330c721b0c32a86970d7635d45a884890a1a111c2618b4d05d60e542a785bf18b90dfe1bf83ee9afb12446bb4c4398862bfa6bdc39305ea2d246a88491096d35d65a38b491aa212446ba83929af301441774d7785ea0bba6bac2f5020535be6a8839305ea322c5a44cad882a32b2353c6c30d4d35465a48d511add35c6233851e9adf2cfc6b78b2e8c271b043094d6f969235bc0be8d709ae70674231833b1ab535c61c982f5097e2d226b7ca3b07260bec59b4d6d99b207726b4c1b703b934c669d8159043206dc07d8011016534be0828afe8ccf00ac03846518da2194412c439396920e4c33380551582014451d8b1b006e2d1c59383130922) (ReplayFast.packedGroup 6 0x36fc0548bcb0b3a12dc21d83850896317428282b90b9a072416685ed04be16f20dfc45f0036120401c86050c0632442848ca502621a041a5815b03c60a0c0df81c10ca218f40d040cf81522e1c3068a9102c605ac5ae8bcb1b3630b2054c0a917950336018814881532bf4615860d152204145738d43185a1834548801900722e1c0b5863100c6180c284834b0902056c0e080a9181e30c424a8b1500ae0e9417940a9803200e40318603199a18141708353015217d406580cf019a0874327839a8c6318345488c3106120c0460f8c0f092a18c46ae4d438c1a2a4400c8b8715ce00e46e38b5d02c63584607848b175234d431b82f11a86018a6e3cba902f211c4618848d0c1a2a4400c8b8715ce00e40b38d61181e30ac245859d0cc612f431b82f5169537160198d9a9b872fc42358ac69b83164c6674dbf88de0bd425b8591185536f60198209028a0a6c2784dbb85b22fc26dcc03308ee082c0a54db788be35426a2cd450c0936d632381dc9b6711fc180801b1b5f117c6d84da988be11ec6448d509b0f005c01c8062986336cc6d78da9156a30c46c38c2d08f62c9c3068a911b6a00e457380bf183e2afc5f84db59b5e18345488da9156a005c59380629b670bc43518daf1862361c616847b1b4f2c9c6d34db18a9e018a6d7cd87185a18346d78a90873f0e841cf83ee9b53361c616860d152236a46d7c30717e136b619982d69b572c9c3068063152136a66d28b270c1a2a4405b8ae70072018c6188d87185a11ec59382f10d46369e1c98bf09b4b18346d18a909b3b080c0774d879862361c6078d9d069a02fc60f4d878c1a2a446c38da1807a2e1a6c3cd9d1aea307c3068a911b0e36846d1c01d17e136865d48c31164e183454880630c0614245c38d1d890a34726cfc22f048536765d48c310c1a2a445738d9d0a12365c5c34d9d979636743068a91175200e45938c310c0618940318d9f15fa35841aa8c0e9b3f367c55a82f50c1a2a445f882fb181e30ac1c38c3308ce35446458b5d000e366a6cfcbf10c1a2a4418280c5183d36763068a91002a006c00c8b5d15fa366e0bc84711b33080c0a54d97890a198a6cac46f0b1612da6c9c3331b2311ac16b4d75892235d26c1c485002e360a65bc46b196d134619684d09b1f07941144d8d9866119c6c5c2d91b1319b430580629b0f1834548830517e13616242803d1b07070c6c0c0631aff33940ac4d7b8b3a0c6425f4d75861e085a6b5c4910b3a0c4c25e4d618c1a2a440828b150b7e30aa6aec1051629355e3068a91020a2f2c1018afc9aab18345488d4385f62fc2593c60d15222e1c0b38ba88c1b0304306806f0c1a057c5e58b8717522c9c58a804702fa30b4240817716ba2ad40108199194a18942848d3515ce01340ac81bb1862324434f8d43165e303c64280bd183d321617e84a28c1b321455a8c2b0c1a35546ab807105ea0c5418f8c0f17e230b423f8abe9aaf183455a8ba9005a2fc45ae81af0332355a6aac051009a303c1a78ae68c1b2ad45938b1517e2008c19b8d5501762b9c03980410c1a01441a78c0e8c1b2c9c58a8ab51752199c0388afd005a032c5ae8199000a18340464d5598562ea418f8d5518592c9e55a8c2b17522fc459382f5062a0c6c18f8c0f183e30b423f8abf1aab05a45c34b27956a35545f88ba904ca00b45ae81af164e06646428d5786b60cdc1a287649aab2f2c6158ba902be05dc0be8b5d185a2e1c22f819909023544312862919221424323869f16a22b9c05e8c1f0946077417a82fd0376303c61883a515d535460108199025d351e18f802d02f609926a1c45d17e134ee23b814a9a5f11241774d2b805a01c2694c29518a5349e04d83449a3f123425d4d1988e20522644cc910d3e128a642c0c7183d31d6025848b1a392c9e0b08b86964b010c0dc848103bd2c7e13381b09633014468f4ac7804e0b62562c481163d0d2e240816b02b10d161a283d706951ae62e286b89587009416a4abf990a1d121bfc38506fd2af6291845495730abc1674ab78326115254ac44f09cd12a65638ab7008a12a458c8abf09162ae417a8ac3063e2b1454a8abc8d87124c3614b1995720bd418b8ac5157a120454ac16907261a7c637874501822a52563c045069e01145928b1900a22b1a592c4a9008a2c9c592831f16812d0e63782d2966b118c0398023033a023463a82d6964b2c9417a8b43191234645a885090d3a0e4c59a4b27862a2c9a691c74518de1a7c22e849e9a4310840954cdb891a2d5e23684b8964f2d040288b2696730cd46624b3596720c5459a4b5388de123c2be84b8969f10042db4b4988b2127a596c49505e52c9e1a882f3092a2d5a58fcb5316a12bfe1ff8340958f0d441798495163d2aee63786d49533039406c474580462bfa254c4a90e8a348455d8b2715851d16022834f0952336c0228745165a2d142cc84be8e8b0d3c0be8cdb1659185e0798744895312a430b8ab7158a2ae40b487130c2e06045618b49158d185e0228cdd01820d3c5a18b19164a2a6464486168da3117434244a98da212a40228b4f1a462c9c3688aba9a471b440228b4f1a4305f455d4b278b3a12fa368c4a9008a3374368834f164d1b4666e86d100893466240848b168512a625480449a2f123c2c384bc9a23165c25f4d0f891e15f46a14d0983d60362598cb31162e))) (q (ReplayFast.packedGroup 6 0x35cc26d8dc91bce02f444b4de7837a07723cec8f1067601a43b246ad8d5a23c419d879d037623aa356c1610d5a0cec48946ad82c2119401584c3002a045437984db0d5a17ec09980df116537866dd83ed07b621e44808de10692266c19d876502c224aa6f2c33b0ec93786232887902be1afc3168c931bc1378e0598c949bc321e400a899b1bb70cec16d4dd39b7a098413981b107da04541ed802d00660d246e9899b10f220dc465833b033a1bcc6ed813b1bbb037c3d04ddb8eca059c4954dd387b60fb41a48dbd006600b41308273036237746ed8119033a378419d8dd30f3937860ce881f122606ec0b387629bbb00b400a815f1bba06746f0881f122633660dd8485007a077466c81589bc30cec2318d730d56377e64982da9bbb00cc0168ddb8ffe212c08c886d0166211c1aa835110ca04144348639109d376601f8dd780c60eac1c94dd5817e073a6e9c0b31ba136ee6e98dbb10e9374e0cc819d11f937466e881bd037224aa6e8c3ed07c60f6c1f4888b037632526e7c11901653736059888e9b97244c0dc8896999309cc1348cc89b03046405981b71b0137266e48339066a21826e4c8690676262a6e3cdc702c205b44094dc791d6059c4074dc39b8605bc0b488ea9b8723ec0b089229b8309cc1348505017e07226dfc1591a6622a2644c16f191232926dec1170232004a6ddc19b10a104762028299023936ae1028146810f021c08f4da78b56369626583ee9b470fd45224da186e20eca6cdc371076e0e2a6c6c191039d31e6294853908a92fde20a8a311956109a5edc329064612441794a31855628c204fc09f024529ee5ed8a7b05f62fda61ac40d1869068613e81d5034107462ab841f0b9907360e8826703990a2e1f88c79051506860c481a09aef0ad408081ca9ac30ae42e74d5d88ee05226abc3f3050d355623a81489603036c5804cff88ea051a518c415146130d614f8c7098630fdc14546538a6216e22fbc5f70ca52ea620b8ba8985b0a9c2e0467f8cfe0e6a5f8c401053a10742ea82b718e217342e784df17e1023e049808e9857062c15c81ce811f023c0094c0f826a05fa2eec52f053a177420085b897e3124c65a4bcb8d9e170a5d4c5430b812e1e23a814a96bb0a341fd84d30b612c9e09a820e962b0dc41d74b018a2e08421acc32b06b12bf632a8422956b125c1754a9189f2170a3f9c5450a9a1fca522c0df0225133e0d8807b099e0cc21bec37d07dd28ce2a685c0843b03cc10e4a318a8a170233fc67f0dad1b2624b8d788af71b242fe857a942b0cc41f746518c3a186206ac03301a9051601981448c9f08dc11c84be8c1b11c40a340498c1a193c02580491461193e3068a45008e28ca306c03b007a00fc58040d388d63542067c471015300b40a440758152181463786511b8601d2054c6511b4a02a203ac07501a6033a2e3c48b02b102a60548daa8597338c6a840d396ba05e45e540a98c1a368454840758c1a2a446d08cff181e01d457e8c31092a02a402a864e80eb18345488cff181e034c03a8ab5002e30b46188495015201546bb8b2700c60bc435184a680eb2fc45d48b5d006602a402a80750026034458a8c31185a12546bb860d1522007422e8c2b05e21a8c6aa40d38ae62f2c5d48b5d185a33fc6078b270c1a2a441018b8709020b2c34e850901a50b2e6168b87090233fc6078c2d1862125405480551aee369a069c34b02b606dc10c82431862125450a8a130a0e141461a85c708a61334165827901a607c26aacc2d1862125405480551aee2c9c2528481170d33fe3068a911b4618345488c2d060211fc6d586030a12333467f82e09a87014c07e4cff872a33fc58a8b27170e34c634c8ac099ff2c9c0798ac1170d33b60798ac081ab03540774c338036338c6db4c2b964e18345488c1f8076018a5d4c60d025a060c0674ae788be128a067cae7170e19443068a91019e2d7400d803d164e018c3028c6f1b752b9e0678b5d08be30b4618845708d230cc61a848d0b1612e2337c41d0b9919460548c3105ea07046aa8c0e8383015459740cf9862183454880cf03820bd45978c0f060230b42468471097507060678c310382303c24a8b2f05e60edc615464f85e618345488c2b074a35720e0cbcb0c1a2a443278afd003207046168471170e00f45938bf11b1a3704618464f838230b40198d9b179507065e580a9170e122c067860d152200f459381c11aae080c58a8afd1a6218345488019170e00f45938631969618da0e0cb8709161834548803d164e070458a863115fa30ac3278c330b2a091410c8bf102b6117467f464f962a2e1c245860d152200f4593845b0c9e052c6828bf1043233fc0ad464f88b61834548848b007a2c9c618844908962fc467f863d99da0562318c0cf015200cc0688dbd028a004c6778075036107063068a91170e00f4593810515fa00cc0e040cf8c1a2a440548b87007a2c9c003805500a6303c58a80cf185a0c045e58d570383052c22b866f0ae609241668c34819f02a40298b15000e11c46ab814a815318345488b87015207040b180cf00662d720e0c1c10c1a2a44573803917e2007403186030a122e1c31881c10c1a2a44573803917e20074031860518de110c16c46319a6a2ea21d0c073015907065f8860d15220bec6078c2b18620c1c616848d05ea0c1460f82eb0742) (q (ReplayFast.packedGroup 6 0x23bc4a58033005a205c00a83db07d2017435f82d70cca1424379814708ee0e42379c033116a00b440b811702be04144688d0501fa08641d2890b1582250a35fc2f5060e0bec379894e80bb00b440b803304c209bc09d814300ba0c1c17d894f128612446b587a10421017609d8033116a00b440b8015022a0b5c33286bf0ef61c0c02e808112091afe01988b5005a205c08b8115020a234449d8d0501fa08c41dd812a82670f6c1f68349000621644a9833b1b7a098413981b1026600cc35f893a8f430bd4685894a8d7f241c45a82051bd61e82099c3db07da0d24001885912a60cec2318dbd002a098413981b111de04cc35f88168de7322c4a146bf8676118c16d866d0bf61afc0b1890a826723bc08a86f3002a00ac45a80df02661ab66ef862c800736f4130827303620fb41ed800310ea0d244cb86ad106600b46dd8a0b00d626dc6a288a9017a274c19b82f70f45351606389b7069e274a505c0031b7a1ab44198a0b00d62cba505c0031b7a1ab4419802d11fa36ec4cb8875002a282c6df80d31a8a18a43238dd313ee0c0c4e98de7017a22a26e9c0031b7a1ab4419802d11fa265c43a8dbf002a35f46a24dbf82c2249a6a2c0d30c5a324c65b88c9818e274a356c0031b7a265c43a80150d5a23f401988c913ee05cc1838d451be2249a6a2c0031b7a265c00a88750d5a23f401988c913ee0c1c0b9845d115235146c34a0f861a2cba464c997141e232417a82fb191626da507c167124d23264cb86ad11fa23246ee86050c0631bc2848d1b141e374c6fa89b7124e046424586631b7d37d623884911bfe164418984bd02f225ea6eec10500c6279c470803f0b7e26da356c16d01a618b41788ddd13ee1ab44db803f05f6018a6eec16d01a618b4178830700c6374e01e89268d5b05b4069862d19260bc46be8d87196e22a46ba89d2800736f4356800307d20f6c015838a8007000c356882a9b9301cc0464cd987da0f6c6e946ad84c209cc0d88dbd0d5a000c6fa819d07da0f6c66c8dc91ba70d1c41387a786721e9a6e4c00304c209cc0d88dbd0d5a33646fa819d002a3724231833b017e200c039808d0c2219a416d4dc984c209cc0d88dbd0d5a000c40f8cd99bea0fb41ed83491ba63364063802b117606746e480690eca05bc0358ddd1325374e1ed83ed069206746e94ddd8056241c2468d0b022a1bcc015802d04c209bc0be820d1bb937d600a87ff005a00ac4308dbb10a237d4438848d120e37fc18f8d0b02fa21726ffc3db07d20e2a6fec46f0b2212da6fac46302de32943168c9119261a7c59c886910da0c6c597886505f211fc25140038d5a36f40018dff10ca37d44388173092a00546fe849505de0c344364dfd90c20c1c22c8869167231bc34f84a308fa0bcc43683a3110137d635680031bfe219424a8dbd07b632346fa803305de366c1794df58006016c6de80151b762144232816d1bea37f26ffc0031b7a37fc4238e011c060bec4304e03802a00fc03186030a1221542458d349c03059c42a4dff802a02fc43482ff1bed37f66dd812f10a137de01f88551bc3059c2a7c48b1b01000e3568dbd002a098413981b1000637846fb803f0a9e36c4452892302ce122c6c08df985f6264a6d8c03f08b205cc180847f1b61153e2a7899305f62cd22a7c45902e60c0423f854f1b0d37de6fb819d07da0f6c1a48dd3130d37de1f683db092a0bbc17a83491bee02fc6fc4dfb9326244c0b98df09bf306746e988969bef00e459a8993122605cc0dc834b19ca361a6f0cdc91bc137d631486471be707740db8dcf019137861f683db068e098413981b11bc137c601e84811b0137860ce87a68f570bd418481c11365000e3568dbd002a1eac232816d1bc2000c01f82cb05f637be17f898a920b0374002400380b6005400182f501920704482400382da11946a886290c22067416580031b9202326f0c7ab02da11946de8015191a37841658ded807e379601e89169bc30bd448282fb131e0f6c1f68349134e10e41b6490582da11946a8862d192600544824ddb8b2e271a482cddb130d1eae356819d1b7a098413981b107da0f6c6f087ab006604ec0bc8349120a37926f5c11501be1bca6f2c1150de61e8406f88b6920f0f6c1f48390920b0cec4b347ab833a016c00a826104e606c41ed88eb02fe00f46f585bd120a379402d83ed07b60d243d589070b321ea428e803501da1e826f5c15f08de164c6f2848d096e23c417a84631b120b5a6f2c33b11e137860ce805b04c209cc0d88de11b8e1d9a6f0cdbd04c209cc0d883ed07b60fa40198471069237846d583909bc30674487896702ce379259ac33b16691ab6139826903961ab26e9c33b0f4d1aae3558c9305ad36d6648864499b3207c01688f08f3b36d431446ad9b7a098413981b11ba636ec6f086ad0f3a203c6e38cd911d51e763568dd31b8e1e726f4c0bf10051e763ce826104e606c46de8dd31bc2130c6dd84650d7e18a435484db0672191c6f381dd0376222c05f891a8f3b1ab41308273036236f46e98de11b76005442887ff08ca05b409786250a12215401e8d1c8d5b098413981b11b7a374c6f08dbb0d5a21443ce816110a91e7623284c3002a04bc31486a90c8e136c6e480bd1bce211a356c3db07da36f41a4826104e606c46e98de1098636ec356879d08ca1afc31486a90c8e) (ReplayFast.packedGroup 6 0x4cc381830710c2266c3e6817311e2225c0cc8db71b6a379a381c13300da1ffc41b880f033205bc6db86290c8e379c3e688028ce3208c17c881e8267182c036827304d21c0c41b87cd1006073c0de81330232045c0098033100e045433847038232045c0368173060e004c38187cd84e609a408c8dbe8e0700cc45d899b04e6045413481cf112e06f4338c7710df604ec06f87ae8c1701b433881730e06230c6f980170f9a182c4e3803f00c618141788c6f0d4602fc44386d51335221e69f86a586aa225a305c7cd0ce201b438188c31be605cc6f288a30d4a182c05f88869bcb01b4139826902320c340e580b31ba21ee2451c9eb1a7e263a443c0171b0e018c451803b0bf6221a4e3c01702e626ec4c38d3f0d460bc46f247cd8e06230c3e68d330ce201b46f98017000611d40b989c71bea283c6fd8479122e00f46c080631136180c28486809bf7117426280171aa6270c23e8dfb0c0a0bc463786a305ae1294199857509ce16cc4df4dfb802e37966f280629beb37d446149c7898a11d41f18269138e26bc24a845505e614042ad85cc938f283c4e34d33931e283c4c347cd80061314338806d0e06230c6f9801708ea05cc23f803f00c61814301860705e2183c66686470d461bcc1ca87cd131e37ec22d899f134e046421c858d0b6613a427385ed032e0ccc15d8dc903b634cc44b4dfb88fe045c2528573134e1ae44d18d0d01fa23523e6c67100da230c6f98173002e1f326f9c86d1c1e01b2461c70300da19c40b9849b1186005c6f98dfb1c12386447c4e09861a060c3c04df388fe00fc6d9806305e21a8c1c988f0918701b40b9886d10a2117c00d8e0900da05cc507887908f6128c1d58e0c8e0701b433881730e06382c436470380da19c4708870307da0f6c08c81171c220d0c00184750ce201b40b98013118613142758197026e385c70986070c8e37cc0364e1b836e373a70bc49b06521e02461c3ed07b638441a1806d0ce2126c4618e17131e0ca419b87e09c2f01b43388e171c21230e4e588c31315384603686711c3637ec70f8e111c31387e036804511f219c470d8dfb02e6384c3028c6f0e8a23c270ec1c10191386e00b817308fe00fc6198045069e22246c088ea9bf705cc1f683e307b60fa447b8de5186537664c38db311e11c0e00b817309360fb41ed8343064a1c0c4c3898b069e37ec44b4703802e1c0c4d587cd88fe3762381c117022a046419b8abf0ef61c0c23f8013027600cc3e680df117d38660b98c33007a247a70bc1170232004c01988c31c2b22ec700c5fb020a2352461c1731c021a7c63788c30e8a04142fd88da9c0334fc1c9847908fa380450e48c3822e0464009803311861d1445d4e13802e018c01e803b0bf6233a708c173033236dc6198629007200ec32381dd036e17ec6e788869c17382c7078851003638343028c6f10c2214400d845f05b13836031803b1c19383e0b98e0b022e0464009803310960414706c5fb109d382e432847f007e218400e8dd69c1321444328db3807e36ca338ce090ce220dc23d806d103e20ac3ff8e0b104e04cc55f4e0b861a02fc41b827304d2200c0e781bd0f713826338883710460d5440180bf1c07208c41b834d104d19c603681330006210c40f882b0ffe01b433888271c062afa338c4c5141e208c23f8e07107e19c4704804b1025382608b8d0d05c2202c35dc39501f919c6011845d0ce219cc6378c910d460b5c6fe8d6f0666203c41d84750d75381e2498d529c0b17342804e0388f211f423f883f104638061d182f29bfb05bc6db4df5822e0f6c1f481191be3004c019838a9bd724ac24989328de700fc170413382d2204a036c06d0266253c6f586f3102d37ae0368dbd0266253c0168ddf91de059448546f382d6242a036c133129e01b437988171bbb0c1c49f48b5889e13aa379c93f0606031c4a345fb822e0e9407e406d8266253c6de8ddf002a21641f6811507b61bcc016802b018e24fc47788b5128e0d0c3a283370cda17ec09880df0dd601b438146f38266253c6de8ddf002a205c3798ddd00c5377e22e893e9bbb1814637801505b224fa6e9c13f0355373621e82cd025504ce08b81190266004a6ddc17912751afe6fe86be983f0d0c2754133929604cc0af80031b76251c60f83131286051c246834d12ad051e23681470971307e60f8003026636ec0af846d019212ec1398269023212346dfc1cb016536ee0af8d7b1275307e099815f12960c7c0a384be826704cc4a546f3807a242a099c93f10b209cc1348133091a12444ab890b0396250c3798817018e0c7c4a38ccb066e0bdc034877a8de7012c08c82fb1b063732099c93f002a000c42c827304c204cc0158033102e06ac47786f312ae307c4a38d45828e241260fc305069a32dc4a1866d0b7e182c60f88d09a0b0c4c18c8a0b92860d344a346f388da0fb41ed84c50de613ac18c8342826724fc00a800310b204cc37982f506260c6418f8943128e205c01f83370f43018c6608604826722d400189570f4200b440b8147120a251c1a68133128524162368319096d1e86001846d006a0c7c0a384b68de711b413783e90d8f131425b86c709751afe2cb85b880bb045c07e40038006017449f41478b2e258a099c5bf020a234202ec00310b2254c6de826104e606c41f683db08c60cec1a48133033e)))) (q (q (ReplayFast.packedGroup 6 0xfb41ed8197033200143028c6f11960d0c69c89bf02f21c144b549bf94320d344b589871b56346c4df4a19933625fc68d8dab1431232e1f683e307b60fa447b803f1b8e23ac1a7848b1b022222382c34d032e005c1f683db068634e4660899a800b032c6f6806d002e032c0318167122e0d340368199032e04cc02480cb13c6000c1f683db068634e44cd8005120225fc6e288ca800b005c08a87050102037416a80050cc9278e438882f139e26cc00b82ff007e278c4c98cc10c0a36dc03149e3866e264a305c30513c6182a338c98f060a272a327c1ab09d9032e02480cb09220fb408b83db07d204643388c1f00260d0c019864f06260e2a60fc003019619c4262804908da0fb4139826107b606ac60f46718ce2204c024806d04e609a40e58837037621f641387ff07da0f6c1a1881f066e1eea2c9c46d04de0fa42628cdb08aa164c2c385148ce3000c065846d00da19c40af8167121e35ac48f467180da01240658491000611b41f68273022e09841ed81190ce2215401e8c8d0686090443080630c0a180c63785091a3a21e426284eb09ce06ac68d801308aa21f409b852319b532de0318ce51a393236338804910d20c144304671819635f43384ac393ae0c144cd464f800611b4139811704c2046426284eb0c9e12ea338c06d0092032c248800308da0fb4139811704c20f6c13783e902320d0c33884c509d6139c0d5801308aa04dc66d85230a2a16042dc4671802e045c08c8671002600cc646803d00c618143018c6f0a1234744eb899b11960cdc5614c8d8ce2046408b8013006622ce4598105119e16fc48f4671802e19c448d891311d6034c4f1cc69196d19c600b803d00c618143018c910a12347448080d313350b2e48d891311d60cdc0cc87a281970124099806d10e220bc4e78923132600f40b38017066e0c1403186050c0631bc28482d70886198c0ac8e1b11490126099806d0596012443889fb105e032c4918167007a34743198c911b7a00cc4c9860b11f5032e0368133009220bc33882cb0f9a36dc43888a513f6231c49180730072005c68e863313c617d431c80cb11b919c609980490ce226ca461c117022a00cc6ce46718266012416589fb06aa02fc452404984e6098402481ab118636f409b80331bfe0c6433884be918709cc001846d059601b413480bf039e32346cd8319118612ec6e884910eda059c6884d9b84e6046408b8261009206ac1ed83e91be13446495891719870d54445464f8c9e06aa646c119022e098413980490356000c23682f5191a283c2488013026e12ea646c26104e601240d5800305ea11b46cd88c30976124451dc96b05f6259a461c26104e601240d581170232193e09b80128c0f11b413083db097612fc22785910b2e16e42734241802e00744304049859609cc1348dd51986181c6e782cb11860d9c03682411ba20122120c15f02ce371c25f860d047e243a024c0031186181c165836706d232346e78a3b0092193c12080351b79193e1308269059e05fc688424187c616743278905078e31fc2478da08093000c236806d022e0464507876d002605fc1208c61009128ee08b83e9023228ec009803318f528ee13082691b360b3c6de80331475366e0bc8d7a947711b41ed83e90b2e241425f8451027628ec1c84cc38c0e04541b4812a8c0f0f6c30383e9198634ce18c83889987181c001846d09d613b41ed844f07d212dc35f83888c0f02fc001846d09d6113c461806d0c0e057c0b384b90b26243a303c273059609a40e7806d0c0e21b66e887708c0f330c1878319059609a41f1800309da16cc2e78119022e11b42758013089e114c1ed83e9096a181c2b48d0f075e08840bf80331b35181e165826919860c3c18c82f5000613b42d98119022e004c461806d04c204541b58049059e04aa024c3e907c60eb400a8117022a05e46e8812b01fa0aec02480630c0e191c0ed886d033224044448d8311d5330e00184ed08da13ac227852f096d230e165883704e609a40e58dcf10060d546468822811b330c04646bb846a0842165c003098a1aec46182ca941f26bc17d898e8d7f09841ed86be938f006c00b8850918711b46a584e9091a09841f1826907b614041b384b70ba616e42be85cc8c1705b406942cb80061aec099806d10e220bc4c980171b6e182c47d846b11860b2c01e892291870bd417d8b2f1365182e41784750c1611d46a58db712460d9c01e8b2f00c626cc30180bf0916221e284866311491aee001813300da09cc13081ab110e230c438819708ea182c4f18017141e26cc01f86bb08f236f40198923118e059c082806311ba180c02e8ccd072a1bca35dca0f1366005c4e38a031b6e121c01f811700c6180c6668d0d0de61aec46e49c7941e26cc4e38db71a660aec50385c5087217aa6dbc167124534ce01f801700c6352430381b70c8e076a4e3c58912ed269e24685009187000c262848d1b81221e0998003105e221c41548a382f2206a443c48d0ce22412305c2f5165e182c417848d096e20ac338c5971085182e17a860b05f626cc4d7848d1bb612da305c2f51326123425b898f0b2e269a099c60b0266221c17a8b2f0ce20c1c1808d32910f04cc30582f5110e209c17e8e1d1045221e305813305ea0c241808e1d13551c0e38188270606207a381c3070612262a099c60b00da) (q (ReplayFast.packedGroup 6 0xe30588f71066307c454835b00fe323c4fb8003002e00f40318603199a142430283ed07b601fc1a3811500aa014c4db88e112f6122c56082e102f203d438a86db010617d2647c8f71066005c01e80630c0a31bc3a289968c1723f43058996991b23dc50cca191065182e47b8833002e182c4a948f7983e22a403f88f6983f01fc60f8833069e26dc0288002983f029c1ad807f00b6032250cc305132d02b630980ac93c7058c18484811b5d258e058800491ef013400148cb80aa373a3d5c2ff0f5522fe33d82d690fb11640b584a290871c0c6eb898a907f251c4eb8d1d123520ee1fd828d0b61206e4b18167126d201e183898e8fff0d4c3dfc3510f4f0d3c4dd42bd8cb20af23cfc3fb0b610d4e1f683e307b60fa444f8c95069a226a16fc2df121605cc49142df82ce05ac4a7408b887604aa044c8170112200c1308273011606c405f87ff1066067466c41099aa632d2045c109000a0224401805500a61ffc40b800701160d4c0cc82df1146203a045c46d1026205c139826902be206c2c98837039606ec04586f9891e161c25c4593891a164a1a9c109000a02244018813102e00dc3638837091a0d4a363c1bb1ada34721ccc46d04de0fa424686c686a71314058850482130014044880300aa208c409848b0ffe205c41781690212209c17e8abf103d077e0ce87a6821302246f4408b9016204c41183e304d209bc1f4883f045e0ecc1cc821b0f6102263ff8817000a001c40981b901160224417816916a218d4323835310660b7c0ee40898112208c045881b021211b46b5882a8213022c40b8005102606e413480a704e607243ff800704c206c44198d19033a371c3b1408b902e204c0dc8269014e09cc0e487ff04c2022c04488230212205c40981b904d2029c13981c903be0c3c43e41df821211b404488230922001402b84b709220f8c1f482eb108616042cb83b08213057c0028817102606e43ff8037000e098408a83db105e060c0c2848116a218d4323810906a620cc23a81df03ba0aec0cb812b029a0da421f82050b7213b2212c4951a910d4e0ce81dc85bf065c45f4109814e0322045c1b1106606743cf408990560b743ff8073014e205c002803704e6045413488130392016424581b901e203241ad843b06a60d5441b8507119603fc10c815d0c6631bc08482df0112201c1c3881f1076008c68d40898c1e007c2fa80dd0112022c0cb819d03320ccc419880f08ea352a084c6f90f7e0fd4212868b0c36042400f8c8e9197045421d812b07c609a41d385cd059a206a45fc1991aaa203a434c117022a00644e38d9d1095211e013846b108e034a430c43f0b71001603680c70009211e63482d68ee70bf418189868e0b1e746fe454f8e0a261a165c871033223ea099c77310c101b62a7806c81970fb41f183db07d221940cc88f680db09cc09980cb00da000c13481c9108e0b2c6e8876f10a221a46fe862d19261d146e54869914a06e4491485191d606e4444476f898a34da165c0cb00da211c1348273039221a413081330356001408b811905960bd4009876f1b8621440cc88f1060623ea428c0690ec51dbe1f683e307b60fa43b78c8b117d0b2e036884704d209cc0e4886904c204cc0d5800507da045c1f183db07d204641a1801310a2370c1658317117f22fc48b42cb9b860fb41f183db07d2322c16588bf82c223da428c06b00d21db2423c26904e6072409980cb000a01b442a884710a205840dc81170232004c3b7c3ed07b60d0c03580690eda0d743b748698196153c434834f108d21a6139854f07da098409981ab0196001403683db10d20d0c37583371b7a22fc0cc806b0f4522fe1a7888890d30bdc3754773833223c2099c005022e046409946eb869e225a2a7c0bb0009032e00281170232032c099c02d0025032e48d8869000a01b4139826104d206ac022819902c202ec0e4889f03721d8c0348dbc809337146598390800b09cc1348119009222fc0248005104e01b406581671235032e3758003098a01b409980490196278c2468505000a209c4d5803f048209cc13481c90a9e246a375c049019600144d5882705f6262a002c6eb0482001403680cb06ba232c19b877310c9232e4c3803f069e225c6f089128dd700143ff8337103d0016001806d0266012406589e307da0f6c00286eb101e0d0c4658d39091a045c08c8013026e164c40d48cb90460d3441b46eb84e6012413481190dd622fe6df80c88dd70984139812d035601b400181330092032c37589e28d7f11b435f40058196001417f8305130d1afe262848d09d21afc25b400581960014432806d04821dce1a78df7108d001603681330092032c4f1800307da09cc13083db002e0014096860b03560d0c4c38d390e0b0d344cd400580da012409980cb13c6000c1f6827304c20f8c1ed83e9000a06ac47b834d12021bae6658d38800b001403680490266032c4f183ed07b60d0c38286eb0ecb05e44b546eb8232045c08a88cb0eca1bac0098033027e22fc06f87729197059c48b4705809201b409980cb13c6000c00b870511960f8c134834d069e26fc262848d19b616642c38e04937f0fb413983e304d20f6c1f481190396378a465c03f002e232c0b3890e91971e844b34705807e057c0bc890f069e122c6c08892800b005c0368049000604cc06589e308da) (ReplayFast.packedGroup 6 0xbc02781f50c0a37b403141f5809e000c6488abb117623c422f813109d607d4239899e909f0ccc19f8947198a24fa3fec1970149153e19f898a859704cc165894312ae0d542a7888e8f7f007449f4763835202922a7c0b91415129e01e8007002a3602165c2cb007a04cc03f804f0222129c3fe854f000e00540188063120206fc4df454f894e1ff401e807f009e000c08881150232153c19f80a5017206a44568901003606fc031454f894e26ec1f683e307b60fa44eb834f016e3252253c03d009e000c08a81191a3a1a14363863708ba065c1788063002a029419f854f13150b2e099804f0006045408c8917125636cc47581a90062029419f834d123504ce0278005006e04cc25388590596215400b806305e21a8c43642cb809e0b2c253813310b21d8c1208481000a00dc02780630c060bc428486a306961efc0dd8393127d1efe0028037009e120403186030a12056c10c8ccd04d2014c1f189bb11c627ac2d082e1143a0e544bf85890ad623dc2e74763800a00dc4a78871124627ec00b8cb6894f0b2c05f8003098a001416580530266013c3b18963094e26cc49188dd0b4220cc50144a782660b2c3b18005006e013c253863705e2090403144a7809e04cc16589630006131400280531a9220cc253891711b2344c4e144a7800a0b2c0298037094d1eae4688d0d12bd1d8e3d589cf060226aa253c04f0f7e005c2538763124623742d08a02894f11e418080630c060bc466686a3094e0e4c42788cf11b61a44472484f9a1a268a3dfc871109e215444083010b410b2e09982cb0f7e26ca434c88910d232d2444c3e304d209bc1f485150b6617323dfc89b1286013c43287bf1b0e180c2848b51122d0b2e00182cb08ea04cc444824100b6001402c847f060200dc02780630c06142466682e1072a22a4698888a91530c0423f8005006e013c0318603199a0b841ca82f10d4614243028c6f04d209cc0e4805b00b20d544548d31121522a6027830100060f8c1348b511a2213142828507106637ac2e68d6f125e16cc27389130666224e22e82d69113001401b804f129e21c445280170ec6018c3018509124621d6245866290d313142e2850285970b2c02d818290b31d8c4d987bf860e261a3b1c3011bf10b7e444835512010b2e02787168267016c00282df030609a402a8273039200dc0278003084a04cc49188eb1216215416589128267001401b813312ae27ec480887913360b2e1838c328267271c6738005006e121431b82f100c621a40e187630da204cc18382ca8da337744a74485890a34740ac838d8386223a16fc269000a015413981c900ae00dc003805b009e000c16f8185084a0e344ab893f1216223c4a78859060e360a1c6c04f0f7e0e3445688a511161b4444b438d871a180c17885090d4621b43408d9713f521b6491892b1a7e244a3dfc7bf060e23544618105117521a64528307112d206e02a80c88f7f23744618105118d0e360318d8710d10b7e1c6894f10b2001402a888f121600dc0278ddd1b060b7c4ab438d800a09a402a82730392013c43682df84d2001402a827303921094001404f80060e3416f838d009e057c0448817105e0ebc0b7880e8bf308d407f438d82be17e41d7804f01121efc1c688f710350e362fc815f08da0ebc00280070296013c04487bf040a37141f483db07191efe487816712750ebe01883ae8bf3013c2fc46db8b3212e22fccdc7121623bc0b188168b2717e46b845918632164425f43af88ea06a40a4404f875e013c03643af8f7e164c1d7815f10ea031c18f8667009a01444b78893069e25aa30ac06700d9164e3df83af02be164c43a80c7063e01c4026805101821b6c45b8893121e25ac42e861511a521d61d789728f7f1efc1d789768f7f0ebc49d8169121d0ebe1ed83e9075e01b402788cf11a205a40b088dd0092233238ac31f07590ebe1d78593800e00a400243af8e2a031c078815f07c609a413783e900da0134028887508da164c1d7831f0b3a345c11783b3168e091a1d7c0f107c60fa41d7891f02c212a22c9c59300a201343df406d818e030403647bf928e1efc44748759b86377c4a7471582be11d438a814a9067124c2824715840632cc48346db800a01340288947111e0d3c4a1434785ea0b62056c03f003a362a001c99712a61b6c1a38037124e1c54419801d02ce02b44db848b11c2000c4e980f1017e0162056c953124e1c544198167003a1b6c1a380370006274c02a88a90372018c30180c5015a01cc43a48e191c2014c45488c98c62198a36dc71510660c1c17d89f7136e279c46488fd08d60d1c49388fd02c60154454803712a606e436d887500e635440568624919311c44bd81791ad51c5600188c88db7000c06289d2868f000c4e980f5818a0012001c34711fa265c235802706b60f6c1f6834101ea22a400188750e2a20cc18280390db6362a47bc1151b991c561398261022a046401481ad01491b6e1a388fd02c6249a305c46b004e338c0974347800621d408b81190062004c1a389b701ea0d3c4544347806e0d1c493805100aa20cc4548997003a254c0dc8167158a018c4fb860308e2124428481590912284c4bd858702f212e21a3ca190c1601441a3460b800621d42fac0311b790d1e4cb82f7136d03d600180b710e9000e646892711ee20cc001816712a5))) (q (ReplayFast.packedGroup 6 0x9be01f804f00c6180c28480050222016c001813304de0324029883f069a3334284803f1256238c2458d6684df000c0888133007e013c03186030a12017405f814785ba34446e885c6826711b4262848d08aa12dc28083e304d209bc1f485510b9a365428a405d80060444236813312ae123402e84b7098a0f8c134894b0a0216142cb85cc8267181c0998a0a80bb181c4a380150266250c2538111009e24fc00e805d091e189c6de405d828e044449f801d0c0e04cc4a184a700ba1684001846d009e09841ed84c51aa6115465a850f09ce13a44ad8333032e06a423388ef0cc30b5c634812e8b43282c4ab405d809e04cc4a1803f094e181c4a3893f003a189c4af8487022e242c2d088d100ba0e5417080fb0cea08646968ac08c4f00fc0318603069e333444780530f55051e08886270c0e000c1f6827304c20f6c1a18d0512ae123469c81471b7606aa313c6070266016c19146078222181c18c894a8c0f000c08881331286252c1cc895706aa02fc44745fb88760db2253c2fb127d04ce4a584a705ea04cc02a888f02221244001839912ae0d444a3890507720baa253c13300aa242c01e8111009e000c4a583130732255c24286370f7e2d2a099c0151b79028619987fc802b04440018133127e005417d83051286251c4a584911a89005609984a71286001c00280150222013c001890b0142255c6c280b7111d02862488007000a11b426280a0894f001c00281330006044423684a712ae13ae3e6844386aa223a187c0b7000904ce1878133000e0014001811108da129c003891712561f34661430f8266001c088804f000600f41878a0f08861f346e884eb0c06142468e8159091626ea275c01500c5110e003800508da129a187c133000e0014001811108da016c027830f03ea110c253c4c5091a028622a80a1098a09841ed8501021304244444443802a001c3e68353071b00f403186030a1234743d3883e83eb001c002803108da0cfc18c81f4861f001c002803108da016c17a81bf067e07d6303817f0b3a2414227809309d506fe0df82fb060a26aa0dfcdef130d04ce00380050222016c00181f5037e34f4248802f000e04cc338803d00620054027800300c618143018c6f0a12347418782d711f227ac199860b032e34e2187c031009e000c221846b02b224040db846d04c20f6c26284550a0621a4050c4e7014213a2099c133117507d60888007000a00bc45941bf8922001c002803108da045c1f183e9061e328465384b702fe161c11d859d01f60ec2099ce01131d044602d80030266044436881bf06020c241838703100e153c4c381f5000e00bc70a41f5809e000c08a8119014a244c05c81970352120444b88f10cc6006c3308ca4837f04440998993060a03144e74111809e04444a78993003a248c0fa89b3037e122c01e8063094e221c30141bf8222248c01e81331326007402d804f000606fc03188fb0c0a11d41d781a9029a31bc0c282051a3627fa0fac111124600f4099894f132600740278003022a04640fa800700aa06fc452806311f6181430181a918de14240528d3505970ccc67841f5822204cc08b811903ea23ec018801283eb0444491804f007a264c00e80630c0a31bc23582d8837f264c235801d009e045408c80630c1618140cb8c6f1b5a0292088c13300b6000c16585fb03ea04cc001838d0222189c09985fb071a013c48986d5007a018c49f8dd110850446001854f00fe013c08881150232001c01b8055014a06a447880630ff6244c0df8896871b17ec0fa8133009e000c139811504d204641c68007006e01540e48681067e109405281970352018c30588ef10a2210a340c9470d02246a1c6c5fb03ea04cc001838d0c4f216448d803d0c4d21661398269084a02e40e446278902189a340c89f0c621a02313c04f000609cc13484251b0207221c6c45d0bf607d4099805b009e09cc13481cb0c4e242c4a389571b7a00c40c1894b061a1f341c6876c8c4f1b546e886270072018c421c60305e21424351834b10d9189e4458627007a1a1236ac05b014e189c05c847b123600f4421462787da0f8c1ed83e9192a02e44eb45fb8c4e001c36a81f5009e2164031803d0076233c2fd891e90b304cc31380310daa07d402782f10d462164438803d13c521c617886a30c0a31bc0278003122621b426284951a360e4c497847d08e624cc287845490b323c4475845d109f120425146278daa07d4099804f0006045c08c86270666216403186050c0631bc284884f198a244c340801300aa225a42cc117023200dc009462783ea1b54099804f022a046405281970c4e329431682f100c600f401c80b71115189e0018119022a02940d4804f11de23ac01e848100c6180c17885090d461a041a583930c4d1b56099805b00060b2e00a801d003600641654627912e06dc46542cb91e222ec23a83af03520534101818483eb04cc0278003059607d400a801d0032376445d847503520534101896683eb21640fa804f0006189c01f80630c0a31bc36a83331126153a36ac04f007e018c3028c9118de000c08a8119014a065c0d48ca50daa23c2313c04f0006045408c89ab067e02e4052889b032e06a401c88f500c6189c6524859809e21643028063007e00e405b889a90b331bc36a89870dd702dc37541f58006131404980950062) (q (ReplayFast.packedGroup 6 0x45c0f38c3e81cf0fec146811318b617ca070c0e101ce004a381c40306811bae2248d648dab03cc08546d184da097c10746bf83d214522c9c59300491aee107821100660522352c5571a0d1a060f380128ceb30fc0f484548b47100c2d183888ce3102c09146078ac6181a331c32d065e0652330c2b90b4e158c2ae863d956e09e22c6c44d089215b210ac58d042918c613c818f08a9189e194832100a20bca30ac1fd04f1184e07581228c1f13fc22a46078aba11522fdc3730711171e30082c08b8313f426845a387ca0d022d0c149005a0ca2241c1e50905163613681b28aab04d40c345518b4632b2036c58d00d9153e240887c8a5f05a459244eb88fe321225ec303157d0d4e29a83528083116c0204485850a2912241c295164d110e0b78da8884b010c69a40878512021a19fc2ab067d06fe14681be882f009c6c843e98096171a1f1c4771b5500960128d1a874305a45a8413388ea04ca067c17b019d021e1fc808687330fd4142842718da368a1c6c0e902450d4e0f280eb0d750d2e14683fb0c3a1b140898b010be50cfe20b8a328627107415b85cc85bf105421342cb88220fd42134241884e32ac2e041f5856a07220dfc3fb023d053627285ba828f15546a64133806206a40a64111807a0d2a084c48f0b0a12f2065c3a30ad5022624a850080db16cc02ec4390bc5010623e85750949005629785b880070054001882b008201b402880c7000626bc4c782f713950106027806d00ce04ca014c46b0221000e001802900a201b2001c015009e000c014881f062620bc40b82f510261204562839310061a7402a85090082125446582f3036e0e940ac80471015010602a87cc80070054044800300ba20bc020880f11460eba020c015011202dc00a80030052017441780cb104e205c40180410d7e0422020c5bf10160104001881f004e11ac0278197025e189440985091a3a0e6441b405d802a022402e80c50e05017600a80890006017441780b7100602240628827073204261a8883680bb0054044881f102e013c40980b7158a200a014c015005202240628029002a208c413801501120d3c02e402980da031c0148109009e051c4d587730265051e02781090052031c09982f905fa262a099c0650e2500a60148015105e031c01489b3002a20bc4e7813300d9042630a8108826701341a788a48223009c330410980520c9400a80cb818a022202ec0b7100500a600a8029063e0c640018e03098a123402e8cc88143122c02585090c79017600a831f016e0222014c00302660054027827304d2072c02e8029000e00dc050804d1ba2019438740a1802a013c00181150232022441b88131a3a207c7018633067e324405281970352203c045c02708d604ba014c015000600146de802903ea380a02ec8171286255c275894312ae013422140158006044405082f5026602840848a0f014204240df80a10212000c088801500ba051c027824105960bec48b803d1a3a18cc30782f50bf602fc06283331136022c4328dc9097e032c0bc8a3a859702fc3528986828f26ec17d899a8213016c084800500aa032408880a10212001402b800308da124417a84b707c60fa404589730b0e0ec4175408b84c209a42cb859d059e04540454109816e000c088827304d207241c680a1018a19c45618109060a0d4444b410992de23dc4ef40a180ba00540018111009e09cc08b826902320b7c12080a11aea07242128013006e03146e880630c0614243098109090a21541d0888a82130fb41f183db07d221e41d08c948143000c088801505be09040a3805d08da013c4c380a1000a00dc03186050c0631bc28489171a3a26ec262848d0a0211542828109036e139c16581588143013c001811502320cfc05c80a5113606a401c80a111e90b7e0a3835305be000c08884830eca0eba241c353028e245c01e805d05be000c088804f11ea006c03186030a1234744dd84c5091a120a050c01b00c6181463781150232182c0508d9086a7005408c811700260b7c0888003002a01740278273022a09a408c803700aa07241c68353075e06a40bc80a50666259c253c01d0f410e362488d4886a70e341a9898b107e0074318438d822a0464480899b0036182c03181970c0a02946378d9286a7045408c8353032e0294199838d1a3a18dc178806306a2007444b438d91d6244c00d8d891b210d4e36388eb0c16244a16fc05b000a206c027805d028e00146658037000604442368865002e018c3018509122e34744dd84c5091a0d4a0a3c111028e005c00c82df138e212c6e2885c85bf051c00d801d05be23c21a9c50109ce042422a42df800600540a3801d022a04640d480a50dd6153a120c01b003a045408c824111e20cfc3b14147807e00540278003022a04640a384a706a60cfc05c80a5032e06a416f860b112e0d544cd4353894e051c02e804f016e0b741a987ff071a246a253c111091a000c2628147090709cc134850504df02dc0e44109898a09841ed8108828f00140018111028e09bc029848d098a00fc02780630c06333428485050a0206dc2e388cf1a1a24cc2e2893684df12342628cc8828f09bc01f804f00c6180c284805d0222051c01f80630c061424241834d1a3a246c18c891e890700fc0318603199a001424182e100a614244958ced11c5120e241848b1255) (ReplayFast.packedGroup 6 0x232a3b1ca0b0ec52a6e19d82d6953316ac2d380888ae30e8c2b84a91860e2622543c9c914b726a417d8844947716942d3843d0bc526c641689b105f6264250ec99106062732505ca3b141605dc50e896d05f225a250eca3b141605dc06385ab04ea09ac2d380bb03922a1c50e8a5a950f0c0c4b84a5b931a22641a8899c948b291417e8303131129164d682f9131928ee0bb817b12f128ce2d585a71439282e0bb817b12f202ec0bb8a0b127a142448883a11129287624a850a94171a740bb817b02be282c4bc4a198926142a505ca0b142716ac2d389691a7e02244c04a0f941a34fc4cc4a0b8b4a169c4b6896913be11742b984eb12e2261421f85e2940711fc240891893ff26d44ca82fb106127ee22e845b134122fe19a8463117e0d8a4fbc1690096273a4f5c19b025d279e006833093c7010c0b481b9139d277e22e82f919f5275e24084a493a7100c34dc69b0721273e2408cde857b169c15e49cb803a118c16c48a3840a228a4e1c9c3181518d62128dc90c2218d24e3c2191581270e54582fb17d926ee00b89ba937f00f44ddc16700c526de2458cea8d570cec01186ab1ae50f5e1f283d7071126ce1fe838907bb0f7422049af81820d123b4c11305121da24d5c36907fe349422049a387fa0ed461c4215852a04d410a430b80c20c2a326c3fb084631ac2f941e383c619324cfc41505020a9c2e3842893370a0416f85c78b8e1a4a48bc2c1122e197a483c5df120d172e15c85ca932f12441754993879232ec46844d189ba13424c7c4e10a6e16f24c5c27b0581261e208842692ff0a1408945c1855a090220cc1930b810d4e1568418852f0a5c1a9437b850a368a0f7c1ef06f525ee139800309a609840d84977803601124b9c04b19351a46025869092cf09fc4b3496f82de05845bd495b882a256c213496b94c60c0c543411f8512047a052c00d000e02924b3c81f023d1d6620a84110eb1258e62d8c308c430d2c0df826d0c41252e0f4852b0a2924fe49f8b8e9287250c531894b150d257e14c85bc8daf2bf436b495b97961a1a4abc3c91976092a4a9c2a70aa1248e491893c90db002c0f380e510d9184e14b861292670dd4499438383d20e0a4a7c30717b1248e40e817312f1204e40989229287250c5f382fb1805252e17c8a6e92870c041838bce927f29640b98bc492770a6463c85bc848310541204813902624ec0b48a429277204c52d4035827600d249bc095002524ce0f38a98925f11d4054492b8a7a083a1c1c52b15350df61c1837c906f14ac41b4631852a18c2493c25b0ba11dce3b98bc291c70adc2ae88e28c2b0cec3d1420184021852491cb61149e05ac5c8491f80a61ffa3a9c3f307e21d4a48dc68104f1245e32a83c88a671494299479f99fe33f41a24513851a187436281bf0f3e01fc289491388ee14fa080c23b020207d2487c41f0b9d242e20f8d608ce30a6c338438d82d62d9a04ec407053602741c64239855e08e246ac293055e2352483c293002924060e18b6683f309ec0fc4511850216c2141c4970a2109660c4828304b123f602d810c91f703c462a48f9847633e247bcc65098a140a0a6c29d029923d614e8278844f08ec11348f183561314477c47509cd23ae03c833091a7155c46948e5825a144e26981ae86f3036c1c841f18a260de40f848e383da089a470c2b518c51b6615386d886f70dec28a48dd896a0f1419448db84f62342463cc3d0be6036c46348d9903e121246ac5df047308e41674015880a0052281c4490a051936079864c91a70ee468a48d1854e0b02296c4090a59233e0c289a7039914b6270852d0b6d19d615b8674919b10242dd85b909ba138455e48cb8922115243ec1f5039a09b443e48c78a2e20ba459c48902b1188e31188b28c9b0aac2a6864d067d230e0d588bb88ea00b40a548b788e206ba366c4d30689188e31186cd189d22ce1fd8484915b0a341fd861d0d8a22b2015c02b01dd22b60df8c590b6122a600780ee914b0ac416745338a661152451c0311a75227e018802f0419183e27e860e8cc70a6433185bc91370844019820e912f0a6429d84050b79223e201834907ca0e42445c4510971084e238846f04252226229844f0ad9221e1db837118f5220623984e88287050c10946d98db2170a43ec5c5044d21e667c8053039921c620f85d090db0834421814890d331740a4486588ea13a242ec371076e2166201838890ab113c2744851880620ba425c403192d08762a3821c907f14d4203883e819b210c066820c9087083423b8210907f03ac4174663841e11d435d41538cc609e20a8c15302a217da41bc0e5042120be1dc8c38905730ec2f9482787ce0f641c5482381e2042a3e6c48d0f99207e62582c090371944087481794aa2d9c0b18b2a8ffb0a540fe87fc902705cc0b38b6a901f0a3461e480b951a05bc520480785f229b2401ca4d14aa05a454647ff83ca0892162c07f05891d9614683fb0ec91ff60d282788ff7333c25c87cd891e17423dfc4b9199e123c2e547ab855a2ea20ffc1ff04f10b1616281be857b0ae415e4613880e184a3d3c2a305811ad60c781ac8a3f1ad428f47a1850216ba33ac5650ba118fe09a81ae857b13fc27e86748343068413e863f0579106620c8a908db3171c36c477386762ec23b2c5b118b606fa3b1c49b030919c605186708e1f))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac1ec85a704e2116c22e8307042e0a0c22a8479092a122c01b805700aa0144174880d045e074c4028815108220e410d81c30f621ed40ae84f50a921a5a245c45b060e085c17a83030c6620542d485ab08aa12541f083d907d609dc1418841105220b4023826b04e218e4406822f043620e440a827504d6072c40c8169091518ce0238d2a888f05a402186c6842f116c18382f508ee11d4224845d04d609c410b8d2f006e015c028880d102a20b441a883d100a120459288390986070c22388410196089417044478a1a086c2238d2d02b91816023807088b7011c24b845b10620bd42b8c0511a55125e23888ca88b70c1417a804704ea09ac4e889e512f2032c502863911be116c492821b164a27f44a881cb02ce122e0dd876a88b7032c1358271045d0b862d485a7092e15c211bc01d167106a62d585a510ca139c0d483331002008c449413388b633ec2b98abc808f282c0af87630916011c40a8915044224644908133126a1624170869f18de08da170c45d0b4a169c275891d00ba24e211bc0470916282c40a884f122904ce490859512620c1c0994221860e24842ca8931019624d4099c0530081032e2d485a70b12179a029c69f18de213a023ca0b026620840998a0b0ec6206424582370d3a14241d0880502be011c412804b1a3a20e411083e9036e032c24988411a262034029869f18de117417c8973105a03442ca88090c6620f2065c5ab0b4e142a023c2210266282c24582370d3a1424240815f008e032c51981b71042321c0ac40cb8266282c41c884514161d8c099881902be08dc34e85091a3a000406580470d3e31bc2c7883d1a362082023c1331416206424582370d3a14241d0880500aa057c17a81c110723474023880d105a0e9417640cb8ec61294065815787b20f9c1c440cb8916282c099876302be120440c82370d3a14241d0880502ae088466680cb1082344c4068605104a012c34c839505c23354562463385f20092302c053074a2cb440c827504d6169c0e5883903761f2c2a687c282af055c56081b7037620945198838844308dc34e850914161d8c09988190916057c2b984a5107a15d4420882d0197032c10c82211a022032065c5a90b4e032c62b882518ea20e211bca0b026608dc41044a58b5216943f4423794161d8c099848b0902057c22e84a5107a128441685a90b4e15cc2ba8841108a08dc17c88250bcf125c1d18566846f057c2d485a50b4e34fc41c85e5046e315a252c1330ec6282c2ca882c8267122c3b184a50c6631bc50c848b094a142434e85e70602057c3b186050a9e18dc178803d137616ac2d289fb0266010443f895d142104ce24584a50a121a740af85e7060233ec2b9803d0ec61814342854f0c6e0bc44dd8673136e0e542d388c9110615ac2498233141e04cc43d48838b56169403a888312bb06a443248c98b56169c2808afd143d181618089410c0a277c4ae85730aea232457e89608bcf12943198c6f09161d8c2f38a1913f6275c4c84a198b52169410289130b1e26a4427c45d13ad179e3b18595094a142434e848b02be27ec2f3884f06120c1c4c645e78ec6165425285090d3a18cc637848b090227ec2f389d7860e35022f3c9fb02be16942d38989134212842b985751352269421c80cb046e179a252c03d0916057c25282f5060e0c044a08d1d13122c944ce48bd93b226b40e088a08b2b16a42d282050b2a244a252c48b0ec6057c2d485a5094a0814489858f1352181600e82d8894b057c3b1848b0ad2129435182f1160200f40af8763091615a435182f10d3a333468e83a10902056c10c8111036e267444c86051a26235c0298a33131226dc1ca8c9900c6006445e4605933a16ac2d38a19134912964fd815f007a3474240815b043204440db84a50ae6275c0208b27003a26fc3028c6f1a812c9e2d485a7134a315c4ce49d78b4e141c50d4569890200f40ad82190b52169c4a0801d08ba0b644ae89d7094a01042b98961129a15a406588c91289275e00e8c4285b311742d485a5040a244c2b982d918ce275a464c5a50b4e116c0208cfb12c225342b9849312ca25642f1834d087225221d5c4a3075626fa3f4c20512251ece2d3850689171fa43d9876302f2282c4188925007a25440af85ab04ea09ac2d38995003a122c0e488a70a1611e4464448b817e122a3f4c7b30ec605e45058831124a00f44a8815f0fd12c0600e89be89171ecc3b18179141620c4492803d12a2057c24587e993fa347431b82f100c600744ca448b8ec605e43d98b01124a16ac2d3808909151a46166856e891705e44a88a0b02be26d43488afd09151a460bc89511416057c249848b940a26d4245883113a200f42d38995064a00744df86910c061fa42848ccd02b615344db47b38ec605e45058831124a254413a826b05ea26544ff830513a2279459281cb13fa06ec492826b04e218e408188df045e281410d87b2964b16ac13a826b0b4e12540e081c90a152c063b181791412166c4f24afd8b52169c2b38569072a086459f89b6919716ac2d488ca958b02fc4144ac38b560fac13b83e107b2269414189888ec71d8c4b44abf8922061255ec975147626123b1ca0b030a282c40e876312da0bec488827504d611c449e8abb095a12340e589810f7306ec3dc4abb8b5616a422a47638b5616a43b1897908e2) (q (ReplayFast.packedGroup 6 0x1fc13a8263036216a42d389f908c612640ce86650f5a249466689b7072a150c3048a0485c301fc13a826303620b7417489f9033a1ea43d182e106410ba623f8d2285ab229c4488169111904ce1a682dd002e02b4029806d009a16ac2d483e10b4e0f9c2458a0d066a04cc4fe847112b21fbc3f08455091e12ac50f892d0fda059c2a188390e2a1faa099c34d00a625640b4892c815b005c4c680ad0266265423882d38b5616a4114c48d08a904ce029891502d22502029c01700a601b42d585a5026623bc4cc4133809a011c3c080530266265422c847f009a005c251869d0a120b742d485a7064208a422482d3134a245457e8ac1077e1aca169c0530266265422c847f009a005c251869d00da011c2d285a705a508a6099801700a6265422c847f009a128c34e806d008e16942d38229134a0b4e48a8ccd0a122b044db854b0a9a17c43cd84d50f1908a60298017131a16ac2d48455092602b2099c053002e11c44c685ab0b52115424680ad869a2672029c01700da011c056813300a6036c00b835503a7209c2ca897082670cd43c440ad802e01b42d585a5015a042647789d4815b014c06d882700a6036c00b806d009a011c1ec83e7072202b4099810903a61dec1e2878a83a7011c026813302120d7c0e9878307861dfa0e9c3c507821e42099c3b70f01042602680470b4e042409981d30efa0f041af878e83a7169c2a1878507820d7c3c941338f1a150c3c3410988ee16ac2d284e70b4e27e46878074815b11fc6284053802e01b4026804707b2169c1f381d31b720e24099805300460cdc3bd878d05aa0f141db866518de1e2c3c385090d3e150c0848229015a11fc25e42298b5616a42d2847108aa123c27380748213013411484a5015b169c502856b138e2492029c133008e074c6dc83e707b20e2400b806d009a16942d380ad0212014c19a877b05a60f141e08c6f0d3e08a42f18a08845311fc1c94053808e36e405681090b56169c029821b0406112423a814513f2065c4aa84eb0d42191c1a68a0d1ad2142a029c0471b7208a405682e912fa013402383af1002014c4394229808e28441d7887e821311742338a00815b011c6dc82dd094a042424380ad075e119c50841099b8a11c4026804707c209ac2d3827107ce0c7c6a3878502120ecc114877d0eee185c2a688e6815b01340238487075e02b441a44a588e2013402385ab0b5216942d383350ef61e341e283b7078211543c58787091e150c2f18a248267074c00b813313a237144b8413383a6005c036848b13aa11fc0238db913b6119c02684a30d3e31bc6a08499094a20a2029c05302651296060886a8933008c54d448b8b561694477448788e216ac2d284e710ed0ba6060885e83a70f641f38391104e165445c4017802e25d4174801703a610e422d85831305116e2d285a70bc50ba64c2801785d2074c00b805d14490de62cd8690802f005c174435587b20f9c1bc40178b12005c21c8690802f16541ec83e70722162400b804d008e086c1018145089211d40ad83551062249457e816712a10d56422893902d62bf2174c1d307b20f9c4f883890afe12920e9c2e90636074a02ec59b00b90c6e2d285a7059a10fc2f441d383a6005c0268047018e248c3c041d385d2005c1aa805d0b3625e4174835500ba166c2b9831b03a625a422d87b31301116e0db8911103a04440b585090d3a277a1aac1d3002e0b7402680470b4e27944c889ed064e00b44ba8cb313de14342ba8c5d0436052c46281f30b250ba60e98017009a169c5048a21135211744b28507036e27dc49c421b806636620e9c54109e6005c16e84990b5616a422a847503a60d5405f88aa83a7005c0e9847705d2013410d83b9076e1f92174c57300ba28242ba8a2280bb16942d3805c843711dc22b81d3002e013402385a50b4e086c50484390bc60b862cd89788437130c24385a7093e1a7466685f10a1a086c2a487e70f320c6c41e816b1261086e3f186f3063620f20e9c487002e01344f2899108ba2aec23a847713d227bc261850d0aea127c335869e802f005c18c815d82ae011c6dc8826802f02fc062804708e2347c00b887b06aa212200bc04708e2347c1358275039e074c02683eb07c20f641f380170436256464a899d166a283200bc017008e11c468f826b04ea073c02685ab07d60f841ec85a507ce057425d8865066611e40cb821b12b224b464a81670c69086e10d83551121086e1aa888d02ce06ec3b641d3818e074a0adc27504c6056a0e9c04707b20f9c0e9821b1a6612fa10dc3d907ce21142cb838883a7011c6dc8591104d05762d585a509cd01b602383eb07b20d0c1d78340809b013403689b102ba011c17a84bf0b2e2a1a0aec15d009a01b44ff415d809a057418082f910410576036804d152220920adc0c3036101360ad806d018e09ac13a804d0392169c283815d135a22741a889bc82bb09ac13a81c90b4e141c0ae88a1069a22ba0aec5a70a0e0d541a789d882b70bd4319406d85ea01b40e980470ae101b60ae8497132a0574184806d0436056c0b58914843715cc2d485a71322085c2f389a4842f15cc2ba8969094a26820adc98d13222454240803d09421a74284815b043218e417088d704362692036c15d0b4e11644c6899113f6266403689a883a720840aec5ab04ea0fac2d4827707c2) (ReplayFast.packedGroup 6 0x33e26284c9039d02f622488b4815b109422284da81130cdc423406d8e2e018e24e875c80bb131428184e6809b31c461a84010255011e1468c4d10750096012893c808308d42cf402582d2244200bc43d06f100060208017092e0094000804d008e116402e8941122a00f40448685036e28cc4ce405d800201040268025002e125c023823718de1a7c2a7890d02e608845094047932a2544492801d08c60cd40d482d68083005c24b8025009a01044cc89f9003a11744948955007305ac24083aa802f009402d800106b601b400b804d008e262401c89b5064a01744dc83af10ce251419b81730ef5017600b8989007226d4000835b004a016c192806d009a011c19a877b02e6251201cc025002e262400e8001009a16ac2d48471008226e4231833505ae19a43548039032e356c11489bc8073005c4c48001008226e419a8025003a013423182d70cca11c402385ab0b52183422a80bd138208144b640258002005c13a8263004a11c424b8825019e01040d882d3137a02d402e4025802e009401c882480bb0d4444e4039802e00044c489b5128a00e40608866808300041ad806d091500e648c8a0300810096000835b00da009401c848b106900e601c815c808305a425e403980a200b40238040804b0134012803900ba265405d88a70182254459a887280bb0144016804700ba01044c8405d80020cd41ad806d008e16ac2d483d907ce017424a845508ee0e2402883d907ce0c54333839080bb24b44ac81690f11010618a807080730094000804d0b5616a441888391042116424a833508aa11dc41e803900822d24029cb430d3d01064188481102900e62ba8841105a032c40e4025804a2064000802510420cd4279835b00da09d4135813303961eea012c00106b601b40268047004a116401c8041066a1aac3f0831500a602d443740538f1213cc13a826b039e1eec0de82d48083116402080b51132278c48a404189a609d413181b103be218a01cc04d00020d6c036803908ee0f641f38941066a1f8418a8388807300b400084f306b601b4023826b0b4e05244a08c63066a1fbc27c87ba804b00044ca833512a200041ad806d009a0f641f387e1062a009423b8388804b0134000835b00da1f84279804704d616844928c6303761eea000c017015a01042698001004a014c4da80391061014e24b882502b6033a012c001015a010400b804d008e01744c489b508c611c40318dc500a623044e080250cca02f436d89c8817b11e4246848f137a2714261850d0be10176056800100ba125c4a88a9913fa0134023827504d624940e581bb0eda0c344f2405d892e25440b38924800302b400b800100c6014c0ab805d1391018e00b896c80030004056806315320c6c510408982d600f44e74063800202b4031830d164a2602031c0010b56169c04489ec800302b4000893d00c602f434e85090211014e0238db900a504260268819121a05ac2b440bd8082013440c854f1219018e00b80391289000605680bd000200e6016805106221812000c0ad08f6010422c804d000220840b984a30d3a142448a81bb02210006056804108b2013402386ab00c600e440088a3107a0004637869f021234fa000c04d1a36000434288148073013422c86ab09a600740b98d3f0d3e1a8c63782f100720134023827504c606c41f1887f004a2134101814480c7013424d89231a7e1a74357869f18de02b405e847b0082011c13a826b07b20f9c4e58c51026620246dc84fb00c60c341c4413383762052031c4f309f2072c3b64039817226fc0318039111902f60208459002e01344c486ab10ce02f469f869f18de030c4e58824817b005c020804d08b22624355886702e6030c4124041802e01044c489b9008e074c412892f032e0ebc4338023026626d4026848b0666224c33486111b9202f444e41d3808e0ebc4338023026626d44a2804d09160ccc48c8893035333844df4133928a01340998825123216ac2d38167007a26fc30185091a3a269c4de4133808e0c7425f89c90b3225b2020c04d008e16ac2d48497008226544fc83af08ea21cc22a89510046249423c849513fa06ec09980c7106104ce0b3803d1afe26fa020c5ab0b4e02240208109121a05ac0638818821305a40b980c7102901060208017009a011c13a826b133226744a08475158624540e5821703761a0c3b6803d06222082020c04d008e16ac1f5827707c20f640848a0f1a7e0ebc23a887b0506008c4968a13143e0b640208a1a82131a7c637845d009a011c3c0830d062227a423a848b03520ccc00e82d6815b16ac2d2806d0212247400b89ad092e274405689db0092263424b89d108ba0134099869f18de1264435894913c602dc45041338902127a056c0471b72074a029c595104d01262ba89dd12e2032c4e64017815a005c029804913a225240b4891c809302b4029801707b20f9c48e894902ce20a40248970815b16ac2d38133134e04cc05682dd066a0cdc00b806d091627e41aa83be85bb04cc056801700da0b74026848b08ce0efc4a887e1064a02d4504887305d20b82233c01700da122c09982dd009a011c13a82630b4e0efc1aa807f0362119c016886888cf0c943f043bf84ea09ac2d381c90a0d0d560298355077e24340b980b510290efe029816b02d202d440c435590b605a442b42e98ae6))) (q (ReplayFast.packedGroup 6 0x6040128911112a24f40dc8770807f00a424d80170002060400b803f0051012606882c8807f00943c04029805200fc02485971475012600b8974805325e400bc017063600fa00bc03f0052005c4a6403987f6259a014c0c300520e4c01f402980a600fc0008039008a2634235816f005227640698001008a05bc01489d900ba11ec4c6846b004e09ac1388a45143a0c1c065859b105201246fe813110d607cc05a88a1123a337429783a50576367a024c001008a11ac01385ab0b4a18b46488c930d3e128402489db08e60b54277405d800201140b7898d004e065c65286290c8e24740dd81dc8053263400080450b4a169c0448829060e00a40cb84ed11ee0ccc0db84170cca14240884029860e000402280270b4a169c0148ca50666189402e8509036e0446088891c8113067c000827507d6098c1ec85a5068100e6029803f000209d41f5826307b2169401c81b301120d040cfc0b5077d02261818001033e240c0b780c10111067e000819f088605a4476444388f60c0c1ec83e70886005c1c44443800216a42d2858f08e614fc1038c511161067e23d830302de067a1a0c3430c9d02260008903011221ea0d9c03f018606cc01c40d381a634fa0d9c3030002060c0d988ed02de1e020d9c30302d21e0201cc00111e6117c0d9819910c624541a088210612006c01c4341922a0004479845f0682278c05a8898868324545228a1d0b3602d444c852f057615bc1da8cdc83670004479845f03662084184801b007224520d9c27504c600040d981ab0682267448a80b5088e22621a0c7b3122a0004479845f04ea09ac0db81c90382262452289f683670d043d24053818600fc029899503660d0600b8a1c836700044798999033609d413181ad0f49014e06181b307b20fac1a0800104ea098c0d6844300a611f42408463123a0cd43d1819b11d9118e1818a45143a032c4ee4443807e030c1c9c01713c9014e23183d907d60d04000827504c606b402982f906060c1c02284f51052009c0b78ca50c4a18a428486a908860cec43580b507262282221c4f51ab622f41c9c4251239014e23180010726011419a87a3033a214c029817301822042029c05309450e4e2318027033632220d9c00113aa23fc4fc816f060627e40d98481125106ce00088ff033f11ac1c980d38b3a1a7a061c03f0b4a169c2cc82cd0bc900fe0d9803e814305f425f403f807e28244c28443139202844d48a5b05ee05f44f08d7b13e9028649c8443139200fc50485ab0b520284510848d12ca11542468001121216ac23689a9097a285a050c4f304ea09ac4b281cb0f7100fe05088450bd2110c4e4830108fe00044848ae706020004484803f0036310a050c443139224e402585e90002242422f85ab04ea098c4b285eb0d0a28844d485e713c2030c44281ab033e211c06983330c4a02f405045eb8886272417c89a88bd3000448481651271110e0d984428b3b31bc5634443888621142f58001121226a44fa89650bd228242df88e90076182c0cd8a1713ea26142ce8491163517a6221884512ca17ac0008909135211ac01380391271110e2f589a90bd2282422189e112ca179e00089090112179a221c00112122cdc0618a21110a110c4b245eb9352000448485eb14120c1c181884513c22cdc51080c3110a24e44b281bb0b2917ae0008909135211ac01389f5130a12442ce85e9108a0c144f08905142e259413b862d19260b6c19d80c5110917a624889f5130a0f641f3805102fa199c68583908bcf030444243498892159a0d9c965000224240b08938833f26a450b8001121209d41f5826307b222140d98349033e18522e3c371076a0e2208cc2b503160794620870f023225ec44f8013123e07222d0c2b310e1167e136825f041916560b781990e09164e04889368017002c68145918b22164c55583351545164e19c833b17b1164660a8aaf066e2fa2216c0db0859162613d89928b0709fc3d3457f8bd604722bac3f505be32ec2b5448787e6121a2b9c5c7084d15c620e85c88ad709fc4684569856e173a27dc2af09f5153e1188c9c893f0acc24f454b959e24045d54549812e06aa285c6d71461140e2eb869489f708c46c744c9966213240b7816116d513d6000804503362522275c2fd0612297a26dcb171646059c51b44c996c205945c843ab851e0eaa262cb5b02d22c820e7c1cf06f5130e5358a7705f22a3225ec0a10c4a09da252c2990ca5127e14985d7059d126613d87a6892f176c1598477851e11da11cc5db0471122e1808a60890f109c14085c688f30d7c214435789e60d5a23bc23f059d119e04c86128817102c04c812288b3025c6244445853e048a1f0c2b918c50eae1188ab886f3025c309430d851e0c321aac29904210c76202838a861b0794118821085e30a043d3422583ca08c4157822485170d7c14542e9854e0902170c401083a175422042dd88360eb216cc16f02c22e020edc19903b6034a16bc2b119a50b5619982da85a711944f5428381762b6213bc19b011508de0608aa683b736d40ed4229856e21f2110c41f07dd085e183880682bb0574407420592c6021a0efc40306ce0d0a0e9c3670689073e30e8689079106a621e8be482bb316c41d415b8a2e036c073415781b601fc269888e828b01fc3b2413387ca1c0a084c0c701822aac02281991735) (q (ReplayFast.packedGroup 6 0x1c9215fc2a504a30a043af42218e9a08841f8841308f21a4c30082bf0e41093e2fb872084431d341108565056e104c15283f108521a4c30084af13161c5c249873c8443104c15283f108521a4c300898b095e1a1c3a387170656245c2c18251049e1b941e88115081a0dbc110818f08b21cf20c7c18d031e0cc236bcadd16fe06e45d045f783aa255a27bc2950c410a06140891685e30bc43a341c784fa23420e2c27d0f4d02ae0a881c5038e02ac27b85f6857f09f415f46a38dae0d4a285c4150a1507c60f882208c431b14310417182e22caa0b2c165008918865ae862080ef115403b86a28eeb05cc0b38b848a9705cc0b68b5a882f105c2a543e787ce2e821acc41306b105964b781648ddf1dd41bd86ee8adf0acc2b7416596c605945ce477997ee1de21d9c41f0b8a0eca2dac5b509be2852100c20103551dde2b280488443169c110431d86e20c723b6c46d116d1bf61e98d248ceb107c33a44c1889a1302378cd57039e1bc2281c5030df91bfe39987271aae1cc237bc41f030a1f3435445038dfe0a1c37b437786ee140a2afcabf0d51140e2af85028d530614354817e85b30b645948b6502ca2e8a3b5cb67174e0594595416b979229740b58b6c8ec71d7c41d86e48c5f112454a4117822e18ba3a5c1350da23122396caf914f204145884715836211d40d543e796fe059c54241f187ce07c413c470587e60fc43de46f98c36208a105c859041631ea15ec41f09be138c15e82c719511bce29e88588db70dc41d680571a291afe15382a30e951ace204893a8d5f183c2c346ab90ba056c44346a988e212da351c18f0361136e2d3818b09b51a8652b8b6902ce2e3234fc2bd0395132e26588ea81ef03e407b8012895f075c12541ff83ca08ba000c00103fd122e53d821709162f32255c4ab095e1152261c37707610d561aa84c28d3b0704631469985ca0c8a2f8c5f116411a5e1b283c10645005614e8014828f051c2e541eb83d6004a2dbc3750b6d01de2718076890708ec29884828d230ad40e546858fee1fcc3ea46218c3a18822d1c3650782168a341c2a50e590bce17983248d0310ec5454673887e10ec5f6466b8fa20dec384466983ca0d2a0cfc29d033d199e124822a8b6f038c63d44fb8aca13ea130c41f06e210142d285b718e214dc12d82610ade36942e746538a6a2172327c23104dd07b60f6860e8c730a4c2eb85b88c6f0ddc35f4635831e063450a46338b8a01722f9c36706870f5c1a140b581d602d2145c413051513962728d26858b08d416241c38d8a187440781c30be517ae20d85ea8c2f14ec0da461587f20a120a2c24d0439039e07385170b460f5c2698145197d184e03788dc87270ffc1c94611883a176422043d9851e33a216cc2d907b1068e0d1820086ab0d545f782fb18190d56183830117ad0b160f28354823709ec06f881f0235039e20180e70be6036c36582c5193d183626e84548c13101428a42c985660a4c20482c88c0b17642b840438372010c0aa451f8a3e04c22c0c48f0b0212da301c111029117c60b68a4c80e7059c520402180e600822f5c371076a0ec22f4c533080e31f441745e7827e1a022e3c185005a06022e1c2d303361e7218cc43906322cea2d7c117011e25ea250c4a106f516ae15a8cd28b53107c2ab85d3057217322a7caf1020a29620d0c1d5034104460008110816b101405a42178606085a231c3fd08c5032e01e80ca807f0ed401f4049855e153a017c02f00910cf6204898e80ab176402a4029867a00a22cec311166d068615281a08b3700043fe459783d220da100c0010401161e20f8ca905aa0b1a2b7c41f058e173228ac41f05260acc164450383da1452164c5d70592140a2a4c5d3002914fe15985db03a114be1f9879689eb0dd41c5419f8baa067a20bc41715d206e45c444ef8b4a23d226dc2b904f104be1538046811b0a6c2a440218042023409744d187f2259a263c16102de2e1225ec4db02c205b452144a384fe0fe408944a18c3a1a2416541c38a2e070a249c233193912061f8842688ff0fcc3d0447d90560b0223dca8b1626041457d446388360ed422041c381b6268a0dec1c3037a2d8a22fc4150b85111605d818288871034222441789e6152c0de81bb15950f6658e816916a9058e26d8a4f02c62d821dfc81b09090e961d283bf15ee0c1457943bf85f60bfc57a43a5945a28ac17b8a2e87270d942204285850a23621a6c41f11a50a6614c824a8637160425c427189223562137c2b1031609c4137897a85af2c2c577810514ad09c616b8271056230fc0c5828f035604fc18d8681068302bc0e4431b856202c466942d7816e0b5a138c28f04e2000410782b1059e16942d381290a6a178a16ac19309a10afe0ea82be859301742e642c78ac2156c22a42999976109a13ac2a717520b1c2b5409f853e1034074809e84d7187436288c6845b0a9c13d83fb11b106ce30e86c5101e31142d741a5853216e20cfc41d0802173402e85ce822306940d3827881a70ff42e340cb82ce3472061c6f90b0e163205ac53b18ed0226497834480ef137c22a405d892632e463840558ab20c4a029c05505d900fe20d822c8053131c03b8330804b0094570834f180d00961a6835115ad005e012803f002e00a402980bb103a0c244b84053817e009600b802904ea09ac0e480010936) (ReplayFast.packedGroup 6 0x2c24167823d021a1c5c0b38b02850309441f88411084e1d1c079801701fe1a2c30d835f059a0a0438b810d161a2c2c02d83190aa90a060868b05161a2c2c0b98319161d094600b875483e3175c08e41c7838e1d3200ac5d30029071e0928017038e0fc420884270d1218740f841c7824a071a0c7c74d024a063c12882310232127c37283f10822109c34482950c421d7a128c18f04620464092849f0c06005c34482950e1218843fa418f831e07d6092874c831f0d7c0c741f18dca121439e41c78c061a2430e866a831b101c1c8411982321d82070c097046604d4624859f031a03840328c0e823307d41f882df0d2618040e38721058a07d400b811903e20fc4174854d0e8d07c61bc841503e20a1c32f41f18faa160c38441198502169416281f507e2005c1a082e905be150c34986010232045462081f10eba120c38b41f1895e1cba08cc3f106820b7c349860105d2150c2d2811907e20b7c344861d057607c42418251085a1bb208cc4af0aea1bec08c870a86830de41a0856b0e110a060fa83f105021d7a1a0c3f10cbe195416f42c583ea1cf4153841507e209ec2b942878caa1202140c2a71335094629882c48443153433f41f58e9a04943b08017084204ac20a83f10eaa109c34386cf067e1d1c37283f1082a109c344861d0d0e1b3c242861d0e0a1cf4148864f04621cbc31087ab0ebe23543ae41f1884215fa0e2c0670191061e1518486829f177c2524017802e1d4209dc13b030d050611e88a4816b1c8426c875e80f71c8c39282870e35005e301836d00f6088400b86930c0202d40a086a50b5213f40a781bd8536025c629825109cd050634986010281053e3a381c50e41050635f898b107e1cf205ac6930c021a1c367836d00f608840a78017037a07d40a08747016a12643d3827d0e35050614f840d057204540c5809718a6050426f81f106820cc20fac2b9083e10842f6890b0b9a156c34781f504a30a6c0c580970e2906f61af86bf04a2262c0de4251816a0942046c18b0119094635f825083eb0d7c0fa82a30f4e09f414041f58e3a0a2c3a441bd837a1d0a03dc60306da1a4c30086890d8a1a1c110811507e2005c1bf85a5081a0e9c13e82c111a2104c195825504ae1d841e8841f0cea0dbc1f784fd09960cc403d81f4874f07ac390437f813a020a088c4870e49027615a81150536062c04b808d18a616ac04e811086db053c3a640e981d2038c16bc0af0162004a15ec0b10399091666881f483d70ad408a818b0b5613bc04ec09d015e02c40f54221829e348208cc2350231050614e82b9031608841ed800309a617fc2de81cb028214a430742218572062c15e85ff02821a7a0a7c125029d0826390828b0ebd053e104814f120e1d7a104c14f002e1b94104875f0c121d82104c3f104121d745fb8746841310541f882090e0e109a104c64f07321cf20dec73714621cfa0a7c017037a053c0e7c2050e4106f614886030d1222b437241838826109a0a8c57b050d053e14586f481e301a40c14085829e1d1a00bc75106be1cbc11080170a7e0fc43b082ad09f21542041c75f18621c8200bc221024a03c400b84930442104c1db875f07921a24362818f051e18743ae86e50e0a1d8c3a3864d037e203c310846109aa1464042808301ba0b340a88b8281e3124c11080f1024a08843bb818f8e7a073c37240f18842178c07840178e5e088400b853f0bed05961a586e8802f005c0b284210e5e1c5c1b686d701760f9a0b2c22102ca107c00b869509e60acc09283c90d121b143438679092606f4167823d0a06063c36b80a7041106f614886de82cb005c11080f1824a0fc4285876080e302ec2f981bd159a06ec56440178442049400b80f1092608840c782cd0842178c1b884bf0e2e0594350802d04ca01c402883b2831f10841b640178e5e108424985e301e219d425f83c90d121b1430e8017048a063c409836d0d91063e37786f10e21005e39784210926178c11082b3083e17442b0855b01e20f2434486c5051e0db42a28103074e0b343648933002e1a842af86f7016e25ec16b826d031e18c41bf884285af25ec0d5800105ad1bde0648059011d157e3b38c310f2d050e29e80ed028503c6110837109261c9c16684210bc60f24345861b0566157c1d980f111fa1bda393c221059a108424985e304420acc20f85d10e5e0db42b086a90d9302ec2f981bd15a1157e2af80650d922cbc2d046df8e0e0f22281c3f10a06073c3d745459736305c0dd8b788a17151439886df0a16073c39483ab0e4d15162e0875d0dca15140e7874707561cf2383c6890c3a1c1639080870dc9124e1af84930e0917de1e486870d9e17da382c3c90d0e1b3c2fb872e8dc71bec27c870c8c07104c24045f786a61d822f9cb9f16fa06e456d44938c1208821ecc4030be50d6623a860284130d7c1ac400184120002157c2af07b111f615a849284d70a34135447984fe11f208cc2950231116615282a70e6910a6152872e84431d441af822108b21d3421487050e6a267c39944298e9a1164110872b0e6a0fc4153841508521a4c300898b0e4e11e405a86de88f315ac39a445984421d34152845908f21d4c1f883f50dc602d42c4873888f30fc41fa83f30fe21c1c48b80b504f61f3a22cc74d08b213e44a944598ec208863a8872f0e9a088415f42818502)))) (q (q (ReplayFast.packedGroup 6 0x14bc11c82518d12060a11cc61d02ae1da2110c24d04a20e0c11c40e588b6178c44b853b09a613740018181012e226c108827901ca064400980b100ca233a0c0c89709a6000c1368d63015e02c41104063827a06040bf846f0176018a12bc7990ef21e52128c2b90b8a156c0ce424d89fe15842d0423f88561402103c85d040e221a0d9cd5d0365030e3df80c31af611b437e85cc8473183c2d0422590261324063808883d31dac0f484c4843b0f1442c41e9898e1daa0edc06500b106ce20181fd04060d640998390833b2adc0e54195818202220bac175174905c60b8854b101505c65d3817114a906264018775071a2e9a09dc0690275018e0bd806280f7072403d826d113505d61438a8a80f701ec0e4416f84da03320b2c26d04fa2ada0adc4ad09661152055c0ab0399047e3078373023d050613681e90c1e072a08fc6b91296183a086c93f01120b6207ac2cd102503760228be5155a2e8460e816f03b5033e14781408157072462f8c5d092a2ada046c0cf110102160c582951ba502065718c0b069e306a031c6d1039100660c88cd6802f0a2c39780170032018c04081e5002a053c11f828f052e01240c38541130e1d7c2e081650d110206147823880c70a2c397801700c2125c00cc0150842006403180810c2e0212040c063003200541ca8421010202162f183aa8103169444b853b09a61374186822519ee00340ca8003055d018e00c80618e8e02343b04019802a0a3c03083f3130e1a2400c81e504620d2c23386e480331d741ca80ff07e6261c34585fd0c361a2436286870cfa192c208874700c60aa40798547043a1b54086839d0af2093400c8db10b61018e0798c8080c307c43af404186f204aa00bc0170ea9007e27c8760802f0a2c397801f002e053c3af8125002e0104372401f85161cbc00b81250366061c147801f0e421d7c372809b01021aac38b874f00c6095c03086890d1a1884289863b046204b40428174810308f40ad401f8366005c3ae875f024a1b94355874f0312065c0c3841306c2095c32686a30d0e1a2428d85190ec2190430e86c5101e047c3b180dd003e01fc040819d09ae03d43a382a9015506ce00b84090a2a04943b086e5055a0fd427c895a830f0fcc1fa86e680830fd41b883b9080601040d987610da60d4a020c41f0aae0d3432983710772061c36d83ad18fe322c02041d586c21d3a0e3c74d03aa1c8207cc0330d1103d62d384fb0cea03e40e3825101ea0d12145c01508ce34820a7c409029d0a060798547073509f609e892a838f071c26682ae84af104c1b0842282a70fac0a941578d8a187414681bf101e055c2d8425587e6261a115c36701cd061e29a8850820310440c340d7856a08ec2ac88e3020208ac6bb82270c1e02bc05880d70962171c00942519a921124632424f92d629e2122c05701f904660048118848301ac0338012846b301c570834f182d001e00380ee84470fbc2da84ce831f09ec0c782c083b302bc6c640d1875608c40f282930a76225c186889b1c0e034443c81d90399088605b80bf1236102429d80ed0d35082610484dd09c21abc16385290c6d0826204895f08321acc29c84ff0b0d07ee204863305aa181a0a3c2b90ba614b40a388cd04ba07ec30782d508a907ee2e98523195d051e22784ff028d07ae15a824483b302bc00941bd8466083a0d9c28d0365056e09a8c490e96056c2cf4145828a0baa0c7cc4703f5063630385d082cf0a74271846f0b79051602984950399048e19484910645046600380b28223155c30240eb84461982070c2b7045d023620a82ab0a9a02341e58240812f101429d8662802b00543a8408d867e03cc110407b8322004a019c2350cd1005608c825100f600541598208802b094403d81670232005c04680150065023632f86550c0500ce04b829b022a0fc43aa8411084e1a2436280e10e5e136c0de808d18a613f461584d3006602c405785110bce1d0424c874881c30a94257898b01c20bc43af40e18e7a038438b40338b4e0adc2ac85ab016200ca041c72103b21c5a03dc16707e2005c08c825100f61d5420884270d0e020c345861b0cf20d7c127872f0e4209f42b9825504ae0cac1e8836f065603ac221818d016e14dc293860f039903ae06d80e9021607341cb8356813b08cc3ff4083802e059c03d875507e2104421386870d261804325875d010605143a3408382ce09440f583f10e5e104421386870d26180432582a5095e15cc4c58717049a1cf410e80e10e8d01ee00b809d00f60fc40758411084e1a24362808281d70a2c3ab407b813a09440b3801707e21c7c20884270d121b1403d81110e4a095412b847f0656145c2f780eb031d0276140816707e2104421386890d8a094415d8119002e10842f6835f057e0b7c04e81bd09fa22242e5403399520f4c0c5829b012e023405781230066045c00942df86f21bfa140c25102ce046400b841305020b7c0de84fd07c10b7e3e28683090d0a061528413090e1d5a0a2c2a3028a1e9a128c167057634820e3c8330091059e3a68119038e059c12881f1024a0a02162c5db08ed0a061f88411084e1a243628281039e1d7a159c29f0a910a1e0b68b5885031b7461886e682cf071c1bc8166831f0dbc0c64167831e071c690801701fe0fc41288411084e1a2c30d811905660a543a380f30502) (q (ReplayFast.packedGroup 6 0x31242d584cb05ae0224095809509fa183c3038085062502560c2823b11c2317c2f2891306ea0ff44d9842f07dd0246470807d026e06bc5a6846d01e1023605f85aa811302ec2d54085886e10cc67a82d680fb02dc2d54039854e00e203dc18b11e2314a01ac565006901a61c5832306ea0912031c46d1699010615c866e8033096c58f401788e205ec25d4015849e0054609830517cd0056184894e800b13e43db400180021cf40028415073200543724005800a0fd41bd861d04a10016002870d002b01f40fa80150082236c32f8655002e0e5400c83c8802f07d402088db0cbe195400b875504aa1d7a00bc1f5002a005c1ca80190b12010200bc005002a005c04c844301d2036c0fa827b0eb2010446d86d90cae196c27986cf0c3630b42a0875503c6042c47d8746802f1cbc00b873d00c601041568005003e117c04286d280c7005c39e8041082a00140fa827b003e1b62020c0050ec100d607b83b0800b000439e807b002a001401a8755000a01a4209809707e60104080898700c61a4c300874704961cbc06b808280d30014159875e80830fcc208827b002a261c33880a3090e1a2406d82530c921b140fb88e50b6100d62ab841f022a169c1b8884b07720eb4196832f0db617a463e8495124e102a002c75d084201a4095808d002a01a414f840b067a036c04b827b012a001400c8957008203a4048401981320d6c0ea81df065e02243aa4005811a0a7c00a840b012e025413d80e301b60cf404f8099006a00640748013012200140ea4091853e005448b83c905461d1c34586f9012100d62088015013201a4020895704960a640ea872f0cae19641e683cb079e077c152867d05021c843a382b704b2078401a409584f6036c00a81b509ca145c1ad8917012a0f2204bc0690e99025634482530c9207e2048c1fb18aa07b4070408d8eba1d7c1f98d570d9619540c14089910e0edc2db82410d3231f203dcd2100d3049400080890dc2005403482c9083e0224000873b00f6005403482930bae051c2dd8089081218e426e800105961a2c2fe808d0e7d02260448068811b145c2eb85770a82172c27f8cbc81130054164840f024a0e643724069800201a2042c61d06f61b9203ec0010e7901ee03d80170e7901ee03d807d002a0b24207839880fb005c034c73d00d201ee09286e480d301ec29f80690ea901ee3af86230eb901a609284a10dc9019e0ef83c5065a14cc1eb4063854a121a030c3670c25007e00f872e80b3024c042404988d2147a020c1c70e5d00de5e1819b171900d61f681528003108400b8001002a010414a818b056209bc04d897b0401000600a8467084204ac00b8001006e0a3c01a80490ebe1b943aa82cb01f20182024c017000200dc01a81870ebe1b943b08415080609ac35e403785620b1201ac01508ce00040a78d208003005400b80010842119c09580cf006e12fc0db8035078e2e946148049151602ec06080c7011212a42ca8ab280932e940b98713060205146054035802e000421084670256033c01b84bf057606dc01a80c1018e02240f480dd06c21c4a01ac371002e000421084670256033c01b84bf05620a3c1678403006a243c20f84fd0b9a15bc29e86f307220e8c101835502e21c4a01ac017006e000421084670256033c01a84bf023a06242978256806f005c000842108ce04ac01a82b1051e0b3c10380ff1266047400c82410092164c01b809506ce0bd4067833300b227cc5458bed036605d42534059802e0004210846702560ac414782cf040e006401a80ff1266090406780590186062438b4059802e00042108467025600d4158828f059e081c07f8933023a006412080490b2602dc055805880930d9c65f834501920cb4274846d016211241794035856a0a3c11882ce800b0d9c0e2400188ce108422d80170256000401a81e5059a0ac4147800508fa0274114827d01d602c4187400583ca0ac4147801910da01242e2855d0ac621e42c980050026050c31e40358842005c233812b0002079416682b10bc6025c23e80d1013900660c880af065e024403e400188ce005c210812b051e0ac4166801901fe24cc0008067006a018c08f403583b20af42c9801301da01a401a40678842119c0958017051e0ac4166801901fe00040f8808d0a7a019c1e384bf071e036c11c893f0182031c0864067811a14f42248019002e1084233812b051e0ac416680ff0002104c0f8893300ce033410980db030e044c35e40678176019c03d40cd86ce1084233812b059a005c158828f064a03d46ac82390192072406d816e811b1084233812b002e0a3c15882cd003203fc00081f11266047c06683c7097e04ec00b842108ce04ac1588717127e02ec06080c7011a0d12066c1d906ce090407280cd0277050435d40e589721fec22784e90df9033619483870282072c10680cd032621941a240019266116c2f188970a76060426980971136084410780030002064400980b10156076a00cc42108ce04ac166801705620a3c22d80e502ae0064031824d033a12da00cc24d05620a3c09d8185017601940608dbd0032246c009859702c9067612682b110ba14ac307819c82af005c210846702560a3c15882cd01ca082420182210a7a217463b84bf01b6089411c41138c3a061c372815702260a243924225844a030440942398dda) (ReplayFast.packedGroup 6 0xce455240e5972a2e6c0498a5281c32f045d8806d1771037e54280771801035612d8d5e804711740118346819f2f8c5ff80771505033653a8069150102be07080af0a861f62059c0050c5d02be2a380e0805300a43e340ad95fe0ebc639409f84ce230c00c40578eba015c38b4097860e1d3a049c3050e9d023e181874e810b0b443a7405f80be1d3a03dc2ff0e9d01e617e874e80ef0bec3a7406d85f21d3a034c2f70e9d0196184874e80af12743a74035883e00d201fc303010900ae015806c80030074000403b880a01da007c09f00f9001e0078006805701f41de803e8023154c261400b833611940dc81dd0c8a190c353850901590026247831a800b0014063807d000a035c14e886100fa0014218802b0a76002c03e800506d2049c06b85a5071600ec26984df00060fbc1988009002203ba01dc0d700fa001414e803a8057001403e80d7053a00ac01dc43f18e100ae03e8005001616cc1b5874f06e20dd41c0847b048a270a014c7c10f9203a43db400b80fa10ec002c00500b601f4005843d029a047405180970075002e272800b005201f421980050182035c14e85a506e201ec07b81b08017001400580db00fa04a402d810f0ca2042a005c00b0a760e3a005c005018200a403e843300ae0b84093829d0056002c1c785370b6606bc0d8814b00ca33ba02bc97b01ae0a742d2801106ea088a01dc0a30ea21cf41fc83be805301f406b844108360534002812900b6044c08e80a30ea21cf41fc80df12fe187c30d810d020d002e049806b005a06ac66e81190316141c00f8234800b044c03e80d7005200540b3803b000a0e3c18e838b09ea03942d9800b01ae00a4002838f0a7613d418e80c9011e01e403480570e9e0e9439e80df014501e606b8029000a13d418e8077022600540b3803b00f204544cb86f680f3153c586400b80fa04a405b8d43035e05e408f40058052005406b8167022600ec0058077022a1d3c00284e506ba1d4203bc5270bf500ee0668014801701f4014800b01ae00540b38113024e0a74607803b08a6113c25b807717b6024c454403b802a00ec1c48527197a056c24880ed0e9d00ee06a817e8017002c06d80d7005200540b3807d09ca0a742d2841b08c6034c1b880f7162a17ac2f085170a7601ec2c081ad03620b94096808f022e0a8439e818f0e99001606b8029002a059c03e8005001600ec23180d30bd6149c5a98581022a2efa01dc005001600a400a819717362efc6e28045002a29e45ec8b11007605b430582f505f6265c5fa400b8016139406b807d053a169420d80d306e203dc29d807b005e06c2005c07d0052044c093829d19ee002c07f805709e20c8c29d81e501ea06f4088400581ae00a400a816700fa0b840898127071e0c7427a853b02521cb40348d4301fe331c06485ab182e01fc002402981ae01f414e85a500f2032421e842f18e216e4269802900060df203cc079016202bc03e84e50226035c1da83c1028a020c0b384b7089e0cc421785af01ae01f414e85a506fa033a03cc07d076a0f0402980d700fa0a7409285af0b4a02cc03c843d085e046a092c0d70106059c03e83c1022612dc22784e5053a16940068331016e10f4217897b02370df42dc40cf887a16e2002c005019e1cf408d86e28233024c08c411f821a2c3208cc6b70231045614e817902b6137c35a41138bba01f200ac01506521d3a088c74f097e0052086c74d00fa1d543ae808901d22fc43b0410b8ea2028c251874c82030ce43b940f986ea0e4207bc0d30b66118a07ac135027e12fc132808281e7026454e8335153d020e19280830e9d03c64a1874e813b027416140ed97762efc17f8a5881d704a403e40e984ea028a072c3d507b9038e20d807c80b301642d382b90e1e0b5c66940e18ff21fcc3eb40dd889a0d2206bc40100f901ce06b881702c201ca042c3370e8a19ec04240d78be22d9a068c4e10c19033e150819f08b1033625c8123097d001600287de81870adc30381ff0ccd02d615b818c8157002c13240838106122c10b84ea81332edc5e183371541020e2458083060a0bdc538408394ca0bfc5e8407b84e618d2036c2eb156a1254302405587f616b413f807d00aa011c142896708f20b04269873d00fe145c32c865d0c3a19dc1e183c1101e1d3c06d888f00fe134c3a8808d06760ce410a871700da0c2a02ac0990ec2169c2d6807d054610a43a380550eba188c39e83c10e9e020c3a882050e4201ec620806d097e10f4503408380fa10f4041807d06d2049c21786e501321d8405582a1054610a433785cf0e8e157430783450a7a134c4e980db02b902ae041807d024e1b941b486cd008d026603e856b0cb2070c1e1875504ea1d72041c07f0132026c37283fb0e4201f401c81bf0eca259c3b0861d09a60a8415184290cb2106433787470496181c041819b027a08cc59940a380fa049c372409f8802069204ec4f70cb1025e06f873c807f0dc420d83fd0bb2155c08881d1007e125413483891b4e14ca04ac44910a90246641823e811b02d43a8408981e61d1a000c305000222fa042c00106c501f6000875a80f701f4470807b053609740c58c49056a0244042848d0eda12dc47c82270b0a15f4278838e810b01f4470807b0b5602140d38444810b01f40d7813911c201ec046809105360a44131897b0316))) (q (q (ReplayFast.packedGroup 6 0x49609280cd00e200540598d78824b12446ca80d3132d04860668071023101ee059800080eb01d403d8a6300d229ba03dc07500f6024c5e7411f97762efc0348bb282372e645cd80691729046608c8bd9179e01e45f3411982322fd40368c12823301a40478c02808b01140348b4080fb168c03e401b803601f2056c0ad00f9045e1c9807c805700ac03e4041808201f208ac1a900f9044e2b8807c8223070c03e410d8c2201f2085c46300f9034e069807c820b0b8403e4103935601f2080c3b500f903f61e1807c81f30f0403e40f5877601f2079c3fd00f903be20e807c81db175403e40e586d601f206fc36900f903761b2807c819f176403e40cb888201f205ec43500f902e61ff807c816702cc05e4099885e01f2048cd590399022e03e83ff091a1dbc2158504810b01f41ff848d012101de16e807c80e7049c03e4071887a01f202fc32701e1012e176808280931a5c03e4001897e000425b40438182074a01ec0730b3212f40b14037897e00046304027820e00da00ec18b0d3a0722005c4bf198e0006000801d001611b45e18027003a002c0008b8c804f057c23680010016007423880450336009c31486470c4a142422484b302fe35e401e804300e20772021c6eb036e010c03e843d16f1010e1f48bb8804f009c5d8403d88e2000400e8045001611b4259844902be05fc6bc8c2117ca2dfc5d08c01004e066c02586250d8e14240728c22806f037c5f24027806e022a00ec0c7001612cc25884490d51006e340867300ee302a005c10d00160334021400b896611b423880850086002c00e817d02be04045eb8a6b167a006c1698625017e142443a8ad4803b2dcc05c8b708017002c013803d003a12cc03b8043010a11c4236845702be02e43568b4504ee304201ec4b3004e01dc042817d08e211b4258815f00922ddc5a08277007a189428480cb180e302c36086eb0b8a06dc4598c08804f05f4238805f147202140af846d14e609dc3168c93004e115c04c405f810a05f4238846d08ae057c06e805f146a292c01380ce81bb1994021847108ae002c06e802705b503760be8a3d00fa10e4520405f82be11c40be8085009614241f48d1d036e1bac51f8027010a05f4236845702be1bac0678a8e8087017c238800102fa03cc022808508da12cc258844d08ae057c5ec804314fa033e169862d1926026600582da808701d45bc8c1505a6189428480cb182e070456c8043084a08642448c1919e603ba03acbd914f201dc5fa405f81ba11c4000804502be02140be80f3096611b403a82d30c4a142402f407580ea2f7202fc08502fa0004259815f013212c4259800102fa02140af805f01f2032c07686eb036e05640aa8489043203d406740f996de01dc5ba40f5889a032c07686eb19e606dc1f48c0081db042c5ef409994c229b4523809901cb0fa40db86ea81bb16fc2598997020602be2f5807c810b05f400084b301ba2e4c4a38b9b14a2252404285bf160e04145768385015e05f425980dd00022e6c5c9846f14a202142df8b07020a2bb42368449068a04844cb82ef000e08f4069812a81bb02c45d280cd887e01f205cc43900f902c621d807c815f112c2248b9b14a201dc5cb899705de279c1cf4099813229b45238c7514fd026603b810b01962dd2042ca5100ee2e5a03acbf900ee29f2024c0f51511002e075807d08da11bc258849b001608cc39e804901ba1d7c1fb875d0a3a0542024c2330e7a01243a684290c2a028a024c07d08de034c03e846f096612c4224844d0ace0ff436082b5039a1a44058826d045e33dc07c80fc8017043403e84b3010a05f4000847108da11bc258849b089211340af800b009215b406680af019e01d419d8c5d039a026405c84391561033603e80dd01461d7c1218059039d012603e846f01a5002e086846f096605f4042800b019a11c4000804500fa12c4224844d08ae057c069856d0486033c0f9850d0262028c024862b0d62148407287db0a8e1f4a072c429008e0cec26840dd8baa2d3a005c07d087e01f4375817d08e211b423784b30962126c0af8101001613040698099815e03745d68b5f171606ec2e1400b80fa11bc258841d0b92034c2c6400188da12cc03e80010ea2002c19a809902fa044204cc07d066a0d6c08880c10131002e259810d001605f407281068017043425980010ea20d6c00580ed02260304077411381820392076c46d0b21039603e811501c9002e000875100fa11c4236817f018210f4076800a821b12cc224846f0225039608c807c80172fcc21e8be8800311b4238846f09661124086835b00fa0d14199815f016e030408b800101ca29545208a2900162932072c0c1016e039421e8a27147a002c524411780fa0d6c1a280c1022e29ac08cc43d14c5045e03e835b068a0304089811580f6041c21e8bce8227044c03e410d88da0d6c03e834508de12cc22480c1021a044e06982ea8223024c549843d1511039621e80c101c90436086806900f6299a086cbd3012629ca085c07701262fea06ecc2f186e03746304107820e01a403d8a6a820f29dc0498bd6819b03345fe8a8100ee2f82080ca93182201dc5f940f795122fa404b8c2481eb01dc60240f3808a25dc0138a60819b03345ea807b14d1033604980cc815f02bc34240998132040407940ef97da306c0498a8a81db) (ReplayFast.packedGroup 6 0x1c000800301f200ec0688123002603042d983d8803f000407c80070172000c00f8343018200542368020803f000407c8007000611cc010806f0e32003c00f85250056189a010c00101f2001c26980030092048c00a8271019201fc04d872518ca06840488732800f000407c80030002074c06080150246040c09980b9085601cc03e8c7b0b16328c0ad852b0a1e00bc00380af17b5007e228800f0165002e07a846d062e002403b4001801601c40004013803e000c009401f8176007c000831f000603040108c1d17ca2b7455680250cda008a012c003183a2e8469683a116fd00861a78ae5152e00fc56a401f80020c5418f800318022f5c606803f003d004e00980bb0101007e0608aa88027000418883170182306c5f68c29007e2aca000c001003e014400180a48003002c07e8003003e009400980eb017600dc000401f801602c400f8021012e01945f24021950a023c535401f80422a140838021003e2a32010c021004e3072010c021004f007c01340218126008200fc10b132d006607e800b00de12d40018014802f038c07a81168027006408c400f809a004c00780488027057c001804b001e004c01a83208027057c00980450015004e009802902be000c0608345197e0c7c05c83df01960cb4255808b002e0b340218d4f0685005e0af802900060c7c05c80c1197e0f7c065832d0956004c1a2845507ca022c0758017000a17943e6825b04ce027c10581aa802f13a4076801f178d004e026800f02be000c00980170641004e001802d002602ec0e6402d88da26ba009c60f0109003e0af804d002600b40078031092a00d4264815f03be0f7c1968449022e0374166804303a60f9405c803d0b660d0a021c0cf016a091a01ec5e50b1e087201ac15f002d00c6026801303a6057c016800f01ba03440338031062a03d46ac80c88063077c19783df07ca03740af8015022e189c26482cd0bca091c0358034805b12440ef81d3065a12ac5ab401380260304029804d0026030406e801480270134248800f02be004c25c8b190079004e237846d00f9003e0af804d00ae00b406e804308920b8c173821b0062134c1d7804f03be0f94197800f002a02a412088bb03ce036402a859a801f057c22482e305ce00c410d80dd01fa004c1f1879f012a01c4007401382be0ebc0ef832f07ca134c02780eb0492091c09f859b043e34240094031843603740e98703026600c42fa832f0296052400981fd0346036402ac21f01fd010e0af804d01ba015402b845508ea074c021831500a5015605c805480af037405c849108e2115402ac32d08560ebc65f402d809a03740af805700b6204c01680551a4e2e1c1f2820a80b7065400a4057809a0c54038816a80ab0374056405380e20622026c15f0097005c005404381820052020c32300e900ae226888a805311b402140258006042a010ca6b00ca2fba00ec0890ea9006e07180f501950066038801900e20094034808f1819006608a80211839005e00e807101d6000c07e80f90036005c08e824900320382012c11517ae01e45f7401781f203f400180eb003a006c0128041020202ac02d8017005632fc19683450052030c23989d301b6043c30c861d0146203c3af402981f2040407e809901d601c400e80410176006c0148003004a02ac28386c303d500a600180250ad200a2012c247004a0382014c1cd0051011607e84be8083000c00e807101f2009a00ec02b00e2000c08080f900a60074064402b820203e401580b700e2026407e8ab515d6047a015c01b0182000c0414025848e0062010c06d1801005e03880fd01f2005c25f800300ae307200bc0210226005c051402181fa03e425f807101d6000c08e804b0492006400ec0510149006e07e80f9097d006600c8069011e2ef200ccbb500f22eba00bc0550ebd002e00d80170006002c05d8b190031006e0018015002e0a0c0018015002e02ec56f808f15a5005e0058003002e0464028802106a22cbc613808f17d5005e0058b190042005c1a78bce802f000c08d800b004a005c010801b00d201140b0801d046d009601080a70922123401240218016000c0158c1b004202845df402b8036000c00581191af2000c0538b9b182605a40dc8495039a305c2238771177e05dc0844021800616645df400b8006005403a84910016000c00a899700e9006e0018b7916e2023c5c0801b16e2024c58c8a48803b11ac0cc802080372dc400d806916ed006e0018b7880332b4c56b806915b100360f7837701f5002e0858d9501a5000e05880e50036007405f80c501be03942ce8aeb164a2cbc071800d019a02f465880030a0e00ac00580f704c202344bd801907521732001c0bf01be0394597800d196202f40668aeb01c62c940e0801d01d6031406a804d18a6023400183a90db5007605f80df01ca01ec0598d4919060ae4020801d1a7213b406b805d04be02c402f81c10391007607280df017e02cc6a48c8305720014031801d01e1017e063805e822703ac3a640f181ca02c406380f0817f044c06680bf082d044e05f81cd0e5d006e06680c700350006000848d039a044c014411f81d607342e48029882e00a2052c10b05d9012e00a810b0096014c041404b800a01cc06480a50202012a03dc12502420334038807b0b32047a03dc12500f60482010c3370041)) (q (ReplayFast.packedGroup 3 0x44401985f9003a2c1a005c0010ec2044c07980eb000617943ae801b01d21d52004c113000203e40798007000604343a8875f0eba081431187210e7a0164214872f09a2011c03f84d3067218fc38b81d71735001e00380eb00261f74004800101f208aa004c00701d601cc38040078146004c003802100e2000c073875e800f001c000800301f2039c00f40078012030400340098002005c07585e500c2000407a8009001e000411587968013000400b80f501c603ac001844d0082005417285e5001200442c5800c800f000400b80f5000e03ac001806f0bca077c1f2800b06420b8c0334021800203bc07c81168027) (ReplayFast.packedGroup 2 0xe61b9400480050226001c000856b0cb218743a880870e41000600080f90006002408287608013002408980070ea21d7c3b08205045a1c8439e800b00321c5c097803909a60ce403f800d1a521cba006c295000612bc0eb8659013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24689 : (runProg 6 (evenMask 217) (s24689,get4 s24689 0) p24689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h56 h64 h72 h76 h79 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4237 u15 15) u56 56) u79 79) u120 120)
  have u81 := (R (R (R (R Z4238 u15 15) u56 56) u79 79) u120 120)
  have u33 := (R (R (R (R Z4239 u15 15) u56 56) u79 79) u120 120)
  have u97 := (R (R (R (R Z4240 u15 15) u56 56) u79 79) u120 120)
  have u39 := (R (R (R (R (R Z5288 u15 15) u56 56) u79 79) u103 103) u120 120)
  have good : Claims4 f s24689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5956,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1344,Z6664,Z1344,Z1344⟩,⟨(R u109 Z2358 109),(R Z7775 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3339⟩,⟨⟨Z255,Z6094,Z255,Z255⟩,⟨(R u29 Z1504 29),Z6860,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2579 49),Z3733⟩,⟨⟨(R Z562 u76 76),Z6386,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1828,(R Z7323 u83 83),Z1828,Z1828⟩,(R (R Z2834 u103 103) u120 120),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R Z6520 u28 28),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u106 Z2172 106),(R (R Z7612 u44 44) u83 83),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3083,(R (R Z5378 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5992 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,(R Z6700 u64 64),Z1396,Z1396⟩,⟨Z2435,(R Z7811 u64 64),Z2435,Z2435⟩,Z3456⟩,⟨⟨Z292,Z6140,Z292,Z292⟩,⟨Z1553,(R Z6987 u28 28),Z1553,Z1553⟩,(R Z2650 u56 56),Z3795⟩,⟨⟨(R u80 Z708 80),(R (R Z6424 u44 44) u83 83),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1865 u98 98),(R (R Z7500 u64 64) u83 83),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R Z2971 u42 42),(R (R (R (R Z5218 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1119,(R Z6560 u98 98),Z1119,Z1119⟩,⟨Z2220,(R (R Z7666 u64 64) u88 88),Z2220,Z2220⟩,(R u45 (R u29 Z3115 29) 45),Z5434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6024,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1457,(R Z6805 u64 64),Z1457,Z1457⟩,Z2482,Z3536⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6200,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z7087,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R Z2680 u120 120),Z3866⟩,⟨⟨Z927,(R (R Z6456 u88 88) u98 98),Z927,Z927⟩,⟨(R Z1971 u98 98),(R Z7532 u44 44),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2999,(R (R Z5245 u15 15) u79 79)⟩,⟨⟨Z1165,Z6592,Z1165,Z1165⟩,⟨(R u106 Z2279 106),(R Z7706 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3234 u64 64),(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z6062 u98 98),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1487 93),(R Z6840 u98 98),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2527 49),Z3619⟩,⟨⟨Z491,Z6274,Z491,Z491⟩,⟨(R Z1789 u33 33),(R Z7154 u44 44),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2777,(R (R Z5060 u15 15) u79 79)⟩,⟨⟨Z990,(R Z6488 u88 88),Z990,Z990⟩,⟨(R u39 Z2035 39),(R (R (R Z7567 u28 28) u83 83) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3042,(R (R (R (R Z5309 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1254,(R Z6628 u64 64),Z1254,Z1254⟩,⟨(R u109 Z2320 109),(R Z7745 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3306,(R (R Z5757 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5964,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1350,(R Z6672 u64 64),Z1350,Z1350⟩,⟨(R u109 Z2363 109),(R Z7780 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R Z268 u8 8),Z6114,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1508 29),(R Z6864 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2590 49),Z3759⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z6400 u64 64),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1837,(R (R Z7342 u64 64) u88 88),Z1837,Z1837⟩,(R (R Z2838 u103 103) u120 120),(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R Z6536 u98 98),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R (R Z7629 u64 64) u83 83),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3088,(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1409,(R Z6747 u64 64),Z1409,Z1409⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7822 u44 44) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u39 Z316 39),Z6150,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 Z1564 29),(R Z7008 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2654 u56 56),Z3813⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z6432 u83 83),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1870 u98 98),(R (R Z7505 u44 44) u88 88),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2979,(R (R Z5223 u15 15) u79 79)⟩,⟨⟨Z1140,(R (R Z6568 u64 64) u98 98),Z1140,Z1140⟩,⟨Z2229,(R Z7680 u88 88),Z2229,Z2229⟩,(R u109 (R u93 Z3150 93) 109),Z5478⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6032,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1465 u76 76),(R (R Z6811 u44 44) u83 83),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u113 Z2506 113),Z3564⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6214,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u80 Z1644 80),(R Z7099 u83 83),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2714 113),Z3876⟩,⟨⟨(R Z932 u81 81),(R Z6464 u88 88),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1975 u98 98),Z7540,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3011,(R (R Z5256 u15 15) u79 79)⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R Z6600 u64 64),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u45 Z2297 45),(R (R Z7722 u28 28) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3258,(R (R Z5583 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6070,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1491 93),(R Z6845 u98 98),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2531 49),Z3635⟩,⟨⟨(R u106 Z503 106),(R Z6292 u64 64),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1811,(R Z7169 u64 64),Z1811,Z1811⟩,(R Z2782 u120 120),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z996,(R (R Z6496 u28 28) u98 98),Z996,Z996⟩,⟨(R u72 Z2071 72),(R (R Z7580 u28 28) u83 83),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3047,Z5325⟩,⟨⟨(R u93 Z1287 93),(R Z6636 u44 44),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),(R (R Z7749 u44 44) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3314 u120 120),Z5787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5976,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1356,Z6680,Z1356,Z1356⟩,⟨(R u45 Z2383 45),(R Z7790 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨(R u72 Z277 72),(R Z6124 u88 88),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1528 93),Z6876,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨Z618,(R (R Z6408 u28 28) u83 83),Z618,Z618⟩,⟨Z1851,(R Z7370 u44 44),Z1851,Z1851⟩,(R u113 Z2933 113),(R (R Z5195 u15 15) u79 79)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6544 u44 44) u98 98),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z7637 u28 28) u88 88),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3092,Z5409⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6008,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1440,(R Z6766 u83 83),Z1440,Z1440⟩,⟨(R u80 Z2470 80),Z7844,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3498⟩,⟨⟨(R u72 Z332 72),Z6180,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1581 93),(R Z7020 u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2669,Z3823⟩,⟨⟨(R Z907 u17 17),(R Z6440 u83 83),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7516 u28 28),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2985,(R (R Z5232 u15 15) u79 79)⟩,⟨⟨(R Z1145 u88 88),(R Z6576 u44 44),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2238,(R (R Z7689 u28 28) u98 98),Z2238,Z2238⟩,(R Z3182 u64 64),Z5526⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6046,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1472 29),(R Z6821 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2512 113),Z3589⟩,⟨⟨(R u65 Z434 65),(R Z6246 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1725,(R Z7120 u28 28),Z1725,Z1725⟩,Z2731,Z3881⟩,⟨⟨Z953,(R Z6472 u88 88),Z953,Z953⟩,⟨(R u39 Z1987 39),Z7544,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3026,(R (R (R (R Z5281 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R (R Z1199 u83 83) u88 88),Z6608,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u45 Z2312 45),(R Z7735 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263,(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6078,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1495 93),Z6850,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2552 113),Z3644⟩,⟨⟨Z512,(R Z6362 u98 98),Z512,Z512⟩,⟨(R Z1815 u97 97),(R (R Z7241 u28 28) u44 44),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2786 u120 120),Z5086⟩,⟨⟨Z1005,(R Z6504 u28 28),Z1005,Z1005⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z7590 u44 44) u83 83) u98 98),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3051,(R (R Z5336 u56 56) u120 120)⟩,⟨⟨(R Z1304 u81 81),(R Z6648 u44 44),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2331 45),(R Z7761 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5984 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z6690,Z1360,Z1360⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7801 u44 44),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3433⟩,⟨⟨(R u72 Z288 72),(R Z6132 u98 98),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1533 93),Z6950,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2626 u83 83),Z3773⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6416 u83 83),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1861,(R Z7492 u83 83),Z1861,Z1861⟩,Z2947,(R (R Z5206 u15 15) u79 79)⟩,⟨⟨Z1107,(R Z6552 u98 98),Z1107,Z1107⟩,⟨Z2209,(R (R Z7653 u44 44) u88 88),Z2209,Z2209⟩,Z3096,(R (R Z5414 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1446,Z6797,Z1446,Z1446⟩,Z2478,Z3506⟩,⟨⟨(R u72 Z383 72),(R Z6192 u28 28),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1594 93),(R Z7083 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2676 u120 120),Z3854⟩,⟨⟨Z922,(R (R Z6448 u64 64) u83 83),Z922,Z922⟩,⟨Z1940,(R (R Z7524 u44 44) u98 98),Z1940,Z1940⟩,Z2990,(R (R Z5238 u15 15) u79 79)⟩,⟨⟨Z1154,Z6584,Z1154,Z1154⟩,⟨(R u106 Z2271 106),(R Z7697 u28 28),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3207,(R (R Z5547 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z6054 u88 88),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u29 Z1483 29),(R (R Z6832 u28 28) u44 44),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2523 49),Z3615⟩,⟨⟨Z455,Z6258,Z455,Z455⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z7145 u44 44),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2754,Z3886⟩,⟨⟨(R Z959 u17 17),(R Z6480 u88 88),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u39 Z2001 39),(R (R Z7551 u44 44) u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3032,(R (R Z5302 u15 15) u79 79)⟩,⟨⟨Z1212,Z6616,Z1212,Z1212⟩,⟨(R u109 Z2316 109),(R (R Z7741 u44 44) u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3296,(R (R Z5704 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6086,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1499 93),(R Z6856 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2575,Z3680⟩,⟨⟨Z558,(R Z6374 u44 44),Z558,Z558⟩,⟨Z1821,(R Z7265 u44 44),Z1821,Z1821⟩,(R u39 Z2807 39),Z5109⟩,⟨⟨Z1030,(R Z6512 u28 28),Z1030,Z1030⟩,⟨(R u109 Z2122 109),(R (R Z7605 u44 44) u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z5359 u56 56) u120 120)⟩,⟨⟨(R Z1330 u28 28),Z6656,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2338 45),Z7771,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326,(R (R Z5870 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5958,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1347,Z6666,Z1347,Z1347⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7776 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3351⟩,⟨⟨Z256,Z6096,Z256,Z256⟩,⟨(R u29 Z1505 29),Z6861,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3735⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6388,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1830,(R (R Z7331 u64 64) u83 83),Z1830,Z1830⟩,(R Z2835 u120 120),Z5148⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R Z6528 u28 28),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R u106 Z2174 106),(R (R (R Z7617 u44 44) u64 64) u83 83),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3084,Z5379⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5994,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1402,(R Z6708 u64 64),Z1402,Z1402⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7814 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3458⟩,⟨⟨Z293,(R Z6142 u44 44),Z293,Z293⟩,⟨(R u29 Z1554 29),(R (R Z6994 u44 44) u98 98),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2651 u56 56),Z3799⟩,⟨⟨Z722,(R Z6426 u83 83),Z722,Z722⟩,⟨(R Z1866 u98 98),(R (R Z7501 u28 28) u88 88),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2973,(R (R Z5219 u15 15) u79 79)⟩,⟨⟨Z1127,(R Z6562 u98 98),Z1127,Z1127⟩,⟨Z2223,(R (R Z7667 u44 44) u88 88),Z2223,Z2223⟩,(R u45 (R u29 Z3121 29) 45),Z5464⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6026 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1462 u76 76),(R (R Z6807 u28 28) u83 83),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2490 49),Z3545⟩,⟨⟨(R u72 Z392 72),Z6202,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7088 u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2682 49),Z3868⟩,⟨⟨Z929,(R Z6458 u88 88),Z929,Z929⟩,⟨(R Z1972 u98 98),Z7533,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3005,(R (R Z5246 u15 15) u79 79)⟩,⟨⟨Z1167,Z6594,Z1167,Z1167⟩,⟨(R u106 Z2280 106),(R Z7707 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3235 u64 64),Z5574⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6064 u98 98),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1488 93),(R (R Z6841 u44 44) u98 98),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2528 49),Z3620⟩,⟨⟨(R u106 Z492 106),Z6278,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1799,(R (R Z7157 u44 44) u64 64),Z1799,Z1799⟩,Z2778,(R (R Z5064 u15 15) u79 79)⟩,⟨⟨Z992,(R (R Z6490 u64 64) u88 88),Z992,Z992⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z7570 u83 83) u88 88),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3043,Z5313⟩,⟨⟨(R u29 Z1255 29),(R Z6630 u44 44),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2321 109),(R Z7746 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3311 u120 120),(R (R Z5775 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5966,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1353,Z6674,Z1353,Z1353⟩,⟨(R u109 Z2364 109),(R (R Z7781 u44 44) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩,⟨⟨(R Z269 u8 8),(R Z6118 u83 83),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1509 29),(R (R Z6868 u44 44) u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2591 49),Z3760⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z6402 u83 83) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1844 u44 44),(R Z7345 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2839 u103 103),(R (R Z5187 u56 56) u120 120)⟩,⟨⟨(R u93 Z1070 93),(R Z6538 u98 98),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R Z7632 u64 64) u83 83),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3089,Z5387⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6002 u44 44),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1410 u83 83),(R Z6754 u98 98),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7825 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3493⟩,⟨⟨(R u39 Z319 39),Z6152,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1566 29),(R Z7009 u44 44),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2662,Z3816⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z6434 u83 83),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7511 u64 64) u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u106 Z2982 106),(R (R Z5226 u15 15) u79 79)⟩,⟨⟨(R Z1142 u88 88),Z6570,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2232,(R (R Z7684 u64 64) u88 88),Z2232,Z2232⟩,(R u109 (R u93 Z3151 93) 109),Z5479⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6034,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1468 29),(R Z6813 u83 83),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2507 113),Z3572⟩,⟨⟨(R u1 Z408 1),Z6218,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1645,(R (R Z7106 u64 64) u83 83),Z1645,Z1645⟩,(R u113 Z2719 113),Z3878⟩,⟨⟨(R Z933 u81 81),(R (R Z6466 u44 44) u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1976 u98 98),Z7541,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3015,(R (R Z5257 u15 15) u79 79)⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R Z6602 u44 44),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u45 Z2298 45),(R Z7725 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3259,Z5585⟩⟩,⟨⟨⟨(R u72 Z180 72),Z6072,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1492 93),(R (R Z6847 u64 64) u98 98),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2532 49),Z3639⟩,⟨⟨(R u106 Z504 106),(R Z6350 u83 83),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7207,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2783 u120 120),Z5079⟩,⟨⟨Z999,(R Z6498 u28 28),Z999,Z999⟩,⟨(R u72 Z2074 72),(R (R Z7582 u28 28) u83 83),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3048,Z5328⟩,⟨⟨(R u93 Z1292 93),(R Z6638 u44 44),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2325 109),(R (R Z7750 u44 44) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3315 u120 120),(R (R Z5803 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5978 u83 83),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1357,Z6682,Z1357,Z1357⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7797 u44 44),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3382⟩,⟨⟨(R u72 Z285 72),(R Z6126 u28 28),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1530 93),(R Z6877 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2612 113),Z3764⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6410 u83 83) u98 98),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1852,(R (R Z7382 u44 44) u64 64),Z1852,Z1852⟩,(R u113 Z2939 113),(R (R Z5198 u15 15) u79 79)⟩,⟨⟨(R u93 Z1083 93),(R Z6546 u98 98),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 (R Z2188 u98 98) 106),(R (R Z7644 u88 88) u98 98),(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z3093,Z5411⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1441,Z6770,Z1441,Z1441⟩,⟨(R u80 Z2471 80),Z7846,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3500⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z6182 u83 83),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1583 93),(R (R Z7021 u44 44) u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2670,Z3830⟩,⟨⟨(R Z908 u17 17),(R Z6442 u83 83),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1924,(R (R Z7521 u28 28) u64 64),Z1924,Z1924⟩,(R u106 Z2986 106),(R (R Z5233 u15 15) u79 79)⟩,⟨⟨Z1146,Z6578,Z1146,Z1146⟩,⟨Z2241,(R (R (R Z7690 u28 28) u44 44) u98 98),Z2241,Z2241⟩,Z3195,(R (R Z5528 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6048,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1473 29),(R (R Z6822 u44 44) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2515 113),Z3591⟩,⟨⟨(R u65 Z440 65),(R Z6250 u28 28),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z7130 u44 44) u98 98),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,Z2734,Z3882⟩,⟨⟨Z954,(R Z6474 u88 88),Z954,Z954⟩,⟨(R u39 Z1995 39),(R Z7545 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3028,(R (R Z5283 u15 15) u79 79)⟩,⟨⟨(R Z1200 u83 83),Z6610,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u109 Z2313 109),(R Z7736 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3291,(R (R Z5659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1496 93),Z6851,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2553 113),Z3649⟩,⟨⟨(R u12 Z522 12),(R Z6364 u98 98),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7248 u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2787,Z5093⟩,⟨⟨Z1008,(R (R Z6506 u28 28) u44 44),Z1008,Z1008⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z7596 u64 64) u83 83) u98 98),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3052,Z5343⟩,⟨⟨Z1307,(R (R Z6650 u44 44) u64 64),Z1307,Z1307⟩,⟨(R u45 Z2332 45),(R (R Z7762 u64 64) u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3319,(R (R Z5857 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5986 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1380,Z6692,Z1380,Z1380⟩,⟨(R u109 Z2409 109),(R (R Z7802 u44 44) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3434⟩,⟨⟨(R u72 Z289 72),Z6134,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1534 93),Z6951,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2628,Z3774⟩,⟨⟨(R Z692 u16 16),(R Z6418 u83 83),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1862,(R Z7493 u83 83),Z1862,Z1862⟩,Z2957,(R (R Z5209 u15 15) u79 79)⟩,⟨⟨Z1108,(R Z6554 u98 98),Z1108,Z1108⟩,⟨(R Z2212 u44 44),(R (R Z7660 u44 44) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3097,Z5417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6018,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1448,Z6798,Z1448,Z1448⟩,(R u80 Z2479 80),Z3512⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z6194 u98 98),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1606,(R Z7084 u28 28),Z1606,Z1606⟩,(R Z2677 u120 120),Z3857⟩,⟨⟨Z923,(R (R Z6450 u28 28) u88 88),Z923,Z923⟩,⟨Z1943,(R Z7525 u98 98),Z1943,Z1943⟩,(R u106 Z2991 106),(R (R Z5241 u15 15) u79 79)⟩,⟨⟨Z1155,Z6586,Z1155,Z1155⟩,⟨Z2273,(R (R Z7698 u28 28) u44 44),Z2273,Z2273⟩,Z3208,(R (R Z5555 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6056 u88 88),Z141,Z141⟩,⟨(R u93 Z1484 93),(R Z6833 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2524 49),Z3616⟩,⟨⟨Z459,Z6262,Z459,Z459⟩,⟨(R (R Z1737 u33 33) u42 42),Z7148,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R Z2757 u56 56),(R (R Z5057 u15 15) u79 79)⟩,⟨⟨(R Z960 u17 17),(R Z6482 u88 88),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z2030,(R Z7556 u64 64),Z2030,Z2030⟩,Z3037,(R (R (R (R Z5303 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1222 u8 8),Z6620,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2317 109),(R Z7742 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3297,(R (R Z5739 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6088,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1501 29),Z6857,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49),Z3691⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6378,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1822,(R (R Z7277 u44 44) u64 64),Z1822,Z1822⟩,(R Z2809 u56 56),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z1031,(R Z6514 u28 28),Z1031,Z1031⟩,⟨(R u109 Z2128 109),(R Z7606 u83 83),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64),Z5373⟩,⟨⟨(R Z1333 u28 28),Z6658,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2339 45),Z7772,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3328,(R Z5915 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5960,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1348,Z6668,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7777 u44 44),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3352⟩,⟨⟨Z265,(R Z6100 u64 64),Z265,Z265⟩,⟨(R u29 Z1506 29),(R Z6862 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2588 49),Z3756⟩,⟨⟨(R u12 Z567 12),Z6390,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1831,(R (R Z7332 u28 28) u88 88),Z1831,Z1831⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z6532 u28 28) u64 64),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u106 Z2175 106),(R (R Z7622 u64 64) u83 83),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3086,Z5381⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5996,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1407 u83 83),(R Z6712 u64 64),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7818 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3488⟩,⟨⟨Z298,Z6146,Z298,Z298⟩,⟨(R u29 Z1555 29),(R (R Z7000 u64 64) u98 98),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2652,Z3800⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6428 u83 83),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1867 u98 98),(R Z7503 u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u106 Z2975 106),(R (R Z5220 u15 15) u79 79)⟩,⟨⟨Z1128,(R Z6564 u98 98),Z1128,Z1128⟩,⟨Z2224,(R (R (R Z7672 u44 44) u64 64) u88 88),Z2224,Z2224⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z5469 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6028 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1463 u76 76),(R Z6809 u83 83),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u49 Z2495 49),Z3546⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z6208 u44 44),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z7089,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨(R Z930 u81 81),(R Z6460 u88 88),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1973 u98 98),(R Z7538 u64 64),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z3006,(R (R Z5248 u15 15) u79 79)⟩,⟨⟨Z1169,Z6596,Z1169,Z1169⟩,⟨(R u106 Z2282 106),(R (R Z7712 u28 28) u44 44),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3242,Z5575⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6066,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1489 93),(R Z6842 u98 98),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2529 49),Z3632⟩,⟨⟨(R u106 Z495 106),Z6286,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1800,(R Z7162 u64 64),Z1800,Z1800⟩,Z2780,(R (R (R (R Z5069 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z993,(R (R Z6492 u64 64) u88 88),Z993,Z993⟩,⟨Z2067,(R (R (R Z7571 u44 44) u83 83) u88 88),Z2067,Z2067⟩,Z3044,Z5318⟩,⟨⟨(R u93 Z1281 93),(R Z6632 u44 44),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2322 109),(R (R Z7747 u64 64) u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3312 u120 120),(R (R Z5783 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5968,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1354,Z6676,Z1354,Z1354⟩,⟨(R u109 Z2365 109),(R Z7786 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3372⟩,⟨⟨(R Z270 u8 8),(R Z6120 u83 83),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1510 29),(R Z6873 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z6404 u83 83) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1849,(R (R Z7346 u28 28) u44 44),Z1849,Z1849⟩,(R u49 Z2895 49),(R (R Z5189 u56 56) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z6540 u98 98),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2185 106),(R (R Z7635 u28 28) u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3090,Z5389⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6004 u44 44),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1411 u83 83),Z6755,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7835,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3495⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z6154,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1568 29),(R Z7015 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2664,Z3817⟩,⟨⟨Z883,(R Z6436 u83 83),Z883,Z883⟩,⟨(R u109 Z1905 109),(R Z7513 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2983,(R (R Z5229 u15 15) u79 79)⟩,⟨⟨(R Z1143 u88 88),Z6572,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2236,(R (R Z7687 u64 64) u88 88),Z2236,Z2236⟩,Z3158,Z5480⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1469 29),(R (R Z6817 u64 64) u83 83),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2508 113),Z3575⟩,⟨⟨(R u1 Z414 1),Z6238,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u80 Z1651 80),(R Z7110 u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2720 113),Z3879⟩,⟨⟨(R Z934 u81 81),(R (R Z6468 u44 44) u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u39 Z1983 39),Z7542,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3018,(R (R (R (R Z5264 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R Z6604 u44 44),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u45 Z2300 45),(R Z7733 u98 98),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3260,Z5608⟩⟩,⟨⟨⟨Z183,(R Z6074 u44 44),Z183,Z183⟩,⟨(R u93 Z1493 93),Z6848,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2549 113),Z3641⟩,⟨⟨(R u106 Z505 106),(R Z6352 u83 83),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7230 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2784 u120 120),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨Z1001,(R Z6500 u28 28),Z1001,Z1001⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7587 u28 28) u64 64) u83 83),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3049,Z5330⟩,⟨⟨(R u93 Z1293 93),(R Z6640 u44 44),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z7753 u44 44) u64 64) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3316 u120 120),(R (R Z5811 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5980 u83 83),Z35,Z35⟩,⟨Z1358,Z6684,Z1358,Z1358⟩,⟨(R u45 Z2385 45),(R Z7798 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩,⟨⟨(R u72 Z286 72),(R Z6128 u28 28),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1531 93),Z6887,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2613 113),Z3765⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6412 u83 83) u98 98),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1853,Z7390,Z1853,Z1853⟩,Z2942,(R (R Z5199 u15 15) u79 79)⟩,⟨⟨(R Z1091 u81 81),(R Z6548 u98 98),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2189,(R (R (R Z7645 u44 44) u88 88) u98 98),Z2189,Z2189⟩,Z3094,(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z6012,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1443,(R Z6793 u83 83),Z1443,Z1443⟩,⟨(R u80 Z2476 80),(R Z7848 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3501⟩,⟨⟨(R u72 Z380 72),(R Z6186 u88 88),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1590 93),Z7029,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2674,Z3847⟩,⟨⟨Z920,(R Z6444 u83 83),Z920,Z920⟩,⟨Z1936,(R Z7522 u98 98),Z1936,Z1936⟩,(R u106 Z2988 106),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R Z1147 u88 88),Z6580,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2269 106),(R (R Z7691 u28 28) u98 98),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3198,Z5531⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6050 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1475 29),(R (R Z6828 u64 64) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3613⟩,⟨⟨(R u65 Z441 65),(R Z6254 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R Z7136 u64 64) u98 98),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,Z2742,Z3883⟩,⟨⟨(R Z957 u17 17),(R Z6476 u88 88),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u39 Z1996 39),(R Z7546 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3030,(R (R (R (R Z5299 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1203,Z6612,Z1203,Z1203⟩,⟨(R u109 Z2314 109),(R Z7738 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3293,(R (R Z5694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6082,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1497 93),Z6853,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2555 113),Z3651⟩,⟨⟨Z528,Z6366,Z528,Z528⟩,⟨Z1818,(R Z7249 u98 98),Z1818,Z1818⟩,(R u39 Z2801 39),(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R Z1013 u28 28),(R (R Z6508 u28 28) u44 44),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7597 u83 83),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3054,Z5349⟩,⟨⟨Z1327,(R (R Z6652 u44 44) u64 64),Z1327,Z1327⟩,⟨(R u45 Z2333 45),(R Z7769 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3320,(R (R Z5858 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5988 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1383 u28 28),Z6694,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2411 109),(R Z7807 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3452⟩,⟨⟨Z290,Z6136,Z290,Z290⟩,⟨(R u93 Z1535 93),(R (R Z6982 u28 28) u98 98),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2648,Z3793⟩,⟨⟨(R Z694 u16 16),(R Z6420 u83 83),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R (R Z7494 u44 44) u83 83),Z1863,Z1863⟩,Z2959,(R (R Z5210 u15 15) u79 79)⟩,⟨⟨Z1111,(R Z6556 u98 98),Z1111,Z1111⟩,⟨(R Z2214 u44 44),(R Z7661 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3098,Z5422⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1450,(R Z6799 u44 44),Z1450,Z1450⟩,(R u80 Z2480 80),Z3527⟩,⟨⟨(R u72 Z386 72),(R Z6196 u98 98),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z7085 u98 98),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2678,Z3860⟩,⟨⟨Z924,(R (R Z6452 u28 28) u88 88),Z924,Z924⟩,⟨Z1960,(R (R Z7530 u64 64) u98 98),Z1960,Z1960⟩,(R u106 Z2992 106),(R (R (R (R Z5243 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1158,Z6588,Z1158,Z1158⟩,⟨Z2274,(R Z7699 u28 28),Z2274,Z2274⟩,Z3209,Z5557⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z6058 u28 28),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1485 93),(R (R Z6838 u28 28) u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2525 49),Z3617⟩,⟨⟨(R u12 Z460 12),Z6270,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1765,(R Z7151 u64 64),Z1765,Z1765⟩,Z2768,(R (R Z5058 u15 15) u79 79)⟩,⟨⟨(R Z962 u17 17),(R Z6484 u88 88),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u39 Z2031 39),Z7559,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3038,(R (R (R (R Z5307 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6624,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2318 109),(R Z7743 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3302,(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z6090,Z244,Z244⟩,⟨(R u29 Z1502 29),Z6858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2577 49),Z3716⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6382,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1824,Z7285,Z1824,Z1824⟩,Z2828,Z5112⟩,⟨⟨Z1035,(R Z6516 u28 28),Z1035,Z1035⟩,⟨(R u106 Z2165 106),(R Z7608 u83 83),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3080,Z5376⟩,⟨⟨Z1335,Z6660,Z1335,Z1335⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7773,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3333,Z5939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5962,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1349,(R Z6670 u64 64),Z1349,Z1349⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7778 u44 44),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3353⟩,⟨⟨Z267,Z6106,Z267,Z267⟩,⟨(R u29 Z1507 29),(R Z6863 u44 44),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2589 49),Z3758⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z6398 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1834,(R Z7335 u88 88),Z1834,Z1834⟩,(R (R Z2837 u103 103) u120 120),Z5164⟩,⟨⟨(R Z1041 u88 88),(R Z6534 u98 98),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u106 Z2178 106),(R Z7625 u83 83),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3087,Z5384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5998,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1408 u83 83),(R Z6741 u44 44),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7819 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3489⟩,⟨⟨Z300,Z6148,Z300,Z300⟩,⟨(R u29 Z1557 29),(R Z7002 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2653 u56 56),Z3811⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z6430 u83 83),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1868 u98 98),(R Z7504 u88 88),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u106 Z2978 106),(R (R Z5222 u15 15) u79 79)⟩,⟨⟨Z1139,(R (R Z6566 u64 64) u98 98),Z1139,Z1139⟩,⟨Z2225,(R (R Z7677 u64 64) u88 88),Z2225,Z2225⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6030,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1464 u76 76),(R Z6810 u83 83),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3547⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6210,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z7094 u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u113 Z2713 113),Z3875⟩,⟨⟨(R Z931 u81 81),(R Z6462 u88 88),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1974,(R Z7539 u44 44),Z1974,Z1974⟩,Z3009,(R (R (R (R Z5254 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1170,(R Z6598 u64 64),Z1170,Z1170⟩,⟨(R Z2293 u76 76),(R (R Z7714 u28 28) u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3246,(R (R Z5581 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6068,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1490 93),(R Z6843 u98 98),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3633⟩,⟨⟨Z502,Z6288,Z502,Z502⟩,⟨Z1801,Z7165,Z1801,Z1801⟩,(R Z2781 u120 120),(R (R Z5071 u15 15) u79 79)⟩,⟨⟨Z995,(R (R Z6494 u28 28) u98 98),Z995,Z995⟩,⟨(R u72 Z2069 72),(R (R (R Z7577 u64 64) u83 83) u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3046,(R (R Z5323 u56 56) u120 120)⟩,⟨⟨(R u93 Z1286 93),(R Z6634 u44 44),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),(R (R Z7748 u44 44) u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3313,(R (R Z5785 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,Z6678,Z1355,Z1355⟩,⟨Z2382,Z7789,Z2382,Z2382⟩,Z3373⟩,⟨⟨(R u72 Z276 72),(R Z6122 u88 88),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1527 93),Z6874,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z6406 u28 28) u83 83),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1850,(R Z7347 u28 28),Z1850,Z1850⟩,(R u113 Z2921 113),(R (R Z5194 u15 15) u79 79)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6542 u44 44) u98 98),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z3091,Z5403⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1412 u83 83),Z6756,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u80 Z2468 80),(R Z7839 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3496⟩,⟨⟨(R u72 Z329 72),Z6156,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1580 93),(R Z7017 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2668,Z3818⟩,⟨⟨(R Z906 u17 17),(R Z6438 u83 83),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u109 Z1906 109),(R Z7514 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u106 Z2984 106),(R (R (R (R Z5231 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1144 u88 88),(R Z6574 u44 44),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2237,(R (R Z7688 u28 28) u98 98),Z2237,Z2237⟩,(R Z3181 u64 64),(R (R Z5517 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6038,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1471 29),(R (R Z6818 u28 28) u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2511 113),Z3578⟩,⟨⟨(R u1 Z415 1),(R Z6242 u83 83),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1654 u88 88),(R (R Z7117 u64 64) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2726 113),Z3880⟩,⟨⟨Z941,(R Z6470 u88 88),Z941,Z941⟩,⟨(R u39 Z1984 39),Z7543,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3025,(R (R (R (R Z5273 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R Z1198 u88 88),Z6606,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2301 45),(R (R Z7734 u44 44) u98 98),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3261,Z5624⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z6076 u44 44),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1494 93),(R Z6849 u44 44),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2550 113),Z3642⟩,⟨⟨(R Z506 u76 76),(R Z6354 u88 88),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7240 u28 28),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2785,Z5085⟩,⟨⟨Z1002,(R Z6502 u28 28),Z1002,Z1002⟩,⟨Z2083,(R (R Z7589 u83 83) u98 98),Z2083,Z2083⟩,Z3050,Z5331⟩,⟨⟨(R u93 Z1299 93),(R Z6644 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2328 109),(R (R Z7758 u64 64) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317,(R (R Z5813 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5982 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1359,(R Z6688 u64 64),Z1359,Z1359⟩,⟨(R u45 Z2394 45),(R Z7799 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3385⟩,⟨⟨(R u72 Z287 72),(R Z6130 u98 98),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1532 93),(R Z6900 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2615 113),Z3767⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6414 u83 83),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1854,(R (R Z7490 u28 28) u83 83),Z1854,Z1854⟩,Z2946,(R (R (R (R Z5204 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨Z1095,(R Z6550 u98 98),Z1095,Z1095⟩,⟨Z2204,(R Z7652 u88 88),Z2204,Z2204⟩,Z3095,(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z6014,Z88,Z88⟩,⟨Z1444,(R Z6795 u28 28),Z1444,Z1444⟩,⟨(R u80 Z2477 80),(R Z7851 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3505⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z6190 u28 28),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1592 93),(R Z7082 u83 83),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2675 u120 120),Z3848⟩,⟨⟨Z921,(R (R Z6446 u64 64) u83 83),Z921,Z921⟩,⟨Z1937,(R Z7523 u98 98),Z1937,Z1937⟩,(R u106 Z2989 106),(R (R Z5235 u15 15) u79 79)⟩,⟨⟨Z1148,Z6582,Z1148,Z1148⟩,⟨(R u106 Z2270 106),(R (R Z7692 u28 28) u98 98),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3205,(R (R Z5538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6052 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1476 29),(R Z6831 u28 28),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2522,Z3614⟩,⟨⟨(R u65 Z446 65),(R Z6256 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1735 u33 33),(R Z7138 u44 44),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2743,Z3885⟩,⟨⟨(R Z958 u17 17),(R Z6478 u88 88),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u39 Z1998 39),(R Z7548 u44 44),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3031,(R (R Z5301 u15 15) u79 79)⟩,⟨⟨Z1206,Z6614,Z1206,Z1206⟩,⟨(R u109 Z2315 109),(R (R Z7740 u64 64) u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3294,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6084,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1498 93),(R Z6855 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2557 113),Z3656⟩,⟨⟨Z554,Z6368,Z554,Z554⟩,⟨Z1819,Z7257,Z1819,Z1819⟩,(R u39 Z2806 39),Z5102⟩,⟨⟨Z1029,(R Z6510 u28 28),Z1029,Z1029⟩,⟨(R u109 Z2121 109),(R (R Z7598 u44 44) u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64),Z5353⟩,⟨⟨(R Z1328 u28 28),Z6654,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2337 45),Z7770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325,(R (R Z5859 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5990 u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z6696,Z1392,Z1392⟩,⟨(R u109 Z2420 109),Z7810,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3454⟩,⟨⟨Z291,Z6138,Z291,Z291⟩,⟨(R u93 Z1536 93),(R Z6984 u28 28),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2649 u56 56),Z3794⟩,⟨⟨(R Z695 u16 16),(R (R Z6422 u44 44) u83 83),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1864,(R Z7497 u83 83),Z1864,Z1864⟩,(R Z2970 u42 42),(R (R Z5216 u15 15) u79 79)⟩,⟨⟨Z1114,(R Z6558 u98 98),Z1114,Z1114⟩,⟨Z2217,(R Z7663 u88 88),Z2217,Z2217⟩,Z3102,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6022,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1452,Z6802,Z1452,Z1452⟩,(R u80 Z2481 80),Z3528⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6198,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7086,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2679 u120 120),Z3861⟩,⟨⟨Z926,(R (R Z6454 u88 88) u98 98),Z926,Z926⟩,⟨Z1966,Z7531,Z1966,Z1966⟩,Z2994,(R (R Z5244 u15 15) u79 79)⟩,⟨⟨Z1160,Z6590,Z1160,Z1160⟩,⟨Z2276,(R (R Z7705 u28 28) u44 44),Z2276,Z2276⟩,Z3211,Z5572⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z6060 u28 28),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1486 93),(R Z6839 u98 98),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2526 49),Z3618⟩,⟨⟨(R u12 Z471 12),Z6272,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u39 Z1770 39),(R Z7152 u44 44),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2769,(R (R Z5059 u15 15) u79 79)⟩,⟨⟨Z989,(R Z6486 u88 88),Z989,Z989⟩,⟨(R u39 Z2032 39),(R Z7566 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3041,(R (R (R (R Z5308 u15 15) u56 56) u79 79) u120 120)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z6626 u64 64),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2319 109),(R Z7744 u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3303,(R (R Z5749 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6092,Z247,Z247⟩,⟨(R u29 Z1503 29),Z6859,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2578 49),Z3722⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6384,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1825,Z7312,Z1825,Z1825⟩,Z2831,Z5113⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R Z6518 u28 28),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z7611 u64 64) u83 83),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3082,Z5377⟩,⟨⟨Z1341,Z6662,Z1341,Z1341⟩,⟨(R u109 Z2357 109),Z7774,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337,Z5954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24689 ok24689)
