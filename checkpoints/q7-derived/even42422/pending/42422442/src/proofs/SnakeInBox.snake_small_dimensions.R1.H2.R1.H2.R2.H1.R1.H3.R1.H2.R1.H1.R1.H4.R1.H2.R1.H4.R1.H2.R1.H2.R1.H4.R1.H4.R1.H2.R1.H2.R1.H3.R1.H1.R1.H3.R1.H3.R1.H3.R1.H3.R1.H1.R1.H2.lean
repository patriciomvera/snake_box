import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 10920940892388331929608) (lf 131948912312360) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1035937878814244998) (lf 1130531063107223622) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584161895)) (node (node (lf 598025) (lf 1080971124496269356) (lf 598025) (lf 598025)) (node (lf 8781505959233624260750) (lf 864790090944610356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339913230) (lf 7969633027961332547596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 62129856913457)) (node (node (lf 14161207443) (lf 86871887822876) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 14227865684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076770979996205891734) (lf 972878686393663536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852597337)) (node (node (lf 10537312397) (lf 98966650126366) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 1130511268542185492) (lf 12685058205) (lf 12685058205)) (lf 6376054863) (lf 3326247))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 864785692898099244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532535098123517960) (lf 1108015258624950299) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16040960235)) (node (node (lf 3020005387) (lf 13087703092) (lf 3020005387) (lf 3020005387)) (node (lf 7583834161) (lf 864791190456238134) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 7969786151448175050766) (lf 1744981) (lf 1744981)) (lf 1974509)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1130481580922486792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1044943977549987910) (lf 6510288969) (lf 6510288969)) (lf 16980484317)) (node (node (lf 12886196380) (lf 10603986974) (lf 12886196380) (lf 12886196380)) (node (lf 12819226783) (lf 1130500274499485732) (lf 12819226783) (lf 12819226783)) (lf 1876131) (lf 3375425))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1135001672419639340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 7969633025762309292040) (lf 7181279307) (lf 7181279307)) (lf 139104127639725)) (node (node (lf 918828891447050372) (lf 112163272900684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388627) (lf 12885540928) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 7969732112650693017622) (lf 119311307415701) (lf 119311307415701)) (lf 8389566549)) (node (node (lf 100615985488019) (lf 1134992876326469660) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 1130481581190922252) (lf 516123) (lf 516123)) (lf 1827037) (lf 3449251)) (node (node (lf 125906229502117) (lf 954858784151683112) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130537658029604902) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3342663))) (node (node (node (lf 4765048839) (lf 112163272884264) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 95663954706478) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980293) (lf 7969786148149640167432) (lf 13758980293) (lf 13758980293)) (lf 62129856897071)) (node (node (lf 95668115988618) (lf 1135023667417153620) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447589) (lf 9298113888429124780108) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 7969885242734605287460) (lf 65426780905495) (lf 65426780905495)) (lf 1135041811574325428)) (node (node (lf 153933104447496) (lf 10603528222) (lf 153933104447496) (lf 153933104447496)) (node (lf 9224227824150015983770) (lf 101164599435278) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8389369941) (lf 3391773)) (node (node (lf 819750800901554310) (lf 963880277192015912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 138001998348358) (lf 117111747289221) (lf 117111747289221)) (lf 7449927751) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 16912449576) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1130538759688732742) (lf 48933166964805) (lf 48933166964805)) (lf 7584161833)) (node (node (lf 109960357789828) (lf 13087637548) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622121) (lf 112162266251316) (lf 35737416622121) (lf 35737416622121)) (node (lf 1966280) (lf 828752500785184780) (lf 1966280) (lf 1966280)) (lf 1657386792527921200)) (node (node (lf 1946329107) (lf 900805692213231644) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 1135024762163822678) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1098979475960266800) (lf 53332287348821) (lf 53332287348821)) (lf 206715971502168)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 1130533258775068692) (lf 16980091037) (lf 16980091037)) (lf 14967029918) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 918828888426643500) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 1130537662861443182) (lf 13490512009) (lf 13490512009)) (lf 1941613)) (node (node (lf 5167620109) (lf 1080969474624847936) (lf 5167620109) (lf 5167620109)) (node (lf 132504104607917) (lf 100062001217590) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 8781623034677966864398) (lf 48933972254741) (lf 48933972254741)) (lf 16175145137)) (node (node (lf 954862087049461892) (lf 810733701276532764) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 1130494775062216712) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311374647496) (lf 7969885260326791331908) (lf 119311374647496) (lf 119311374647496)) (lf 2064576)) (node (node (lf 1573020) (lf 819749693805658152) (lf 1573020) (lf 1573020)) (node (lf 175926223028284) (lf 1130531060825522212) (lf 175926223028284) (lf 175926223028284)) (lf 1892515) (lf 3506497))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 828744803935240200) (lf 13758980235) (lf 13758980235)) (lf 139104396091565)) (node (node (lf 2080497675) (lf 1135019269370642508) (lf 2080497675) (lf 2080497675)) (node (lf 1482805) (lf 12885688384) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 1107986673470193686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329169461)) (node (node (lf 118208171532423) (lf 963856088607408156) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1130494775330652172) (lf 1548467) (lf 1548467)) (lf 1827027) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 11677319208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 101166881923120) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3490125))) (node (node (node (lf 13355786375) (lf 138551552344104) (lf 13355786375) (lf 13355786375)) (node (lf 97318524477583) (lf 116559910174766) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 972878683709308936) (lf 14832738501) (lf 14832738501)) (lf 13503521126143666995246)) (node (node (lf 3288457225) (lf 14362001475) (lf 3288457225) (lf 3288457225)) (node (lf 134702591025301) (lf 13690994764) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 9076861023945032040484) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 237595) (lf 8855211861385427648542) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 1130522263255973902) (lf 8389140541) (lf 8389140541)) (lf 8389369885) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 138004548485228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 8855220876281263800364) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 1130537661385048152) (lf 48933166964745) (lf 48933166964745)) (lf 132506789404873)) (node (node (lf 9597722763) (lf 107214061436974) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 954862083492184116) (lf 7583703087) (lf 7583703087)) (node (lf 7718215763) (lf 1062950676525318156) (lf 7718215763) (lf 7718215763)) (lf 16175194345)) (node (node (lf 5704687637) (lf 1080949679992406044) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 16107044960) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 8560262124484747264048) (lf 6510288983) (lf 6510288983)) (lf 2056435)) (node (node (lf 10551960982613777399822) (lf 86867861684254) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 101165137092630) (lf 4228309039) (lf 4228309039)) (lf 193520556818524) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 11543363628) (lf 130303739125901) (lf 130303739125901)) (node (lf 13490495625) (lf 6493884492663606050824) (lf 13490495625) (lf 13490495625)) (lf 68727060930605)) (node (node (lf 112710479093899) (lf 13087801408) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281685166) (lf 117659958689846) (lf 131954281685166) (lf 131954281685166)) (node (lf 102762089264516544363790356) (lf 7969786154746709934100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577896691)) (node (node (lf 5838659603) (lf 105563585773596) (lf 5838659603) (lf 5838659603)) (node (lf 12886417588) (lf 1130511267736879112) (lf 12886417588) (lf 12886417588)) (node (lf 778333) (lf 8560262136579375169606) (lf 778333) (lf 778333)) (lf 3162371)) (node (node (lf 1368227) (lf 94564442800168) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 101166211096614) (lf 12953575601) (lf 12953575601)) (lf 1990851) (lf 3195205))) (node (node (node (lf 1543577607) (lf 954870333990141982) (lf 1543577607) (lf 1543577607)) (node (lf 26941189349391) (lf 819750796135940142) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 828752500516749320) (lf 59928551710789) (lf 59928551710789)) (lf 139104127393965)) (node (node (lf 5301854223) (lf 116561319460942) (lf 5301854223) (lf 5301854223)) (node (lf 11363716799950764785684) (lf 9298113886230101524552) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002017000365523092) (lf 828753601907441700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 963857191810515078) (lf 10469769244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 1130531059214909452) (lf 1564843) (lf 1564843)) (lf 2056403) (lf 3490065)) (node (node (lf 30239724216359) (lf 12080021544) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1130522265537675312) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3391829))) (node (node (node (lf 11208417415) (lf 1597480) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 117659421818926) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738445) (lf 7305793433487435923464) (lf 14832738445) (lf 14832738445)) (lf 1080995317913796782)) (node (node (lf 149536802717708) (lf 1597536) (lf 149536802717708) (lf 149536802717708)) (node (lf 9002857885867424759972) (lf 14227767374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 882806693175001126) (lf 122610110881943) (lf 122610110881943)) (lf 135805928259798)) (node (node (lf 1302683) (lf 7822203200455068467230) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1130534357884059662) (lf 4094009373) (lf 4094009373)) (lf 16980353229) (lf 3473695)) (node (node (lf 26940786663433) (lf 639016) (lf 26940786663433) (lf 26940786663433)) (node (lf 43435608825863) (lf 1130512371275055172) (lf 43435608825863) (lf 43435608825863)) (lf 16577847527) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 7896017206044386557996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 1130537662458789992) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542600)) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 1135006070466150452) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 828743704826249230) (lf 14295916691) (lf 14295916691)) (lf 16175194289)) (node (node (lf 117110136283283) (lf 7895981168451274506268) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 137999849668635) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 9076861030542101807152) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675216444)) (node (node (lf 12819095695) (lf 116558836432926) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 1130533258909286422) (lf 12953575599) (lf 12953575599)) (lf 1892581) (lf 3359035))) (node (node (node (lf 10000343173) (lf 864780749122306076) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 963864884700430380) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012041) (lf 8559919828922833928200) (lf 15638012041) (lf 15638012041)) (lf 110016824868412175078228012)) (node (node (lf 112711552835717) (lf 109964249792584) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 138550679928886) (lf 3557187603) (lf 3557187603)) (node (lf 134704738771155) (lf 1107986673335975956) (lf 134704738771155) (lf 134704738771155)) (lf 16309182643)) (node (node (lf 5838659591) (lf 918820092333621276) (lf 5838659591) (lf 5838659591)) (node (lf 499739) (lf 1130533257969762312) (lf 499739) (lf 499739)) (node (lf 778323) (lf 9076870070726705397868) (lf 778323) (lf 778323)) (lf 3227907)) (node (node (lf 29140078370853) (lf 819750793317302312) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526449) (lf 1130522264866586662) (lf 12953526449) (lf 12953526449)) (lf 7852597349) (lf 3342661))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 900815588220796974) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 828753600028393480) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 9298226494919463764140)) (node (node (lf 96217938911367) (lf 639043) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 138551887888456) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 8560081973902582349860) (lf 48934106488855) (lf 48934106488855)) (lf 1135041812513980628)) (node (node (lf 1543675913) (lf 783713199668396062) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 1130538755796418572) (lf 2056371) (lf 2056371)) (lf 6510321741) (lf 3408153)) (node (node (lf 100617059360903) (lf 900825483422728232) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 1130537658700693552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 3424599))) (node (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 131953073193006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 8560181037701221892104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407344877742)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 16107044942) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 8781623047872106397734) (lf 135804653068439) (lf 135804653068439)) (lf 135805122822326)) (node (node (lf 10478020865789331144716) (lf 9297942726354516951070) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 1130493676355878932) (lf 12953559213) (lf 12953559213)) (lf 1826911) (lf 3326245)) (node (node (lf 57727649128485) (lf 14227767336) (lf 57727649128485) (lf 57727649128485)) (node (lf 118210990497927) (lf 1130534361507938372) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3195235))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 138546787385384) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8486466154191170060422) (lf 1130533262130511942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161893)) (node (node (lf 4899282953) (lf 11543085091) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 16174915785) (lf 6493920523659648335884) (lf 16174915785) (lf 16174915785)) (lf 62129722695729)) (node (node (lf 14161436819) (lf 774704900767809564) (lf 14161436819) (lf 14161436819)) (node (lf 11437512784544503578646) (lf 131955623329876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061472918) (lf 1044936280431722544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716105818216)) (node (node (lf 14832345237) (lf 819742000042917918) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 1130512368053829652) (lf 16980091061) (lf 16980091061)) (lf 6376054815) (lf 3457321))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 105564659515436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512069) (lf 1108015261108060268) (lf 13490512069) (lf 13490512069)) (lf 15906726059)) (node (node (lf 5167489035) (lf 12214362166) (lf 5167489035) (lf 5167489035)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135158341) (lf 8781442890692871716878) (lf 64327135158341) (lf 64327135158341)) (lf 16175177905)) (node (node (lf 810733704834072708) (lf 783712103512260636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1130484879457419272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794713) (lf 1044953873154637912) (lf 794713) (lf 794713)) (lf 9335178535360133824700)) (node (node (lf 1294492) (lf 131951999451166) (lf 1294492) (lf 1294492)) (node (lf 1581121) (lf 138001058660388) (lf 1581121) (lf 1581121)) (lf 1925351) (lf 3408193))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 11543511084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 6493920521460625080328) (lf 5167996939) (lf 5167996939)) (lf 139104396091621)) (node (node (lf 918828892453707914) (lf 954875284275494988) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308953267) (lf 954868680561950784) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 9076536757075279380502) (lf 134704738771093) (lf 134704738771093)) (lf 8389566517)) (node (node (lf 118208171532435) (lf 10469621788) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007679) (lf 1130484879725854732) (lf 1007679) (lf 1007679)) (lf 1810643) (lf 3482023)) (node (node (lf 125905692565637) (lf 963865983540641832) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 1130538757541249062) (lf 581699) (lf 581699)) (lf 6778560549) (lf 3457353))) (node (node (node (lf 9597689991) (lf 116561319460904) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510375) (lf 1135002771931119662) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906480331) (lf 8560081958509419560968) (lf 15906480331) (lf 15906480331)) (lf 62129856700463)) (node (node (lf 95668115988614) (lf 14227767363) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 116561923440716) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 9076689887159191650340) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2023543)) (node (node (lf 153937533648916) (lf 6420241643651337650206) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362575925) (lf 101164600221710) (lf 4362575925) (lf 4362575925)) (lf 6241820701) (lf 3440925)) (node (node (lf 1035927981531652258) (lf 109957605818408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167502018) (lf 138003206307928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 7084333445201925619756) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1130531064315183192) (lf 57729259987013) (lf 57729259987013)) (lf 62129453998121)) (node (node (lf 13422895238) (lf 900827139535339566) (lf 13422895238) (lf 13422895238)) (node (lf 3288719401) (lf 954862082686828596) (lf 3288719401) (lf 3288719401)) (node (lf 16107798728) (lf 828759097855049740) (lf 16107798728) (lf 16107798728)) (lf 132507192107241)) (node (node (lf 3556941843) (lf 954848888546983964) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 14362083414) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 1107986675215024176) (lf 5973401685) (lf 5973401685)) (lf 2056315)) (node (node (lf 10551816850382935736334) (lf 918821191845249054) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 1130534358286712852) (lf 4362592311) (lf 4362592311)) (lf 1585320401457348696) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 1130538762373087342) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930667)) (node (node (lf 5167751181) (lf 1135012670153392192) (lf 5167751181) (lf 5167751181)) (node (lf 105564995961004) (lf 12214452278) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995510293) (lf 9076861011850404134926) (lf 51132995510293) (lf 51132995510293)) (lf 16175145137)) (node (node (lf 954862087519248516) (lf 98966515908636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 1130500272620437512) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564376788) (lf 8560181070686570725444) (lf 14564376788) (lf 14564376788)) (lf 16913400000)) (node (node (lf 303139) (lf 864785690750451752) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 1130533259848810532) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990891) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 900827138461597726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 7896017207143898185774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 7969669054559328321544) (lf 15772246155) (lf 15772246155)) (lf 132507057627309)) (node (node (lf 3154239499) (lf 13691543628) (lf 3154239499) (lf 3154239499)) (node (lf 64324987297813) (lf 138551351017536) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 8707836062781040951318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664576213)) (node (node (lf 118209782210711) (lf 8855401011470265925660) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 1130500272888872972) (lf 1548459) (lf 1548459)) (lf 1827019) (lf 3391755)) (node (node (lf 1026919682161262724) (lf 900818886352863272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 138001058758704) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3359055))) (node (node (node (lf 10134610055) (lf 327715) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 963865984212058158) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 1044936277747367944) (lf 15906480325) (lf 15906480325)) (lf 132507192090799)) (node (node (lf 3288440841) (lf 14362894422) (lf 3288440841) (lf 3288440841)) (node (lf 103915996881045) (lf 131955086458956) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415315) (lf 828759099599880230) (lf 135804250415315) (lf 135804250415315)) (lf 13798700558169410289718)) (node (node (lf 253979) (lf 9297933719155262193694) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1130531059349127182) (lf 4094074925) (lf 4094074925)) (lf 14832804045) (lf 3359007)) (node (node (lf 26940786663461) (lf 112156629106728) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 138004682702958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 9297942734051098345516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1130538760896692312) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461640)) (node (node (lf 11476770955) (lf 11677319203) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (node (lf 102158438002440724053245970) (lf 1107986672799105036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16175194345)) (node (node (lf 46732801187861) (lf 1134992876326158364) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 16912449632) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 8707836077074692112432) (lf 5973401673) (lf 5973401673)) (lf 2056427)) (node (node (lf 10671546511) (lf 1134993975838097438) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 138001058545686) (lf 4228309023) (lf 4228309023)) (lf 193520556818520) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 954857685445673004) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 828739306377019400) (lf 128106595131529) (lf 128106595131529)) (lf 62129722466349)) (node (node (lf 112711552835723) (lf 918844288233209928) (lf 112711552835723) (lf 112711552835723)) (node (lf 131954281685164) (lf 1135007169977778230) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762974726248130400632852) (lf 972878684514615316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662547)) (node (node (lf 2080563207) (lf 109961632350236) (lf 2080563207) (lf 2080563207)) (node (lf 516157) (lf 1130512367248523272) (lf 516157) (lf 516157)) (node (lf 761939) (lf 9076861042636729712710) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 1400995) (lf 1135001672419213352) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 138001058676774) (lf 1581247) (lf 1581247)) (lf 8929278100447367282850) (lf 3227973))) (node (node (node (lf 2617319431) (lf 1134996726899245086) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 100067235512366) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625468997) (lf 7969732104954111623176) (lf 59929625468997) (lf 59929625468997)) (lf 9298240007368016167116)) (node (node (lf 5301985295) (lf 138546787237955) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950764670996) (lf 963880277863219272) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9003002018649834291348) (lf 7969741127546529169444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139104664461493)) (node (node (lf 963870386419851410) (lf 9298239962830412316700) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056383) (lf 1130533258238197772) (lf 2056383) (lf 2056383)) (lf 2056395) (lf 3522833)) (node (node (lf 88859811084653856798556166) (lf 100062001020968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1130531061630828592) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3424597))) (node (node (node (lf 13355901063) (lf 783720904101576748) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 1080959575597514798) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480269) (lf 7969876220142187741192) (lf 15906480269) (lf 15906480269)) (lf 1080995317913796782)) (node (node (lf 149536802717704) (lf 16107044899) (lf 149536802717704) (lf 149536802717704)) (node (lf 9002857885867424759956) (lf 1135024762163740750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 972878685722574886) (lf 135804250415303) (lf 135804250415303)) (lf 135805928259766)) (node (node (lf 1269907) (lf 7895990176750040891422) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1130537656418992142) (lf 8389107757) (lf 8389107757)) (lf 14832738461) (lf 3178789)) (node (node (lf 57727649128487) (lf 963886874261880872) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 1130522266879852612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3309943) (lf 1597579) (lf 1597579)) (node (lf 59926672416781) (lf 810742497369554988) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 1130538761970434152) (lf 57730333745161) (lf 57730333745161)) (lf 131957033582792)) (node (node (lf 7453250302387237781643) (lf 864790095440904244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 12080382004) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 828744804337893390) (lf 16309215443) (lf 16309215443)) (lf 16175194289)) (node (node (lf 99516339626117) (lf 774704904257503260) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 16845832219) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 891820490707484740) (lf 6510288981) (lf 6510288981)) (lf 14020088513050138345532)) (node (node (lf 14966579343) (lf 9298122870339612098590) (lf 14966579343) (lf 14966579343)) (node (lf 12953575583) (lf 1130534358420930582) (lf 12953575583) (lf 12953575583)) (lf 1925349) (lf 3391803))) (node (node (node (lf 11074084997) (lf 900827138327379996) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 8855401020266358947884) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 8707493781512778776584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627)) (node (node (lf 112711552966797) (lf 1135017065582231619) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 109964048269376) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 9002893894868871446548) (lf 134704470319301) (lf 134704470319301)) (lf 2007157)) (node (node (lf 5838921751) (lf 9298077833243826683932) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 1130534357481406472) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 9076897092324469669996) (lf 778315) (lf 778315)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 864786790262095912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581241) (lf 1130531060959739942) (lf 1581241) (lf 1581241)) (lf 7047258181) (lf 3162439))) (node (node (node (lf 4764852231) (lf 94568939094056) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 918829987938271278) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124496039062568972) (lf 7969741112153366380552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1957999)) (node (node (lf 783713206178758790) (lf 1597518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 112156629123148) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 972878685588357156) (lf 65426915254295) (lf 65426915254295)) (lf 1135041812513980596)) (node (node (lf 5972877333) (lf 810734797835272222) (lf 5972877333) (lf 5972877333)) (node (lf 1400987) (lf 1130493675953225742) (lf 1400987) (lf 1400987)) (lf 8389402717) (lf 3424537)) (node (node (lf 127005875364007) (lf 105559559241768) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 1130538758212337712) (lf 117111747322053) (lf 117111747322053)) (lf 7449944167) (lf 3539287))) (node (node (node (lf 73735) (lf 107213927071788) (lf 73735) (lf 73735)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 8560262102494514708488) (lf 61028197523471) (lf 61028197523471)) (lf 1974385)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 16912449614) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 9076861025044543668262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986913385)) (node (node (lf 10478164980977407000588) (lf 95668115193886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 1130494775867523092) (lf 12953559197) (lf 12953559197)) (lf 6510338135) (lf 3162407)) (node (node (lf 57727112224777) (lf 117654187327528) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 1130537660042870852) (lf 127008023044231) (lf 127008023044231)) (lf 15503777959) (lf 3228003))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 786472) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 1130534361642156102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047258185)) (node (node (lf 9195012228) (lf 11544059948) (lf 9195012228) (lf 9195012228)) (node (lf 3288719405) (lf 7822320306140008218676) (lf 3288719405) (lf 3288719405)) (node (lf 1671368) (lf 7969669056758351577100) (lf 1671368) (lf 1671368)) (lf 1657386792662171696)) (node (node (lf 7748434236364146507923) (lf 783712100156768284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 138552693194836) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 1062950678941237296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206716105818200)) (node (node (lf 14832345229) (lf 100066161770526) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 1130522263658627092) (lf 12684992669) (lf 12684992669)) (lf 6375989279) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 9298059827641410191404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1108015258960576620) (lf 14564270279) (lf 14564270279)) (lf 16040943819)) (node (node (lf 1946263557) (lf 13087719478) (lf 1946263557) (lf 1946263557)) (node (lf 132503030849709) (lf 109963377180726) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 972878684111962126) (lf 46734814781461) (lf 46734814781461)) (lf 16175177905)) (node (node (lf 954848892909928580) (lf 95667980976156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729161) (lf 1071975470918910040) (lf 729161) (lf 729161)) (lf 16980517057)) (node (node (lf 12886196380) (lf 138549069316126) (lf 12886196380) (lf 12886196380)) (node (lf 1441187619047702576) (lf 1130511269615927332) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990887) (lf 3440961))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9298239971626505338924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181295691) (lf 828743704423596040) (lf 7181295691) (lf 7181295691)) (lf 132507057823917)) (node (node (lf 918828892453707908) (lf 963882483530252364) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308920467) (lf 116561118134336) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 828759098526138390) (lf 134705007206597) (lf 134705007206597)) (lf 7852564533)) (node (node (lf 118209782145171) (lf 9298113862040845713436) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007667) (lf 1130485979237498892) (lf 1007667) (lf 1007667)) (lf 1810635) (lf 3514795)) (node (node (lf 810742502000967812) (lf 95663954444328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 101166881308699) (lf 614467) (lf 614467)) (lf 15906709733) (lf 3391821))) (node (node (node (lf 10134560903) (lf 13087014952) (lf 10134560903) (lf 10134560903)) (node (lf 97318524510351) (lf 11677581358) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980237) (lf 882806691161735176) (lf 13758980237) (lf 13758980237)) (lf 61030076637231)) (node (node (lf 1006739465) (lf 14228676692) (lf 1006739465) (lf 1006739465)) (node (lf 101716973625493) (lf 963882476886474828) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 8560262117887677497380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986896983)) (node (node (lf 153937533648904) (lf 774706002561171486) (lf 153937533648904) (lf 153937533648904)) (node (lf 4362575917) (lf 1130511268139532302) (lf 4362575917) (lf 4362575917)) (lf 8389369933) (lf 3473693)) (node (node (lf 1035923583015338118) (lf 1080973869248479272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7822338331541218279556) (lf 127555698122856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986798663) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 7895990184446622285868) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1130533263338471512) (lf 40136939708425) (lf 40136939708425)) (lf 7047028777)) (node (node (lf 13422895236) (lf 107214061289518) (lf 13422895236) (lf 13422895236)) (node (lf 62125695688745) (lf 98962489589812) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (lf 16175194349)) (node (node (lf 3557007381) (lf 963856087935942684) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 131955757547606) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 7969876242132420296752) (lf 5973401685) (lf 5973401685)) (lf 1024123)) (node (node (lf 10551960965571011592206) (lf 112160789856286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 1130537656821645332) (lf 4362592303) (lf 4362592303)) (lf 1585320401457348696) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 94564443078700) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1130538762775740532) (lf 14564270277) (lf 14564270277)) (lf 62129722662989)) (node (node (lf 42334217805837) (lf 12886237248) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275027628) (lf 116560447045686) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 6493929535256949604372) (lf 64327135043605) (lf 64327135043605)) (lf 1974449)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 101165472743432) (lf 12416630964) (lf 12416630964)) (node (lf 14564376776) (lf 8560262135479863541828) (lf 14564376776) (lf 14564376776)) (lf 1966272)) (node (node (lf 319523) (lf 954857684640038952) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 1130534359360454692) (lf 175926223028272) (lf 175926223028272)) (lf 1925315) (lf 3547567))) (node (node (node (lf 1105927) (lf 918823944785068062) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 810743596881182766) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 6125057697579801018376) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104127590605)) (node (node (lf 2080497671) (lf 13690830915) (lf 2080497671) (lf 2080497671)) (node (lf 11363464594523139899412) (lf 13422411848) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9003002018649834406036) (lf 9076861016248450646038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664576181)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 138001058463756) (lf 2056381) (lf 2056381)) (lf 2056415) (lf 3408145)) (node (node (lf 8412526040113556504708) (lf 954862082686615592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1130511270421233712) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3457359))) (node (node (node (lf 11208351879) (lf 1335336) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 8855401021365870575662) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 1098979473275912200) (lf 13758931085) (lf 13758931085)) (lf 132507192058031)) (node (node (lf 1225005487863463944) (lf 1335392) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702322458773) (lf 138552156323916) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 7969786164642314584102) (lf 119311441748119) (lf 119311441748119)) (lf 135805995245751)) (node (node (lf 221195) (lf 94568603549726) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 1130533258372415502) (lf 4094074909) (lf 4094074909)) (lf 16980353237) (lf 3408159)) (node (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 138005085356148) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 1130533264412213352) (lf 57730333745221) (lf 57730333745221)) (lf 131957033582820)) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 963869282746941492) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 9076770938758344933388) (lf 14430150867) (lf 14430150867)) (lf 132507192074417)) (node (node (lf 99516339626131) (lf 10469310492) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (node (lf 729175) (lf 8781623053369664536624) (lf 729175) (lf 729175)) (lf 2072701)) (node (node (lf 12819095703) (lf 10603839518) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 1130522263792844822) (lf 4228243487) (lf 4228243487)) (lf 193520556802136) (lf 3424567))) (node (node (node (lf 4630814725) (lf 112163272884259) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 9298113870836938735660) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143177) (lf 7231754255613330292744) (lf 15638143177) (lf 15638143177)) (lf 68726792233005)) (node (node (lf 95118293049477) (lf 109964249645128) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 12214599734) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1071957876316946452) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443662515)) (node (node (lf 3691241495) (lf 7822338307344378200092) (lf 3691241495) (lf 3691241495)) (node (lf 499763) (lf 1130522262853320712) (lf 499763) (lf 499763)) (node (lf 761931) (lf 9076861052532334362712) (lf 761931) (lf 761931)) (lf 3195139)) (node (node (lf 1466531) (lf 11543085096) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 1130511269750145062) (lf 1581245) (lf 1581245)) (lf 1876069) (lf 3260741))) (node (node (node (lf 4764803079) (lf 1135014319085289502) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 864786792409727022) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167084)) (node (node (lf 43433863667727) (lf 138551552344142) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 117661166649416) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 828759099465662500) (lf 1761367) (lf 1761367)) (lf 139104664330421)) (node (node (lf 963870385950048390) (lf 131951865233436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 1130534357749841932) (lf 1466539) (lf 1466539)) (lf 9224371956932425629850) (lf 3162391)) (node (node (lf 88859811120682653817520134) (lf 1080963973643681832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 1130533260654116912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16443547813) (lf 3539285))) (node (node (node (lf 13356032135) (lf 878297596391964716) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 11677728814) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 8560172030501967134728) (lf 130306960629957) (lf 130306960629957)) (lf 131957436268718)) (node (node (lf 149536802701320) (lf 16107044931) (lf 149536802701320) (lf 149536802701320)) (node (lf 9002839869819446395028) (lf 14362001486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1044936279760633894) (lf 119311441649815) (lf 119311441649815)) (lf 135805928128694)) (node (node (lf 1269899) (lf 783713203023888414) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1130538755930636302) (lf 8389107741) (lf 8389107741)) (lf 16980353181) (lf 3195173)) (node (node (lf 57727112241161) (lf 116554675683368) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 1130531062973005892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911015) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 98967589650476) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460469257547055112) (lf 1130534364192292972) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 131957033566408)) (node (node (lf 1155085) (lf 107214464090164) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 131953475846196) (lf 4362477609) (lf 4362477609)) (node (lf 14430134419) (lf 8781388847497343172622) (lf 14430134419) (lf 14430134419)) (lf 16175177961)) (node (node (lf 117108525670533) (lf 8855211860285916020764) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 138005084799003) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729173) (lf 972885284000301124) (lf 729173) (lf 729173)) (lf 114852565098911132447113276)) (node (node (lf 8191210140077751713934) (lf 117658348077086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1130537656955863062) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3440955))) (node (node (node (lf 13221568645) (lf 1135014318951071772) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 6493893499862860808200) (lf 1663051) (lf 1663051)) (lf 132507057873069)) (node (node (lf 774704907278172292) (lf 1135017070347386952) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 918839883542921280) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 9076861015148939018260) (lf 134705007239381) (lf 134705007239381)) (lf 8389566579)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 1130537656016338952) (lf 516147) (lf 516147)) (lf 680011) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 900815587817930792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581233) (lf 1130533259983028262) (lf 1581233) (lf 1581233)) (lf 7047258149) (lf 3211591))) (node (node (node (lf 2617434119) (lf 107213926793256) (lf 2617434119) (lf 2617434119)) (node (lf 91277957880799342247591950) (lf 112161863598126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12249124504285601153036) (lf 8560036922513145774088) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856929871)) (node (node (lf 86871016292486) (lf 1080980471888609364) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573477) (lf 13690847308) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 1044936279626416164) (lf 65426781003847) (lf 65426781003847)) (lf 1135041812513849524)) (node (node (lf 5972877321) (lf 86867861372958) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 1130494775464869902) (lf 2056363) (lf 2056363)) (lf 6510321693) (lf 3522841)) (node (node (lf 127005338427527) (lf 12885426216) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 107764488560708) (lf 112713432342661) (lf 112713432342661)) (lf 7047274567) (lf 3359067))) (node (node (node (lf 73733) (lf 954870334929666092) (lf 73733) (lf 73733)) (node (lf 8781505959783715651726) (lf 100067638165556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322848423038629232654) (lf 9076770936559321677832) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 7822131141761518780444) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 963886874932985940) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 882806693846089776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986913369)) (node (node (lf 10478164998020038606868) (lf 7896017198347805163550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 1130500273425743892) (lf 16980123837) (lf 16980123837)) (lf 6510338127) (lf 3211559)) (node (node (lf 57727649128457) (lf 1080981565829988392) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035945575462789314) (lf 1130538759554515012) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9076870068535266164902) (lf 3342691))))) (node (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 16107044904) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1130537660177088582) (lf 1646665) (lf 1646665)) (lf 7584161865)) (node (node (lf 109960357789828) (lf 11543273516) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695688749) (lf 109963242962996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1966284) (lf 6493992581253686394892) (lf 1966284) (lf 1966284)) (lf 1657386792662138928)) (node (node (lf 1220629) (lf 810733698323644444) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 1080981565830070358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 1071957878195994672) (lf 1777753) (lf 1777753)) (lf 206716105719896)) (node (node (lf 8117414155484147122316) (lf 105563719991326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 109962706092076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638012103) (lf 1130538762238869612) (lf 15638012103) (lf 15638012103)) (lf 9224444023324234301610)) (node (node (lf 3020136461) (lf 954870336271843392) (lf 3020136461) (lf 3020136461)) (node (lf 132504104607919) (lf 112162400469046) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327403610181) (lf 1071957875914293262) (lf 64327403610181) (lf 64327403610181)) (lf 1974505)) (node (node (lf 954862087519248530) (lf 7527082315773431414812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 1130493675550572552) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 1108015263054217324) (lf 119311441764553) (lf 119311441764553)) (lf 2064624)) (node (node (lf 1573022) (lf 783720896249823272) (lf 1573022) (lf 1573022)) (node (lf 1441187619047702576) (lf 1130512369127571492) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1892547) (lf 3473729))) (node (node (node (lf 13221666949) (lf 878296495940796446) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 131952938975276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 6493929528659879837704) (lf 15772262603) (lf 15772262603)) (lf 139104396091597)) (node (node (lf 1171471) (lf 1135019264605519939) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 117660629778496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 7969786155846221561878) (lf 134704470204565) (lf 134704470204565)) (lf 7852433461)) (node (node (lf 100615985488007) (lf 116558702215196) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 1130493675819008012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 2056413) (lf 3547567)) (node (node (lf 1026919682631049378) (lf 1135002771930857512) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 101166882185264) (lf 680003) (lf 680003)) (lf 16443580645) (lf 3457357))) (node (node (node (lf 11208302727) (lf 131948912074792) (lf 11208302727) (lf 11208302727)) (node (lf 105015240155303) (lf 9298113871936450363438) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 891813890416492552) (lf 130305886871749) (lf 130305886871749)) (lf 13503521126143666995278)) (node (node (lf 3288457229) (lf 1135024766928781398) (lf 3288457229) (lf 3288457229)) (node (lf 134702591025317) (lf 117661435084876) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 9076770951952484466724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986798679)) (node (node (lf 153937533632520) (lf 774706003769131038) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362575901) (lf 1130512367651176462) (lf 4362575901) (lf 4362575901)) (lf 6241755165) (lf 3490077)) (node (node (lf 1035927981061849222) (lf 1135017065582231592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 138004280049768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 783720899605282860) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1130534362850115672) (lf 57730333745223) (lf 57730333745223)) (lf 108807456308923179341512744)) (node (node (lf 80396297311661228071944203) (lf 954870335063883822) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4362477615) (lf 12080234548) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 972878683977744396) (lf 5839167571) (lf 5839167571)) (lf 16175194349)) (node (node (lf 5704491029) (lf 85768349745180) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669479) (lf 138552827412566) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 7969885249331675054128) (lf 6510288983) (lf 6510288983)) (lf 2072827)) (node (node (lf 10551960982613777399830) (lf 963857187447881758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 101165136306198) (lf 4362592287) (lf 4362592287)) (lf 1585320401457348696) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1135001672419491884) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012101) (lf 5460866824533992112136) (lf 15638012101) (lf 15638012101)) (lf 68727060930637)) (node (node (lf 95118293049483) (lf 12885450816) (lf 95118293049483) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 963870382258569270) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632900) (lf 828759098391920660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913395)) (node (node (lf 2080563219) (lf 7527136358968959959068) (lf 2080563219) (lf 2080563219)) (node (lf 12886417590) (lf 138001058430984) (lf 12886417590) (lf 12886417590)) (node (lf 14564360392) (lf 9076861041537218084932) (lf 14564360392) (lf 14564360392)) (lf 16913400000)) (node (node (lf 1351843) (lf 963864884028997672) (lf 1351843) (lf 1351843)) (node (lf 175926223011888) (lf 1130500274633703462) (lf 175926223011888) (lf 175926223011888)) (lf 1925283) (lf 3178821))) (node (node (node (lf 1006706695) (lf 107212987547678) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 98967723868206) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (lf 139104127590573)) (node (node (lf 3154370575) (lf 13691805772) (lf 3154370575) (lf 3154370575)) (node (lf 11363716799950764785700) (lf 954873078608461896) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9002984002601856041108) (lf 6494001601647080685604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134706483601589)) (node (node (lf 819742003734659206) (lf 1134992876326617116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 1130512367516958732) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 3457297)) (node (node (lf 1368103) (lf 98962489376808) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1130512369932877872) (lf 1728707) (lf 1728707)) (lf 15906676933) (lf 3342675))) (node (node (node (lf 13355835527) (lf 548904) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 9298122879135705120814) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 1107986672530669576) (lf 15906611405) (lf 15906611405)) (lf 131957436268774)) (node (node (lf 149534520999944) (lf 786499) (lf 149534520999944) (lf 149534520999944)) (node (lf 6936804533563976614036) (lf 116554675683406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 8560081975002093977638) (lf 122610110881991) (lf 122610110881991)) (lf 135805189939383)) (node (node (lf 1286299) (lf 7379481342685233922078) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1071941932995690510) (lf 8389107765) (lf 8389107765)) (lf 14832803997) (lf 3440927)) (node (node (lf 57727112241189) (lf 6443089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 138005219573878) (lf 47834058006599) (lf 47834058006599)) (lf 15638257831) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 810742496161595436) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 1130534363923857512) (lf 48933166948361) (lf 48933166948361)) (lf 1080992019110461640)) (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (node (lf 16309199059) (lf 9076861010750892507148) (lf 16309199059) (lf 16309199059)) (lf 1974511)) (node (node (lf 117108525670547) (lf 774704903049543708) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 137998641618964) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 9076770958549554233392) (lf 53332287332425) (lf 53332287332425)) (lf 14020088513050675347548)) (node (node (lf 14966579351) (lf 9298113863140357341214) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1130531059885998102) (lf 12953575607) (lf 12953575607)) (lf 106994141370981130044981282) (lf 3522871))) (node (node (node (lf 9463472261) (lf 116561319460899) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 116559775957036) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270217) (lf 7969624018563054534664) (lf 14564270217) (lf 14564270217)) (lf 110016382146554406048989228)) (node (node (lf 112710479093893) (lf 954873085252239432) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 131953610063926) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1098979474081218580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577880275)) (node (node (lf 5838725143) (lf 7896125283639350624284) (lf 5838725143) (lf 5838725143)) (node (lf 499755) (lf 1130531058946473992) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 9076861061328427384936) (lf 1007709) (lf 1007709)) (lf 3219847)) (node (node (lf 1351717) (lf 810743593928343592) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 1130512369261789222) (lf 12953526449) (lf 12953526449)) (lf 7315726437) (lf 3293509))) (node (node (node (lf 1543626759) (lf 10603749406) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 105564793733166) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 6494001586253917896712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8855504637150434525356)) (node (node (lf 96217938911371) (lf 1335374) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 13422559304) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 7969786163542802956324) (lf 65426915254343) (lf 65426915254343)) (lf 134705544077493)) (node (node (lf 963870386419851398) (lf 138548935098396) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 1130537656284774412) (lf 1466523) (lf 1466523)) (lf 6510321749) (lf 3375385)) (node (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1130534360165761072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 864785697394393132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010555477762724118670) (lf 9298239972726016966702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 7969885227341442498568) (lf 130305886822541) (lf 130305886822541)) (lf 131957436235950)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 786510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 8560262118987189125158) (lf 135804250415255) (lf 135804250415255)) (lf 1112522164304265398)) (node (node (lf 1286173) (lf 8855220868584682405918) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130485979774369812) (lf 12953559221) (lf 12953559221)) (lf 1135028616360984732) (lf 3309861)) (node (node (lf 26940786647049) (lf 1080980466318344232) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 1130533261996294212) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 3162467)))) (node (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 100067101294636) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532535098123534344) (lf 1130537662727225452) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 7449976939)) (node (node (lf 1946263563) (lf 12080144436) (lf 1946263563) (lf 1946263563)) (node (lf 7583703081) (lf 138550545711156) (lf 7583703081) (lf 7583703081)) (node (lf 8929188018558074372242) (lf 828759097989267470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16175177961)) (node (node (lf 117110136348821) (lf 9297933718055750565916) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 1130480481410842632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1044942878038360132) (lf 6510288969) (lf 6510288969)) (lf 16980549869)) (node (node (lf 12953313437) (lf 1080950779504492574) (lf 12953313437) (lf 12953313437)) (node (lf 12819292319) (lf 1130494776941264932) (lf 12819292319) (lf 12819292319)) (lf 1876163) (lf 3350935))) (node (node (node (lf 10000375941) (lf 10469269532) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1080958476085887020) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 828740405888663560) (lf 5302231115) (lf 5302231115)) (lf 139104127639757)) (node (node (lf 918820095354028164) (lf 13423370312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308936883) (lf 112163071557696) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 7305649325995941199894) (lf 134704738771141) (lf 134704738771141)) (lf 7852679221)) (node (node (lf 84023517546408279781031942) (lf 85768350056476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516139) (lf 1130538755527983112) (lf 516139) (lf 516139)) (lf 104576584825608356753915930) (lf 3416479)) (node (node (lf 99517413499013) (lf 95662746484776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 1130534359494672422) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3293511))) (node (node (node (lf 4764917767) (lf 105564055535656) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 963865983540903982) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601103884) (lf 828759097586614280) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129856897103)) (node (node (lf 95667109314694) (lf 1135023662652096579) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 954875277631717452) (lf 134702322573461) (lf 134702322573461)) (node (lf 65427317907527) (lf 1062950678135930916) (lf 65427317907527) (lf 65427317907527)) (lf 1103514964915290292)) (node (node (lf 5972860937) (lf 1134993975837786142) (lf 5972860937) (lf 5972860937)) (node (lf 2056347) (lf 1130500273023090702) (lf 2056347) (lf 2056347)) (lf 6241820749) (lf 3375389)) (node (node (lf 127005875298439) (lf 954873077803057192) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377247941) (lf 138001864130628) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3391835))) (node (node (node (lf 335881) (lf 1080958479508570156) (lf 335881) (lf 335881)) (node (lf 8781505959783715618958) (lf 7527136372163099492404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339945998) (lf 9076861008551869251592) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 62129856946225)) (node (node (lf 12013723795) (lf 9297870667660967264284) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1135023662652194900) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 891813893100847152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986815065)) (node (node (lf 10478164998020038606860) (lf 810734800788160542) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 138001058529300) (lf 12685058221) (lf 12685058221)) (lf 6510338079) (lf 3309863)) (node (node (lf 10920688686960707141640) (lf 14362001448) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 963880284776317062) (lf 1130522267014070342) (lf 963880284776317062) (lf 963880284776317062)) (lf 1908841) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p25273 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c41878d848fb31f6440f87e09ce70eec1984e71861a3612737c5bb0bb61a04307473f8e7e1f42722c6b10ba63912720c5f91c81364603a8d90900b208c4024817880e1aa2406c817101939b610d85bf08aa394a0a7c1ad1c6e074c17d824d029d39ae0c981508f3320cc3cc83469cd30edc1594e67889e3942732c6b10de1398e2f0847b1bf1398601c80869cbf06c46c24dc9898614ba269c1b11b91133e267854309a50fa61e483e89cbb00e40424e5b8b8e17ac30a4e5986aa09da72bc0370109395601b80868eab20843aa4e498792010c7244e538c3e18da728c181017d393e0c980dc9c9b09a46e34e299c521efa725c1931c05392623b83e69c63093406f431780aa38c2189c313062e0d823fcc8230ff2165a40dc5e50786100427087bf0dd61f9c40d4e478362079a354c6a90c35391626382e90dbd390e04880de845700fc0c08093045602f2720c30f03cd38fe1e0802907b138f63b0876c9c7708441b04e398052140a71bc1ad0bce07523a5c5ef1b95023e3a5808e9c6b1efc71481d29c67060401f8dde9c630f0c2f284d707e938be203808a9c5b0bec1974237846e08ac1b04e2b9b0e1ef2714c7e70efd19c62d5867089e313c427685549c4f09540e945038782170425383d88a0314042a485029b3301d46cc4e25892a13fa711c6b10ba616ca710c4a907b119d61e486749c3f00fc0c08e0480bb0bfc02e44018bca13841fa4323807e005c04982d706c10c86190834f064501760d685df00ba07521fec3cb07f90be6037840085eb0be41a482f49b0b01d46c24157806e021400780c082a7055c00881529c3b06bc02081c492b3034406989588dc303e409146dd8dc2167436e4e1b8e1a15940558dd70c6a089470cc82d0f1320543c44e17840e097a70ac0910179384e1ce831a9c2303e40a84e0f815624e2706c11f05e5382e04880da9c13024406046f98e1e1ca237ac6f50b4a1be20f4c5f903d1117e1cc845e8f2b207c3ca4e078de61bc418c84fc9c0b024405f4e038122037216bc2d70245373e6e78d029c0306cc105801e9bff09343394dfd802616ca6fdc5e71bf30f0c1f94df7878601841fa4df585760d826f9c1b10bea16ca6f8c60f03a637be2d187fe9b8300446e04ded841209da6f5c4af10561f4e40f87d290231c3440846b78b661c4435b85549bd317a430a4827868e1e844198798903b209c39fc73f0fd6163a3a0c7411039379e1e083d69bcb20843dd41bb835606ea6f1c065010d1ace38886b30aa93786104809701b5377e07c8124818b10fc2ac84588187030c00380c49bbb05ac1c98135031d376e0b5839501aa06426ecc6d10d9616ca6ebc3730c6a1c6a6c0c7f10fe61ea222fc209054609f222dc45b0a6a117a095c4e51b021dba093c127001204aa046c1af0076175417381ca81170234002808a8e6f011c1f2473580061cdc39a4dd58c4a11326e9c09508ca03026e8c7ed0eb7207c3ad4dbf89ea36fa6e7cd010dfe342a6e6c5bd0375372e0d88dca88070f2c2014dcb861a079a262c4c30a5512ee25d84c50aa937262f781e69b8f06c42f781e48def0c6437b4dc5812e09bc06d4dc38b8e18526e0c01701b936fe212852c9b7b0b0c1b04dbb85760c726dcc047025136de1de81a69b6b12542aa4db388d21212405c82110152dbe5b88b6f0aa936c62eb804907cd1ede3f387b69b5f064c0a7c14f002e036a6d6c6ab05611dd641187749b57064c07046f78d621bda6d4c4271b4f17b46d2440389ea1094201477981f60d8239ec04505da04a2133c73d0ef1026e0ba809a84c7099c131836087ff0f2c1ff4da5879610026cec5f30bf609e26ccc3cb1b391dae6cc876a9b471d0c3b846578ba2195a38bc70d0e2d3686310866e9b3f0eec6624d9d8bf610026cdc1b103d11f2e3e58d9990661fa208bc11d022e007a6cbc20904f936562b584ca880b0f2c2024d939b0616426c8c3cb0bf610126c7c1b10bf607a26c6c49509a1362e41987ca900f205c4034d898d621b626c3c8230f6136162fd81e68f67201c40b87b28faf20cc3eb47cd8ec21faa3a1c7430f991e1e41487869b07352c3f54d818e821f626bfc7b70fce1dda6bec57108f135ee1bc8d629af31e3c40f87629aef1ec441188009aeb05c40ba80dc9ae71b0c1b787189ae31e3c40f882a8c3b082413c461b8c36166430e4d6f8b4a16ac3374d6d8b32166c33747678ece20ba6b5c09d0c52358a6b4c5f10de5359e09083e109a5204e3a188129a9f0dc46a74d5d86da35726b2c1b3036a0d826b1c209048d358638783870ca21c8a6afc6090d0d19de38686769abb1c342b486c30e311dee1c5877a9ab7031c6acc7430e9e03c23b0c8290ec11d463d480f10e8b1d143a84d5786fe09026aac7a30f1b20a43c64d53879a0f3c2aa4d5188ca1552285c50b091e12ca6a7c5690c621c6a6a6c2bb0fef08241bf83608f5705a42b4817c8e931d243eb84e48ef70adc18146778ad21c6233ac5d307d1168e410877a81c719d42d1867681c3038400780e28e8f1d1c3d547338e661fdc2cb478b90661e2a408c6850e3620446a5c829104d35263d08d4790661daa6a2c09d048d350e1bf82428ecf1d143b34d4182d2029c0bf8d3f81e21d84414874c875f15f42c843ad875e0ccc1d64d3d82d215741b3817c8b2b05ac2bf838f031d164e2ca85310b25) (q (ReplayFast.packedGroup 6 0x7cc6614ea5880e333426c8cab00ae10e469b85dd07ea1ef46c38067086234bc3d68e5d197938860188ea5192d00c66668d351d5e32ac71080309d6b00ec043403180c600c2742c03b048935fe2e181bb1afe39da710ceaf1956018c6668d35080e10a474284391cba34cc6978d37197a017c26c802f0bba338c7104eaf8056039c68c46998bde172c135ce4703ca072c6a681c88497175c0e54031810e00e40ad8cbc805738bc01584331a6900ae0188cfb00ce3a146978699197a3ad464b802b049632ac1358d391d5e34cc02d87bd1b0e12a47108e771a6e16d42f784390d56185a75ac03119f63ace0338e569d63175c0e44eaf8852022a018c0311a6e3ab621c808a877308cc0e44031886634d434c8cbd006207bc674803b1d0e056c66640319a4e092c6558699197a38bc219803119d234d404680598e0234ea018c5df00b200c42de83b90fe6349c10a8ea90ffe168c0e9824d076e0aaa754c60f0cf639a21dcc5df0ee61dd42d1880103a6183c126867b05620ee46934ea78076071234cc08b0d3210dc69a4e2d9cae325a34cc0390d323a1c666469980721a6469980690852021a34cc0391d1233ec2f38d270116101c3ef87c10f020edc1258cab00ae38b40eb824d04b20ac434c8d388497018c0428ea719f6022c125803b19d207bc21c8d369d4f018c13488228497092c219c4370115092e0318d351d5232f41258d371c9a33ec2198d2f006612a44078007007633a42e1808b00c6101c2158e771d4e34ca219c03d08660222125cd3500c6349c1258e851a5d092e7548cbd1d4a325c015824b082a12a42dd87ad101e381c3dc803b0cf6099c67481bb1d570ee410a82b29d53018c72e424b8bb2177c1258cfa9d4f35043d74ea5806e203a245c46d091538c601d80849c4f177c0fa81d29a83179c03085a31c62074a660c2751a81135e26b84d919811f7e02f8e268def17e437b47b58fbe1ed2751c62301253a862c7879b0fd53a7e2fc81e49d3b08442d94e9b820a007a65fc4c707d5024e049821289b7136c65f4e999ada37a2345c5e90b8a1a2c30a4e979a9a0cba74ac3bd05613a461dd81a89d1f06040934e8d8232041273dc5c11ced339e2dd87b09987094c0e94cc189c2339a26bccc109ae330a736c2bd0209398e2f58e649c530b040824e2399ba33440f98cd499c738ac1fa426b80ce09aa26dc4d909b6338a33ac4c70ce9386e03483fe8137112404d4e079b5e16ec01988011b0e39da6ebc5dd1bf1373602c82530bbe074a6d7c5bb0c1d35ce7148e368f771ac43dd4d678d22186a6a7cd6f0f7509ae1358d418bea0792191cd531cf505d60ba8322906717e4703482986e23502410c03f1d191ec62ef87b087af0f041eb46718be219c218cc5e10631206e02f881a903f0dcc70d481980d636ba40ac3c91d21203e03180848ffb19fc73647fb8792388a200c3c308010b5e07d82d68fe706ac6e647f18e1a375a3f3c56b1acd05f60b4817c831705ac0c5419182d6064238ec70d0e3906f60d581bc82ff05a40bf417982d205e20bdc16902f50f561e083d4831f05ac0c7418d82d606320ebc1ad03ad0fd61e183f483a706b40e947e58e1a353a3f1c70d1ae51c6638687188e371c3438d47ad882a3a3a3cbc7ad0f2d1da63d687688ebb1eb43ae47538f5a1d4a3e4c7f30fe11e7e3f987c88e771e7c39d47bf8fce1efa3e3c8150f8d1f0e40a87c28f0720543c1474f902a1d3a3c7c81f0f1d1e6e414879a8e7320a439c408f9052023a3e2c8290f891e76419879c8f2320cc3c847df901e2062398c8210e61165e3fe85968fbb1fec2cb453f8fca14fa3e7c7e30a7d1e763ee853e8f371f7c29f44938f9e124a1a3c79d068d1ce63cd834680071ce400147318e62000a39dc73b0005016e02d8e629d27019472b4e3780c238da18bc411062d0be61e582f89bf701846fd4dd5879a37526edc5851bb51cde1e487369b9701c46e5440380e6100a6e2c06d1b8904160b98104842706cc10941e5836207920f1c1b103c511361e6844c830f05bc0c341cd835e07320e5c1af0395071e0d781c6839306bc0e441e1836207821f2c3c907c90fae1e483ea8c4f1c4c31342c7836a0b1a24fc3cf093d07160d781c4833b05c40ce47238e1e1c8a33bc3750ced0f9e1e483e687c70f241f1474b80e21d2a726c06d1c99363e03a8d8e9b630f246d84d618ae23582748c46d07cd092e03381b104d20792122c2450696092a710c4151c413a3e0198e209d1b0604091801701791ec60f987b09d1717cc6d24e8980ce0212724c5cf1c913a1e03280849a9b0e746a64e85807a0212720c0671c811e063cf87809d070ee41984e818742069a1ebc02f01560f5a6f8c3bb034d37be0318086904702143ecc00701bd1eee2f886f08f6306b412a86811be112ae6f7860e87b300cc1e1877d0f02208c3cf87b10f820f621f9c033078620043ff882310421ec43dd83d987ae0f641fa83f3095612942c0843f0a7e1f642724e7f83620c3c2fc81e283cf06c40f381e50612098a720c1b11c8139f63f587d190521f42710c3c10b763882713c3c31c4d39ee35985550202127a73cc181077a06a2338c6710de139de1e083d883ab06b40ea4e3587060d8218cc1ad1cc6096471a41e980e206c418c81e89ceb1ac43794e71836239c2713c4d907e936160d68e268fc3) (ReplayFast.packedGroup 6 0x3a0c68c41ab85ce072a0bac04907d101661318d371a723a940f385bd0bb600ac63f8031192e016469981750c1e1a0468c867b077a1cb20bac3c30356014401188010ffe1dd46f287f307ea04c4050873480b300ac63f817504c634dc2de81e7005631fc0188c97004634e42ed8ea5084a01646978489090a19ec2278ebe83cf08ac0f38ccc8457098c69b802b18fe104c699841b08e1079e20382631a6e00ac63f84131a66106c69a84191a5e309c6118159197a130439b852908c211a427784e90aa901660158c7f184e308c0728cab00de0ffc6d9848509de13a423085548063098c69b802b18fe00c42038413083610646998d351a5e010c23681e707ca166426084031d8100c6018802b18fe0134028804f199a392c655403184c634dc1158ce90b7a01646998d39005631fc0188d1901d21ec46558cfb012201bc2fd8e4f1b4a3334212817582ba34d2018c2631a6e08ac67485bd05ae01646998ea5005631fc1f98ccd02ea079c6978031197a057c238cdbf1a6900c601f81811c661b8425082c9006239da1f9c02b18fe056465e82e39a4e06040d0c3b7035105d62cc85a1079600ac63f8c2700e6100c69a815f197a349c01f818101f20edc091801f03420b8c0ca817484570164699802b18fe01041158cbd07e632ac0af81591a6a03a46668d19080608cc71643f3845632f402c8d3300de380c175c02b18fe0564766422b80b234cc1158cab00820f2c0d7806f0122007c07e8c271846380c0488e51033611c46a8422b85d608ac68c42eb805603a463f422b984e308c11981810456208417582db19860d8466683b1032a068218cc2591c4d0b5e02c8d33005631fc013802919d234bc2eb81e78846205202cc02b18fe015469c82631a6e176c7528c21184a01640108043008200fc6978ce9197a16ec0f3860f1c0e12a40ac83f283cf098c69b85bb0cf6079c3db8de7089e121a0f3c2631a6e34e43408d190cf63a943bb87f31d56349a02cc02b18fe015469c82631a6e176c75282d719560c6402d8cfb0f7a1efc3ba880300b203a468c81e719d216f43f9860f042a19ec7348d2683cf309c61181e71a4d01661318d37005631fc0138029004a33a46978cbd0bae11b440a83eb085a131c02c8d3485af02440158c7f05ae00a40128d2f197a11b472842d7812200ac63f82d71a5e11b42e48e511a6a057c65e45c9885a11b424242d7812234e41318d370bb63a942dd82d70d32361c400860f0b921a0465e8e791a311a6604882d704c634dc2dd8de7089e394465e85c984c634dc2dd802b18fe015469c85db1d4a30846128159199a0fcc0c9860f0d0236dc68c42d784c634dc2dd8d390bb600ac63f82d70f5a379c7338cbc85af01543d78de50a2a0fd2131c02b18fe0b5c68c8e4d01d6325c0488263086a34d40ae8ccd04cf01ac7274263805631fc16b8d1901d6325c2e48d2f005239341eb8d3304c63a9434c804119d2170c6d3804119d2001404887af0f7235041338d8519f51a660158c7f05ae34640758c970b9234bc0148e4d07ae34cc1318d390bc20154752869919f609540e9877d0efe361c3df83f509aa121422783d5094214342948d349da3170c6f381bb089e08547044699805631fc2e48d2f00520f5c6998263184e308c036869919d2170c6c287770f6e369e6f3844f090936162e1802b18fe00a40de81bb059208544108cbd02b2369c66645c98b9210bc40a4675808e19d240ac0431029178e2f18d849d8b060470a4e4d85ae34646d6c02b18fe03a465548178b961aa617281ca884f170c6f343d78bda3b1216bc6a9086a34d4203881719d200ac63f82d7192e008c6d68ea51a7210bc2138d2f1a66170c2f080e51956393467d8ed30ee61ebc1eb81ba902f00ac63f82d7192e008c6d68ea51a72172c40b8ed11a5e3b542ec85ed0bde34cc67d831919561aa421a8d351da61ebc0af8503197a34ec693804505d2072a76ac5cb0d561852769c5a31bca074c3ef824d1b563332768c42f0d51189e22386269d9f0aec18f4dad805631fc029804f19f6393465542d78d5600ac63f8c271846349c7638d3502be32f41db803f030236b415981a105ae0e8411b4263805631fc131840d008634ba766c19319993b2e2e48d2e9d833b046664ec982be34d2763c4350c353b1621382f89d8705646664ea5805601fc63f4cc3805631fc0ac8d2705ca32f2185c5fb03c9098e0158c7f080e103475241e7998608cc0e48e1d0b32166c16a81e704c6003c0f1821306160d82760c1591979330e1708cc2805710cc0154ebf9bce35dc3074ebd8d4e186a016c02d042e06ea75dc5d503953ade2cc8da49c5b16640e44e2186fe358a215c5cb039100f63ba88010c1d00c63dc8267037900ae69a802b1a3200c42158d331c5a3adc6748e21004200f401c80371a5e32f464b84090952085c6bf4eb9895239da75bceaf006138b60158d191c5a33a4757c03b1d0d38b60fc81eb1a6e33ec6d3c74b1a4d10ae01880651a6a00ac68c8e21004200f401d8039006e34bc6748cbd192e12a410b842b042e38b46d38d369c5b07e420a8d7e885700ac68c8407085635fc0fc8d369c433a1c0184cc384760712018ccc31a6601a40188e2c9987388469a8cc301153a9669785c91029330e66684d91956015c0158d19080e10e469b85dd07ea1f043c08ea519f6))) (q (ReplayFast.packedGroup 6 0x1494291851515a53bae2f9866e89571c7c39341d38956074a0ddc0350b8606ea774c64b017d3b9e0368e029bfb00546fe4ee5889e3b8e2dd8de68847108c5f24d939b261c6a5f2c46b1b612ec60208ee2965b2cb45f281f517613b8e2e8823f039106ae2ea81aa9dc310346fc4edf8b6e07d43074edd8ad20dd438d4d499a920ea2185c0750615263e3c487a692e725cc069898e9db717bc30a427f808a09fa76cc0610f61368634685f11b413b5e02a83f49dab05cc0b7804502493b4e3108df29da30f241e5843a87cf173c216846b07cd3b3626a852a9d9705bc0b881a29013115420c8de68f6f20243db8de69ae315fc6b841a582de05c40d2467384ee19ca764c38f075119ce34b86729d8704dc0c641c785ce071a760c0ad02fd3aae1e783cb09f93aa63ca87a49d4b06cc0d882769d2b157434c4e8b8286052400f4e838a02141424a852e9cf7125429384ca84ff0bb413f4e79841e09f2735c559192d39a6321863b0b65399e36686d30b65394614a8e4f80fe03d2726c57b158d38d62d285990dbd38ce2ae8d669bff15746b38dd58f9a163a6dbc57d1b6715746b387cd0b2136b606881911b4f1dac2c94da38b2603c43a9c7530fe90fa62e9867507d2361605b81869ae30644113c76b0b1d088e11383370445359e1b880a702fd35461cd872c812b02542aa4d418aca0abc65e4d3b80de141213fc5d5039909ee13f835104f51fc62ac881d0fe113be10284ee95a31b0c3638ad088e334242388cd49a7317e40f14d378ab61f8a69ac207050a207a699c49d020931fe03681e0905731fc4154d2f9a0a1c7c6844d278ba207223bbc1070eed34662b2871a99f7076419647938e721e4c1804cef856e0b3a674c1c7199b17542e88722998714642594cc1840e0a1c1124cbd8c6a159438e4cab8aca1fc264bc43f08b931fe3e984b2984f0764709463d8c8a18f42d945c990621722612c36f0d921c62611c6091a0530862e783e88d2b0dbc34a8718905b1e543b7481789320412401c1ed19dd1f563b487d48fe7352c38c47cf848217440e547bf8c120a7c34447b986ea15a4314871a8f3f1c7c121477f892a13f23bbc6bb05e51dd621f847e8e8701b400f47379b4611fa370c50f0b251a66086817c8d2b35c416846939a961f8a30bc5610d821c622e4c6c10ced16f61cc827c897312e42aa44f582760c0a277c1cf04f10ab6156816089d31f1c3b2448b8f3e20ba238c5d5038d11a62268554855f20b43e3845c855b1d843ac426d808a0712115c5cb038d053e3a78770806300ec0e4402b8dbe1b6415d8e34804f01ac73540258062009415682eb045600ac63f814f19d2009c1578cfb00a63a941eb8423084a34dc6978d3502be32f4234824d04da389c68c877d01d6361c3ba8c97007e3b42234c031004a0abc67d82ad07ae34dc2ef846900de00ac63f80df0122325c0758e951a310ab66998471005631fc0a78ce9004e3a942778773037608543ff84e9091600c401282af19f6179c11584351a6e11a4156860e89df08ac6998031004a0abc67d8de50bce00ac63f80531d4a168c0e9824d1c6e0fd46d5813b199913a669a8d3309de34dc2388031004a0abc67d85e7045600ac63f814f19d2009c75284e90ee61ffc3f9860f042a0a6c6938ea91a3113be018848b045600ac63f814f19d2009c2f48693085e34bc27487af0a06370c69d44e9806200941578cfb0bce08ac0158c7f00a63a947694471829e33a42de8d37006216d4238448b891634dc6b38030891700c401282af19f6179c2448469829e33a42de822b005631fc0138031004a0abc67d80531d4a19ec34d860f1a3220043ff87750b4606ec1428e26855b0a6c68c826d055908ae0128031005631fc20382eb1a66104c1158d3685d701bc745422b806217a4349822a829f00c40158c7f08d2053c2038e8b1a66104c69b85e90b96079e3498616829f11a4018814f1a663a2c212848b197a0f9469d82eb03ce34da245c469029e34cc01885f3080a00ac63f815f1a6a13d4761414f829e34dc2e5803108e317a4349861487b312b473d42eb808a205c693414f9a4e00c401282af19f6179c234802b18fe014c7528e7319860b941738ccd197a34ec175815f0b7211c40a7802b18fe00c401282af19f6179c2348053184230941ec8d2f009207240708e0304da3882238c5b9005631fc2f380531d4a00c46108c250b32166c2eb8d2f095a0f6470381d30cf637fa234c02500d633346938cc31ce50b8e3a187ce85af175c2168814855f01b46604025805631fc65580e91a32039464b82e30049079e3808d34804b0094693404f80820722012ccbd005631fc76482d71a6e36b468c802b18fe00940f38cfb1956013c01880e5192e0edc34d81a908d234bc24385bb0832113c05d8de7055e1ebc12685a31c4d11a6216848a82eb175c0ba42d7805631fc65582d7005631fc0af8d3500621a547634403808a205a1f9c6b5058d0f9602285d505da072a0f3c02b18fe32ac0f382d781d23462131c5d700920faa04ac0951ba908ae0158c7f080e1034765861683cf32ac01885f5005631fc0728c9707e633346e58d26807b16ac2cd86de805b16f42ed8681007a00b202cc0f905ca04a2018c059199a00ac63f8031192e03940758cab1a32064c6db4059805631fc0188c9700b233a466180eb1a4e) (q (ReplayFast.packedGroup 6 0xa2c5e583611b8a29aa4acc1cf03c201c44ac89c514a225d403f8135189125667eb8fc512b1356630a837f1fa529ae79f8c9e92b325647be498394ea3f0c0a88983057629ac18f85f903ca0054502828b178f01fc7d94a6b9f8605441bf8983057605c4038814103ca16942d38599140a0a2c5e58d5906c238040df81210db20bc24f1c0671fa9260e0e78f3514ea3f5c7be84f981a63f144f7415186fe3f0c589898305760c7418d8fa109f227144f181a300fe317c5978f0d02a230cc03580e7187d278e09682bb06fe067c0a5892314d601fc3bb87591e5913e64c182bb06363e841bf8fc313c6068c502828b17963c3462f8bc701ca322a0a8c37f057605bc7c68fc11aca3c341b08f3102a21bb4377814509f238042cf8f6a82a30dfc0a88e111f3e0bcc0e08d8893c70aec18d817103263e84502828b05760dfc62f8bcb19d6327c0f680e506c233541168c8a93073f0c5898fd91fba3d247ed89e313063da44ae8135193e20646624fdf9a9619da6f0cde11c16091a4f1c9e31fbb3f5c53a49e393c63d267e289c493c73d240cf819313c63f6e4e98fc580fe317a4f1cf69121e317c662815902ba020409d85c91a02278c7e289fa9fb33f0c7ec498392b2033c7b489829fb33f540318a751fae3d2664f8f4901a63da44f74fd7851628127eac37f1cba395c04281bf05de0d541204f198ade3c627e9c1c10b8e0bc27e8c5f900da07927e7c10705dd17261ba87ab0ed217227e6c4390c353f2e24f85549f93074455a4fc78cc62bda156c375055a1eaa7e2c52713e93f0e1de8fc29f430dfc0328085037e3e827e1cfaf15913f061bf81bf02360bba411c06310453efe03281549f7b3b2c6a64bc7978e327c1b08fbb80d637827dcc06500c606727dbc1db04f13ece15d8c5f17963ecc18d831f1f6b019c74f4fb3857605c40a381411f653d6e785866b0cda3d6c7784fb39cba35627adc7111eb532866468c6101ca32827d8c00f017d3ebe1d187289f5b0e843fb4f0b8c8a3c2a7d5c0b504813ea6040852502cd3cc62b78f309f4f00140f04fa59a72363c0f080710a013e8e1c583a89f4300e41774f9f857a03e41774f0d82de3c341b04f9d83b6384a7bdcf7b043d3e6e32582449c7b38f46714f99871e3cca7cbc5430a9e11e27cac1b705e93e4e0da8f5c9f230a947768ce3013a2ba43258e209f1f1c6c3b38eec9f1b1c4c10683608e8b1d14079499f933e29ca7abc0bb1ead35661bf836105de06fc70047719ab21dc27c5c3ef08f93e2630682029f0f0e540c84f859a961c6a7c1c173057a1fda7c0c56906ea3de40be4f6581b23d92245ccab09163ca27bfc11b1b093df664f8c7f19d53dee0db82ee9ef31d9c33b4f778f121d927b5cf6b0b661b642b78d529e1b0dfc1168f0c830b0dfc32281c1049102560c280bb01293dd603881e48f671b6417946378f6618da7b9c1150236007a7b8c5851bb935261c78d491de93dbe35d8e0d87023832794c5650c6a3ca27b6c37f06aa0b6c1204f6b86fe0bc417981c10306354c2d9499f819e267a76ac2f305e23b541b04f6983a233aa1adc35506960d6c74e4f6786aa0d2c1784f6581ae007a7b1c2f105e601140e44f61885a11e27afc5650ad224e27aec2bd003d3d6e1bf87f71aca0afc2d94f59818e03b27abc573030d3d565d882f69ea70a7414c89b08e8b1d143d44f5184f23d1c13e4f4f841e0a0274ecd651d3a0d827a6c28f0532283a7a5c0411c293d2655480d314a13d1e0368e469e8b01fc0794f43857e0d827a0c3611aca08342d94f3f9e7e298406889749e7f033c06989909e7b354c700495992b227ba79dc04307d53ce614e828f13893cde23984869e6b019c0f04f3381a216140c842d585aa0d82798c11f030d3cbe1bf85730176061c17282449e5b14540b24f2b81a603ca794c0ab192d3c4631a8f109e4f02ac0784f25830211e2791c74707513c8633b81070d76133a78fc76119c53c761c280bb048d3c6e1cf8360877301041dc4f1986fe047c05d81869a3318bc68c4f17853a0eb278ac5691acd1f963f285690ece359a789c245049208241584f1181560892787c43718bd3c360c082ee9e170dfc15281c11e1308241214f0780fe281277fc0ab1ca13bc6335866d0b653b862b78efe860f102c1834edf8bbe3b7a6d6c57d1b59330e2ab8cc287c7174c1f14ec380aa3b8275cc5831d851a661b68698805b07e4016431980a60c626bfc0351afd124e0198eb882db0f1c249408f82da023a760c3711d813bb61ba8ef09c7301a47764427806a109a0e3c5d5038d30962b08c24997b105c71c43d980660f6237bc373197913de27b86f69e0b172c0e54dcd83e63732200c05f08013bbe16f8eee997f174c65f4eb180923ac2781c5590b213b062b38ec09e0315741b685230b1e1f3474a4eff976217440e58efd823a061a3bbc3750ad21d846a5817d0eee19da77dc561021e0dd40be43e986ca0a641d243e387c615cc1f44ef98ac6359a671c56719c53bde2bd855d0b1d04ae095818e829f06440a780f29deb160c09b818e8a7f10fc2af853e8e8709e413e80910e853bce1b486169de315a40bf4ce3815205fa23ac38b0749119e23384750aa90c1e2ee80290b76147428a8ce31ced0c16183833d060919a630f86689ddf03ec1f94e2780a6389a776c4291ca932fe0238cbe95a7) (ReplayFast.packedGroup 6 0x2d845b1825b05fa1ce25c7c0c70326096c17e82ff171e2e4439c4c6397921aec3c3857507022f146978739056a318c0c38c8b04fe087466a4ab385762aca79fcf3f05b10eae1b283aa9eb31b547064f4d8eb6058a79fc19f043d3c6e660804f05dd3ba616c821f19b3067c39442d9834e0b6479f80e1077a327a667c8250e31330617785d505e50c8e0cb832295670e7c5594c63870202740c08f7a94ab0aec78d475f9e9a1d7c52a46f796261bdc5744ab385e20d840db82050441267e17885d11ec51e261b98616843f087c4a845378ae214da3afc28f050a288210fc21f035114de3238722843f05a43af8383199e00ac4cf8a7519b23a5c1b880a7040e087c63182b505763c343cc85371622359c3b28789198218a431987230ae22ba24cfc7250ebf25443af81a88f0b0ef4657475f94ea0ddc0b48ccf00563d64520899f06e20a141038c63056a087c5598a41040e0a141c88799077a2f2210fc3710ebe1e140bc8ee9043d318e1b882f105e606dc0838c629eb329d41bb8169199e1c341ba8e97014e0a141038f150ebe1d943c4821f036e0bc415a82bb1e1a1e627a4c07f02cd318e63181789dd3041c7ca42d980560b6269fc5870339333e4a88ccf0daa00ac53a8f4914863ba405382851a7d3d260698af695670aec5594f3d8c0e1a2270cc10f0b91333e66789508def0dcc37b8e191e213ce62c3814b0339333e74b86bb199e2c4a797c5f70de53c361c88ab49dd33be45804e978056290a6bac5f90de533661488285147d333e7bc8f1498c73ddc10f471d8ed21c724f1c3951341267e52080a7129d200e4a880a7148513e62a8854709950b6616c8285051626c216cc9c5052a283a158c74f01e907fe06980f08257160c09541df8ac6077a0a8ce57006e3ec2015c02b09f205443878ecb1d2e054427c81a90aea069c765802b0e1e0dfc0ff82b10c921c8c19782e905b20e7c11b818683ff054427c81ff0e0719243964201933e33644018c6283ff13e4611815103fe06a42ba81a71d9600ac387837f0e463cbc6ba86bb0daa1b4c17382d9016a0cbc12189e3140a0eb43d287410f4e1e0c3a7839f07d6027410085ff0c1a1c0c1858e7f1122333c2958587033a031c0784ccf88762b5a381c703133f267c0fa81fb199d1c0e04e807901e9080638186e3064a073c03f820093c7065c0a381411e7922467438e5700ce0c920ffc4f91591053e1c9814e83bf043c0be402b93c613e401582a50e5900ae0a8870f06fe3b2c0ff8d6509f206a42ba81a713c60ac432487230daa1b343698ee9057600ac4488f8d1f82082c08a81df002a169c6a981e5032e3cb20efce67003e077c0a38f2c9dd305441bf84f9035215d44f182b10c921c8c36a81ff034e0a0c5648ab5140a0eb43d287410eb61e9c3a786bb160201fc28e870502ca059c374812d020e2c2c0c38587013a3d640ce41ff89f2069c1cf8ab5140a054427c81a90aea0dfc4f181a707420ac43248283069e2b241d687a50eb61e9c3c187230daa29d40e88b0100fe14740ff8167036e3f3a62bc06300ce09da4f1c4f902a21c3c4f18c5709f23a0262bcc5709f2054438789e39d9606a42ba89e30e3e0dfc6ba8f0d1b8b0d5416e82429aeb0dfc12282ed030d278e2ba870f06fe1c8c6e2835513c635d417a49e386fe0b6c4f14dc586fe0d8411782f098af0d4427c81a718ae35426acc0e518bd315e27c815118460dfc3248ac90486091c0db809d140a0eb43d3878318ae073c03f81fe98af0eb43d3874f19d603d43538c4f83ea340a611cf3913b60a2c52a49e3847e061a27cc3bb09f1267e62781ef18ad1a2e087850a89f3054438784f91d96353450284f907320a8c0a8872513c61a2c4cf4bc786fe06fc7d54a738b4e16b4337499f8546267a345c2090bde1a2c7a849e384121874345899f9dd22c42345c37f1bd21a2c0e0824292b3003400e812489f328141de84f891230dfc1b0822905dd19c672e80390022049227cc15112b20e6c3928a7309f2278c7e244f994e613e444882bb063a3cb40c9814b193e19c467582591a0d22464488bc689f329cc53a8ab503a23da47be8f3509f125660a8870f06fe0ecc39281a314e605bc4ac82bb06c23d246e28d59193e308c4cf4f4985763cb47d08fc492b329cc53a8fc919d63cd44ac4d598bde3562624c0a902f529ce145829f14e52cb61ba8ce290cb07f40f88cf48f570dd43d541518e520ecc39483bb189205441518b2d0362068c4f1816f1eb6076c6a687271e1621947a44f5b82a231240d182a3165a0dfc7ad85f503ba117c7018d631ed71a843934f5b82de06c41048e471ea200547ad87269e933ef438887130b6535d60c08240989305440b8837f05462cb40d889e30e4e3c2c62482bb03b635347c687110b662196432807f165d31260a882a3165a1c9c0cf817104122c4c6ba8c4904f935d650289e31e8e17e42f7895100fe0dd46378c6b1f221bec7bc4b2d87760544151820904ee18746ba80150026018c39386911eb62cb45024d759aea3122796c2bb06353ba614f8c2298931c9c47888ed1eb530ce040852502c9054639483bb02a129ae1ba85691f1d1c76418871c93073ba412041518e520dfc4c18fc302a2068c0b789e312b20aec53589c500fe2cbc78683611b8a317c61f80e7186529ae0d1837f13c6256415d816f140a)))) (q (q (ReplayFast.packedGroup 6 0x3dee1dd8d06947f044c51f4f7987162ad27bbc13702c51d463a883ac9eb7034475c4ddf8776377a645c3bb191535e62b38c968d8b35e40bc46bf8d7e1b142cb4f598d8e0b422f6c5ed0b653d3e7e38b109e7f001406f4f39873e3ce278dc6b11c6a1bca1a3c78f068d3b561c987911a8e0c040c581cf018e09da754cf4d0ec53a5e14c83ac9bbf04341de8dde9ad73a5c6b542ad83723aa2130c10d05590976130833f04b93aa662f8ea719a93a5e3b488311ab9377e6458821904232ba6accd590ef50c0e1818cae9ad715a434c4d599d520e9268cc36d0ac6044c0be4abd86ea15a43b08d4b1579309e01c812295fb2cb43b38d18957b3bb46b5871a84970124125482d8ec61e3c16643039cba00e40088122827b04f42c18303105a063a167c3a51aaa0b3a38ec0a90e3928fe6bc82d092b3002400880848e3b15a41ba871d1dd9200e12382430c43010475d442b83f207dc63542fd879e0f24264427f808200fc177421f956a060e3748b0a829f322c6ac8c9e8057053c015872c812f18842fa866e8057087c0c183830aea0bf40a7818311e2087c0b783830e1e025c0d383a11aca15d436686d31de200ac0c382df1d3a1ab4215402b813a053c0158c2715920eb43d3874f14863944502421f8352053e1dd814f0576060c01580971daa087c1c18a3f04b60ef40c1802b057615d413f87858706267c391427f83060e0c2ba818700561c7c13f881f1d2d087e1de821e863b377c71d421f8576068c1c183991d962e3c3878d65063a087c1c1800d1cce0bcc02282f0863b0aec0ed8f2d063a064c2f8827a843f0e0c15d8e3b043e267c39182e98ae2121a10fc2bb07061c3c36a86cd0da625646ef8f9d1d39053e0158ed5043e067c51f814f1569096e0c08f1a843f00ac76a8a3f077a025c1cc821f15fa200c645421f877a00ac76a8a3f0306025c1cc83830daa096c16f821f0f09096e79f8c5f04b60ba40538c8b157a00fc78d4f43801e0014060414f9342281457b807f029d3cfe3388e149e1b006c00680bc9e0f0e0c36a856d0e453b5639281829b2b0f840908d949cf315ac23c854f09a1385671d803b05dd2b3e292851d159d383e2d385f11e9e007a0c1c1830e5137f610780b10135060e1de81830e51309e7a986f78dee28820c1c3bb0305053e2c280d1029d2096293849507b636523afc147184d1bde14a89da8307060c394442b9d4a046c08a8f651cf209ec0ee801e83072c4c3af842b0dee1c9c1c082bb05e606040c181150236383404b83990056209474b869705760bc40d78dfd003e267c758820f1cf2026470a8ed48def1c9c34b809707323a94215875f0056383c37b4ea5836606c413c4e0f857616c42cf866b0db11bde3af842b057600ac335875f033e025c1cc842b0d763a5c15d8dfd00563a9400384f501ba383c13e8295040a1bda752c38102de38ec08a81830302007c1078e7901322d8c1b086d90b9a174c70ac4791c1e0a545e54e0f93de122c4f54dfd83b2309c035827a904b0aec2cf8f6288572c4c2158726903f341466a821d191519ae1c08f31023e3c6a215c75f0056290c3358dfd0d2210ac15f8d69140a0a5440f442b833e0e040158a43104a2ba427a842a9bfb00ac5218097073237f41aa8e14904b32ac24588251552383c4c84e1584f228147a882950bde17e440f4dfd87020bcc08d842b85e200ac5218f63140a10ac2ce8599052a1bcc40fcd091a161bec681466b8ebe067c1c088f10056290c1b9809707321aec40f866d0cd62ad470a8f310dae1b3c7788dfd1c063a9270ac9a11c1e209438c85611601207e3af83810056290c04b8399103e0d5416f82dd1c2a3c1a773c27d1dce09e2783c27d04f201b45028f51052a17bc6458cd51a06395c774c1fb18bd207e40f875e9d47174c23c481f80560e045218097073205bc502829517960d84102881f15d213d471d818104fe322c66a821d0d42341271dc2ef1982072270ac09d0156061c2b98ae89c1f351c7b88af69be3174432a4b8f8e2638ea3afc727140a2e3c015807f18be0b640458c8b09061d7a6dac26f1c2534be24a85270ad60f6c2644c6381a21dc47b84141828e050400f4b91956601c413b4b8f9d2e0a545024afd95fa2af25b1c7111e852bf601f804105e928fe51f89b10536280251fc295053e28fa559cab304f92af670a80bd001e083c73c8ab384ee17d4723491b8ad636d23afcab3123602a451442e980fe243a16cce57006e003c05e425b80fe26c204bcabd05b2096c2ba83830e5a0bf404b8abd00560b6412d83830aea1d7c1748187013a2b2478383ad05621e9a561c51d15f92af61dd80969567029c707498f8d7a1cca27ac57307023dfa16cc25b19b20b621d5ce5d1cae061a16ccdf1012d0aae3b08d6684b73a4404b421f92a2043c58042138dd213d204bcf3f0e5a00ac3af82d9043e3ba42ba870f070205bc53a8e9704b60aec1cf8f5906c20aac39185370c521a8c31d8ea30426025c79c852b157a0e341b283ab131e2aca55ecac3157a14740558c8c8557087c7748a751e7e00ac3af8e97040e2b241c6836507561e8c1558c6296c312742aa425b843e0e0477485751e7e1cb412d82fd8d421c8a12dc02b1e7e1d7c53a8f0d1dd20b6474b8ac907561e943a087a10f161e8c1b282070d761b5455a8b010a3a1c145c78af701a6) (q (ReplayFast.packedGroup 6 0x2ffa07bcc070df63022065c04906ba0d3416b40a38bbe014c71381ad179a19cc5ec90870b7600a41e088011b0e3b8c71f83d9089e12845be804505ca04a407b87350196028c5af8e1f169519ce388870f0ce5421e38785b90c1e19ec393508580de037a57fc7110e1e302437d8c070ce70b9c57f43e787761be2175c71306ba0d4c2f982eb0ce50b5e16b83e7048d420e38886f10de6135417d8d739ae61ff22f6c7130e220f2c2f64e09889e01041198e08846b1a9411a50818e26154c1af854d0a8e2ff45f883cb0d6d41fe38786fb20da2fb425f8d1290131c3c3934023804616dc404507d88aa379a83dc4bf0db108d6389870f04693bae3898eeaa0f31c4c387867b0cfa2ce411ac2351be141de6058d87197941d6209841917e141ce6058413166941c65d98beb0bc641be5f08061176541b637f8be2a0d71c4c38881af0792175c2d950698e262ecc5ef85df1cde36bc5f5867b1dd5419e60e8e6f17ed373637f8bee96e337345b38b5d1db22dc26e6cde50b4637345df805b176d41966008bf5081a2cda831c5bb0b722fea830c0671d69417e1728e1c83a7177c0e9505d821e3aa40ef4fff819e3ffa82dc3730c6231827ffc57f0ab63ffa82cc3791579415e01485bf1ced415621b8e549bef0b9c31047fd8bce37da3dbc455005e1edc3fe505383723352828c56b099137566ea817a8e7f155c2bd873f0a15413e09a8393031d162e2b4858b1b0619da826cf230fe9412e34288130fdd41262918592a08f3fec3d45045874606a2313c63f0c4d410e6c086e0a083193436887228e6f0d8c1d440d581aa1cda81fc57b0a1e163a415cc250d9220aa804c36d02f9371e0368dc69893159c6244f5f8d4212aa183c055060d3a562ad8f5e9b270db474a47439d4a1d0a630c55b1b25316e62d8d1118c207d46764c5398a6402281ecddd13ad40ee70c8998a0030e341c58a5299f333e48008ceca0730dcc38c483d8ab6157441e50378afe25827c2c3691f0933c667881f118c940d62bf857b133940ce3b08efaa06312fc179502f8ece32aa80fc38f1de938460388e109f0f1d84776809d06fe091c1aa87769a8b1ddc77683551a893cee0678f869a43292459689209943003c00280bc988317ec2d94c37994230dc62080eb190111de23b8f3a98cf31942058c669a3f347c2068d20a02f405c68050139a5231ce639901f18f5316e8098c7b03e6316a61bc0e701d230da2a2c54f0a8a1332816c3830e4540ae2c98d819b020eb2810c1af204140a62ba8722a04f07d45d74d319a622f2a74fc06d1d3d40961aa82bb1ea13cc600482bd023238ea746c3811e61126624c8e8c94ab05c452a50238c923c1a414c55d105134c659781fd17cd313e1e785b10b4e1bcc27d486590ca313a696c36702fd34a66948d2d081a34c2810c1b30485407e2058c769a53104c20c8d28a03b156c2ab88e0a037174432c454387023dcc7c98542a03336bc6bb8ee29d3f31fc74f8ecea02f31a40fe8d22a02b171c2e582f0a02707c40fe8cf6a02324c40548abea01f146c4a349358aba15642ab8934a01b15742ab890a9b8b0dfc6e2485f90b60a6442f500b8706399c391500999ae33b40f68c6090cb219480481f318b140264328c6aa00f0af41ac82bf1f95314e8038c5b03d6314a803c1f703e2334a802c1e909f521ce14c828f10e53a3615e8e8c8063174401850038afe089c0c644bd8ab615742ac893a81b7001c00280da897312f425c4f4186fe3d024a2c55b0aba155c4a24f3b8b9e3cea170c0691d69063e2bf8227031d0b5617082d49ff3064c0824f5d9eba3fe40f781fb18b13fe662881f519a13d7666e8cf503da31aa627cceb189e317a796c06b00da3cb24d5cff91355282e1c0816f137735947ae8360935726ec1458285135526ee5058295137533e612b825319f1400612c8d149a2716942cc86d8991b344c646821d19ad3ffe2c8876b03213ff60558da295c3156c2ac855715c1150e0c3801f0a860412358c2f30d621ece66087b29963331c630815919613fee3e485929ff30a64147829d134d323e6808c5f02be32ba20ec521010210723a2c745075903966528c6901ca323a6a0c63506e635027fbc5b10b3e1b7a51fc6c7147d3fa62b386989fa71aec7e9430986c20c2413b4aff8baa1b6a54ccfe915fe2a627f4c6c31fd13fd62b784ca9ab30e2c6ac4f3f800e3cfa7f9c007000a03722cec1cb00221674163413d872604f24edc1b913b53d5e1c28f569dab04d476a4ff198ae0212727c74f1c9d3bf62b78385016a3bf27f7c18707ca09027f6c6ef0a013fae2c38e249fd31b045484fe786c60b427f2c3a3034d3f8e02282409fc3041c0db82cc9fbb0da438d424f849e0c0235bc5f70d6d3f6e37187049fb304442854fd787262ad27eac64b1e39398621b8e609fa7041c1684fcf816a061a71ece3d1e653f261c38360820304042aa4fc38ad63eac23c4fc18ba61b7a7dec5d10ca528fe1b68a3f1a31198633086010d0d3ece04c844c9f63005c00880de9f570f6c2444fa18d8e142a57fc6c715fd3e7e1b081b7056a20b61b6810d105a1a6257ec37515f93e7601f81228d731ae424e82c69f2b0e1c32888031ac13e462d485af0cdd3e3e00b8009017d3dfe0048e049efb0a4407842cf856e0b3a3aacd190ece309209fc7730eaa04fa7a7cf4f14e9) (ReplayFast.packedGroup 6 0x2eec3d78331065a168c15482fb17a607c471b405590121d2c39586730bca05d402485470aa2134402a8c19170e0f643d78de51d9a3b5a02ac02900aa19cc2f280490e1616ec4dc88010ffe361c6f28e3f1bce100476b8dd70abe10fc26f84dd00b609a48448b170f3a1d5c0b142698e162c745c6879d02221fa42c6802b139d016e02481f503fa09a41ec8b9d17822f646e5830d00e217d411a859903c230a402d8c1e84d307f40fa804916ee2dec5be8dcb061a01c42fa82350b3207845c58b8900b70ee4134805b00462d0218bc74b101205d418b86ab0ce6179402489d507aa2c6c2dd8b2109421bec59e89b90ffe379429449b98cf6012430781fd137114a62f28ed709aa14a2590cb1b0cf627541ea86730092151c2a88b25076e13445908596964b16ec02485990ba2372c37d8b3d183e2f0471f8d771dbd2c6e0ba89d507aa19cc2f283c30092151c2a88c19166e170435789e10f5e2c6c59084d1076e16642e88dcb182a2eec0d687330c3e1a5c60b4b2180fe277a58dc4a1095a01645c349e18b8201241ec8e3f170e128402c49d58a9a1b8c2a883ed0a0a14b24dcc6fb0d5a2f6218bc74b10121b8c0ba83ed009215342a88c0b09f6186c59a8317172a13844f081fd0d5a2f4218bc17518161d2c30d8b35009227a40fa8bb91b96166418b474b82ea1d2c8368c0a8e971d2c0ba8be68e971cac40481750e96201e2dd80490d5a1a5c5e58d3117d63b6421b906117651d2e33d85e500921c2c6d788010ffe361c6f2840116362e4c1ea8b2f00523b5c76187351dc6137c26e855f087e1e743f4858d14091cae0ba86ab8bbe2fd2354c70f07761caa30dc08d0df6304227ccb39046a2caa1eac03b086e378a1dbc0450d510c5e37d81e7182105d675e8435076e172c02485470aa2186c27c81e70992201c0ba8bf318220c5c5c2840317c50c5e25683d90f5e37942008b950e9627e20bac4f9076e0c5c3de8d8702ea32f40af8bdf08062e020bac3b709f23af421a86e30b96079c18b87bd1b0e01245fd8bed02ea100c2548b8c82eb00a482b83d50d56113c0ba480797a21bf45ec474b83e22ee43a58be289f3186c75e8435076e172c024880709f226e45ed8025176203ac5ac480787da1c442a68551179a2ff42f58833100e2ed227cc5cb0c3613e44dcc5eb10dd201e0f8908289f318a475e84350aa2151c2e581e709920edc5ed8c13185a129c43785e9100e19fc27c486f8d4e1852403c6110bde27dc0f88bc28d57307c60686fd0049186e355880883cf1c4438783e503cd13e60248bf9181e307461580290b7e0c5c3de8d870a06124c279cc2907ca2e2a25fcb8907ca307a1dbcead0b961a9c1db8b3d0c36185421a85eb166a1bf459f43b78b961c4438783e51d8e079e27c86d882eb1c4c387869f0ca5032e2f481e680e71c3c3538726809301242038ebc80930edc7178049080e0d341ac9065166e3004758824b1b6205d42088f1920e6032c03943b7809238bc2118407076e36c2211d0751666102c59843b7809238bc203834d06b2108c599840f08162cd41db8b3088470124203834d06b21064209841b17e22ffc1dbceb1049605d40398f19019712fc26081a9076e0bca039c0cb1d610126203807305c20122039c4f30bda01cc5fa85d7080e20542118eb106ba0d343eec2470f031c3c30244f380e6106c38784f31d6241ac3ee86fb20fe19cc3c08c108fbb15341e581af0a8e1c4c2a9835f0bae1adc758870f18261e0606586058d5a1c9a279c71117e6177c2798bfc8bbf1bec5ef867317f50bfe37d8c288357418c7af8bf6809317b459b8605009217b459b860d10dd01260d780731662175c6208b29035a41ac2f98b3b0a9a0f2c2a387130aa60d7c35b8b3f0bb2101c024842305fe2ce4403861f0fba1abc59e81ab165d165e37d8b3c85ff41ac2f98b3b1b62113c75882150bae17b459b835d069a108c40a8247167241e4729407387961c4c1ae85530e220d7c2a683530a8e0d640d790970832165c62086b70b6617cc2ef807300de01a4592832505022c845948b3f16760bfc12c8a528bbf425c20c81af0b2e310420384151d6a2ca43888713079616cc2f98b3b0a9a151c2a9835f0d6e2cfc59a835306b236fc592832505fe177c83c860d0d5a27522efcb3b16520d741a98279165607cc4dc4597a12e105420c8407009b17542e885990b760f0417c8eb7009a01cc03a8069164a2ca459a8b39167a2c842ef82eb1676187c12c8597211a2cfa2cbc1ad0d5e0bfc2cb878103ad425e2f69097166e101c17045ed835e172c2f65097882e101c1ae83531816423460d8dbf172e425c72f8bbb05fe0bac60b909917a609e40f889b984aa26e284cc6ad09110bae38985f305d61a6e34d866ea12f42341a983591b320c92725cb571c962dca84ac7130cf619f43378bd6a1272f9c848cbed0e022f8a620c7130e220f2c62050318d2e19ba6f8c7130e1e37c4329823f089e2c7c0178ee28ebb05d426090308a7f104c2ee80551bca37e476b858109aa423c3858b1b17de14fc200875d02c5423e38885f90de101660228058a117422c5dc86731782423437d8bc2a11b1c44279508b87961c4c2a9835f0a9a151c0d786ff17861adc2ea870117813cbe3888f2ea113102c1ec44f38bee13cc378508797f61c045f947358b76106471f42d78e02))) (q (q (ReplayFast.packedGroup 6 0x29640ce80d112dd0006018805d0062176c017867d0b6e01240008b3103fa183c3ff85a300b22ed40268bde80b30954713404d8a9a15442fd8e5f00ea39c41878da5080a109427f4001806200bc2db80490f6e017c02c8b1f1bee2cf40008d87100239bc0ba86fb061a2cfa000c04907b22c8c1db804d0a061bec0008b3f0f621f84594404d966a10940264059809216dc3db83cb050618a41ac8551035e00a40fe8e6f1002361c82b8ee30942113c07580411bee03a402c8b7300de024470f8e4b1d35016602480291dc6113c38083d900b22e14212848480b3012438782e500b2109470f8b6881d701241ae834d048e071c5ab83d916860b94136405f80be012414185ff1a6239bc3ff880b1002361c01885db005e19f482b80ea80bf012414185ff1a6239bc3ff880b0062176c017867d00be03ae334824d04aa0c2c594405f809239bc3ff880b1002361c1e080310bb600bc33e861f0b6e008c38580291dc6114422980e910d619a43338733140a093412a857d08fa12441858b1905c500c6017865b0b6e008c0248bf10f6e2d3c0188e6f10021ffc6c3805f1666415c5f084a1009237dc60383d917060b94747405f80462fc401785b70092017c82a8bff01d61eb41f28b8281d72fc460383d91cba2e0a02fc06300ce2dc2018c023005e01242db8bf10f6e2d3c0f981fd176e3acc599402f804600c45f88c03046a2f3c1348c0101d62ccc01781f317c22edc720808d01ed00be5d88b4f005e09a46008235179e0b8460280491cde20046c3805e85c31c3c347872681d72ec45a7823501d62f3a134c235179e2ec45a7869f1f9a03ac59940318bda00c460a8bb1046a2d445e980eb03cf017459b40318e2600c40ebc5f3206107166cc82ea80631e040d78031038a31042e88d9908520c5a0e2c175175e07d402e84f882eb07cc0fe8b2900bb10a4170403183ce01740188bd503ae35dc0ba4031838a30745d8803116aa03ac59d41c5809239bc4008d8702ea0714014802f167238e45a941c582ea16ec0248e7704d207240e285d5183e0f645c482e517d109a6024834d0a8e011402082691712061c212810f121105d60248d2702ea008477241e7804606bc5fb85d10bbe420202ec3cb00921c4c2a9835f0a9a151c0d7805d03ae419c73785d118821adc8348c2b0ce60bfa0ebc04917ae176c0eb8dae80bb01244008d8700ba2f545d88b4b005e017e771844f0d42017a02ec7ff0b4620046c383cb00921c4c2a9835f0a9a151c0d781e7183a2ec42e88b5518821adc0178bbf185601745cd8dbf181e1eb428184f283cf20046c385bb00921a040f389e5084a10a413485d100be37c422780291bcd09a660687ad0e0212fa0f3c8011b0e16ec1e580490e260d742a9871106be0d342a685470e1e06bc0f385f70d6e18f42ea81c1048e307c71c8b390e0238fc60684a1084a01620f3c7ff0b46079c1e5835d0e220d342a683530aa206bc18585fb1cbe01d4620863d0386366420282470e8610940a284fe83cf0d741a686a1048e2ef471c82551c4e2ce20bac7130e1e406a02fc7130e1e3ef202dc6c113cd0156017907c8047008c283805f03ce008c28390870046141c2a885470992079c02d817507da012418382690772277c21d803b00aa1c042ee8b8d0f5a1ebc6f2832c8773129c2548b3d00aa2e32134c02304d2129c5f642698046141c2a885470992016c0ba83ed0092277c21d8eaf0a0e0fb42a6855109fa27cc26c8b9280b705d41dc8bf50046141c1f68269087601242a3870f0aa2017c2648c1915a2129c37e8a8517ce306c172805b170d0ee613480230a0e0fb4388854d0aa21c0437f805f167a30b40fa883317810c5e59c81fd17a909a6011850700be008c28381750a8e1544264826917ce01545c38eaf02b62e5a134c0230a0e15442a384c9007601242ee906304d22fec18b832d8fbe3a1c5ce431780921ef46c38493171a01545f642698e02008e1f38be304d210dc01181e707ce05d402485b90bba0fb438787270cf61ab435086971a62183c40087ff1b0e168c5ef8bcb165e2fa484490710052415c6f384a30a7d09a6387804903ce27a41f381750e4e201c5ef41e782ea06ae1f38be680470f9c0ba8be7004616ec2db81aa80470f9c01188011b0e079c5f683e717be0f942ea80490e221c3c36c84a11cee1cd401982688047008c0f3cc1100bf17540f340238bba0f9c0248bed062e0f942ea85dd07ce008c02487110e1e2fbc5ef8b7f00661b642508e770f5e379419684f7211e2e4c26a805f07e90cb62ee83ed00920d4c1ac906f17660fd40fa84d5165e1bd41ea831a862f183c0ebc67b1011016e5fa85c1061a2eec03085e7035a0f0c2a3870f0aa2041c25683d909a21ebc2d18de500b61ff46fd85f109aa305c37a82fb03ae19944c78b04861b1c442fc830f0de509a62198b2280b71c4437886f309aa0c3c3fe8bba80b3279c4ef86c91395015601d82e512b204a2011c17507da1d2c18b80231816186c21d4023862e1d2c0ba8673086e008c2cb8b36804720243a5872b0ce617940ba804900aa0edc17285b50ba2016c4dc88010ffe361c6f28e3f0802128402c81271732008c0c08b4480b70edc2e885b505ca00a40248c1500b62e5c20087bd1b0e38fc6f384a108aa049c0c08b5080b719cc60c83b70b320b941368dcb13c2) (ReplayFast.packedGroup 6 0x33da02cc0591a1d098e1cc8dec811332542708c8480bb022402e42338816343202ec3c9079608cc11a86a700b909567fd882e80bb0f241e5823300ba08d669484110836105c6954233846a1a9c12a83cb079208cc12cc409081e31d212ac3cb079231ca11ac407091108ce63881e7882a31e20eac61f0c6d017620385a70b3e184a01dc03b00b9023604687aa8113101c0e94075a05e3b0201dc075079207540f387eb0ec2352c3d58eed0cee3b74083809d0d7618a473c886303aa079c3f587611dda02746a58edd0c521eac08383c90cee1aec73c803b080e00540068083011200ec20385a70b3e186428f860d0a5e31ea0f3c03b03af147c2c941d58076101c24241d3802a003404341a18a0e04e63f5859281970e547ff4075807601d428b81c50b25028e1528e2080eb1d54051405f894a1e7201dc03b00bb35ac051403ba09204e402f80cb00ba0f243f587ef0ec2352c03a88130f563bb433b8edd020e027401d86bb0b8218a43d78e790906237431588dd0fca234441b83bf0d7a068439988a70cbe180415086868273032c82487eb0ec2352c77684551db9024604888ea80bf4124065805d07921fac3f687611a9601d43ad87ab1dda3b7446180330076017c3d785070a4e04e446241c7818e3ae209cc7ab02123bb441a83bf013e1cc403d813902c9071681987ea81d70eec7c340cb81d6032c77681ad8ec203de3f5904881d7027407b80a9014e03aa07bc7151ed503ae065805d0e2a03ac07b856b09061cbc0d0c5690342164c2c885190afa23420d0c3750fd61fbc6a588130c2e21f446e88d10092223c431866302eb0a446af40f7819603ac02e81770e2a0f242bb90490fd6017c21b886100fe3a4463240eb879a0f2423c80eb020e17243d588c30ec21da43f588310b2619dc28386bb05f903ae1e483cf01d620bc3e485930a0e146426588c281d70dd41e483cf0cee185c35d84d11185032e38a859f0b62028c01586c30db605dc00e800d079204340918cba814700ac44e40919d560f2c627814b10b1017e3b08d4b1e421eaa02ec8b92092017c1ba83c90fd61d846a587ab0cee041c35d84cf00b902363b38edc80eb1d846a587ab095a19da032c6bb020e3e0202fc50700be22cc03283750ad222e42c78f1f0fd5017e02f8065917215f445a405f91720dd41e485930b161fac35d87611a961eac7768edd020e02743148e7900bb077c45b405b8c52027453540599a2e13846634055822204344854053939a043c483404d86e618c42ad871a80930a8c82c403b8b7e0152018c1f91a4500060188001049600ec17383e516fe01240008431011501260af8b2e806300ec018800104960b9c5f1403b80023ac4018803b0bae0edc2a38551099a098c7ab846d08d60d741a681a1048d00ee0188001007610bc849403b80020d342eb8eb106ba2f9440a87dc80630004125834d06b20f9c216875c805f0fdc27d4023a0da3734609400180460004017803103ce3002018c5cb0bda2ccc21c80cb00623012017c001005e008c024803b17e230041e085bf0b96016c20186731706301c1ec87af10de17642f485eb0bde30146048bb70c3e1abc0d68732807700042f68be700761ab4354403b8bda00045f38001007617b45e98059182e2fd4024835d06a619cc0268c19177609e402982550bc626f43be842520ed00ee2f68bd300f234c40f8804d17750006011800100762fc45fc80598d2e3baa01dc0010076008c02c8be10e26017202cc71300b2017602e81d71675016633980231666301c21982d680770004011803b00b2301202dc02317c1016634b88088077000401785b7009200ec33980591852016c33d86a880b71c3c02f8bbf03ea3b7c3808801181e361c212805b20ad017e72f830f0df630aa02cc7130be619e43378059049a19ec026805f03fa409a02fc0492116014c0e9403b800200ec21281c517d500ee000803b17d6016638985f30d3500ee1e580010e261c440d7803b0bb216cc2ea9090807717fc03c8d31005e16dc024803b1b0e20043078683212a17dc6e7403b8e2600ec0eb8c0e807732f40464001800201945e5800100ca017c01d802f165e01d46c38058811b2f7c5f18bed0f5a0f945bf4059805e16dc024834d06b22f7c01480551dc601645a640758cfa01240d788011dbe2ecc62085d517da1c046cc842517c5019602f803b005e19f42db804900ca20043ff8d870b4601d4339804d011a2cc459e805507b22c7c0488b22811b19cc6c3802f0b6e01240468319176a2f0402a83d916922dec048c23320bd0236017865b1b0e028c33985db0b6e012404880eb035a07d40298e2703aa0bec04640eb976a2d7402a806f1c862d22051c5b700920d741a9824d0502389c5da805500522d247048ee2812316dc5e08091049a389a048cbfb16e601540378e4316ad023612685db0cfa187c7978d870b6e023435787f90d5a219a046cbfd16ea01540378e4316b101d60248b2b009a2ebc0fa80a280cb00bc02487811656013476f8bae80bf00ec017867d0b6e008c0248bf1179e2ccc5f0805f1b0e200476f8bb7061a2bfa02fc04900aa2d3c1198df71c3a301c17283d91705016622782330186096c70e403b80460174018843717fe2f84011808d0e02301a018c03b0cb601241ae854d06a641846f78089176e2d9c140806504b2)) (q (ReplayFast.packedGroup 6 0xeb201ad047062d00562888da6801b00340cf88f10a4600542c9401b853e3d12006c01b11b623c401a88f10aa600341e683c90b221fac3b087c5108a148c20b81d30ca215c423c8f07013a0bf447241d389ba233c2bb8f070c5239aa00dc01b0e4d030629183951b5900761cb801c81230c9c6dd402d8a4614fa014c3990546187200dc725095a1c9401488f1033e10cc2c880158fd2351c0068503002a006c06e845f11b622646ed885880530034478843905fe20f2006c029001a2112014c8f10aba00a43f587611ace2222014c8f10b22164c2bc8507012100761938ece801b00b4392848706f600b42ba800d0e4600a47fb83cd079211e400e83270576096a00ec029033e074a006c02d0aea1c94014837b003a0034239818702521c7c1de83b30776140c2d3859f002a00340e4899f204a0aec6cd8408805b23c43938029203a0f540cf80c10fd6352c0ea84830aa64074291802c83ab21e445e8789116d03062c884bf0afe2142014c1d504ae05bc014856f1aa6003400d80c1033e3a342cf85b107920f3c24285890a4e1b6c264425783aa07ee392848683ab07ec24481d5033e05bc014856f1aa60f341e483cf0b12149c73d84c903021c7c6be41d583f6067c2b788f10b5a167c1e683c90caa11e40c08415076e1aec28384891cf6164c3f487eb1a8e352c12b855b03aa1c64423887b066636b212bc85511aa3d6c47341fb91e21c9412b850703f6222212bc7250ade167c2d883c9079e1324265811f0db507ee2c987eb1a9623ec0eac56f079a0f241e7855b06e640e438d86bb0c523c9426841d391e2148c472855710b2413c4524073877a0eec681405d85561faa01dce230b4607e40f58cf4806b157442240338b7e1eda016c58f0fd623ec6a582e2805300a402e8033117e121c1e683c90e1e16b42cf80330caa151c23c809d00e600a447883cf1da213dc03c802d033e060421984cb094e155c2c887ef0e9e0b5c077402d805a0d741a98503001a3a24140402d8e1e00cc2d6859f0caa151c01684870067095c00a801b01ba00cc01d819f108900ce38788fa805b005400d8596805301cc016840d0e1e16b42cf83cb002a0f2400d80290caa120c06e81d3033e108c17040298b7200b4227854707960f341e484790816136422780010a060f240148bf9179a2e945fa867d0432220424188788053000428183cb006600a46028ba7179e19f42ed84fa806716fc0008c1717522f4c33f842704320752014c5bf0002140c00a85dd00522e845eb80350cfa3afc0fd9055165500a62df80010d0613ec0148ebf03fa41545934029800200a40198b271cc22de2205c0010a060f2c1e48bd5180630745d58bf7182a1a040fc85e1006a170c2058ebe8b7300b420680c70a0e151c38788f1079a0f2414185b908f202746d145b98b5a167c35286548b2f03740cf84f6805b103400a801b101216ec20688090b5a1c3c2cf86590b7200b435383bb0b2e10dc0e945978e1e34c42cb402d8d4e0f245fb83cb1806140c00a801b182a102c01685bb854e037a2dcc00d00360302206c40d090e095e387840d0b5a167c32c80010b761ab412b85b90b9611ec5ad85c116bd172e0008503175a2f5c2e0c2191111095e281835d06a609f460e8b6d17aa11ec12b888c8b770f2c2e08c02881b0f2c2068b670b76300c40485c18d5a0f2c0008ba716ce140c602835d06a609f45e7821904ae21d2206c40d10120f3c28183cd0a9a151c5b785e107922d94227867b00022d6c03986ad16d62d7c20584fa881b236c1e683c90a8e16ec23c8f0d10120f24281847b17f2005424185c1081a395459d45c181a2067c42545bb8796140c1ae83530e1e16b42cf83c90caa1a7c352848304fa074c21188b501a6222a2dcc8d5118218d443d44df86ba137a2dbc1f703d607e462e45b5800209020f8ccd119aa07c462845a399d607bc681459790c221a431a885c8aef233c05488448abf0a7443842b185621fba2a9c57d11b514fe1838d92882f236c42288a10afa105a294c0a90a3f146c17e4517852a06e464345038d2e29ca27dc5bb006a07e475f44f98afa163227bc00d079a0f2400d80bd08f1129e253885089e7412c2c94225867e0ccc11244df8002090a26ec8cf108a23940878c4889b3101c0e9842388464192048c8f10afe15ec04844bf8a32164a256c8fb00762112254c00106ba0d341518242894f223c06588e0894b0a8c13144a386c63e8a250c7c70fdd124e2888227203d063e2888137031d0f5620383d488d7146c2c687cd03bd114e32d847e88a31a4c3f544398ab6156446444338afa15fc42744178b1a1f346c9441587920f3c2b584d0882704340b1440f8ed64122204c5a70b3e005400680850c2a3d74438426b800209aa202c6a30e45100e68c87d509650f56297805c865b0cb468f8c6a85ff0f341e4864b05fd0efe36183690fc61a54418833d1e450d1e1a382cc8773192478443b787920f3c7fa435f8712061a18cc37706310cb663384130832346a09ec2b70dd204f218cc2bb064e0bca18bc3691f450c3e15d8327072e0c6a186cec1060f1f342c942ff8ae602ec23c42fd821e3752175c12d02b2067406380ee85cf034c64042e5854635ea171c8cf19562222016c0011756305460e8b53005a2f52170c8bd007620ea16bc859019e2262134c1f903d6) (ReplayFast.packedGroup 6 0x6cc0d78283076221041c29021048202ec32983170d1a09e218bc283076221041c29021036606bc12080bb0c520e741d083170aa60da447b431790a6213442483170aca3e143d145539d921e8c46588f71a9615947ee41f7850606d42e041eb836206bc0f881eb03ee316227bc2b71fcd106e1c383b8876b0e642af43b18e1e0ec41c383b51aca157c0d243b587661cb41d883870c921ab481043b1801600641da80bd08360ec42e0809d0aa622b41d687a70e9e235c27b88948aa7002c00c83b5017a106c74083b1876206d22a1c28501a620a21dac3b50b9235442a185b0876b23b42a183b50a86172445683a1073e06642e5887305c61ab42a945cb910a21046db88d68b93069c2a1c543036a0ec420d81a2880b0e242ba84048b83217c14e829510ed154e0098e5d065e053a150c00b00320a0c2e082a10aa602fa2e1c68f0d4a09ea2e0c1b3035e0a0c0da82a1070e09022a1c1710e1e150a2dfc457019e1dc22ddc7610fd61282089c48f022516e66c1903e8b67145437487048b63106c0d445ad9a9634da2d3c57f0a46168e2ad858e894f146c25345858a4605921dac1a908361ca21afc5230ab613e2171c57506bd0a8615088a9053621da0fccd0919aa0b2c65741b5876606d42d485a110dd06d60da886d036206bc0fc8bd3174207bc5d741f9836206bc0fc82e3175106d61da81b3036a10aa0f9c1f318a915e666981f319c9085e66f8d05042e32422bbcc5f03da33aa2afc1b3036a0de421545538ca20e1c810454387360df46b244db86f2002c0d981af00320aa44c1902085430a64150887e89af034407844ab89ae136c67043b9854a0ee220dc16f0e1e0e246b242e18afe161457b42db873a082413e816f070a0d8416082c303a602bc05a801e839f02ac054892080933b2c17083991f0608241bb8d6516c61fdc6a682b50a86027401582db1a8637140e0804108160f542a980bb0166358420d81cf0092255448a8901125a12ac4a140498aba15dc3f5855f00922ae22bbc5910afe0ebc4ca455f8fd21fac6a38049134a3dc457d41cf8732082420a8277039e01c40ce85790b0e157c2bb855d0b221fa43f587910ec201240bf8333161e2ae409d83008aef15dc2c887ef0e9e245403f859f853e03d22bbc55b12ad157e2af855d0ab6254a2afc5910fd62c5402489548aa70824170854307320b6c6a1804106ee35940e08b631f06102c1ea848689570a7c63142db8d420b6c2a1823f09560bd2204c27d081209da2a3c6510e4d150e170839906ee35941048241037e3e0c6a685431566105471082db0d42151a2a1c377041209040df839905c238845b18d6505b63e0c2a181d30d1a10542a3c4871eae068a2a1c45f00da00a216dc20905c20ddc1cc82db1eda10ae765836085b70e64104842b1a860ddc17082db06c205c40c081a288570e641708209007e3e0c205868d1e6d0bf612c8c7080e70bf40398ee919a90bf62158cdd03fa3142170c37706b21c3c388800105e20b8426f85cd0db20ddc1ac800105de0e641ae82e1048209fc38781190a861c9a170c37706b20004177835d0e1e0e6417082fd04fa1a5c39342e18e1e1c9c1bb835900020bbc08382f10e221c3c170811b0072048436c90150b9a34c42af42e186ee0d6400082ef020e0bc4388870f0a8e004408a81190db240542e682e10e1e021469885528a8f0e641bb835900020bc41ae87110e1e15dc36c8e8d0346165c34682e10a8d165e13e8ea5082915de1cc837706b20004178835d202a17341708ff11a6226d22afc2e10aa726cc4d685c91205151e00087130e220d4c1ea86910076216a2a1c00106ba137c120868d0815003e0078005017d140e108862689f7360482444f7851e07fa26ec75301e513662bd84a689971b1c25944c1893a050c27f44a18a223bda22bc57f1e7504761c48575023a36120e9c20904ee358c0e98240883f147482e440389c2107a11ec4a108ad035606a8dda8227158c0898402845f08bc11e8360897f112406f44ad80de0ffa253c5570b1d010e021847707d6174c391400d801a3d0221cc00d201510ce0068f92884700342a1441b801a26ea20cc00d1415105e0068f72828300340a04415801a3d92206c00d1d390d6e006835a881700343a14409801a3b4a1f3c00d0c790f560068ef0879f003474543cd801a39a21e5c00d1ccd045e0068116879300347004353801a37ca1a5c00d1bb106ae00685b2803f003400f402387ce0d2c0d583c906a6008c5ef841901162cba17ec03f1d89008e01183e700020d341ac82fc86970f9c0d580231b3217fc000834d06b21e040458d310792108c17ec2fd05e227441a584c10a5d0f261f381ab0f0217fc0458d3113d10ede2b0882a80470edc0d583e707921c442a685511066008a1e4cd99076f06ac1f3808b076e2f8c20d8b2e876f06ac1f389e906a700045d181ef176506ae75e81aa869700045d18bed05962dfa170c00105c22e845a5821d17a90bfe2be8f0083f300040fc81f3173d0bf6388870f0ba641ea171c1f903d62eea170c00105c60b845d542e38432085c5a942e184362d1a16bc001175e2e840f68b2a85572bd4538866316190a06087817a80ab0d541a582ee80a70154029425788ee3f0439141d3801a1744769400d91e2148c00681d311610756150902a83a7164c3fa87470abe))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb46a5875b0fc63d240b28a97020e04b419382bb05e6330400e80490cd63622065c3c1133a032c53843c3819e0e542918d708783266c537839507810ab654a8a3913f601fc15643c18a4636b457943458ab611442d343438a46156c11e4091803a3844048424f85ae0d220e8c76d0ede1ce43ca824e81ff07441448cea80e303fc03843398a4607da11ec81d0fc5055630b8d83094d01c6038815482731ad40da827c806b00d409c8177035104e631b88ef006a15741e383c502720f0438681690c3e3a8209cc637006a23bc11e88e3021e12c43e88138847b0ce442b88ef0686161c24a861f0ada0ce442b81710e1e00d4477855d02d20f1c1e2858f1d423c043f5833b113e1d840be8f070daa041c11e84d108ce23321a1c03511de15740b483c7078a18c4474858f1d423c043f487eb06860cec1a2889f0f221d840be86d50426041c2f643c191de148c4778613006a23bc2ae858f0fd61d841e383c502d23a8419d81df11be1fbc3e183c10786338c20e88c711760f6c1dd8bdc86730ce4477857f006a15740b488f90e1a108c3f58590867323bc2bf80350aba17ec31b861b0b1e0cec3f487eb1a8e1d840be81070d32377444f88a306721b5418c88ae847b23bc314823c8bf700d4477855d0c7a0cec2fd861a8c7b17ec01a88ef0aba15fc2c787eb0ec200d40ef88e28c6f148c477463191de15ec474462b856e28fa01ac03511dd189e2c381b303390f8e6aa84f68683171c30a40478712011c1f1834105c5183e05880b70031171e2e385c50b9508f61e083c50ab208f478140358a4600d22e7c6ad0489158639281a689630f041e385570961011e02386751842172a23bc4950ade183c36a8f07023e3a3472484d0868311dc2e5403591de173c2ac88cd108600d447c8561068222ba2b0c19f10ae158446c46138afa234a2e7c8430b9e067c42b861b068636b446c45cf8b9e22ba307c575092a1b5408f85270999173e30f83388ac30344309860e806b23bc2e78857033e22bc2b0862711c6227c29c80351145189e2ad82550fc5187e2be88d88c370f1c1e2816b0afe3a8230cc49d0286045473645cf8afe173a309c7cb0b25183e1e183c50afa11f22e7c16b078a0f1c386855b0f361fac2d145b98ab616e43f1434183aa23d41c4864709f60a641478887112e02ec2e643398b1e1fd43a383c7078a173c750834106720ea22e7c34306760ea21f5c6bb1ac1010e1c4857500860b8c0238cbf07d6173c2e544b5822212d2306c09d08b112d636384b48c171b546b042f98bee0be22cdc59b0899154e09d85528bf7147447145f1866a084a2f6c319114515861e083c70d8215846f58ef28bd31aec69745e78b0e1dfa25bc3771be912d625a8533096d15e60c08fe3025109a613485788bcb0d2c0ce45e39d1a047c1c0866b045a0bba2efcfdb0649160635d87088a733a341c082bb023e10e466c44db8b261d4c72844399e0e1b547aa404f8576013c17b434984120d2416082430b9a010400c401581a200540c64423878a0f1c3cd441786ea318220ac63f003d0ede28d8c25076e20bc29c87c9094d0f9e14d88130f061d3c304807f1ca21efc10e820287ab164c2c8857f0a322662183cefb0a360c1a16dc2c1081507b663481ed19b5002e00582da879f002c21c43cd8016108a1e5c00b082d050600581408763002c2c0434b8016105216bc00b07cd06d600583d48367002c1e741b180160f320d7c00b0795045e00581168357002c3fd415f80160d2a00fc00b03550066005801e802710fc26d400b835e21b40af801903620ec40058013010a0cc416b81b50366069c0d4838114a906d60d7815f065d06be005801310da0ec404281ae82bf0ec40da415b82b6057c62345d78c62156c40843b18bae0ec414188d70aee23b21d8c3b111ed17762bf905a8baf0ef445645779b020d7a0f8c55b103a30920f5c3a101b906be0d881af03e207ac2bb43158ae21c8a041c60b01061082188c31506220d820f2c1af003e083c1e48e2d03c9174e1608d328b9b0a946b145cb871240a211dc23b045a0c4a2e4c009000a0552200c19b03450f662008e2b07b117064e88915140a27fc2ddc5bb1b2516561b387a10f46351c3b0859502b605f22d8c39d06aa0b0c20442cf86c60b3a0f5c28303d508be000822e8ac70d8c6a442818ac60a02208c1711f59096620882588b5f00e474344c18b0e1302048c3970121137e2b8904086b70d441ad434d869a137a2d4c1b11881168601b889086130e7418445818bf2383a04ac16f01290b3e1c582ce8abf0e147f7425b8702096a1abc357200d154e1b18d5889b716047c543e986e63c4216ac00105a90d6e1ae835a87730e246b0865101763d5c1f28f12876b0e3c1f443178ab62822150c5231b59098e1048fd483ef41342c7401980322254145886c81bb1c3c7e44019862e07dc0d981af050600640bb80dd04c622ac150876910623b743148d431ad6226a150c569036606bc7768699013a355c44d4263836200a426d8f9081bb1c3c1da82a080330ec40fb85af0b5206c40d98013035e0a0c00c802906f2098c120866f1c06067c26d4019862e07dc2d785a1036206cc00981af00320a0c41c83852042090405d86530d1a09ec13c83a101b90c5e18b81f6854306bc1c383b905410c5e18b817720890c5e2d785a10362) (q (ReplayFast.packedGroup 6 0x12fc6be44c18b0e130427f8db91f2d166e7ab81a707f6358432880bb02861cf412286ad0e590fee6b0870f1eae15cc2c3816f092a3bf426185550892111c0d9811702be0fec2f343f387e60aaa2c2c0b50365157e38f8802898b02d401cc03905c512c60948019015e0b8a234c7d902510fa600b849d08d10b1610483a10b0e05bc387857505560fa406e83f3058a005c24e86df0b36155222ac2630771102e057869287d30e140b78209073a18dc39686490836172c2ea86de878f19242e641f18aae07c2155c7030b9508fe10482a5048107c62ac8ae2830715f40f840fb804e068a007c3c500b61c9407d8b07001e28e414d80271292029c0158ddf152903ee01383c500b61c9400784b11232252c82487ef07ce243201fc55d035a359a007c3c5077a0eec007804904120ecc02d8725004e0df43878ecb06c208fc5838a951292043401f82c113f60a7c03f8caf184e317a01fca951292043437a8aaf030632e477780fb1ac2048c572803f0152324a11fc23f0cca243429182319a0201fc787852c801f2c2c01383c500b61c941de894d001e08c411fc02d152d08c63288f070a56175c32d82ab01c63452007c027001e2c2c4a68ae720921fac3b08fe9152d003e013805b078a0fa4007872504620eec1de837d129a0f1c205823f1c623c1c32d852b191d0f1e013802b0cfe041c1e3817a881701543cf82f487d31c94118865b055b0ef46454231929a02a4573402780b6009c39283c483f3148c658411580220014094402796160f141dd82ad00b60df401385cb022a19cc118865a822b016c08a81f905c508c6024869483f302744ff90491c9e1fba013c3c507760ecc02d82ad022a0b8c34f816f06fa1c3c0fc86730cb602bc32780b504621a6c1b082c10b62102c00c802700da368419041f9822a016c17183c50d3e1c7c82483bb17620bd41d982ad013a0df426281f907d22c3422a8a3c87d302740b7870f0c9e08c482483610fde356c2d841f98d3e0454156805b078a0eec38f82e317620bd40fc83e9209107e60fc897c898b26742df81f914950ab61de83c4822b0f142c2818100b615d41de83bb022a1c7c2af84c507ca19cc35582ad020e1aa2355ce8d0bae1aba08ac3c507760ef42c2810700b6172c3558673022a0ab4354c5230d51115622a87ee8d53164c3f6875b1e9227fa1f4c7e91a8e0fa208ac05b078a16141de83bb0b961aac0c08e8d022a046c69386a88d570e640c0837d041201241208ee10d551abe51e867319191a6e81a90490fd2351c34d899c8d5705bc104857901f60372354c3c500b6172c34f857502de0df438782f1057e127c2c485550ccf118c243455f854608242af4585878a1a7c02d858501c2121c15580e316160ef465186671ac213142918ca88d4b37447a4469f833e0f122ebc523158511561f389fe8843181c2928f3d0102175c22a842080e301c413b43c5878a2c2a31ecd6108360e1c32385cd0082028c75d43c5878a2b1c82487f50e8e18f41d643c58352069c563872d00b619242e58387078a106c2e68621857a18821e2c3c509f51a6e6ee8ab08d2b082440145df87421aec1c4816f0e1e13d436686d305762954206820f03b605042ef4693816a00621e3c7610fd60f1a213c4270f6a1baa348c6c70222330a340c6631c2d19fe2ae8559126d0b2e03f8164840701fc3048f4904060b2c38446418c9e190400f467d8d8e04447f3462d8c0618b434446798afa034c33ac6630ee90efe08383be878b0f1456346738ce626bc14d89fc8ce70a7c14a8a3a8ccf199c536829b1419199e1488285147519964a5829f1219196e32d89c3053e29b232dc291051627f232cc7c51e51072e10486970d423d441218599039519562ad85911b0632aa329c7611a8916162c289728c7b0a6414e89ae8c6f1c446de4631808a072a30fc08101e500d601a86be800700d4001461b806a1cea309c0350e6117ee01a87328bdb181c38345978776329a1f4cab11ee22bd2103c285040e0fa2051c3a102e2192c1bf8209054a3c2c0518b63069a02e40da8f830b2d175e04080f48b0b033c0688a5e80b72c2c2c2805a84c70a94131458589f60a744ff454585820d2a1e3c3af15e90f16147829d1385016e02d8ac6857b0a941048385074205c47858b63178e06d413e8597022a3e0c15e85511ff10b5605d8f9a81970a6427d405b80b62c24065819f129200ac6b58a9481ef0dcc2eb405b878e2c3c06580f7033e0b54151805a85ab0f1451e40f7878e2c3c065819f054e016e1cd8171129a016c16a8379157a03da16acaf51b6e35ac50c405b86ee12c4104804905aa090c02d824089632bd46db8a3c88cf0a548294451887a02747e14423887a11fa207c09d020e1aec3148e791f860f6c2968544878f2c3c0658727033e156c538894d078e0d7c57a43c786ea1fac3f787611a961e0c78a8eed165a1c6c51e809d15ce18a41548245090627fc0db8ad500fe0a2c7c443c5929a1f9458640cb8196069a179cabd0fd5032e5858ecb03460bcc0658b0f133a15fc2ad839906f62c3482d8591147a1fa43f782090546351c3a78ddd156227fc14f807f01e603d4063809d08be358c12081d3058608ba1e0c40f08ad0bce0d180cb161e26742bf89ff00fe0bcc55881351bba1dbc3ad858485e727fc03f855b054e0dec29185a70fd6) (ReplayFast.packedGroup 6 0x26c125824503c2070c43281bf1c6a185204ac07f18d6025463741258bca05340e08310812b1bec636405380860eec1de80db06f2014c0708fb11e7e36ac2c3819f04021c9435084831c0a148c1238355079201bc04a8125036614a2100c04300a603840cf81711b563cfc7d883bd01b60de424387270ca235842b882010a4e112a100c0c70a46164c3f587ed0ec21d04100809d0d36368c14889bf120a27042be83fb8aba147a100c6bb0b0e091c1e4806f1fb60fea029c0db0086014c39284830a46164c10087eb033e1d841aeca09122a2cb44f6405380860ecc1dd83bd01b6121c11386951d96010c1bc8587033e005c0ce812d0292026c1ae85af1c62209412080550a46014a1aec4ed092a2094022835c89db04b42918c3709da0d740df80528d37244414089f680a7164c3f6875b00a6058a2f5c3f70bd6140218bc1071e91080618b82008d2b068c7ab87270d2719446b083e50489080610089c88b7f397471882f4865b26348278aa684973a4c7428e8680d7064c03540db89121a9c021872504960384242858702e23cfc7d8808b018e008c1bc83bb1b5616fc260852313d20204339809d01b6065424a856b079215540378461065919fe50487771229036e2978c6880d7036c1bc88191f7601ac25b8de11c161f3a2dfc30b1fa23a0a125c08b0495166e1858fa504761402125c04309121c94242864b07660eec2df8379044e166c1238245092a15ac105867f09821a4c0d18f571e32041c1f2824b0992141c35285928d273ce47d386268cff010c291869303463c6433f46938b261fac6a5819f0c4e06fc4e88d370a7e244a33fd037062e16443f58d4b0cfe34dc4e383c312bd19fe4db83c312b519ce2c9875301dd199637783208937126c379465b8c821c9a327caed1fd22a7a312c5f71ce9181622b89811a6e26922f2c14d0b55166e02182270a5e148c61b420d86aa083418f86ed003d14a62c987eb0ec2352c2948d370b35174e1fc8076844f02e411345ab9e72068c2058585830205160a285d2844f02cc05d822684d30b942c2824283df09a466b8ced03de3442067c5e5019e16aa2f2c99501a625ea00bc01700123ec431341ed83da33ca2e8c2a304120de43e782e488df19dc38b893d0c5e25521aec241048a0d74231846e8b9f064c0d145b783460ecc69f417382e61de2113c1a30766189a0f9c07f03e508064b0857f044e115a0f9c2010b6e07cc62645bf877a010a2d8c2470ba209022a8c5510d720d822d5c0d114c9060e5328a7b0306293a188c14507920c422d2c2b7021a0b422d0c11b1e8914a649a8a89151e2a4c294892a88d7157423545298afa14a20e2c1c5094d12fe36b84be8677043c57140c58afa10fc23e405f8aba05a42be8ce3015210fc624833b00be0312032cd2f00ca20922cdca9f160a34644ab41eb841207aa2c2c0411c0913fe55f8a831fd224c2262c17316c111be23785548087010c0d444c18d5a1a9c43244b18c4a3eca24ec2bb0b410fee28285011d06153c7b042db858e169472342c580da0f220e0c045030d06160e08f6703090aae13180e084933c14125843a812b149c2f34043834e025430c80431e323d5c3948d610e5a1cf435682d483671ecc358849b0a09046e14e828b14ad010e0d3849d0b0e046c04a8619058a02d409480431e7202bc00c809d03660b6c7d2807700f2148c23482b08367069c2c3811b012a186416280b50252027429183fa808712740d380950c320b1405780b50032161c08d81b302de066403780630a0213f42a8849b0e52010c15586d30962092437944b185761bbc006449d834e025430c82c5016a161c08d8129013a141c2c987f50e8e0fec1f4846907590fee2c987ef0e9e368c07783fb00fe2772234c3e907f70a741f9c28f13910fa656080d314ad0ede26e8592858b0b141718728858b06cc0d380950c320b1439443518d8212ca162c2ab0e7a121c32485ce849317ac26041958c0a1a84123411b834e025430c8149032a0924394816f05c6046c15583c905be0372124c0af0b0906ce04a84770e5102561fd80950e5104a61d085e481cb04441db4095812a141c0d981a70b261fd43a3816f0b0e1c3c2ba82ab007a0fa41988e35058a03941c2872d0e3e04a40c380af016a113475d85550d6613ac00f85c70d5a200c1aa8351063e06747a3803b13ba2744800873682530e140c08129008a11a4124835103390ac6158859283670254293848481cb15d4387838502de052c0a18149032a13c41f984b1000e11342d582c71f1902562ba870f034e161c1c2816f01ca061c05780b503660aac3968095008600f422685550d66127436f84b10b8e0b6c2808f1b1e72018c260c43b09090b6e1fc8484812b02bc05a81b30aea1c3c2c3838502de12547f585e70da21b2c22580950bee007c37983a104120a9416d8f8c81cb15d40d3838502de060426082ab0e5a0f1c22581150a4611a41988e5d01c9112e3878587092a3fac2f386cb0aaa17dc379815f1e72112c84244c18302069c0a581430292064c26084b1098a0cac29180e48983069c0ca81490286052c1f9c16f1dfa0f241f980dc88d304547d8846887f70fec39444bf87be414204dc149032606cc1e4809a87f73d5c05d81a70ca235841fd81150b361cb431e84bf0982120c29744bf9c6a00f478d81ab1e72))) (q (q (ReplayFast.packedGroup 6 0xfb657d865514610f9655c8655143d0f5e1dd82e706230aec33542e78fd6352c291855906220b9c5248afb06d602ac2bf87ef0e9e1fac3e2878d0fd2351c2ac8dad01a2325c19e8da3031a03bc10c815905990f561088278879316042e540018002010a027c70f02de0e241ce82bb06c2083c5c7857503b607641e781af008a0f2c321804e86230b9c54f42c386ce0b0c76442e799561f8c50e42558d323b0450e41bf864e012207bc663050e03da092c19f127903067768ec11491017e02f8a5d037e017c09281fb033e2b74060898c83f7157449e404d84aa01320e9c11f063104960df805f078626340cf812483870dcc0aa412580be00a456e8a2b0a8624f203cc72515d9017e0fd805f00f2049405581c314ee18cc82487eb0f8a39ac53141c38ab2074a092c07900be00a40fd8a11142618bc82487ef10261efc4d34079837e07ec02f80790386148c05582850ab20f0c6d180d3033e04920e1c1bf03f6017c03c85231a6a15642c987eb0ec2359c4ab40798ab20f0c01481c312d6291414890490a461fac3f787610e9e1f0c4098421144a067c14880c3123e02a41408f7d01ea28d406380790a4e0ef461b41c38a46070c0cf85930fd2362c2ac83c312d219e44b241c38a46164c3f587ef0ec2204c596891d0c5e1efc481405f83f600a402f8a7b142a122c532405f83f606fc02f8523033e00a42c987eb1a961fa46a381c31bb6081e4d28cab12d9070e2ac83c312ca049669a899280bf070c0d18029018607ec0df85230052164c3f48d8b024a031c6d58311018a017c1f685e6824b164c2c3839b00523ce469f82e7040e0f2424a812485cf073c17343c986220ef434b8cf88387141c2c9802903f61214293820700bf1fbc3a787eb0f8a1d843f481c31242017c51b43118fde1d3c3f58761062203c41428a2f165a245a103c7eb0f0e1d8457883110502245c1038940878f15f44ca43b3934a1f8c4c043598b261fac49283590a7e0ddc52743599a9629ec4928cab1a6e28540c18a4e863724b47608a1e844b0a6c31980ab04490c4e28d8af0861b148c1864311815202ac48b41fb83f606fa185c2850522291a162c38308710b0e2ae859480e70eec03942af86da1692134c50909b1093e28e84b484970d542f14249872e12da123c387078d08ee014800e80930a8c0244073877a01ca113c5110e7d08362c1849284030e1c324872283d30da41b3893a83cb0e3452e41e38c361f020e9c655195618d429d82ae839b164c3f58761157e3b0451141c381560a140ff41c195d6013457641bf805226ac27d852307d2288c7fe8abe808b0f2c1714039839a011402082e2806f00dc01c40438412010a0d9c59d156506562938e248307352c0c141859f7216fa0c1c7b90ca504966c7900481370b5c1a6406b89361402029c3970c6d010e0ec806b085500a6021805305460824014806d05ca12a478e809b01720e6410483791d96089c0d1854506c1026e014804300a601b417280b905460de41cc83bb0092072c1048f950e4d00a6021805305463b2c10483790732026c31b83bb009204940c18ff3005209d477385d08053010c02984870d2e00a20c1c39905460de422f84a503a607642d5400b854612940ec800a824b0eec0cf8f390296037406d82d70cb5036e0ed86648137010c02982a3073208241dd80490136036c22f8ee71fe6174206dc697090d026e021837900a60a8c765820907320eec02485510b0e067c04d845f005203640c980db03060494702418381b21744092c00905b50376151820906f209a206dc39904120de406e83610e4e1c4425486451aea16a4282409b8086067c2c3837900a60a8c765820907320eec0248551024a12c406d83590aaa026c346826881371c9c6b787210135036e1cc820901ba036c3368726824b010c2c3805305463b2c1cc83bb009212940ce85f50286036c16386971add036e1cc820906f22e3c1b0866f0d1a12a204dc2c71efe0b92036c64b0a8d01ae16181db049d015e0ec84a480a7014c02183b307760ef406d83791d9601ac3538483013601b402b81a3092a149c2b7812508620eac73d84c900ce0f9401d41259dfa15bc29383bd0d420d3435383bb06f21304039830b1f4a0494124859b1d19026e39283bb06f203847d88f3f1046067c70284c1058a065202bc04300d61c9406d84830d423b2c02983b307760ef41bc806d00ae026c03c84370852092c2808fb50a460c6c1aa8247013a033c339409b8e4a0ef4350834d0d4e0ecc1dd8379098201cc04d81830dba0f9415d86b10039060e57083d50fd2351c29187eb1a9602542fc823b062608340c28605030629a204dcf7503d2026a02bc48315c20f5429187ed0eb61a5c353840700fe05940d98431086e3cd46808ca51a3a34946798d2300ae339a0d9c6a7098234e40f1809b9a260252036c6a10b0e3ce40ce814904960784260406b9d96010c1de80db090e01ac24a88251a5e15ac1f2806d0e4e1c3c3498555044e0604200406d890e199c232824480d7121c0298043077a036c393806b01c2068c11386931ead01ae2438d610ca21c3c1d983bb077a005c0358f3902963cfc411809b1b8e01b474f807303ca3e5204dc3211cb62192035c3b3002e121c76583bb077a026c035882318fe219421a83d71cb6140204dc19f07760ef42db82270292) (ReplayFast.packedGroup 6 0x15ec1d681f7051e0cd41098a52815f003400183a3078a1b843fa87471e2e1fac6a585110ab2083407780c50ab225840ea8a07037a02bc3148fdd14110316006800307460f1437087f50e8e3c5c1f983ac81830d941b18a1c815f19240de404386fe08242da8410802710f4750400d81821cb42ac800301820f142888e4d0b1a1fbc3a7800d14463bfc4ee400d835a1c3c2ac800301820f142888e4d0b1a1fb43a087eb0fa21d841c386490026408c562852b091e010c0b785cb0d761b4c36685b3096612bc551810707a60aec6a682e315760f5405a80af073e29540a0800d046e08b44ee861103de0bbc08d8e7f093a07e2021c93120220a02009c6490cf615642888e4d0b1a1fb43a0875b0fde1d3c3f587d10f8a1d843f48d8b1a8e13fc54185cb0d7616cc7ec87050e122a8c37386e500862b041f4843f0b42004c062881b02c6041c703860d05c5010e1c285cd015e0a941a68209073a06f40218987038e09da111c1bd0c6e191416b81b51f6d06f61528209073e0e140b785cd069a02bc021836104ee03641a441ad81821ca2077c1a9018303040cf82230ab2000c06080270a2215ec2c687ed0eb61fbc3a780ef035a1564288857b0b1a1fac3c38a0712c206f44da42238182067c00180c1004e03bc39285110ab215ec2c687ef0e9e1fb43ad81ad14121fc44da41bd844a063a0d6ceff00fe25b4098c13702c903be00180c10ab203bc09881ad033e088c01341ad80060954013413181de000c0608027037a15642bd85110b1e1fb43ad87ef1026080c0988ab7011e1efc3178ab88263000c013857b0a22163c0df819f07da023c39340ef8006030401381bd0ab215ec288858f026206b4077819f0447144415840ef8e1e067c01381bd0ab214442bd858f026215ec288858f0fd2351c4b080ef046106b62ac81ac82631fb43ad87eb1a9601fc098808f02ca067c09b89a2837b15640de822304aa067c28885590563258482789d684ab06fc0cf823193920cfc4b04223837a0aa42bd85110b1e1fb43ad807f040605940cf8137130a0c9c0df823112f5080e09d82ca837b1c940d6c5110af6163c3f58d4b0fda1d6c09889d10b722822077c0ef1d7104c603f819f02ca04dc1d940ef818e002a060c00301de073c2ac80c1035a0b241018955129a20fc490829b0af6144481f863309b60ac427987e90fd61fbc03e807b0fae1e1c3e288130446325c22e845b0c5a1a240de84410886176c3b98de50bf6184c76186e50262139a101c30d147a291c2bd84a115fa0fec3f487eb149228dc3c887610daa338c6248333066a041c1098319063506b6101894d1242144426d85c08183073c060894d124215ec32a8254818306b439280c084ab1c944ab42038ab206b412a40ef86b2156411d85110af616343f6875b0fde1d3c3f587610fd21e440778203122a338c19983350426275a101c07f02ca04ec4968431156d03be1ae83590ab208ec288857b0b1a1fb43a0875b0fd61d84001820308722454624810f020e03bc4fc443980fe3d240838165063204b435d8fdb003910c6054859e8407156411d85110af616343f687410eb61fbc3c1874f0fd61d842e0807f08622554495829f040510c60548fe901ea0a7c54e435d8e4e0d663928559047614442bd858d0fda1d6c3f587610fd21e441ac8431125a04ec165835c8863338c5968333066a084c55c435984761564288857b0b1a1fac3b0843105520de40018327037e0aec1ac867f04630a2c11844318862255c2dc892a88632cb4327442b8006003a200c5111eed0fb64d1833f14f10f9635d85b287ab261c52b8ac7067f0e540c7405f87162a9a001c02900be000c0658a2a85d701fc14a83b680bf017c0018abe85870d9c2ae857f071e0b0c0fb42078d3229fa02fc00300be00a457590490fde28ac1f389ec83a7041c077c6d50631017602e859280bf017c0148003145601e4291855b0b261fac3b08d670249017e0148003145601e44c685230ab60dcc2bf832d0b2605546d987eb15c624f46a58d3720722a2435d81d28007000c01480cb09f60a744da400381de017c001817b833e1cb202fc05f01560c3429184db1229017e10380290006161c02f83a10ab2073c490802d209228743f587ef0fda1d843a7875b050205ec51b810705d612542b686d5099a30cc2938a26861f05c479c814b05cf0924137830e840f1c9c077c0ef0052000c0cf8a230a4602ac26d89dc82670dac15b81111eb103be07780290e4a04ca077c029040e15f407742078ab216443f587611a4219547608956839b12c41ea844c81df03bc51841339262148c0e640ef928601d457d4003a092081c01485590fd61f14001896d134602ac31983e48007081c014800300bd023e3f687410fde204c3df86090c520f22001c559049a000c3f7874f0fd61f1404780ab1dfe18cc64b89f0811f1fbc3a78a3101a2006c4da40038afe1fbc3a787eb0f8a1fa46c58d470ab22be44798a47087e3ccc0688775018a02ac19f818d01de178422e808f026604bc03e8669101a000a103d049034e0b9c3f58d4b0e4a081a1f2cc971329081e014820685cf0b9c0d343d7873a37d2173c72503460dec3f48d470afe3774014852307ca0f5c1dd82e708020fb2210ce5d1c29100615d87ed0eb61fa46a380d1031a04b400e86b1020e3d24504848b1369)) (q (ReplayFast.packedGroup 6 0x204c33a848109e609740ba868708fe01843018607037e11146b987bd0722201434086388213123c04f40a5956e027e09d86e909c9020e069847e807f034c041866308a211fa009c01304a600fa021c0d309ba13e201fc043033e148c01f89428087148c1f4804313b9020e0698da2807f034c02189148027094c01f800d0026150c2ae83af0fd61f441c180830e4a14dc1588a230d762b14345823a8107148c071855d075e1fac3e887e91b161e2c06985430ae21c3c2be81710106027c014823b1ac214ac35d86cd014a11fc654843d1f62066c7e540a58cc61a2c581409f81a6150c2be8a47061628dc331846b066e0ccc12f40838daa3c1c6b08629148e0c2c33184f280270034393855d075e1fbc3a787eb0a86004c3948083013e120c56c409f81a6187c1458a0881070aa432580ea802715741d787ef0f861fac6a587610afa05a40b88a4911061c341ba81c51dda1eac38d87190a4628dc04e80a5013e041c08486290d761af42418e790046289c1e8841d07de0fc402d861b0b0e246c0b68012807f0034129803f15821c9457d81830a22020a0c1c72515f608ec02d8a311c661d843f581d7159a019470c8af081070ddc2bd84a11bfe1fac3f68a310eb60aa40c183271556080c4f8403f95f2020c57d82bd007e28c215ec23b1ac21aec36a8af1021e089a041c3750fca0c1c5188af1047615ec28884a118c2162c3f587ef0c521aec3b087c31dda1eac04e81071cf20f441ed89f101062b32158c38305610a762be894284a7094c14e8a4e85631b5429b872c853b094c14e82b105790a7612982bd047615ec2879045053a0da40aa85a30fea1d1c78b800d1e32270214ec4fb053a271a15ec0cb14290ac61d1872d208a003405d8f570d5a1a4a129c28f09f509464ab835f128507464ab8e331491062e0b5813503a2062c12982510f250a4e3c68cee84530adc1c8834682bb259c114897e82b732c40ad8cad02ba310a146cd0919fa33146578cff07b2342a140c5150bad07c62b681f084ab057c29b4125821a04940b1423d939e0adc4e942379f8e29d2092c12b024a1d5a118c3bb195d08b636a8d2e845306e44ae42258a2617b2111ce59064900e61c48575199a00e2110c355057e1022109c71f133d00d632f865d0069081e247835083f30e3414483a683bf077c1fe40ad8ace18cc0568ec109d2325a0f8c3870e463c1c40141df895a077a0f2d013046a0bf20efc5f31b3209ea0e9c3f7087507063618d08837f180430383f4825707e434c41258a661d22021c07f05160eda006c00d00062b9c0928abf008607c45754125800600345738125154e04ec28881bf127a067c553800315ce26341968533025506fe001800d15ce0494553813b0a22077c25041258006003402181c103a62634092800d0006010c0e081d3131a05c41be870f072e2b9c2888aeb0aba12843f587610fa21a645448327057629540f28ae306763be42858a2b0d7606fc178852b14ba27b4114828d1a01074e57381d3127a14445758593011e27b20efc7ed0eb60b2c4f641d38aba12840c787eb06661d840ef869902fa2b8c0e98a888383000c0068ae700862bb42ad903f0fd61d846a581c11456081c4c6819f127a11bc3d586990d76041c18c8a88840f0de42ad903f0fd6352c3f48d470a2204dc77a833f20060ccc52e80c70e360a8c3148abd069a002c49e41f18a2207520f2cf070daa188c178822f0cad046e2b680ef8daa1e1202fc3bd1b3d010e006804303ca000c57385110a6614c408d819f157e017c553813b0dd213943ed87470f2e03ba02fc00d008607940f8811b033e2afc0018ae70a722a2402f81fb8f521f24370411b801a010c0f2855b15da07c40018ae70a2214cc4c681370256046c553412b87261ba4095411b95ce046c5448563040d07a62ff869d07910796001800d15ce40fc3fa874703d22afc78b89ec80bf1cdc1d681e503f6017a0f4c72503d107ee0fb8299145507a67d7800d157e2bb400681e91512010c0cf8003001a2b9c81f87eb1a9614442bd898d065a063c15d83270666055438c8f6f15c507a6001800d0b722b9a0b2c5230479010e00681fb001a24f4001800d02ca010c387836705862b9c81f87eb0fea1d843c387471a7a1a647d18107131a2a2419d8aa707063c1c81186d5057629543148a2b05ee08140db8221052627b2021c93d03d20b0c573857b207e1fac3fa87611a961d1c696869915da26345448fdd1f462a9c15d809d06720eb40f282830436010c5154165801a05942ae84bd0e4a24ba0b2c00d08560594103c725157d05961038abf02ca24f20fac20f0031059681f87ed0e821d6c3f58d4b0ec21fa43c8851115da1eac33b81070d760c64553813b0dd20594182870703ea27b2103c213207e1fac3b08725040e24ba109d03f0fd61d8410986991511084e49d85b9124d08361b183a483f3043475441f7854a0e7c1c281710412088a094c1410251071e3fa87471d2d06f61c68736835b0eec024411b8576047c1628e8c81df0e2c2f88fa2818b03041d68fa3015f0a6450f400d801a000c1d183c50dc21fd43a380af1e2e0eb414c89b4815f003400183a3078a1b843fa87471e2e144407780af018a046c7f282bd03aa281a08dc6e10fea1d1c78b89d10946275a062c3a3078a1b843fa87470fd21e442ac90010a22) (ReplayFast.packedGroup 6 0xa4042867118ae0d5471d4029877a067c16480eb0092000c26a85230a560e8401483551566328461b4029877a067c0248377074205c41b0820f017a30da011c00507ba2acc1aa821304fe35f2010c003059203ac1de804909aa148c29583770742067c01082bb0ebe01aa010c5c9063a0d54038400381de008406a8003059203ac01780d70286036401d80ef011605c42c38023123615ac010872500520ddc0cf83a108c211940c9849907760d2c09080fb1b1a012c16e836104de13040be81a0805f000c0a1856b01de008439282c901d600a41bb819f0b0e0a9c1d081711a7e0eec017812d0046246c2248627024203ec1f08d8d0a0e1b5c36781b50b7a0d542c987ed0eb61fac165817d8ec2245471987771365050e16480eb01de00a40cf80210006148c39282a709061a9c297808b02320eec80b402188560084007403b8a4e209407d803a805f12541d08d3f028605242c381710a4e0b0c69780fb097e2e3c367801f076200ba08cc5930fd61d844a2817c80430084393406b88420c7413f8c368077046400c4021891200ec07783bd059203ac1d08d3f02921c3c18780211d32134c13d4021847603bc1bb819f059203ac387830f00760ef41dd8021074234fc0a4822d0ae22acc1aa82110f0a108418e81af07ba074a010c2c901d60e8401d8d3f025a03bc3878571033e113c11d81710a0e13c4224844708c2118c23284890c4e3c1c81683cf080e10d421b80210d760eec1de85930fda1d6c03582cb038907f623d8cfe838b17640a780e701d230ec61c8c350d064062035c5930fd61d841018c9f0b261fb43a0870903fa30fa01dc489045a03bc387823b038a0ddc0cf82c901d6148c18783bb077a161c16480eb01b2122406b826700d6164c3f587610406405c21084291c620afc2808d75007501ae2f58da900d613f20e2c377033e0b24075870f091208b428385930fd61d8421b84350ae20e840b883bb077a081c13781c506c240b416e8073040507463f5876103a1081e4328203a01a05f60be8914838b0eec2838489086e10d42b8870f0b0e05c438f84630aaa13ac0e2855d0aae025448541c5838a164c3f58761012a05f60be810f13f1071604a891482fb24540be8371136905fe13b8d6f1ada17cc1ad4175865e38ea077c2c901d60f1400180ef035103ee24a8d9481df0e8430c84f5069637f431340eb80c203ac026801301de14441ca8da71de903be00680fb02ea05fc19382bb01de1c9407d8377040e080c81f89a50fd61ddc480417f801a03ec0ba84d502a626140bf896c81df03ec0068175038a03ec00680ef0e4d081e193831081df0c9c15d856b01dd07164d1872701f613540a9800d0c1626144b682870276017a0bfc13b050a017a0bacf19034503ee006851101f61c940bf903f0fd61f444d2857b057a26640aa820706e6041c7ab896c81f703ec38a872681f7003407d81c5207e24044d287eb0ec21f444cc8ef90d160fac4b640fb801a26644d2817504d21fbc4d1896d07ce258206ac72500b5018600980fb01aa01820e8caf112863be451840d581d6013400980d5009a094c0018725005215fc79d876d1a8e1d843f483c30ab6075c56c81d1023e2092129c04d0e4a094c1e140d58e4e068c23b857f078614d42ab8b0315e2198c06a42c3904a0b7c69740f7934625b407b899484bb265433189a280c303ac026801304ba018215ed03b12010976026801304b9097e18b8e3a84bb000c39289a5005225b41b9855b078e148c2c787eb0fde352c3a7903902aa1aec4cc8d2f019e2624142861e80c3068c393802912da11dc38a899513462664067828700c1094e2ad85571609080e2ad855d11fd07162ae855711f905fe2ad8557132d04262888108809b0134527410982123d6a026c013009a03aa084c76b09f101360d1804d12f604242d387e91a8e05fc11d8183819e3ae20bfc1090b4e1fac6a5857f02fe0aec193855b142a0dcc81c81550d763834534417f8212148c2ad904f14a504263928a7a809b00340d18109009a08ec78c8f570a4615ec0bf81070b1e1fac3f687d10eb610044bc820712e10136026857f142a29e482d8a7a82ff156c2ab8a66809b25e44bb804d12c504260d1810902eb3d5c05d83bd0d2505b60e482f48213148c2c987ef142a29e41f389c881d7069c009c013149e05b40758013001a148c0ba819f0a46164c11d81090c161c9a084c7eb0fa20ddc492855d02120aec193877714d229ec1f5868a82131fa43eb857b14d204245294175833e164c3f58761124a38cc50a40eb802605b4527800d0e4a29ec2ad872502ea016c0cf903f0fd605fc32582a901d624920bfc5110af624946ff8a1482eb067c0148925142a36dc532416d8026094c52b403f8c3e086c33940138026094c0ba816d047615ec014817f153a24ac2918291001a41242ae87e90fd6362c3e881831ac2194435d868b152600fc5474183a0921fac3b0800d0a4624ac2bd8a9f0306162c20b87ab081e3bb20bfc16d047600343258a8312561c942ae84a1153e1fac3f78e1906ea1d846a587c3152605fc0be8677013a041c35d84831cf22a3c54383d107de1072026c523009905d60098175037f28744958db7151d060e54f892b060e2a4a0bac01304a605b60cf8a8282d300ec753886480c3198c2be8519094e1fa43f7878b1b16)))) (q (q (ReplayFast.packedGroup 6 0x138c07580b102c6033406486e71bf201f408581e2823315fc2c887e91a8e060a07dc3850816358a050c56d1f5603ea028c2c1025100d614d836b20921fbc3a787eb0f1a1fa46a385230afe03446d680bd09ae063419e815900fa0144050812f059a0b4430d821d006a13ca07dc2910cc607fc0418685013a10f43148f970aa903de7e180ef8cc6108a075c0811866181c2018224817b034407940b18a2204c2021c0810a42010a052ce1d04da061a051c6370361027e152861c812b24c42b18900812315ec25385570d8e39f47ec408986c607e2041c57d010502162918ace80e305c40f5406b809a2932030c2c901d5017e164806080b30a940e5405586aa06ca027c579024d00562bd8014809709744bd404986d606e4677404587c611d201dc0f712f500be51b8db715e100966d989008047183c0c3401d8afe0f1a001c003034e007416481ad01d5007600680230a460124012802f003a0aec193866b0ab615fc2c787ed0eb61fac6a5803b146e05541998dad146100ee19382bb09ea0ddc1b986171c760c5c4fc401d804a156c017857f0b1e1fac6a587e91a8e01242b9801d059203ac153800300763a3408f809d008a009c0a9818f1d72126419980c70c1e1c6435d84830a5a1334267849707be06d40274045a09e20945558aa501a20204339403b8ab6413c2bf8aad0386287a017c02f0092000c4b680031d1a027426d8960805f0094001896d06e626641e38154804b148c00e8025009200bc2c98327057613d439283770fda1d6c12f8a08805f1c942918ab9072636b457d40258006007439289a48047000c0d3401d801a007400181a3034e0ddc1dd872709ea047c36a84df02d9007600181a7077a0b24075801d10123b2c124820f05760e641bb8b8f0006068c27a87270ae20c9c0228e3b009601540128090803b0ef41dd8727008a003c00181530a4614ac16480eb07320ddc0d184f500aa00740118059007607741a0802f0911016616480eb04f609dc03b8e991ada0d5470a81c91ec6041c0f786bb044e27e2022c3bd008a012402ac2c901d620240b784f50006370402c852300a901661cc8377064e3cb40fa83d680ab13d4407800300aa3d1c2cc85ef039201cc02c405589ea203c0b787270ae2202416480eb07320ddc00183bb00aa09e41aa87851c760bb402c8f5d1d8e07b202cd0370b261fa46a3903d12c101561398e9906c2219415a85930fd2258476a89d68097084c71d83cf03ba0f2a024c0030345011639382c901d60e641bb8045062a193411083bb133d01163938809059203ac1cc837700061b4c366804905760c9c0d18ecb1bfa096c2068045029a036a024c3bb0e4e1b3436982c901d60e6400181a309ea0724024801d0096013e2de827b03ba0d6a025c2c901d60e6476587270d9a1b4c38f880906ee000c6b48de909120fe42808507086e10b42e9807304e20d4c1b0844713e20b7c6be809d009619cc06889608097012c0ac8c9901d232ba025cc9b01d2017a024c7270da6000c16480eb0732068c27a81c9025a2e4402a81070a46164c7a687ec8067404c0f2823504b2079a018cc7d1896138463b402f887611b461b40298906077a001c003001900765598355041e096c1e64003805e007416480eb00060a9c0184003805e00a429c800280630ac43944029805e007416480eb0742000c0cf8e8d00661be419780b101b2092c0144003835200bc00e82c901d6028c00184d506ee1c941dd8f3100620d2c1f082c901d6120c35385230a5a077c04590170b261f9c80987eb0d76279c7ef890880630eec018403b80ce38c45598e5d00a900c63928377059203ac24186a70d2e148c296808b0b7a164c80b835502fa1faa017c01d059203ac1d0803101ae036401782a704ca1be401481a8805f0b24075803101b2035c00184d50a4614ac00e83a1032600bc1c0857309ea067c1e686f9083209bc01d83ab09061a9c236859303be404c3f587ed1a961d040248c5b13b2279c77989de80930e042ef853680770b24075803101b2035c01784f5033e00741c084330796028c0ba40318062007435682c901d60074019cdfd09ea0e0405183a1033e1ca429b86d30d9a06d413e827b06aa0d6c02781dd065e0f2c71d4031803a0b24075802f054e06a2017c2c901d606a41dd801d0e4a000c26a85230a56028c24186a70232022c80b402989ea1062012cd4f04f5008e6c8817f04f500860b88322803b003439683bd0776007416480eb033601240b8880900460b9c012849906960f84090856b06ee000c26a83a10e4e1bd408d86d51e0e137c1aa82bf030a1f9c268863f003e141c296848d1b3a101c21a85930fd21f5c04a84d50dea15ec1468021013e26a2012c3bb0006135437a87270a4614ac16480eb003a036401183770af60e84024819f0336164c3f487eb03a2362c3b08203004a36447a385ef00b2405c7188031095500962b880c709aa1224012835506ae09e421e8452804b101c0638421042621946808c53085e3d2c6be8cf1087a11fc23e8089006600942708cca8047064c00e40218af60a6c052401d877600741bb82c901d60e840248727077a046c78384df044100761dd800309aa0b2407583a1009200840ce84890e4e15042a5854d00460aec709801d0f0a076c7324023877a067c39382c901d601241bb83a10046) (q (ReplayFast.packedGroup 6 0xb60018ab48047000c10f401d80062bda009c003159100362ba820103ee3bbc038400380060034016801d037d00360178023001a1c940168013153d00962548024801b008c006802d003a24ac54e87e5143a004e11d851100690036011802f0aba00b400e8013153e148c006859300ba1fb450e87410052012453e402f803a24ac016c523005a14fc0174035802608ec151837905e63bda017c01d12ae007414e8342805b14fc00e80350e4a00bc4aa892d0b261fbc3f68741005a0126006823b07ca358201ac01d126207544aa80350196248201ac00d003a004c11d863d012900be00e800d00261c944aa85930fde00a4016c92107ce2452014c70f0ca2068c012c171073a08241bc82e506c202e405982c10696015c00c4023835200760068013004a098c00e8003143a008c0658a828047067c011402582f6008e001801d13023f9400e80031506148c0018013001a008c131801d143a1c9454f83730ab615fc012858f0fd61fbc6a5874f20721c6c35d802d004e34bc5478a8701a200a2016c01d0006008c3928a9f0ab604245474025803a000c4c08025071e0a84001801d004a2a2c2bf8013001a008c131801d0006129c3fa8747076a285a012c01d00062604011857f00260034131801d00062a0c5498a1d0e4a070c54f40239fca008c00e8003001a004c4c08a83153a17740178a1c804700740018a9d153e148c824808f13a10076012801d004616e4013855b001a00d40eb83af159a0efc4124023805a0034009802304c600740658a48804b00b40068013003a098c011802501ca28dc0258af0804b2bec2be8b051492071c2534023803a0e8c29181a70b2600340168025071214dc35d801304c600741b185730fd61fd43c687470752012419e8f391fce03640838022804b0e24006802d0a6e1aec0098263003a0e8c0138511004a047426f86cb036a140c02181a700be164c00983a106c61fac3fa878d0e8e0ea41d68049067a0a0c0a081db1fce09ec13c810706960d5440b4025804a28dc14c904280bf035c6fe404b853215da024c0030189010e1c4825480470514011403f904a3f4c6974029810200fa00ec0290086067c2ad801d02c9010e0148ac106be00d62d687ea805300b40148013001a098c3928a490a46067c4d28afb01a20bac5044029805a00345658523071214dc35d801304c6288c2c987eb0f1a00a4551804913b900a6016800d1596148c1c485930fda1d040f4801304c6288c0d38029004e3ce406382eb13b900a6291800d0a6e1aec2c987ed0e821c14371801309aa009456284df0d9606d4281815f03b617f43568028805b1cb4393819f002600340168035148e268c29185930fde1d3c503807f052a02f457c4035833e00d42918043209100d6291859300260034016808f136a21ac01a89f08087023c4b0402f870a08247ab80bb054609042d88630805b02ec22a865105c9001e04f80011dce07640ed8007047e16c4135401584120e7431b81b500030a94104839d0c6e027c0ed800105ae090a009c013002a067c0178013805a0054009892505fe2992017c02d14ae00bc11d89ab09f500be396800d005a00540098a5706c61b843f587f50f1a1d1c39b83ad067a0a0c4d582d51fc23d5a016c01500260034016871501ca0dbc02185b90476016c017804b1b2601943b087eb03ae0d7c566404b8ab61c540068251128624843f587ef01a60a146a5874f0c3e1c642f48932805f00bc4a34043802a067c021402d802a004c02f819f00961c94016404b802a017c0cf8013009600b601689568097005402f804b033e004c3878061209200340b887e90fd6362c3b08d9312aa0a744a1894d01a6161c077891a80c300342bd85bb0a2225544a185930522034c33187e91b4613cc6c5809d0c5203da025c05f002a004c0cf80610476012c3928957149236dc57d404b802a004c02f819f009601f41d783130b2501f63f487eb1b161d8403e8d930a7a25544a18663010501f6026804b0ec21f446c98947201e132a030c5bb0122251a02fc72d00be010c00a80130b7624c4147904280871cb4021805f847626ac00680150026120c29185930fde1fd43a78747037a0fa430f8aba80871cb400a8013008607ec0de4043801a0fa437087ef0fda1d3c3ad805f1356187c021405f9eae120c0838fa915750136088810d128d010e2418aba804b04441134015802a01344bd4015809a00540308981001a00944d2855b00be25b414289950086120c4c4405f8b7208ea026c02500be01341a28a7a80bf009422b8d470fd20e542d382a115f5012e2ae8557128d00962b08015802a00944d1403b877a3dea012c07d047600544b68025009600ec4d24025803a0092025c01512f601f411d830b12da017c01c80e1019e038c02585231b46327410e84f280fb005403e8003130101f600a897b00fa003405085b91349028628885930fde204c3a787e91b1616ec480816f09aa1c3c2c480a1132901f603e823b00be0034227801512f626644c0896d0616146c2c987ed0e821d6c3f788130fd61f443c6811106d61b1c348824f026619847d482d30922109c382407d800600544cc8091130100561e0804d14f2224c00a823b142a00d45324015878229e4449804d0afe04642998511026e164c3f487ef0fda351c3eb87c30eb61d0400a8eb909ca) (ReplayFast.packedGroup 6 0xc6323857508f2120c0234027871214dc38a867b001a05c4387811d0086009c0a3814108921a9c0cb80ac804f010c08e83890a6e1b2c38a867b001a05c438780270de2398c2fb803100a2018c03b8483010614b4019819b097501de1c4853700ee131c26184830066020a03bc46505c501460b8819b015a153c04c80df022e0064028810480630e2429b86cb00861bc42fb8e630da20474241808315a614b40408031010e00cc6348e45102a0b8a018c5f70bf2022c03b40278086009c015848301062b4c29680810062386c1988c688063022c01840ad890612e425d808307fe021c0194043871214dc38a867b001a05c43878f390296161c24a891b090602b42238dc900860b8c0a286ef1a76183a056c14b1e72179c17c8fea809b02a46bc403f9f1e3e72011c02b06610076026810f01dd006e01681a9015e0e6c08480e7056e18ac0af8d6b001a012433d8023003a02cc0968d3f018e1224203803f01821d34048801b015903062c38527032a34bc31285e68167008c086862b02be0adc0598525010600fc3ac807102c102b61b680a90ace338c05681bd0eca35fc3e381e2807f0db43b0878d1fd200fc04840b3821a0db4095816301221d643b0878d02f20abc05386bb1ac2023a011c00f004604ec09240af821200bc01680af0056050c315815f027a003c15b836d035a0b8400e81911c7a1db4048878d1a9600fc6ae800d0cf61222057c0d10039007e00f8f3880d702ec04f81b902610186072828b0165017e08c8f99017500d609982850305003602480cb012a017c006806b0aea00d410086bb00260eb43d3874f01ce02bc030407180fe012a01ac01301ce069c01580c1012a068410687a30f4e1e343a7832b005a0adc01a80d30cfa01c40948f2702c901c62c3820d0f4e1d3c3d1878d0aea05bc38784950aaa01c435d84f7015f041c171809d01e101c62e584050c763ecc64f4035856e068410687a70e9e1e8c3c687a10f220e2429b86bb006a041c08882e3013a03b404081590ef6008c0af803f010501ae06581a8801b012406580950352015c2ba8201034e0034035841b0c42091a035c02b00d500361648575040200340a9818f1d76106a006c57504021aec3248283001a06040ba8245036e0534009405f8092032c04a805f035202bc0d382830c92172c0638469083608241d080710baa04e2057c0af01cf00ac0a140af835219242e586bb002600b416781b7083602ba069c3c50046154a057c01d01a601f2030c0350059017e02480cb00be1ab404a405f834e017c0d483c502e21c3c2ba802b00c203a407380230dea0cac6498c6f006e374c057813b1992065c0808fbe815f02bc0b640618056008c37a832b1a15017e06381a90aea0e2409783a11a7e05245c883ab040a00ac01c805f00af018402b405f80560ca45e48bc519aa317c02f807f034203041d281b3104d04be0d489ab037e01fc01580390652071c62f80d3038a3da405e40f7839e03dc0974155849a0a240f08f6881b704cc0cf8920815703dc055819f02b9032e04a8725009101ce3b6876f0f2a0c04277873880530e4c0b58799040a3b5200fc37d0e4a3b2c1de839d0b9e0eec0758637003e00a406e864101b6076c0f38278803f0e74387837d1d96173c1dd80eb06c20ad41eb872502aa1c942e783bb03460df4765870f01d60f5c0398189077a007c13a832102d236840e481210196046c032810d05362082075c3551b69007e1be870f077a0e741eb863706c209e415a81db003d01ce1be82e919d1007e39283bb011e068c0c4837d077a121c28181d1003e019426f82d900e607240908a3f01d505561de839d1d3208ac13c81db1db6370c2e283150e46030c2b680651242055451f812883cf09d46a7832083cb0a946cb41e3887e1162032c065103d01d6085811b01ca01d406641df873a088a0eec1110a1a3d220ebc1f70351075672b8fc481ef02ac05380f683a734441198d0e82eb004c1c6807c82a70e147e7414d851e0d8c39b817505261e8a035c06b051e0532087c10f02a504ae2b3812a83a3193420a41cb81ca02a406641258a2a0494298812a839303940cf8118837b043436281bc838f047c0c2846700d5071601b8e8883870244047801d091601220dfc11f01a602ea0dec2b7021a0b32001c0031e9d06d600182368367000c11e41af80062a620d6c0031fad06860018f78831f000c611418d8006278a0c2c003141d060e001897482ff000c4a7417d80062b6a0bac00314a105b60018aa082cb000c56f415f80062c020aec003131505560018a1a82a7000c548414d80062a020a1c003153504de0018a408267000c4b34131800628b2097c003145104a60018a328243000c4e7411f8006271208dc00313610466001895c8217000c50141098006254207bc003127103be001892881d7000c4fa40e58006243a066c00313d5032e0018a008193000c49f40c580062bba05ec003155102ee00189ee8173000c52d40b38006248a058c00314c102860018990813f000c546409580062c42048c00315d1023e0018a428107000c56b40158c8a3b2c00a407d800629d2032c283042e086410d8c8880c3000c7a9405f800628844ed8a8080bb000c0ae405780061bda025c003140901260018b12808b1b6c3228802806b0d8c022402f80062682015c0030055))) (q (q (ReplayFast.packedGroup 6 0x69c012801380560ef40a18095011e00ac01c8013009500960d3807d077a08242e5802b00a100861dd86dd003a049c0d78cb680270a5c010400980021212002c0cd0176048407280091fd10006241800100260ef400a8005004a01f474a802b002e03bc07280c906de1b0c03f8f2b0fe61d32002c005004b1c9400cc01702fd00160158ecb0e2a00141bc82090036005c02980ef008a0eec0e0401580260ef400a80250026067c00c40238776327a00ac483002a004a010c1b90085005639281c2800b00ac06180f7034606240738015019a039400284e91fd10056073807f186225646138ea71906145c0204013800206a400980230d5a00841c286970d420eb46b187a10f4e02746a3874f0ea203d4063807f002a017a010c7290056120c0008013075a1e9c3a786970d5a008c1988d07034e008404e804702ae3d0c0788c8f03aa10940fe80ba8047069c356802b090606a40008013004605f404f80b10176022403f87a70f4a1d3c3ad8eff01e603d409880c7013a0e140148f39078a0774062856f030e041c28a8f48805302ec19480bd02aa317c03380fe804701c400080290046317a014c001002610a43a2802319fe11ec34b8d06804b1a5c0144019890600ac01b401587420792002c11b019a02ec794810a8003001434b8483003206a40d18ecb000200540738d6b0049000602a806106f2117c06b800080331a5c24180190e4a0a0c0e1802b033e00a401bc725006b01f4067802f031a012417081910eda352c0a187e30aca024200cc011034d001e1ce83850412001a002c0190746001200cc02d0056050c01b801b0026067c0bb867b001a1c3434b848305060dbc15b8019009a00d41cc803d02ba036c21f80ab1a8100f60b581351ee20e4c03940358e1a00d47b8803d0eda02e432c8184809b004c1418697003600a415b867b001a0dbc0cf870d005e00f403e4029833e0e641048ee70d420b9200cc483056e19ec006836f006e006c009819f00561c34141817d014200640588565073200a466740378056050c33d86c30019006638680bd013e0adc1b7803c8023063c002805703ae1cb2004c4e9009900160158005031e015c1048283034a069c0d4819901b20e140088009016a3bf407d8241009e08bc7ab82db090e1a3c30e401180ae06a41c28005031e069c06b80d9033208241418019002206042da81728023015c0d48385031e069c00281991eae01642434005831e015c1048283005606940d381a90742016c1c28ab304fa15341b08011000a00dc16382430d1e35ba02dc3a11722067202ac921052a0392028c3870abd011e0c0803e808700ac7398cd48083043406d403d8722062a01bc34f00a900ce040808280630a6c14f811a804b030c07b8725055a01d414a8136802f1c940738d6b009100560b8837901ce043401e90090ec61d6c01286290c9200c400a805305ae3ea404180331e92005a019c5070a2a016c1fb8fec8063009432480e7021a00f480487630eb604b40a5805b0a2a104a00ac0250c9218a4073801500fe005e06680310e3a042a00ac20b004a1924073810d007a40243b1875b002a0e5c0b3850701ce043401585150a3a005c02d402581ce043401e90090ec61d6c00a817105520de41cb802b006600dc09680250416059c28385150a3a035400bc1770b0e005c79c8f3f01be02fc091806f00c630bc3bf80a902c900f62b4856700f100de073810d04c205843ac87611fd201e2019c08100fe01ec0c4821505f6039c1b6810d019a159c0548fe90eca1d8c3e3878f0fa600c416882d3057200cc6bf81e3017500ce1b6810d1f42093c20f813f037500c63618725021500961a68f9f048500560b882a906f20e5c073810d005605dc104872500a6009400a84a9048600c41b081b700fe0ad44168569021500561048645002a035c204403184120de417284a9048603740a88f8f00820c240918c44804b192c0124027833e006a010c1a900421ab401840218d460e242ba87150cf600340158021004e170a010c3890e2a19ec006839f02e2064c010826f03b6028a018c1a9005600e401e808e804300c406b80d90e2a19ec006839f02e200ac3878575004200e417181cd0336045c2aa80fd003200dc01986b31c6a1b7c0d885c703e6046c01ec33100c900ce2e5868d006609e2018c7150cf600341cf802b033a34fc0d485410712009c0ef827b1b421eec2e5402783b20eac02b8331029d008638a867b001a0e7c1c4857502e200ac29b80271c6a00f40108115028e0b8c7ab803104ae06ac35a8637063e0c9467d8092806300ac08a86ad0d4e1a5c24180830a5e0214018806900ce018c0e9827b135500c602b815a804300ac1c48537004e38d438a867b001a0e7c38780210a9e152c22480471cca010c171803102e603e4160819d064a09bc06f4043816e183c0a08042808f009c01084490e2a19ec006839f00563ce40a580df008e1614307404787121c5433d800d0e1e0b8c018817300670cc4075403185c60e2429b8e35003236e401b86a70906020c2978da50065008632383890a6e15d40b8802b0e1e00842c384c50d66183c75186de804300ac1c48537007a38d438a867b001a39941c48537073e15d40b8870f004200c40ce85550d66127c07e810305c63d5c1b0832504de024a018c5490062183c021c1811c51) (ReplayFast.packedGroup 4 0xa6c021819f00ba023c14d83bd00d60344011400988be025c25240058e4a067c0718095036a033c2cb400380560044004800f012a1c9c1be856d000600c46748037077a010a001c00f0022000c0158011001e02543938005033e00241de81f104120eec00e4003812a0934148800301c600ea007c011033e005c08440058022067c0848629000a1c9400c8029011900160028095006200ac008819f0212007c053811b00fe0eec014800e803f025401882ad08e6030a002c629005600440cf81090052005c04a806d003e008400282ad007e08c2002c19f053e0012010c28304720ab200fc0950022067c014802b039601fc14f83bb001f0ef4007401d8052047c14f807f001f0c0c62f4009801e0024396400f833e042401580e70066007400782810226057a00ec009033e049c00e801f004100ce004802b035e067c093801d003e0a0429583bb1965007e0cf801f0006038c1dd8cb4801300cc00481090056007438a81af1f0100ce00a8725002a067c00c4015835200240d3401183520026015819f001200cc0458011002a0cc462f40158d5a1224004c0150012067c01e83b90e5d00f60cf80150e5e00540cf82b3001200442b9838919d200dc0214001890a00042434009801205ea01bc08f009606e40a140298212043407340258ac2)) (q (ReplayFast.packedGroup 3 0xe00a8005034500060068003001e00541de8ecb0346000400380cf00fa01c4025828b187a002c241808a8017003c00a800d0056000c0d18005077a3b2c0008035000f0e5c1bc80070412002c33686370135000600680030346003c1558000801b0004007867b001a0054015801702860dbc0d1870d077a3d5c16a82631faa041c0db807d040a00b4114816b005d005e01380148027068c001801a801f003c39680118006009a007c1a3034e0014393400986f6010c1dd80a508e215bc0d74005833e1c94002824d004a0024328848680131c940094005833e038439280950056067c002824d077a00940048039011e) (ReplayFast.packedGroup 0 0x808f002a004c002800300560ef40258037052a0022002c0110029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25273 : (runProg 6 (evenMask 217) (s25273,get4 s25273 0) p25273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h60 h63 h64 h72 h76 h80 h84 h103 h104 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u28 28),(R (R Z5408 u84 84) u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1814 u103 103),Z6580,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u60 Z2633 60)⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z4356,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1200,(R Z5603 u112 112),Z1200,Z1200⟩,⟨(R Z2002 u40 40),Z6894,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2847⟩,⟨⟨(R u65 Z447 65),(R (R Z5072 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u28 28),(R (R (R Z5846 u63 63) u112 112) u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2239,(R Z7636 u28 28),Z2239,Z2239⟩,(R u60 Z3066 60)⟩,⟨⟨(R u80 Z708 80),(R (R Z5246 u63 63) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z6196,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2393 45),Z3506⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1117,(R Z5459 u112 112),Z1117,Z1117⟩,⟨(R Z1844 u40 40),Z6681,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u8 Z250 8),(R (R Z4468 u63 63) u127 127),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u8 Z1221 8),(R Z5658 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2136,Z7111,Z2136,Z2136⟩,(R u128 (R u104 Z2880 104) 128)⟩,⟨⟨Z505,(R (R Z5101 u63 63) u127 127),Z505,Z505⟩,⟨Z1410,Z5960,Z1410,Z1410⟩,⟨(R u12 Z2260 12),(R Z7699 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z5306 u63 63) u112 112) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z6356,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2510 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4186 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R Z5501 u112 112),Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z6741,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2769⟩,⟨⟨(R Z296 u72 72),(R Z4592 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z7313,Z2177,Z2177⟩,(R u60 Z2958 60)⟩,⟨⟨Z550,(R Z5170 u103 103),Z550,Z550⟩,⟨(R u29 Z1475 29),Z6032,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2313 109),Z3333⟩,⟨⟨Z927,(R Z5333 u84 84),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2530 49),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4280 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1173,(R (R Z5561 u103 103) u112 112),Z1173,Z1173⟩,⟨(R u104 Z1951 104),Z6822,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2794⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4668,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1344,Z5800,Z1344,Z1344⟩,⟨Z2209,Z7532,Z2209,Z2209⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R Z5207 u63 63) u84 84) u127 127),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),(R Z6125 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2335 45),Z3452⟩,⟨⟨(R Z983 u84 84),(R Z5376 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,(R Z6500 u28 28),Z1756,Z1756⟩,(R u49 Z2587 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z6596,Z1820,Z1820⟩,(R u60 Z2646 60)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4368 u63 63) u127 127),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1206,(R (R Z5624 u63 63) u127 127),Z1206,Z1206⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),(R Z6948 u28 28),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u112 112)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u12 Z460 12),(R Z5078 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1388,(R Z5855 u112 112),Z1388,Z1388⟩,⟨Z2243,(R Z7640 u28 28),Z2243,Z2243⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z724,(R (R Z5276 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1536 93),Z6216,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,(R Z5476 u112 112),Z1122,Z1122⟩,⟨(R u104 Z1851 104),Z6692,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2734⟩,⟨⟨(R u8 Z262 8),Z4538,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1242,(R (R Z5682 u103 103) u112 112),Z1242,Z1242⟩,⟨Z2151,Z7154,Z2151,Z2151⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z509 u76 76),(R Z5122 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5980,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7734,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,(R u128 (R (R (R Z3313 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z5315 u84 84),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6380,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2514 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z5508 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z6768 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2775⟩,⟨⟨(R u8 Z302 8),Z4616,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1307,(R (R (R Z5746 u63 63) u112 112) u127 127),Z1307,Z1307⟩,⟨Z2183,(R Z7351 u28 28),Z2183,Z2183⟩,Z2965⟩,⟨⟨Z556,(R Z5178 u112 112),Z556,Z556⟩,⟨(R u93 Z1485 93),Z6052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2318 109),Z3341⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5339 u63 63) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6451 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2551 113),Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4308 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1180,(R (R Z5571 u63 63) u127 127),Z1180,Z1180⟩,⟨(R u104 Z1961 104),(R Z6832 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R Z2809 u63 63)⟩,⟨⟨(R u8 Z359 8),(R (R Z4691 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1349,(R (R (R Z5810 u63 63) u112 112) u127 127),Z1349,Z1349⟩,⟨Z2217,Z7559,Z2217,Z2217⟩,(R u60 Z3009 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5218,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z6144,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2339 45),Z3458⟩,⟨⟨Z988,(R (R (R Z5381 u63 63) u84 84) u127 127),Z988,Z988⟩,⟨Z1762,(R Z6516 u28 28),Z1762,Z1762⟩,(R u113 Z2602 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5427,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z6644,Z1827,Z1827⟩,Z2660⟩,⟨⟨(R u65 Z221 65),(R Z4404 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1211 8),(R Z5633 u112 112),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z2089 45),(R Z6987 u28 28),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u12 Z475 12),(R Z5084 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,(R (R (R Z5865 u63 63) u112 112) u127 127),Z1400,Z1400⟩,⟨(R u12 Z2249 12),Z7667,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z748 u16 16),(R (R Z5287 u103 103) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6251 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1131,Z1131⟩,⟨(R u104 Z1857 104),Z6719,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2749⟩,⟨⟨Z282,(R (R Z4552 u63 63) u127 127),Z282,Z282⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5697 u63 63) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2158,Z7231,Z2158,Z2158⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z516 12),(R (R Z5147 u63 63) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5992,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z7776,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5322 u84 84) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1640 80),(R Z6406 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2518 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4228,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1151,(R Z5527 u112 112),Z1151,Z1151⟩,⟨Z1930,(R Z6795 u28 28),Z1930,Z1930⟩,Z2780⟩,⟨⟨(R u8 Z309 8),(R Z4624 u103 103),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1330 u28 28),Z5772,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2187,(R Z7490 u28 28),Z2187,Z2187⟩,Z2989⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5186 u63 63) u112 112) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),Z6080,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2323 109),Z3397⟩,⟨⟨Z941,(R (R (R Z5351 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨Z1712,Z6468,Z1712,Z1712⟩,(R u113 Z2555 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,(R (R Z5576 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u104 Z1965 104),Z6839,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R Z2835 u127 127)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R Z4708 u63 63) u112 112) u127 127),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1355,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1355,Z1355⟩,⟨Z2222,(R Z7578 u28 28),Z2222,Z2222⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5228,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6156,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2363 109),Z3464⟩,⟨⟨Z995,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z995,Z995⟩,⟨Z1772,Z6536,Z1772,Z1772⟩,(R u113 Z2612 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨Z1834,Z6664,Z1834,Z1834⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z4420 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1215 8),(R Z5645 u112 112),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2116 109),(R Z7042 u28 28),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 Z2875 128)⟩,⟨⟨Z495,Z5096,Z495,Z495⟩,⟨Z1406,Z5902,Z1406,Z1406⟩,⟨(R u60 Z2254 60),Z7680,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z5297 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),Z6276,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2506 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,(R Z5494 u112 112),Z1137,Z1137⟩,⟨(R u104 Z1863 104),Z6725,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2759⟩,⟨⟨Z292,(R Z4572 u112 112),Z292,Z292⟩,⟨(R u29 Z1260 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2165,(R Z7246 u28 28),Z2165,Z2165⟩,(R u113 Z2939 113)⟩,⟨⟨(R u12 Z521 12),(R Z5160 u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1471 29),Z6012,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),Z7844,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3321⟩,⟨⟨Z894,(R Z5328 u84 84),Z894,Z894⟩,⟨(R u128 Z1650 128),Z6424,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u49 Z2524 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4252 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5543 u103 103),Z1167,Z1167⟩,⟨(R Z1946 u40 40),(R Z6807 u28 28),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2785⟩,⟨⟨Z343,(R (R (R Z4647 u63 63) u103 103) u127 127),Z343,Z343⟩,⟨Z1337,(R (R Z5788 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2198,Z7506,Z2198,Z2198⟩,(R Z2993 u124 124)⟩,⟨⟨(R u12 Z567 12),(R Z5194 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z6096,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2331 45),Z3433⟩,⟨⟨Z979,(R Z5363 u84 84),Z979,Z979⟩,⟨Z1736,Z6484,Z1736,Z1736⟩,Z2575,Z3719⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨Z1196,(R (R Z5583 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1975,Z6850,Z1975,Z1975⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4731 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1359,Z1359⟩,⟨Z2234,Z7614,Z2234,Z2234⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z692 u16 16),Z5233,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z6180,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2382,Z3496⟩,⟨⟨Z1002,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1002,Z1002⟩,⟨Z1800,Z6556,Z1800,Z1800⟩,(R u113 Z2616 113),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1015 u28 28),(R (R Z5410 u84 84) u112 112),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1815,Z6584,Z1815,Z1815⟩,(R u60 Z2639 60)⟩,⟨⟨(R u8 Z160 8),(R (R Z4365 u63 63) u127 127),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1201,(R (R Z5607 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u104 Z2068 104),Z6905,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2853⟩,⟨⟨(R u65 Z452 65),(R Z5073 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1383 u28 28),(R (R Z5849 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2240,(R Z7637 u28 28),Z2240,Z2240⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u80 Z710 80),(R Z5253 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),Z6200,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2395 45),Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R (R Z5463 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 Z1845 104),Z6682,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z251 8),(R (R Z4511 u63 63) u127 127),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1229,(R (R Z5662 u63 63) u127 127),Z1229,Z1229⟩,⟨Z2144,Z7114,Z2144,Z2144⟩,(R u128 Z2881 128)⟩,⟨⟨(R Z506 u76 76),(R Z5110 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,Z5964,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7712 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3209⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R Z5309 u63 63) u127 127),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1606,(R Z6360 u28 28),Z1606,Z1606⟩,(R u113 Z2511 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4187 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,(R (R (R Z5502 u63 63) u112 112) u127 127),Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z6752,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2771⟩,⟨⟨(R Z297 u72 72),Z4596,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5733 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z7318,Z2178,Z2178⟩,(R u60 Z2959 60)⟩,⟨⟨Z551,(R (R (R Z5171 u63 63) u103 103) u127 127),Z551,Z551⟩,⟨(R u29 Z1476 29),Z6036,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2314 109),Z3335⟩,⟨⟨Z928,(R Z5334 u84 84),Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2532 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4288 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1175,(R Z5564 u103 103),Z1175,Z1175⟩,⟨(R u104 Z1953 104),Z6823,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2797⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4671 u63 63) u127 127),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,(R (R Z5801 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2211,Z7537,Z2211,Z2211⟩,Z2999⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5208,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1501 29),(R Z6127 u28 28),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2336 45),Z3454⟩,⟨⟨(R Z984 u84 84),(R (R Z5377 u84 84) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1759,(R Z6508 u28 28),Z1759,Z1759⟩,(R u49 Z2588 49),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5420,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6632,Z1821,Z1821⟩,Z2647⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4384,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1207 8),(R Z5625 u103 103),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u112 112),(R Z6971 u28 28),(R (R u104 (R Z2082 u72 72) 104) u112 112),(R (R u104 (R Z2082 u72 72) 104) u112 112)⟩,Z2867⟩,⟨⟨(R u12 Z462 12),(R Z5081 u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1391,(R (R (R Z5856 u63 63) u112 112) u127 127),Z1391,Z1391⟩,⟨(R u60 Z2245 60),(R Z7641 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3105⟩,⟨⟨(R Z745 u16 16),(R Z5280 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z6220,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2456 u40 40) u64 64),Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R (R Z5480 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1854,Z6696,Z1854,Z1854⟩,Z2736⟩,⟨⟨(R u8 Z263 8),Z4546,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5686 u63 63) u103 103) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2154,Z7165,Z2154,Z2154⟩,(R u104 Z2885 104)⟩,⟨⟨(R Z511 u76 76),(R (R Z5126 u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5984,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z7735,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R u128 (R (R Z3314 u112 112) u127 127) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6384,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2515 113),Z3619⟩⟩,⟨⟨⟨Z87,Z4216,Z87,Z87⟩,⟨Z1147,Z5515,Z1147,Z1147⟩,⟨(R u109 Z1917 109),Z6772,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2776⟩,⟨⟨(R u8 Z303 8),(R (R Z4618 u63 63) u127 127),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1327,(R (R Z5752 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2184,Z7378,Z2184,Z2184⟩,Z2978⟩,⟨⟨Z557,Z5179,Z557,Z557⟩,⟨(R u93 Z1486 93),Z6056,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2319 109),Z3363⟩,⟨⟨(R Z933 u84 84),(R Z5342 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6452 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2552 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4309 u63 63) u84 84) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R Z5572 u112 112),Z1181,Z1181⟩,⟨(R u104 Z1962 104),(R Z6833 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2817⟩,⟨⟨(R u8 Z365 8),(R (R Z4692 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1350,(R (R Z5813 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2218,(R Z7567 u28 28),Z2218,Z2218⟩,(R Z3025 u63 63)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5220,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2360 109),Z3460⟩,⟨⟨Z990,(R (R Z5385 u84 84) u112 112),Z990,Z990⟩,⟨Z1763,(R Z6520 u28 28),Z1763,Z1763⟩,(R u113 Z2603 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5429,Z1091,Z1091⟩,⟨Z1828,Z6648,Z1828,Z1828⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z4417 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1212,(R (R Z5637 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2107,(R Z6990 u28 28),Z2107,Z2107⟩,(R u104 Z2872 104)⟩,⟨⟨Z478,(R Z5086 u84 84),Z478,Z478⟩,⟨Z1401,(R (R (R Z5868 u63 63) u112 112) u127 127),Z1401,Z1401⟩,⟨(R u60 Z2250 60),Z7668,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z755 80),(R Z5290 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),(R Z6252 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R Z5489 u112 112),Z1133,Z1133⟩,⟨Z1860,(R Z6720 u28 28),Z1860,Z1860⟩,Z2750⟩,⟨⟨Z283,Z4556,Z283,Z283⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5700 u112 112),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2159,(R Z7241 u28 28),Z2159,Z2159⟩,(R u113 Z2927 113)⟩,⟨⟨(R u12 Z517 12),(R (R Z5156 u63 63) u127 127),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1468 29),Z5996,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),Z7789,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z6408 u28 28),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u113 Z2521 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4246,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R (R Z5531 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1941,Z6799,Z1941,Z1941⟩,Z2781⟩,⟨⟨(R u8 Z310 8),(R Z4643 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1333 u28 28),(R Z5774 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2188,Z7494,Z2188,Z2188⟩,Z2990⟩,⟨⟨(R Z561 u76 76),Z5188,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z6084,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2325 109),Z3399⟩,⟨⟨Z959,(R (R Z5358 u84 84) u112 112),Z959,Z959⟩,⟨Z1723,Z6472,Z1723,Z1723⟩,(R u113 Z2556 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R Z5577 u112 112),Z1190,Z1190⟩,⟨(R u104 Z1966 104),Z6841,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4717 u63 63) u127 127),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1356,(R Z5826 u103 103),Z1356,Z1356⟩,⟨Z2223,(R Z7581 u28 28),Z2223,Z2223⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5229,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6160,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2364 109),Z3488⟩,⟨⟨Z996,(R Z5397 u84 84),Z996,Z996⟩,⟨Z1788,Z6544,Z1788,Z1788⟩,(R u113 Z2613 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3856,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1111,(R Z5438 u112 112),Z1111,Z1111⟩,⟨Z1838,Z6668,Z1838,Z1838⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨Z244,Z4426,Z244,Z244⟩,⟨(R u8 Z1217 8),(R (R (R Z5646 u63 63) u112 112) u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2121 109),(R Z7057 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u104 Z2876 104)⟩,⟨⟨Z502,(R Z5097 u112 112),Z502,Z502⟩,⟨Z1407,(R Z5910 u28 28),Z1407,Z1407⟩,⟨(R u12 Z2255 12),(R Z7688 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z759 80),Z5301,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1582 93),Z6280,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2507 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5495,Z1138,Z1138⟩,⟨Z1868,Z6726,Z1868,Z1868⟩,Z2762⟩,⟨⟨Z293,Z4583,Z293,Z293⟩,⟨(R u93 Z1281 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z7254,Z2170,Z2170⟩,Z2946⟩,⟨⟨(R u12 Z522 12),Z5163,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),Z6016,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),Z7846,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3327⟩,⟨⟨Z906,(R Z5329 u84 84),Z906,Z906⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6428,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u49 Z2525 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4254 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,(R Z5554 u112 112),Z1169,Z1169⟩,⟨(R Z1947 u40 40),Z6811,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2787⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1341,(R (R Z5791 u103 103) u112 112),Z1341,Z1341⟩,⟨Z2199,(R Z7515 u28 28),Z2199,Z2199⟩,(R Z2994 u124 124)⟩,⟨⟨(R u12 Z569 12),(R Z5195 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1496 93),Z6116,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2332 45),Z3434⟩,⟨⟨Z980,(R (R Z5368 u84 84) u112 112),Z980,Z980⟩,⟨Z1749,Z6488,Z1749,Z1749⟩,(R u49 Z2576 49),Z3724⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4340 u103 103),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1197,(R (R Z5586 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1996,Z6863,Z1996,Z1996⟩,Z2840⟩,⟨⟨(R u65 Z440 65),(R (R Z4732 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1360,Z1360⟩,⟨Z2236,Z7625,Z2236,Z2236⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z693 u16 16),(R (R Z5234 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z6184,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2383 45),Z3498⟩,⟨⟨Z1005,(R (R Z5403 u84 84) u112 112),Z1005,Z1005⟩,⟨Z1811,Z6560,Z1811,Z1811⟩,(R u113 Z2617 113),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R (R (R Z5411 u63 63) u84 84) u112 112) u127 127),Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z6588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u60 Z2642 60)⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4366 u63 63) u127 127),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1204 8),Z5610,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),Z6925,(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u103 103) 104) u112 112)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z455,(R Z5074 u84 84),Z455,Z455⟩,⟨(R Z1384 u28 28),(R (R Z5852 u63 63) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2241,(R Z7638 u28 28),Z2241,Z2241⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u80 Z712 80),(R (R Z5257 u63 63) u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),Z6208,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2397 45),Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z5471,Z1119,Z1119⟩,⟨(R u104 Z1849 104),Z6683,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u8 Z258 8),(R (R Z4512 u63 63) u127 127),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1231,(R (R Z5671 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2145,(R Z7121 u28 28),Z2145,Z2145⟩,(R u104 Z2882 104)⟩,⟨⟨(R Z507 u76 76),(R (R Z5114 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,Z5968,Z1412,Z1412⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7714 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R Z5312 u63 63) u127 127),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6364,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u113 Z2512 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4188 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5504,Z1144,Z1144⟩,⟨(R u45 Z1885 45),(R Z6753 u28 28),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2773⟩,⟨⟨(R Z299 u72 72),Z4600,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,(R Z7332 u28 28),Z2179,Z2179⟩,(R u60 Z2961 60)⟩,⟨⟨Z554,Z5176,Z554,Z554⟩,⟨(R u29 Z1479 29),Z6040,(R u29 Z1479 29),(R u29 Z1479 29)⟩,(R u109 Z2315 109),Z3337⟩,⟨⟨(R Z930 u84 84),(R (R Z5335 u84 84) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6449 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2549 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4296 u84 84) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1177,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1177,Z1177⟩,⟨(R u104 Z1954 104),(R Z6829 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2803⟩,⟨⟨(R u8 Z354 8),(R (R Z4672 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1347,(R Z5802 u112 112),Z1347,Z1347⟩,⟨Z2212,Z7546,Z2212,Z2212⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5214 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),Z6132,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2337 45),Z3455⟩,⟨⟨(R Z985 u84 84),(R Z5378 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1760,(R Z6510 u28 28),Z1760,Z1760⟩,(R u49 Z2589 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5425,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6636,Z1822,Z1822⟩,(R u60 Z2648 60)⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4392 u103 103),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1208,(R (R Z5627 u103 103) u112 112),Z1208,Z1208⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,(R u128 Z2868 128)⟩,⟨⟨(R u12 Z471 12),(R Z5082 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1394,(R (R Z5859 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u12 Z2246 12),Z7645,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z5284 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z6224,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2457 u16 16) u40 40),Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R (R Z5483 u103 103) u112 112),Z1127,Z1127⟩,⟨(R u104 Z1855 104),Z6704,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2746⟩,⟨⟨Z267,(R (R Z4550 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5692 u63 63) u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2156,Z7176,Z2156,Z2156⟩,(R u128 (R u104 Z2886 104) 128)⟩,⟨⟨Z512,(R (R Z5137 u63 63) u127 127),Z512,Z512⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5986 u28 28),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z7748,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,(R u128 (R (R (R Z3315 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6388,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u113 Z2516 113),Z3620⟩⟩,⟨⟨⟨Z88,Z4218,Z88,Z88⟩,⟨Z1148,(R Z5516 u112 112),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6793,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2777⟩,⟨⟨(R u8 Z305 8),(R (R Z4619 u63 63) u127 127),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1328 u28 28),(R (R (R Z5767 u63 63) u103 103) u127 127),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2185,Z7390,Z2185,Z2185⟩,Z2979⟩,⟨⟨Z558,(R (R Z5182 u63 63) u127 127),Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z6060 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2320 109),Z3393⟩,⟨⟨Z934,(R Z5345 u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6456,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2553 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z5573,Z1184,Z1184⟩,⟨(R u104 Z1963 104),(R Z6836 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2820⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R (R Z4706 u63 63) u112 112) u127 127),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1353,(R (R Z5816 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2219,Z7571,Z2219,Z2219⟩,Z3041⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5221 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),Z6152,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2361 109),Z3462⟩,⟨⟨Z992,(R (R (R Z5389 u63 63) u84 84) u127 127),Z992,Z992⟩,⟨Z1765,(R Z6524 u28 28),Z1765,Z1765⟩,(R u113 Z2604 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5430 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1832,Z6656,Z1832,Z1832⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z4418 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1213 8),(R Z5638 u112 112),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2110 109),Z7020,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2873⟩,⟨⟨Z491,(R (R (R Z5087 u63 63) u84 84) u127 127),Z491,Z491⟩,⟨Z1403,(R (R Z5871 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7669,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3158⟩,⟨⟨(R u80 Z756 80),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),Z6268,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z5492,Z1134,Z1134⟩,⟨(R u104 Z1861 104),Z6721,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2754⟩,⟨⟨Z290,(R Z4560 u103 103),Z290,Z290⟩,⟨Z1254,(R (R (R Z5701 u63 63) u112 112) u127 127),Z1254,Z1254⟩,⟨Z2160,(R Z7244 u28 28),Z2160,Z2160⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z518 12),Z5158,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1469 29),Z6004,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z7825,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6412,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2522,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4248,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,(R Z5537 u112 112),Z1155,Z1155⟩,⟨Z1943,Z6800,Z1943,Z1943⟩,Z2782⟩,⟨⟨Z320,(R Z4644 u103 103),Z320,Z320⟩,⟨Z1335,(R (R Z5778 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2189,(R Z7501 u28 28),Z2189,Z2189⟩,Z2991⟩,⟨⟨(R Z562 u76 76),(R (R Z5189 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z6088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2328 109),Z3422⟩,⟨⟨Z960,(R Z5359 u84 84),Z960,Z960⟩,⟨Z1734,Z6476,Z1734,Z1734⟩,(R u113 Z2557 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R (R Z5580 u63 63) u112 112) u127 127),Z1193,Z1193⟩,⟨Z1967,Z6842,Z1967,Z1967⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4719 u63 63) u127 127),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1357,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨Z2224,(R Z7582 u28 28),Z2224,Z2224⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5230 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2365 109),Z3489⟩,⟨⟨Z999,(R (R Z5398 u84 84) u112 112),Z999,Z999⟩,⟨Z1789,Z6548,Z1789,Z1789⟩,(R u113 Z2614 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5442 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1840 u40 40),Z6676,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨Z247,(R Z4452 u112 112),Z247,Z247⟩,⟨(R u8 Z1218 8),(R (R Z5649 u63 63) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z2122 109),Z7091,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 Z2877 128)⟩,⟨⟨Z503,Z5098,Z503,Z503⟩,⟨Z1408,Z5942,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7690 u28 28),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3183⟩,⟨⟨Z776,(R (R Z5302 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1590 93),Z6284,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2508 113),Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4184,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R (R Z5498 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1871,Z6736,Z1871,Z1871⟩,Z2764⟩,⟨⟨(R Z294 u72 72),Z4584,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5720 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,Z7285,Z2174,Z2174⟩,(R u60 Z2947 60)⟩,⟨⟨Z531,(R (R Z5164 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1473 29),Z6020,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2306 45),Z3328⟩,⟨⟨Z907,(R Z5330 u84 84),Z907,Z907⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6432,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u49 Z2526 49),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4256 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1171,(R (R Z5558 u63 63) u127 127),Z1171,Z1171⟩,⟨(R Z1948 u40 40),Z6812,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2790⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4660,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1342,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1342,Z1342⟩,⟨Z2203,(R Z7516 u28 28),Z2203,Z2203⟩,(R Z2995 u124 124)⟩,⟨⟨(R u12 Z574 12),(R (R Z5203 u84 84) u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z6120,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2333 45),Z3439⟩,⟨⟨Z981,(R (R (R Z5372 u63 63) u84 84) u127 127),Z981,Z981⟩,⟨Z1751,(R Z6495 u28 28),Z1751,Z1751⟩,(R u49 Z2578 49),Z3733⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4344,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1198,(R (R Z5597 u63 63) u127 127),Z1198,Z1198⟩,⟨(R Z1999 u40 40),Z6867,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2841⟩,⟨⟨(R u65 Z441 65),Z5066,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5838 u112 112),Z1375,Z1375⟩,⟨Z2237,(R Z7633 u28 28),Z2237,Z2237⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z694 u16 16),Z5241,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z6188,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u45 Z2384 45),Z3500⟩,⟨⟨Z1008,(R Z5404 u84 84),Z1008,Z1008⟩,⟨(R Z1812 u103 103),Z6564,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2626,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,(R u60 Z2645 60)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4367 u63 63) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1205,(R (R Z5616 u63 63) u127 127),Z1205,Z1205⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),Z6947,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u112 112)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨Z459,(R Z5075 u84 84),Z459,Z459⟩,⟨(R Z1385 u28 28),(R Z5853 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2242,(R Z7639 u28 28),Z2242,Z2242⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z722,(R (R Z5267 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2421 109),Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R (R Z5472 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 Z1850 104),Z6684,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2731⟩,⟨⟨(R u8 Z261 8),Z4528,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1236,(R (R Z5679 u63 63) u127 127),Z1236,Z1236⟩,⟨Z2150,(R Z7124 u28 28),Z2150,Z2150⟩,(R u128 (R u104 Z2883 104) 128)⟩,⟨⟨(R Z508 u76 76),Z5118,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,Z5976,Z1440,Z1440⟩,⟨Z2270,(R Z7725 u28 28),Z2270,Z2270⟩,(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z5313 u84 84),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6368,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u113 Z2513 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,(R (R Z5505 u63 63) u127 127),Z1145,Z1145⟩,⟨(R u109 Z1905 109),Z6767,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2774⟩,⟨⟨Z300,Z4615,Z300,Z300⟩,⟨Z1304,(R (R Z5742 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2182,Z7336,Z2182,Z2182⟩,(R u60 Z2962 60)⟩,⟨⟨Z555,(R (R Z5177 u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1483 29),Z6048,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2316 109),Z3339⟩,⟨⟨(R Z931 u84 84),(R Z5338 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6450 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2550 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4299 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1179,Z5570,Z1179,Z1179⟩,⟨Z1956,(R Z6830 u28 28),Z1956,Z1956⟩,(R Z2808 u63 63)⟩,⟨⟨(R u8 Z356 8),Z4688,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1348,(R (R Z5806 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2214,Z7550,Z2214,Z2214⟩,(R u60 Z3007 60)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5217 u112 112),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1503 29),Z6136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2338 45),Z3456⟩,⟨⟨(R Z986 u84 84),(R Z5380 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,(R Z6512 u28 28),Z1761,Z1761⟩,(R u49 Z2591 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),(R Z5426 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z6640,Z1826,Z1826⟩,Z2651⟩,⟨⟨Z218,Z4396,Z218,Z218⟩,⟨(R u8 Z1209 8),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2084 45),(R Z6985 u28 28),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u104 Z2869 104)⟩,⟨⟨(R u12 Z472 12),(R (R Z5083 u84 84) u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1395,(R (R Z5862 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u60 Z2248 60),Z7653,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z747 u16 16),(R Z5286 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R Z6249 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2458 u16 16) u64 64),Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5486 u103 103),Z1128,Z1128⟩,⟨(R u104 Z1856 104),Z6714,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2748⟩,⟨⟨Z281,(R (R Z4551 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1251 u72 72),(R Z5693 u112 112),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2157,(R Z7227 u28 28),Z2157,Z2157⟩,(R u49 Z2895 49)⟩,⟨⟨(R u12 Z513 12),Z5139,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5988 u28 28),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z7761,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5321 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6404,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u113 Z2517 113),Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4224 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R (R Z5520 u63 63) u127 127),Z1149,Z1149⟩,⟨Z1924,Z6794,Z1924,Z1924⟩,Z2778⟩,⟨⟨(R u8 Z308 8),(R (R Z4620 u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1329 u28 28),(R Z5769 u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2186,Z7489,Z2186,Z2186⟩,Z2982⟩,⟨⟨(R Z559 u76 76),(R Z5185 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),Z6068,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),Z3395⟩,⟨⟨Z936,(R (R Z5347 u84 84) u112 112),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6460,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2554 113),Z3706⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4311 u63 63) u84 84) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,Z5575,Z1186,Z1186⟩,⟨(R u104 Z1964 104),(R Z6837 u28 28),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R Z4707 u63 63) u112 112) u127 127),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1354,(R (R Z5818 u103 103) u112 112),Z1354,Z1354⟩,⟨Z2220,Z7572,Z2220,Z2220⟩,Z3045⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5225,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6154,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2362 109),Z3463⟩,⟨⟨Z993,(R (R (R Z5392 u84 84) u103 103) u112 112),Z993,Z993⟩,⟨Z1770,(R Z6528 u28 28),Z1770,Z1770⟩,(R u113 Z2605 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5435 u103 103),Z1107,Z1107⟩,⟨Z1833,Z6660,Z1833,Z1833⟩,(R Z2677 u84 84)⟩,⟨⟨(R u65 Z232 65),(R (R Z4419 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1214,(R (R Z5642 u63 63) u127 127),Z1214,Z1214⟩,⟨(R u109 Z2115 109),Z7029,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u104 Z2874 104) 128)⟩,⟨⟨Z492,(R Z5094 u103 103),Z492,Z492⟩,⟨Z1404,Z5886,Z1404,Z1404⟩,⟨Z2253,Z7671,Z2253,Z2253⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z757 80),Z5296,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z6272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2505 49),Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R (R Z5493 u63 63) u127 127),Z1135,Z1135⟩,⟨(R u104 Z1862 104),Z6724,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2757⟩,⟨⟨Z291,Z4564,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,(R Z7245 u28 28),Z2162,Z2162⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z519 12),Z5159,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),Z6008,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z7835,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3320⟩,⟨⟨Z883,(R Z5327 u84 84),Z883,Z883⟩,⟨(R u80 Z1649 80),Z6416,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u49 Z2523 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4251 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R (R Z5541 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z1945 u40 40),Z6806,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2783⟩,⟨⟨Z340,(R (R (R Z4646 u63 63) u103 103) u127 127),Z340,Z340⟩,⟨Z1336,(R (R (R Z5782 u63 63) u112 112) u127 127),Z1336,Z1336⟩,⟨Z2197,Z7505,Z2197,Z2197⟩,Z2992⟩,⟨⟨(R Z563 u76 76),(R (R Z5192 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z6092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2330 45),Z3432⟩,⟨⟨Z962,(R (R (R Z5362 u63 63) u84 84) u127 127),Z962,Z962⟩,⟨Z1735,Z6480,Z1735,Z1735⟩,(R u113 Z2558 113),Z3716⟩⟩,⟨⟨⟨Z139,Z4326,Z139,Z139⟩,⟨Z1195,Z5582,Z1195,Z1195⟩,⟨Z1969,Z6849,Z1969,Z1969⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z406,(R (R Z4730 u63 63) u127 127),Z406,Z406⟩,⟨Z1358,(R (R (R (R Z5831 u63 63) u103 103) u112 112) u127 127),Z1358,Z1358⟩,⟨Z2225,Z7612,Z2225,Z2225⟩,(R Z3049 u124 124)⟩,⟨⟨Z671,Z5231,Z671,Z671⟩,⟨(R u93 Z1527 93),Z6172,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2381 u112 112),Z3495⟩,⟨⟨Z1001,(R Z5399 u84 84),Z1001,Z1001⟩,⟨Z1799,Z6552,Z1799,Z1799⟩,(R u113 Z2615 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1116,(R (R Z5453 u63 63) u127 127),Z1116,Z1116⟩,⟨(R Z1843 u40 40),Z6680,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u8 Z249 8),(R (R Z4467 u63 63) u127 127),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u8 Z1220 8),(R (R Z5652 u63 63) u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2133,(R Z7107 u28 28),Z2133,Z2133⟩,(R u104 Z2878 104)⟩,⟨⟨Z504,Z5100,Z504,Z504⟩,⟨Z1409,Z5956,Z1409,Z1409⟩,⟨(R u60 Z2259 60),(R Z7691 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z806 80),(R Z5303 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1591 93),Z6352,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2509 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4185 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z5499 u112 112),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z6737 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2768⟩,⟨⟨(R Z295 u72 72),(R (R Z4588 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z7311,Z2176,Z2176⟩,(R u60 Z2950 60)⟩,⟨⟨Z538,(R (R Z5167 u103 103) u112 112),Z538,Z538⟩,⟨(R u29 Z1474 29),Z6024,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2312 45),Z3331⟩,⟨⟨Z926,(R (R Z5332 u84 84) u103 103),Z926,Z926⟩,⟨Z1659,Z6436,Z1659,Z1659⟩,(R u49 Z2528 49),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4270 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1172,(R Z5560 u103 103),Z1172,Z1172⟩,⟨(R Z1950 u40 40),(R Z6818 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2793⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4667,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,(R Z5797 u112 112),Z1343,Z1343⟩,⟨Z2206,(R Z7517 u28 28),Z2206,Z2206⟩,(R Z2996 u124 124)⟩,⟨⟨(R u12 Z580 12),(R Z5206 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),Z6124,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2334 45),Z3451⟩,⟨⟨Z982,(R Z5375 u84 84),Z982,Z982⟩,⟨Z1755,(R Z6496 u28 28),Z1755,Z1755⟩,(R u49 Z2579 49),Z3735⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4354,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1199,Z5599,Z1199,Z1199⟩,⟨(R Z2001 u40 40),Z6876,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2844⟩,⟨⟨(R u65 Z446 65),Z5071,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z5845 u112 112),Z1380,Z1380⟩,⟨Z2238,(R Z7634 u28 28),Z2238,Z2238⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z695 u16 16),(R Z5242 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z6192 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2386 45),Z3505⟩,⟨⟨(R Z1010 u28 28),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1813 u103 103),Z6576,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2628,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25273 ok25273)
