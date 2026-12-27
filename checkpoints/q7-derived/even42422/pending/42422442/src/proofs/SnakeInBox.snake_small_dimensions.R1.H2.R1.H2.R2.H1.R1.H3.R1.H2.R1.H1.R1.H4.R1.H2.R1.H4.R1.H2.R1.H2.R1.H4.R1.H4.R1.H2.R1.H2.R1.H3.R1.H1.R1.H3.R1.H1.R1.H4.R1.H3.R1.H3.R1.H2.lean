import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s26815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 6641611578635998052380) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 8855446078252865290324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 101164465455116) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739467) (lf 918841536836894748) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 139649520484396) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711868629) (lf 792718756500865044) (lf 16711868629) (lf 16711868629)) (node (lf 66528305913909) (lf 9002803822876323872788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810733704834072708) (lf 1008913530995081268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575901) (lf 7527136372163099492404) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1130512370469748792) (lf 1843297) (lf 1843297)) (node (lf 16712114409) (lf 7674728336952530599984) (lf 16712114409) (lf 16712114409))) (node (node (lf 8412526040113556504708) (lf 14362632278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8855355999663247949896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 7674485120582419595272) (lf 7986798663) (lf 7986798663)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 117658213859356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579145) (lf 1130511267736879112) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 6789077437138304417806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 900814488306475052) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577405079) (lf 98967723868206) (lf 16577405079) (lf 16577405079)) (node (lf 778323) (lf 1130512368188047382) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 114359142055956) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 153933104447496) (lf 954868685058244672) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575599) (lf 7822338320538517733428) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130537660042870852) (lf 843843) (lf 843843)) (node (lf 114852565098911132447113276) (lf 108863999754296) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532105) (lf 17047249022) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 9298167929425630068808) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 7674593206973476683784) (lf 66528037642313) (lf 66528037642313)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688749) (lf 7379508371979579588652) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879364) (lf 1130511268005314572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856913489) (lf 8781442890692871716878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11678113926) (lf 878300895061114926) (lf 11678113926) (lf 11678113926)) (node (lf 8120705081) (lf 112161863598126) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956932425629850) (lf 882796796832153638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798732086666477846630) (lf 114359276273686) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 157236471185422) (lf 13422362691) (lf 157236471185422) (lf 157236471185422)) (node (lf 565315) (lf 9298239976024551850036) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 16845946950) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443))) (node (node (lf 15637815433) (lf 1080981565829988419) (lf 15637815433) (lf 15637815433)) (node (lf 15638012041) (lf 8855401037858544992332) (lf 15638012041) (lf 15638012041)) (node (lf 16175145161) (lf 7674737322161552801800) (lf 16175145161) (lf 16175145161)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607917) (lf 8265042159511796252716) (lf 132504104607917) (lf 132504104607917)) (node (lf 12617996332616565440534) (lf 792711607997562894) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132507057660081) (lf 129751902421006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1135002774548742190) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 8855392014166615818286) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1130511270421233712) (lf 16980353237) (lf 16980353237)) (node (lf 16577781975) (lf 114360215797796) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 13691805772) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 9371864829330008408128) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 16846258284) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 129756331606096) (lf 3490073) (lf 3490073))) (node (node (lf 8633859947400709554314) (lf 1135039055815114819) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 139652204838996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 7674485122781442850828) (lf 62129722466349) (lf 62129722466349)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 1062946280693907620) (lf 98966515908636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 9150666042126304673878) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 108861046964236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 954848888547205148) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 9298122878036193493036) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101239497) (lf 1130511268542185492) (lf 15101239497) (lf 15101239497)) (node (lf 112434528969722038816768052) (lf 8707691946493453205524) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 954862087519248516) (lf 1116999922052169780) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107765) (lf 9298023803242437673012) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1130534360702631992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933496) (lf 108863462883376) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10847144907794593103878) (lf 15033983072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 7231790284410349322248) (lf 16577798375) (lf 16577798375)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 139648446742556) (lf 131403519221903) (lf 131403519221903)) (node (lf 131955422757064) (lf 1130517864806744072) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735727) (lf 7231862345302922264590) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828891447050372) (lf 13087637548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454247) (lf 105564793733166) (lf 16577454247) (lf 16577454247)) (node (lf 1827037) (lf 1130533258909286422) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 90170020102166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286299) (lf 1008911876090257472) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 9150503893848021368884) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 16845930564) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703836) (lf 127555697705016) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15637815463) (lf 1008922877850550356) (lf 15637815463) (lf 15637815463)) (node (lf 14027399367) (lf 9372081006510169096264) (lf 14027399367) (lf 14027399367)) (node (lf 13282196226605860044872) (lf 96766150443016) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 8264952087519248678956) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 1130533258238197772) (lf 14295916741) (lf 14295916741)) (node (lf 62129722499121) (lf 7305739393590442262542) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435940877) (lf 11678277678) (lf 5435940877) (lf 5435940877)) (node (lf 1581241) (lf 8855355985369596788782) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 936839992360697894) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 91270471270436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1573020) (lf 963880282359513160) (lf 1573020) (lf 1573020)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1130534362313244752) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 1044931881714614408) (lf 1135024762163740739) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980235) (lf 9298167931624653324364) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 8560226073697495678984) (lf 7449960523) (lf 7449960523)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 1482931) (lf 9371846803936382615596) (lf 1482931) (lf 1482931)) (node (lf 103367511432038389123694614) (lf 882790748645785614) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085497268139327664) (lf 7305586274501646270484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 900818892459933748) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 8265105211006091182126) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1130517867491098672) (lf 16980353181) (lf 16980353181)) (node (lf 66528440393785) (lf 7231952430489609371686) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348923200854310916) (lf 1008918473160097859) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 131954281152576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693))) (node (node (lf 59926672416805) (lf 1135043456478969976) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 138552827412566) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 7231790286609372577804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 9372026976508780085344) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368015970476) (lf 114358605185036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3020136461) (lf 1080949679992627228) (lf 3020136461) (lf 3020136461)) (node (lf 1098977826827436180) (lf 9371954890327439704108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159665344712) (lf 1130534358286712852) (lf 123159665344712) (lf 123159665344712)) (node (lf 139104664576181) (lf 8560172037099036901396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 712727) (lf 1144013272338382900) (lf 712727) (lf 712727)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 891820488761327684) (lf 15101321425) (lf 15101321425)) (node (lf 2089211) (lf 114361021104176) (lf 2089211) (lf 2089211))) (node (node (lf 15503581351) (lf 16644333688) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 138551887888456) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (lf 3375405))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 7527055302971760164908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 16845438984) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 9002749776382260445198) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1171471) (lf 1080958476085649452) (lf 1171471) (lf 1171471)) (node (lf 1107989974287270038) (lf 109962840309806) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827019) (lf 792723704772952100) (lf 1827019) (lf 1827019)) (node (lf 9298276040562678857908) (lf 7305739397988488773654) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279055281468375052) (lf 1135012670153392192) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702584) (lf 123157382692916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 8560181070686570725444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416589989) (lf 1117009263874179139) (lf 12416589989) (lf 12416589989)) (node (lf 128106595147913) (lf 136353133035596) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 8560117987306438590472) (lf 136904835915977) (lf 136904835915977)) (lf 3473729))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 9371756731943835041836) (lf 11879702701) (lf 11879702701)) (node (lf 16443416773) (lf 10403020812) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107241) (lf 101164599672846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288440841) (lf 963865988708352046) (lf 3288440841) (lf 3288440841)) (node (lf 136902151184565) (lf 116559910174766) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 1130533259983028262) (lf 6241820701) (lf 6241820701)) (node (lf 136905775440087) (lf 96768029491236) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15033958556) (lf 1117002669690388552) (lf 15033958556) (lf 15033958556)) (node (lf 1613893) (lf 8855337980866691924032) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 16846028880) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 9298276018015710412876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 114358336749576) (lf 16040943819) (lf 16040943819)) (lf 3457353))) (node (node (node (lf 11208417415) (lf 878296495806578716) (lf 11208417415) (lf 11208417415)) (node (lf 1990835) (lf 9150503889449974857772) (lf 1990835) (lf 1990835)) (node (lf 14967038103) (lf 1071941932995690510) (lf 14967038103) (lf 14967038103)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 12080930868) (lf 5704491029) (lf 5704491029)) (node (lf 1466523) (lf 9298167915131978907694) (lf 1466523) (lf 1466523)) (node (lf 794719) (lf 1071953478740197424) (lf 794719) (lf 794719)) (node (lf 1693419988264583224) (lf 7674737338654227218470) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11611185285) (lf 1117004868713644108) (lf 11611185285) (lf 11611185285)) (node (lf 12027736542807803314182) (lf 9150539929242110165056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 5239505895649074839560) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 135255768875116) (lf 3408159) (lf 3408159))) (node (node (lf 90673421238059478307651620) (lf 1144052854756982908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 138553498501216) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 7305649320498383061004) (lf 139104127639757) (lf 139104127639757)) (lf 3408215)))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 34637904994319) (lf 9150503880653881835548) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965257) (lf 698134917183275016) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574827) (lf 6789068429939049660430) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049483) (lf 1144000075715338268) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819308695) (lf 9372062976718496792620) (lf 12819308695) (lf 12819308695)) (node (lf 136354475966664) (lf 16845537300) (lf 136354475966664) (lf 136354475966664)) (node (lf 139104933028021) (lf 8560181044298291658772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675913) (lf 918839888039215168) (lf 1543675913) (lf 1543675913)) (node (lf 516143) (lf 9150485879449511854132) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (node (lf 14020088513050675347548) (lf 7674728341350577111096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745419399) (lf 16912449603) (lf 11745419399) (lf 11745419399)) (node (lf 12101532530700077023300) (lf 9298113886230101524552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 8559964864919107715080) (lf 15503777959) (lf 15503777959)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 8264925065921484406828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 6789149494732342476814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95667109314694) (lf 1135014320024813612) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 8855337970971087274030) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130537657895387172) (lf 2056403) (lf 2056403)) (node (lf 69827109511271) (lf 8560172038198548529174) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10537312397) (lf 1144019866924638272) (lf 10537312397) (lf 10537312397)) (node (lf 12953575609) (lf 8265096207105371308084) (lf 12953575609) (lf 12953575609)) (node (lf 1990891) (lf 1130537660177088582) (lf 1990891) (lf 1990891)) (node (lf 1148555359906676926) (lf 8560226106682844512324) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15637880997) (lf 1135023667417153620) (lf 15637880997) (lf 15637880997)) (node (lf 13490495625) (lf 8855392030659290234956) (lf 13490495625) (lf 13490495625)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101)) (lf 3178821))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 16174686383) (lf 7527172396562072010796) (lf 16174686383) (lf 16174686383)) (node (lf 9003002017000365523092) (lf 738675560569667598) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 108861181181966) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1225005487863463944) (lf 1080959579020197934) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 499755) (lf 136351119769646) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1130538757541249062) (lf 15101305037) (lf 15101305037)) (node (lf 16577880279) (lf 8560172045895129923620) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 1144024267454660680) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7822338327135587500096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 16846225512) (lf 6778560549) (lf 6778560549)) (node (lf 3490065) (lf 135253218738246) (lf 3490065) (lf 3490065))) (node (node (lf 11611234443) (lf 1144037459110920259) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 123159530176596) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765)) (lf 3440973))) (node (node (node (lf 73733) (lf 900809546141335580) (lf 73733) (lf 73733)) (node (lf 64325255864357) (lf 123156845821996) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 7305658332095684329492) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 963869287243235380) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 9372026949020989390894) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 11812429872) (lf 15101321431) (lf 15101321431)) (node (lf 16712130805) (lf 127554489745446) (lf 16712130805) (lf 16712130805))) (node (node (lf 15369281669) (lf 1144026463994478659) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575462789314) (lf 9372081002112122585152) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 97318390292645) (lf 7379472334386467536924) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 139654083887216) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 96766418878476) (lf 132507057823949) (lf 132507057823949)) (lf 3359067))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 95667980976156) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 9372026969911710318676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 7674728317161321299980) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9298113870836938735660) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101255881) (lf 1130500273425743892) (lf 15101255881) (lf 15101255881)) (node (lf 68727329300533) (lf 96766955749396) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954848892909928580) (lf 1080971125033140276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389140541) (lf 105565196386356) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1130517868027969592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905641238713) (lf 107763951239216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9298077857433082495048) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 9002650693891923230728) (lf 7986798631) (lf 7986798631)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 131951865233436) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353741) (lf 891797947497889800) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 82472901722126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 900827139401121836) (lf 112711552966797) (lf 112711552966797)) (node (lf 12013854871) (lf 9150395804158429397038) (lf 12013854871) (lf 12013854871)) (node (lf 778315) (lf 936833944711200790) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 127553281785876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 153935386165268) (lf 954868679756505152) (lf 153935386165268) (lf 153935386165268)) (node (lf 17114341567) (lf 7896125296833490157620) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1130538759554515012) (lf 942147) (lf 942147)) (node (lf 139105000128748) (lf 8560226100085774745656) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15637733541) (lf 963886879429279828) (lf 15637733541) (lf 15637733541)) (node (lf 13490512069) (lf 9150666034429723279432) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044900) (lf 91268592222216) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 7527082324569524437036) (lf 4362477615) (lf 4362477615)) (node (lf 12544200348022960848916) (lf 1130512367516958732) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856913457) (lf 9002803819577788989454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95667109314694) (lf 864786796906020910) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526453) (lf 7822338317239982850094) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1130511269750145062) (lf 1810525) (lf 1810525)) (node (lf 13798705064518622167126) (lf 127553416003606) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 157236471513110) (lf 13423370312) (lf 157236471513110) (lf 157236471513110)) (node (lf 581699) (lf 9372026952319524274228) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163))) (node (node (lf 15637880969) (lf 1117010363385823299) (lf 15637880969) (lf 15637880969)) (node (lf 8560226109437932765320) (lf 9298122895628379537484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016073) (lf 8560181037701221892104) (lf 16712016073) (lf 16712016073)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 16174817457) (lf 8855337969871575646252) (lf 16174817457) (lf 16174817457)) (node (lf 12618104422856248672278) (lf 828747553117241358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367919587536) (lf 130851414065166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 9150539919346505515054) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 891809493645049904) (lf 14832803997) (lf 14832803997)) (node (lf 9372063017957968363734) (lf 127554355527716) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 116561118134336) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 1130537662861443182) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 130855843250256) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 1135039060579942512) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 123159664394326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 9002650696090946486284) (lf 68726792429645) (lf 68726792429645)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 105563585773596) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 9372026971011221946454) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 8560226075896518934540) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 954870333855924252) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 9371909854331165917228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950549) (lf 1130512368053829652) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028083) (lf 101165002326036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9371810779537410097204) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 1130537659237564472) (lf 193520556818512) (lf 193520556818512)) (node (lf 1024123) (lf 8560226095687728234544) (lf 1024123) (lf 1024123))) (node (node (lf 1324114368157466630) (lf 16107044931) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 7305577260705321746440) (lf 15638257863) (lf 15638257863)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 8855392004271011168284) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430988) (lf 1044920334828765192) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773485231) (lf 7305649321597894688782) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828892453707914) (lf 954857684640227372) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577257623) (lf 7896071250339426730030) (lf 16577257623) (lf 16577257623)) (node (lf 1810635) (lf 1130537656955863062) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618382004) (lf 91269531746326) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9298077846437966217268) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 936857584546742342) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 134152767569976) (lf 2089087) (lf 2089087))) (node (node (lf 12416508041) (lf 1080980466318344259) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035271) (lf 116561923440716) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860028488) (lf 7231952413996934955016) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 8855247897879028072492) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416787) (lf 1130534357749841932) (lf 16443416787) (lf 16443416787)) (node (lf 62129454063665) (lf 7674674275065304383502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288457225) (lf 11677491246) (lf 3288457225) (lf 3288457225)) (node (lf 16711688377) (lf 9150503890549486485550) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1130517866820010022) (lf 6510321693) (lf 6510321693)) (node (lf 16712130803) (lf 7231916400593078714404) (lf 16712130803) (lf 16712130803))) (node (node (lf 1835164) (lf 963880277192015939) (lf 1835164) (lf 1835164)) (node (lf 1630403) (lf 7822320312737077985344) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130537660848177232) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 8707800060372300988486) (lf 3482023) (lf 3482023))) (node (node (lf 1044936279761125512) (lf 1135024766928781398) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1053954476615417994) (lf 9150666036628746534988) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 8707800026287440527368) (lf 16040960235) (lf 16040960235)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 891797947900542990) (lf 14430134471) (lf 14430134471)) (node (lf 7986913395) (lf 7674521155976508391444) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 900818886352986164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 8855401021365870575662) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1044931880975925296) (lf 1826911) (lf 1826911)) (node (lf 66528440295481) (lf 7305793449980110340134) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348927598900822020) (lf 1008918479804039244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 16375832692) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077))) (node (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 139652339056726) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 81373255860236) (lf 139104396091627) (lf 139104396091627)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 112160655638556) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223437) (lf 9372081019704308629600) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 127552744914956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167620109) (lf 1116978477548462108) (lf 5167620109) (lf 5167620109)) (node (lf 1098979476296204436) (lf 9150666019036560490540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354475983060) (lf 1130537656821645332) (lf 136354475983060) (lf 136354475983060)) (node (lf 134706483601589) (lf 9002893894868871446548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14429642899) (lf 1144013269854871604) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 7896107282434980642868) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1130512371275055172) (lf 15101305041) (lf 15101305041)) (node (lf 2056435) (lf 127555160834096) (lf 2056435) (lf 2056435))) (node (node (lf 1368199) (lf 16643981379) (lf 1368199) (lf 1368199)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 95669054717996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 9076536752677232869390) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 122891) (lf 1080971124496269356) (lf 122891) (lf 122891)) (node (lf 1107986675349635222) (lf 7822320302841473335342) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 7674674279463350894614) (lf 2023543) (lf 2023543))) (node (node (lf 1279072873654419468) (lf 1135012667535679552) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1441187619047702576) (lf 131953475846196) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 9002902928456405270596) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11879620745) (lf 1117009268907638868) (lf 11879620745) (lf 11879620745)) (node (lf 14027399365) (lf 138552156323916) (lf 14027399365) (lf 14027399365)) (node (lf 16712016103) (lf 9002839845076273135624) (lf 16712016103) (lf 16712016103)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783085) (lf 7379562415175108132908) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295802005) (lf 16845471756) (lf 14295802005) (lf 14295802005)) (node (lf 132507192107217) (lf 9002893891570336563214) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435924489) (lf 963865983540813870) (lf 5435924489) (lf 5435924489)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 1071947981182058534) (lf 8389369933) (lf 8389369933)) (node (lf 16712130791) (lf 7305739405685070168100) (lf 16712130791) (lf 16712130791))) (node (node (lf 303139) (lf 1117002671837872200) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 9150485886046581620800) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 127556637229126) (lf 3375377) (lf 3375377))) (node (node (lf 3154485291) (lf 1117015865977405536) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1130534357884059662) (lf 16577650887) (lf 16577650887)) (node (lf 16443662515) (lf 7305649324896429572116) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 954862087988478004) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 9371954891426951331886) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1130534360165761072) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264484920) (lf 108862791794726) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 15369347237) (lf 1117004870861127756) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821732469624815622) (lf 9298113881832055013440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 6493884492663606050824) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 134156391448686) (lf 3440927) (lf 3440927))) (node (node (lf 90673421184014633310388236) (lf 1144052852273938499) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 139653010145376) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 8560027917512914272268) (lf 139104127639725) (lf 139104127639725)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 9298077833243826683932) (lf 61026184060943) (lf 61026184060943)) (node (lf 7584096337) (lf 698136016694919176) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574823) (lf 9002677718788222386190) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112710479093899) (lf 783720904101576748) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577454265) (lf 9372080991117006307372) (lf 16577454265) (lf 16577454265)) (node (lf 778333) (lf 1130500273559961622) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 9002902902068126203924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3825393685) (lf 12886237248) (lf 3825393685) (lf 3825393685)) (node (lf 8523341871) (lf 9298059832039456702516) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130533261996294212) (lf 942181) (lf 942181)) (node (lf 14020088513050675347516) (lf 8560172056890246201400) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503581351) (lf 16913031292) (lf 15503581351) (lf 15503581351)) (node (lf 12101424440460528091144) (lf 9371900862525073948744) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 82472499068936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408175))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 9150368781461153497132) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 792718755963994124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 7674593210272011567118) (lf 1974385) (lf 1974385))) (node (node (lf 9597698182) (lf 1144008874291871788) (lf 9597698182) (lf 9597698182)) (node (lf 4362543157) (lf 9150485876150976970798) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 16845668388) (lf 1728667) (lf 1728667)) (node (lf 69827109511255) (lf 107762206408726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14832345237) (lf 918844280247222339) (lf 14832345237) (lf 14832345237)) (node (lf 12953575601) (lf 8855401024664405458996) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 1130538759688732742) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 8707800059272789360708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15637717129) (lf 1144030862041055299) (lf 15637717129) (lf 15637717129)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 8560172030501967134728) (lf 15638241481) (lf 15638241481)) (lf 3195205))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607919) (lf 109962706092076) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 747682759824424974) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8707800029585975410702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023082331226124) (lf 1080971124630487086) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1007677) (lf 138550143057966) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 16845684774) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323415) (lf 107763145932836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 1144024264971190339) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7896125303430559924288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1130534364192292972) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 8707908152260916215888) (lf 3277077) (lf 3277077))) (node (node (lf 15772000427) (lf 1117024659922944112) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 135249057988616) (lf 62129722662989) (lf 62129722662989)) (lf 3457357))) (node (node (node (lf 598025) (lf 900805692213452828) (lf 598025) (lf 598025)) (node (lf 64325255864341) (lf 131952938975276) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1130485979774369812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 64329148440629) (lf 8560036929110215540756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516339626117) (lf 963869282075697204) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372394033306) (lf 9298276001523035996206) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 17114603743) (lf 16845766704) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 134151559610406) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99517413499013) (lf 14227767363) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 112163608428616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 6051171642093026263048) (lf 7986864231) (lf 7986864231)) (lf 3178789)) (node (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 138555109113976) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 7231952416195958210572) (lf 132507057823917) (lf 132507057823917)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9372062998708729348180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 107761535320076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 9371900847131911159852) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950551) (lf 1130504671472320532) (lf 16711950551) (lf 16711950551)) (node (lf 68727329169461) (lf 7305739396888977145876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519248530) (lf 1116991674574110772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130531062167699512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114361) (lf 7674737344151785357360) (lf 16712114361) (lf 16712114361))) (node (node (lf 1324083581831888902) (lf 14362894422) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535120453701) (lf 9371864833728054919240) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 9076437670186895654920) (lf 6912794663) (lf 6912794663)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 136349911810076) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 1130512367248523272) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 6125057700878335901710) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907278172292) (lf 918828887084392492) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16577355943) (lf 7379562416274619760686) (lf 16577355943) (lf 16577355943)) (node (lf 680011) (lf 1130517865746268182) (lf 680011) (lf 680011)) (node (lf 134705544077493) (lf 7305649325995941199894) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 153935386165256) (lf 963875884313002048) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 13154607172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105000128732) (lf 8707800052675719594040) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12416589991) (lf 963886874261880899) (lf 12416589991) (lf 12416589991)) (node (lf 128106595147973) (lf 9298239987019668127816) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 7305703361494888349704) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446959) (lf 98967589650476) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 936833944040112140) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695761) (lf 9076590795872761413646) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739465) (lf 918829992434565166) (lf 1006739465) (lf 1006739465)) (node (lf 1515701) (lf 7896125293534955274286) (lf 1515701) (lf 1515701)) (node (lf 6510321749) (lf 891803996086911014) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386390102) (lf 129752439291926) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 157236471513102) (lf 954873083104755784) (lf 157236471513102) (lf 157236471513102)) (node (lf 614467) (lf 9372062981116543303732) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130533262801600592) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))) (node (node (lf 828759099600830600) (lf 1117010368419266646) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328511995280900106) (lf 9371909871923351961676) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9150666052579048063176) (lf 9002902895471056437256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162439))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475564880044) (lf 9150485875051465343020) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419007622332438) (lf 828740405016592398) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367919390896) (lf 134149948997646) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751533025017898) (lf 9298113871936450363438) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353229) (lf 1130512369932877872) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 134151425392676) (lf 2039929) (lf 2039929))) (node (node (lf 10773132750418740527108) (lf 954875284275494988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167502018) (lf 117660629778496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1130538762373087342) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 134154378182736) (lf 3391773) (lf 3391773))) (node (node (lf 26941055131685) (lf 1144046257687216240) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 78074720927756) (lf 68726792233005) (lf 68726792233005)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 7527172387765978988572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 9150666047623862812768) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 8707800028486463782924) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 8855446056262632734764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711852233) (lf 936833944576983060) (lf 16711852233) (lf 16711852233)) (node (lf 136905641320629) (lf 7305793440084505690132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 188435) (lf 1135006070465912884) (lf 188435) (lf 188435)) (node (lf 8389107757) (lf 7527172400960118521908) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 1130538758749208632) (lf 193520556802128) (lf 193520556802128)) (node (lf 1040507) (lf 8707800048277673082928) (lf 1040507) (lf 1040507))) (node (node (lf 1433767) (lf 16107724912) (lf 1433767) (lf 1433767)) (node (lf 44535120453641) (lf 131954818023496) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 7674512142180183867400) (lf 15638257831) (lf 15638257831)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 9371909845535072895004) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430984) (lf 1130531058946473992) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773452463) (lf 8560027918612425900046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046286980775231620) (lf 954870334929666092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855785096216887446) (lf 9371810776238875213870) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056413) (lf 10403102742) (lf 2056413) (lf 2056413)) (node (lf 9150688575524852891828) (lf 7674638250666331865110) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1269899) (lf 1080969471201927232) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 9371864822732938641460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 1130517868967493702) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 135252279214136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637880999) (lf 1080980471888609364) (lf 15637880999) (lf 15637880999)) (node (lf 15638012103) (lf 117661435084876) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 7305739390291907379208) (lf 136905372803303) (lf 136905372803303)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 7583703085) (lf 9150395803058917769260) (lf 7583703085) (lf 7583703085)) (node (lf 16443482325) (lf 1130537656284774412) (lf 16443482325) (lf 16443482325)) (node (lf 13577312605488510795824) (lf 9002839848374808018958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435940873) (lf 13087653934) (lf 5435940873) (lf 5435940873)) (node (lf 2039993) (lf 9298077843139431333934) (lf 2039993) (lf 2039993)) (node (lf 6241820749) (lf 1044926383417786406) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 7305703376888051138596) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15033958556) (lf 1080973869248479299) (lf 15033958556) (lf 15033958556)) (node (lf 1663171) (lf 7896107289032050409536) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130538760359821392) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795))) (node (node (lf 1044936280432230536) (lf 1144031964036055126) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1679437) (lf 9298239989218691383372) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 8781587002582412951560) (lf 15906726091) (lf 15906726091)) (lf 3375433))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 7896125292435443646508) (lf 16308936883) (lf 16308936883)) (node (lf 14430134423) (lf 936833944174329870) (lf 14430134423) (lf 14430134423)) (node (lf 7986896947) (lf 8559964871516177481748) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 900827139937992756) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 9298122879135705120814) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130531061630828592) (lf 6510338135) (lf 6510338135)) (node (lf 66528306077753) (lf 7674728331454972461094) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044026257412) (lf 1080976068271767619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 138551351017536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 16846323828) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 135255500439656) (lf 3522845) (lf 3522845))) (node (node (lf 59926403915789) (lf 1144050655733727352) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 131956428636256) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 6789077436038792790028) (lf 132507057873101) (lf 132507057873101)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 7822338307344378200092) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 5534689832924518449166) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167751181) (lf 1134992876326379548) (lf 5167751181) (lf 5167751181)) (node (lf 12416606375) (lf 9372026947921477763116) (lf 12416606375) (lf 12416606375)) (node (lf 136353804878024) (lf 1130538756333289492) (lf 136353804878024) (lf 136353804878024)) (node (lf 139104933028069) (lf 107762072190996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 8265042163909842763828) (lf 532543) (lf 532543)) (node (lf 1843421) (lf 936856485035114564) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 130853695766576) (lf 2056427) (lf 2056427))) (node (node (lf 1892519) (lf 16644595832) (lf 1892519) (lf 1892519)) (node (lf 57729259970569) (lf 7896161336625625464904) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959)) (lf 3440941))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 7822203208151649861676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 698139315498287116) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374702) (lf 90169483231246) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 122887) (lf 1135001675037114412) (lf 122887) (lf 122887)) (node (lf 1107989974287171734) (lf 7896107279136445759534) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 69827109511283) (lf 101165136543766) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1279072875734867988) (lf 1135014321366990912) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1441187619047669808) (lf 136351522422836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547)) (node (lf 1148555360443678910) (lf 9076689904751377694788) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15637815461) (lf 1135023665269669972) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 139651667968076) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 101164197019656) (lf 15638257865) (lf 15638257865)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 132503030849709) (lf 105564659515436) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416725) (lf 698139315632504846) (lf 16443416725) (lf 16443416725)) (node (lf 132507192107185) (lf 107761669537806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436219405) (lf 963877534318641198) (lf 5436219405) (lf 5436219405)) (node (lf 16711688377) (lf 123156980039726) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 1130534359494672422) (lf 6241755165) (lf 6241755165)) (node (lf 16712130775) (lf 8560118002699601379364) (lf 16712130775) (lf 16712130775))) (node (node (lf 319523) (lf 1135017065582231619) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 9298059838636526469184) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 129755660517446) (lf 3408145) (lf 3408145))) (node (node (lf 7181017131) (lf 1135030262339436640) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 9372081008709192351820) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375437))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 1130537656418992142) (lf 14430036119) (lf 14430036119)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 954862082686738484) (lf 46732801187861) (lf 46732801187861)) (node (lf 1400987) (lf 9150666020136072118318) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 1130537658700693552) (lf 778327) (lf 778327)) (node (lf 1693419988130267192) (lf 8707800042780114944038) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 12148056197) (lf 1135019264605519939) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504384708614) (lf 9372026958916594040896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 6789032397843495747592) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 135256305746036) (lf 3473695) (lf 3473695))) (node (node (lf 90673421238059478307651596) (lf 1144052856904466556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 136355548954736) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 7674593209172499939340) (lf 130307900154029) (lf 130307900154029)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 792718755695558664) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 6051207674188580175886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 878297596391964716) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508055) (lf 7379508373079091216430) (lf 12416508055) (lf 12416508055)) (node (lf 761939) (lf 882790749182656534) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 108861583835156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3825393673) (lf 12885450816) (lf 3825393673) (lf 3825393673)) (node (lf 1040447) (lf 9371846808334429126708) (lf 1040447) (lf 1040447)) (node (lf 876647) (lf 1071964473856475204) (lf 876647) (lf 876647)) (node (lf 14020088513050675216444) (lf 8707746009480191049784) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11879637157) (lf 17046986878) (lf 11879637157) (lf 11879637157)) (node (lf 12101532526851584983048) (lf 8855401035659521736776) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 7231862342004387381256) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622125) (lf 9297942734051098345516) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 1130504670935449612) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 91268994875406) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95667109314694) (lf 1144021519279570988) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524816023605) (lf 9298059828740921819182) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 1130500274633703462) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 108861718052886) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 990878240020267148) (lf 918844288233209928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526449) (lf 9150548929844295155764) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 13288824902) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 8781587035567761784900) (lf 3195139) (lf 3195139))) (node (node (lf 12416589961) (lf 1008923970718318659) (lf 12416589961) (lf 12416589961)) (node (lf 15638077641) (lf 9298113888429124780108) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 9002893888271801679880) (lf 136905372803273) (lf 136905372803273)) (lf 3227973))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 12953460909) (lf 7822320301741961707564) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 1130494775464869902) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 114358739402766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023082331226120) (lf 1116988376039227438) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 516147) (lf 139649654702126) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1130504673351368752) (lf 15101304989) (lf 15101304989)) (node (lf 17114783975) (lf 8560181053094384680996) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 1144024269602144328) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 9150503900445091135552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1130537662727225452) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 127557308317776) (lf 3375385) (lf 3375385))) (node (node (lf 11745452171) (lf 1117024662070427760) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 136353669906516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 6493893502061884063756) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 13490004103) (lf 900827138327379996) (lf 13490004103) (lf 13490004103)) (node (lf 64324987297813) (lf 136350985551916) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255893) (lf 1130493676355878932) (lf 15101255893) (lf 15101255893)) (node (lf 68727597867093) (lf 7305703368091958116372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670533) (lf 963877534721294388) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 9372080992216517935150) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 882806692436803640) (lf 17114587351) (lf 17114587351)) (node (lf 16712130793) (lf 7305739412282139934768) (lf 16712130793) (lf 16712130793))) (node (node (lf 125906229502117) (lf 14228676692) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 7822338331533634011208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751)) (lf 3195173)) (node (node (lf 130303739125901) (lf 8855211860285916020764) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 7674674273965792755724) (lf 139104396091597) (lf 139104396091597)) (lf 3440987))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 792728653582860428) (lf 7527082315773431414812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 8855446079352376918102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 7674737324360576057356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 954852741669879836) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 9150548925446248644652) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711868617) (lf 882790749048438804) (lf 16711868617) (lf 16711868617)) (node (lf 112434676557187077582389300) (lf 7674674278363839266836) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 954862087049461892) (lf 1116991671687995444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 9150449850652492824628) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 1130533261190987832) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712016057) (lf 9002902917461288992816) (lf 16712016057) (lf 16712016057))) (node (node (lf 1324114368627269666) (lf 15033172035) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 78074452492296) (lf 16040927463) (lf 16040927463)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 138548935098396) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329734856) (lf 936833943771676680) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192058031) (lf 6789140487533087719438) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918820095354028164) (lf 918841537910636588) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16577355927) (lf 7527136368864564609070) (lf 16577355927) (lf 16577355927)) (node (lf 12765696389844770111562) (lf 1130531059885998102) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513108) (lf 8560027923010472411158) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 153935386148872) (lf 963875879145463872) (lf 153935386148872) (lf 153935386148872)) (node (lf 2089151) (lf 8855355988668131672116) (lf 2089151) (lf 2089151)) (node (lf 1892581) (lf 13154345028) (lf 1892581) (lf 1892581)) (node (lf 139105000063196) (lf 114361557975096) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11879637129) (lf 1008922871206674499) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 9372026963314640552008) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 7674638242969750470664) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 7583703087) (lf 7896017206044386557996) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509764628) (lf 1130517865075179532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129722695729) (lf 96766553096206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288457229) (lf 11677319203) (lf 3288457229) (lf 3288457229)) (node (lf 16711622837) (lf 8265060175009817395246) (lf 16711622837) (lf 16711622837)) (node (lf 6510321741) (lf 1130512369261789222) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 130851950936086) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15101075613) (lf 954873077803057219) (lf 15101075613) (lf 15101075613)) (node (lf 680003) (lf 9372080995515052818484) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1071971070926241872) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 130855037943876) (lf 3416479) (lf 3416479))) (node (node (lf 1044936280432230564) (lf 1135024764781297750) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15772262603) (lf 8855446073854818779212) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 9298059827641410191404) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1130504671069667342) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1085498367650955440) (lf 6493929535256949604372) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 864790095440904244) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 9371900848231422787630) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 936845489918836784) (lf 14832738461) (lf 14832738461)) (node (lf 66528440393833) (lf 96768163708966) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773348927599370608674) (lf 963882476215304259) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 16846274670) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 135253889826896) (lf 3440925) (lf 3440925))) (node (node (lf 26941055082509) (lf 1144046255204073539) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 136353804124246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630988) (lf 6789068428839538032652) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 1062946280693858444) (lf 109961632350236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448841) (lf 9298240000213807661152) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 8781587004781436207116) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5167489029) (lf 1080953531236483100) (lf 5167489029) (lf 5167489029)) (node (lf 1098979476296319124) (lf 9298167914032467279916) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950537) (lf 1130533258775068692) (lf 16711950537) (lf 16711950537)) (node (lf 139104664576213) (lf 7674728321559367811092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 188423) (lf 1135014320561684532) (lf 188423) (lf 188423)) (node (lf 8389107741) (lf 109963242962996) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 16845832248) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 8781587024572645507120) (lf 2072827) (lf 2072827))) (node (node (lf 11745419399) (lf 16643981347) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 136352864600136) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8559955857719852957704) (lf 16577847527) (lf 16577847527)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 7379481350381815316524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898653896) (lf 10402988040) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788374758) (lf 8781388847497343172622) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 918828892453707908) (lf 963864884029186092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1107989974287270054) (lf 7527172397661583638574) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810587) (lf 16845553686) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 96767089967126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 117659824472116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637733513) (lf 1117009266760155220) (lf 15637733513) (lf 15637733513)) (node (lf 13490512009) (lf 131955086458956) (lf 13490512009) (lf 13490512009)) (node (lf 16175145191) (lf 7674674271766769500168) (lf 16175145191) (lf 16175145191)) (lf 3440961))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 7583834161) (lf 9297969755648862617644) (lf 7583834161) (lf 7583834161)) (node (lf 14832803989) (lf 1130538755796418572) (lf 14832803989) (lf 14832803989)) (node (lf 13577312604388730732592) (lf 9076626824669780443150) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219407) (lf 954858784151855150) (lf 5436219407) (lf 5436219407)) (node (lf 12953526453) (lf 9371864819434403758126) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1130531060959739942) (lf 8389369941) (lf 8389369941)) (node (lf 17114800375) (lf 8560081973902582349860) (lf 17114800375) (lf 17114800375))) (node (node (lf 1835200) (lf 1080973874818842696) (lf 1835200) (lf 1835200)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 13959913552) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 9002947965552190685254) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432214152) (lf 1144031961552699459) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535388921925) (lf 9372026965513663807564) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 9002947931467330224136) (lf 15906726059) (lf 15906726059)) (lf 3408201))) (node (node (node (lf 13355835527) (lf 774704902311346204) (lf 13355835527) (lf 13355835527)) (node (lf 1466515) (lf 8265060173910305767468) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 1044920335231418382) (lf 14967038151) (lf 14967038151)) (node (lf 16577896691) (lf 9002686729286012026900) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 918833290969448500) (lf 3557007381) (lf 3557007381)) (node (lf 1466539) (lf 8855446057362144362542) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1130533260654116912) (lf 8523620447) (lf 8523620447)) (node (lf 1693419988264583272) (lf 107763280150566) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12148121765) (lf 1080976073842098252) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 16846340214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359007) (lf 134156257230956) (lf 3359007) (lf 3359007))) (node (node (lf 90671650296583557193433100) (lf 1144050653250650179) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886871693) (lf 136354475212896) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 82472767504396) (lf 132507057873069) (lf 132507057873069)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 7896125283639350624284) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223433) (lf 9372081028500401651824) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 6051198666989325418510) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1135014318951071772) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577405107) (lf 9298276000423524368428) (lf 16577405107) (lf 16577405107)) (node (lf 136354475983048) (lf 10403086356) (lf 136354475983048) (lf 136354475983048)) (node (lf 139104933028053) (lf 7674737328758622568468) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117657878806662) (lf 900827140743299136) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523358271) (lf 8855337974269622157364) (lf 8523358271) (lf 8523358271)) (node (lf 1843409) (lf 1130517868833275972) (lf 1843409) (lf 1843409)) (node (lf 2072701) (lf 134152230699056) (lf 2072701) (lf 2072701))) (node (node (lf 15503515783) (lf 16912769148) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 7895990184446622285868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 1130485979237498892) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788341934) (lf 6494001589552452780046) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 385039) (lf 1135001672419401772) (lf 385039) (lf 385039)) (node (lf 1107989973884518550) (lf 8265042160611307880494) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715)) (node (lf 66528440377431) (lf 7674728322658879438870) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1279072875734867980) (lf 1144019869408149568) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1441187618913452080) (lf 139650057355316) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 1148555360443547838) (lf 108864805060676) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12416491657) (lf 1135023662652096579) (lf 12416491657) (lf 12416491657)) (node (lf 15638012101) (lf 7896161338824648720460) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 12953460911) (lf 7896071249239915102252) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 9076689875064563744782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219401) (lf 1008901984982138926) (lf 5436219401) (lf 5436219401)) (node (lf 516157) (lf 131953073193006) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1130537658029604902) (lf 8389369885) (lf 8389369885)) (node (lf 17114783987) (lf 7305793448880598712356) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 112163071557696) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 1130538761970434152) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 134153707094086) (lf 3457297) (lf 3457297))) (node (node (lf 11745468587) (lf 1135030259721961539) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 117661971955796) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 130851011411976) (lf 1941613) (lf 1941613)) (lf 3391821))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650839) (lf 10403037198) (lf 16577650839) (lf 16577650839)) (node (lf 9224480056519836713138) (lf 9002749779680795328532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 954870335466537012) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2056363) (lf 9298239972726016966702) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 1130538758212337712) (lf 1040479) (lf 1040479)) (node (lf 136905775554793) (lf 114360350015526) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15369412773) (lf 1135019269370642508) (lf 15369412773) (lf 15369412773)) (node (lf 127008023044231) (lf 9298276011418640646208) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 7674476113383164837896) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 90673421238059478307602444) (lf 6420241642551826022428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 138554572243056) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 7674638245168773726220) (lf 139104396091621) (lf 139104396091621)) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 116558702215196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085556937) (lf 882790748243132424) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995246) (lf 6493929531958414721038) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093893) (lf 864785697394393132) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577405095) (lf 7527082325669036064814) (lf 16577405095) (lf 16577405095)) (node (lf 761931) (lf 1130511268676403222) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 8560226080294565445652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825377289) (lf 13087801408) (lf 3825377289) (lf 3825377289)) (node (lf 1581247) (lf 112162266251316) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1130534361507938372) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 107764488110136) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416508069) (lf 17046683715) (lf 12416508069) (lf 12416508069)) (node (lf 12101532530700077006856) (lf 9298122893429356281928) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642341) (lf 7305649318299359805448) (lf 66528037642341) (lf 66528037642341)) (lf 3506479))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 7674638246268285353998) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11678113930) (lf 810743601377476654) (lf 11678113930) (lf 11678113930)) (node (lf 8120639541) (lf 9371846805035894243374) (lf 8120639541) (lf 8120639541)) (node (lf 1663131) (lf 1130504672680280102) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519593046) (lf 8560226081394077073430) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 157234323701774) (lf 13422362659) (lf 157234323701774) (lf 157234323701774)) (node (lf 106115624272048) (lf 9371909858729212428340) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 13288562758) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847))) (node (node (lf 15637881009) (lf 1008923977362178134) (lf 15637881009) (lf 15637881009)) (node (lf 14027399305) (lf 9371900864724097204300) (lf 14027399305) (lf 14027399305)) (node (lf 16712081641) (lf 107761266884616) (lf 16712081641) (lf 16712081641)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672326) (lf 792718756098211854) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507057856689) (lf 127552879132686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023082331209736) (lf 1116999921649516590) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 516139) (lf 8265096203806836424750) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 882802294390292528) (lf 14832804045) (lf 14832804045)) (node (lf 17114783959) (lf 108862657576996) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400995) (lf 13690830915) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 9298077853035035983936) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 15838961772) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 8781713142954398154832) (lf 3424537) (lf 3424537))) (node (node (lf 15772016811) (lf 1135039058432458864) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 138552693194836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 6789041407241773760524) (lf 68727060930605) (lf 68727060930605)) (lf 3539277))) (node (node (node (lf 109960357789828) (lf 918820090991370268) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 1130494775867523092) (lf 14430150857) (lf 14430150857)) (node (lf 68727597867061) (lf 7674638249566820237332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117110136348821) (lf 1008905283517022260) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 7379562419573154644020) (lf 4362575917) (lf 4362575917)) (node (lf 139653010940118) (lf 1130511270958104632) (lf 139653010940118) (lf 139653010940118)) (node (lf 16712130745) (lf 101166881374256) (lf 16712130745) (lf 16712130745))) (node (node (lf 125906229436549) (lf 14362001443) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 7896125307828606435400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 6789041405042750504968) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 97318390243469) (lf 9371720694350722990108) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 139654889193596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 8707691942095406694412) (lf 139104396091565) (lf 139104396091565)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p26815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab286dc5c70bd1436609c8148a137162c1a5909a889f14542278498a1370eb484d50d78686160485e90afa15e1f2286ac3fb06d10fe61fc83ed09810e962af83a4855304e402180a6854b0a9415482faa1a71ea4421503f90a6205429247c1a07e183a3a1c7430f8143060aa8053218143462e5860e874b0e942e250cf868200b41ad50cd8b9618ca865c6510b0e18ca85dc34921754326852860aa18f1d643b850c583be0bea861c1552183160c0c550bf8b160d2c1d6837ca177012c85d50bd82aa16140c550bb876e0daa85cc215031102be09c8043015d2096412878ea16f001c00b856908a20daa85ac139000e004c2298102a1671eec3e350b188aa0a1c08350af900a1e32238c5470b4d11b6238846d098142b62d390aba0c642a63e2881ea14f085c0c450a58a721a9a7f4c0751fd1428e2b4845120993de61a48f78a0e3010c09c9070904b1ea441285a2a1430cf40a445818b0211741b942b58b2a01a41bf42b385660b9c15a509f807641ca81ec1532079425e0aa9096a13b05540c590570b51426e23a837ea133001c08b50978af201740c5437986960de284ac06f06f9424e7be8142a12311cc1bc46b1895a12a419387368d571b3c80946158d6214ac35546118c2a14a4308508f883e1364203508d8e16134c04a90310bca07d4845c85d0f2f20e43cb4b738cfe1a045b950898aee169a843c56d0301421633786a8a10715a4354508185360a5c17d507f812a383283ec325055941ee071811682d3054c01881ed02d141e60718106a0ef03fc1475075810602e2839c08301510f9e19083e6a0e3020c053506f825a04a4053506d810602ea835c15f03b2008a834c2110c65419e00a8542a0cb1614831c34306e141861a1806106e520ee417883aa0bf09a417d505d8096040a82dc15d0b26150a82cc5a50312415e31b881e8fc31f143f0505583ae08ba829cd0b04ee324a828c441209f216c3f4c8490fd141361a483b900820daa825c5430e2619d42604857876e17120b6c1531f9605b23a3c8570e8e2024283504990b6211e37887498e92211a6f4c3030e350d661a0835890a300c401c8de88f8b21443e2504782a605a238dc70b0e354116032807ea087161c2e246718e2619c2820c3410a960e441ac503f83f60bea338c671098140f613b854d006a05aa81dc6a30e4902be0718102815702ac00480aea073137c1af83fea06f1c4427e86df0e6d40d639a829f046d1b1e19187110d8e1cda803c313200d40ce34f868f0a8540c618685e50e3d40be40788110f651c9e388832309f61cdc2c784db0e4e172c084502d89f640aa1f3c1d704a608d21f0c3e1093e0f9a7c5c4d30bba3e2a815c71106461ce2814c4f502220504813c463204b3f3c3b9502389ca1c9a084c70f0e4a1c9c33785630a850416082800b0211408602583668e7f006400980ba8e7b001439f873ca03f17441e5438180e60e0280ec5090e5e406e7bd88068ebf21243af4381869611e42ca8380a0330ca439d50178c8615cc2d450158a9a05a27fbc34b1fed404e1938734845711542494089811208ac05c5011822e006405d500f84e20bea806c4df0805402e13482aea013012c083500786060cca802c851103d04f6094813c8e771c4439d437b86960dea801c34902b6013401150018aca0fdc1b2483d9ffe169a3a1c743107931ce6398c7109813ffe3be88209ffb15b402683689ff720143e0477d90a61df21bdc47507520dea7fcc58b1fe13fde23a83a906fd3fd607282fa8f0b038c0248289020d1d163a2878493fb024c04a89fc9fa3022c05d476f9fa21dba7f9c34b06f53fc61a5837c9fdf16442cc82309fd30d2c7f44fed9f8e317a7f3cfe70edd3fae30b82348ea31d443b747198e161c627f4c59906f93f9e43288069fcb04bc0a54fe386960e027f0cfd30a113f7e1a5859907013f563008fd48eb720bc3ad4827907e209a7eec66f0d4d3f6e26c83fe9fb3136c7ebc70f0e4d1eee42987ba8fdf21943f74fd5884210023c9c8590f251d463a888070a113f4e7c488089fa3219442a47f590221fd27e7c7490fe53f3612b833e9f971f0440287828e6b1c4439a4fc98f76214c4104fc7825a02ea7e2c67f06121c727e1c5cb0c1920ce419864c9f83075c1184fbf8b1217127dec1d70c0e05cc1044fbb8a6614e43174fb98a4e14a43174863866e217a41bc08d0bae3eca419c86310ca20ca3a5c74b106d3e5e1858f969f570c1c7d54fb7856e0bbc11c4fb582be058417d4fb383ae082a7d8c78710a21ee27d7c24f0492298a7d6c70f0c121ca27c6c70b1f193eae38584d70cfe1c727d4cf8f06613e9e3a5875701b51d963d6875990b21d923a6c74d0eb13e960b782069f4709fc3d687a190b21e827d0c34d069e13027cfc43308893e7621984629f37093c1994f998bbe07d27cbc4d70bbe1c7a7cac2691f27075c17d4f9189ae04d27c7cf890f593e3626b871c9ef315a41b547b58ef618de42887868c6b3de419a40c18c6a14c431b40bf817e0044060474f8e9e1ed23cec8390f391e6643287989f17193438f88351f13216442b4f87849e0c541998f85828a3e0e3d58f8190ca1dba7bfc1451efb21ac3bbc8110eed3dee43288629ef3218c43287aa8ed70b7c0fa43378e9a1daa19ac33705ae0cd27bbc4cb060204d2286c3c707f9142e286849b0a15) (q (ReplayFast.packedGroup 6 0xac2889c77d10421692885c7c30e8a05aa86dc0610b0a429a86bc139029542b603190dca07715648238fcb06b50df6034837ca06300640834407845202f2200c4010956101a76cc63721793b3e2c28061042e40c270bced91c2d3b362bb90aa9c631f1483143b18d16150a15ace35076206bc15a41fd83fa38be2e7903a9c570c7c19f4e258a0e1d0440442b59dc20ad41c18e251c620ee4771805b0aee418c3e2881f1c56192c7174ecb84d20a2a712ce311dc238940678ecc83bf077c2a14e31834e0ec2717cecf1d9615dc8318e2f0f8a38c222bc45706d942a62bb854b215942362e9903b810a07827ddc58f1f753dde280814c9dbb0f548204edb864e0bea76bc50102953b5626d87289da714040a74ec98aca182a753c7591eed3a96032907a9ceb16447f14e278a96442a1d8c2b50706389c1d881c11d9238d47688edf1c67016481d4e31903e4462717c64b1da138b609c81049c4f38d415a83831c4a3b2473a80591c4e43e2715d1191db5389e3c687c920ca3b7a712c3af056938762a486ed0b4d385e019908c9be315541ad473d88a60daa15ad1211d520ad40888b88856b3b8439e82b51c4a019c80a81af22250ad6890873d1c3a3b8415a8ea71c5642ec70b81c30236389a15ad1131c5a435c03482b51daa15e48518e331c5e38c437386410a92209641290968e7b1cf40d78df08e7b3b247e291211d52015c39e8ede9be33f147708df1037a033c86d4e758af2161476e4df19dc23f1476b8041224201fc0648df11da63a9476b90b5023639d26f9c269051937c66f9838b1be11cf62c290bd0f1a1f2408883748def0104337c06900fd16ae83190a9010116a62c486f70cdd02062d585190b5100be070802f01021cf2892c4571ef13f160348ff29f7b1bac7de4ea780d23f12752cea707163a927dbc3251f6d448e17782b6a2430194822800b022d38ae71583851c513b667e491189daf3b6476e83911dad447e04383ed203d44767c08142a23715dc83150f580b243d288cc54b0b493b562c8837e9da73b541c58ed2a22738b41c58e2aa2031b9c2d150db9d9a0e2c76750d79c5a0e4471450afa0ca427685790bca11b0f5c8204ed987160e1476c5031a062419282cc5490dda16aa821c56506d140ee8328585042a40c27ddcfbb0dc540d67dc9042a0631f2c3c781889ceb39d41c58e72a02b16641bf4fc58b160dfa3e0c5630f813ef62bc909c9f171c2c7c54f99864e40d27cbc043222521962bc905890a7151c42948598af2440242bc30d211921261868f9890830d2488c48398c7e436a143c705050d20be03090d68b030d0c2c0481d82a6405240dc70b20612066387903a8e4f1c9c81648178abe215a390c70b0e41059e0a9816682cb054c0b2416b82a605aa1aec34106b906160aa818486e70d0c1b9418982aa06220c3c155030d1cc638687308e5b1c34396481184a23ef2407c70b1f2d1ede3858fc48e3b1c2c38e437586860dd238fc70b0e3d1cbe386872e8ef31edc3bc476d8f6e1db23d3c8110f4d2016408880e8fbb20443ee476190221d821e2c8050789001640280048f9320143e447db90721f6a3e8c8390fa11d5e41c87568f4721243d1474190b21d02172c85905c91f5e42c87d68fa721943e94803905e2102292c81d0a49200640d85248fff206429247fd902e1492253c803094d1fee3fe84a68ff31ffc25347d38ff2129a3d3c801094d1d063fd84a6878b1f4c1e242e58f4e0b92002c741000943a602d90e8a17b018485e42b586960ad284ac34b2129421e0ad908682d3154c0b4506580c24192428c03510a1407e1a6901ea0471c3c8115021869240821bdc07306f540061a490009fef01cc7fb408980da0222075c12b01d519de389867683c3057c0f047338e221cca39bc7110e6d1ce6388873887970d341e5418182b606021b3c34906cd0db61a4836c8bab1c542ea47258e1e1c92391c70f0e450dfe1a5837e88770d3c21d47298e1e1ca27c6c30f1f190da61a4836886cb0d241b244798b2a11e281bc327206d3ff61a48ffc9f5b13947d6511987e60da288bc2ef05d20aba87fc63b0c5d062e2bc815521fe062a88ac0691fe1444e09c810122230064052510f80d244362c88ff0a21715d487f9096a1ab0ebc1a58473056940162e5860a8f0f15dc3c3900521113e562b290d48f530c947ca478f8f521e3a3c3c1550f0e062a884c03d20890a5614a82faa20f018c03f505982aa085c3219058a20b415c2d251038b1e172c2a1437186861e3c3d487cb06e1440637590c321ff415c2d3501180ca404287ed0a90b4942462ca90908fcf21643f350fb82aa08740c4435b86820d6a876c70521d943e60aa818aa14f055485350f788a612523f9c45f094e1fcc42487fca1eb15e485c50f380de3f8a84dc54b0ae6190c2d24fdf80ea3f7a429c6470b4920ae039909a88f30d2c039847906fd205630f85251056214c40a501d89de4072878c31f056143be097883f86560522416c83f1059436e0f5855107b6436a876c451092942ee2af845321751e9643287a505c90e962c583a4a173055485c50eb8146040a337c66f0dc543a62be9062a1cf14e431950e5807a01fa1bec34b0b160ec41be50d38d86434c3c750e38daa0aca870c45509310dae1a4836aa1bf14a431950dd807601fa86ac349008e4352143c28708aa) (ReplayFast.packedGroup 6 0x78c65b909b1ffe207293ed06f24f70fd41fd8d14a4f30094016802b19be32c41fd8205015949de0038fc6a4eb042425a82eb0e6d49ce2a58358a46b1b7c23d43a1874248d2938c5cb0b22194c319526f9fc21c7a935c65524d549a6094812d24d149b63208b8ca4d7164c11390cca4d3080c052526787ea41ba932c65f0ab6183a850c1292141498e2c78632a47f15a491f52618f6a411a92fc04707e641ba92ec2f5025204b405380ab008a082292dc38920c54966095812d02ba01d40115257897e04a4257812d0156029402383fca4ab13dc0a252538a8e1692917cce71a8e429c664522389ae0c3c38f521f9f060cc2619cc6f071631aa60dc4d70e3d306660d8c19018a03246134c19983203346224c1b983630cc0698c6c987704a40a44c1d98763074911921f1831488e61d8c1d025203540689223184d30ee60e922b00c6489461d8c3301aa31b261dc0c7019e311260ed22b1876307462f80c9244a339a60ec063245e3072928c0390ab2494c8b5522b8252052c28b9250876b159402083b52455494e7e58358a3e303cc8f850cb8b96432a928d25119f23f1c92980cf1865494e92880d519f1030e17a82eb018549466228cf9018e3f1c636524f9f8e31ca926c1290299492e3458724a47f0ecc91f40c38462030a61fc027005a30fa924c1290295491e163828ea48b1ed40c4520b8092482a921d243072a0e5c68a5243984e0e4460f5241a21a344291fc45106c948ce7e38c58993b321c9198119193948f60308864a47701541b952398b96416a91bc33f029148d62b2922aa46704ac23a8116a463152c2a68cdf009a32c2917c12901a6488c673522d8aca0ecc915c3f106d148a62988612a44f156c32e83bd0b8927e64fc809314b144361d4910c98470e1461152258252488e28b814aa443157438085c4a43f0344628516387b60e541ac4cc598d6458c662482990523fec1ac4cfd993a0a7467e42d989e20b6290ec053214d030e09680c2a4370c541985219a4320f641ea8c3ea43331141ed8d14a42f3f1c1175113a226207290ac111028120662708818a427025c09b45ed8bda17e42a1521189d21c947eb868b240d483e0af815d045d48362659188a4170a248f5520986920d341fe52078bee17ac2a152058d221a842a152038a66149c35652019fce142a8ffc569224a0dac04f813c85b305140fbcfe70a0d07ce0fb82d903e547ce12c91f2a3fb0c2c04881369b933ce46e483891e9147ee1c983911ba547e67a08dbf072e3d0a8fbc4e323eb1a5c39251f3831a08ca3d3c70b0f4d47c626786850e42413c7cf51ef89d23f5a8f6c18d0389479e17f823d23cd47ae2b58180879f12941e78442a3d30ca411bc6cd09fa1cda119c23705d208ca40dc4c71fc2206a8f3c1d303e947960c682b2a3b718a48ed47a78f4e1c7a8f1c18d23c3445c11851df8e9e129a8eec4fb23b70ca439c51d98cfe1a045cc51d78f32087a8eac4c90f6d03ae21c80eaa3a711e480a82aea36f46dc42d51d18c3a473e18e84f70e5d47363a5864ea39702340f7519181da46428acc56322b2183a8e4c4d30e3d471e33a843aa2ff1bc48bf872c9fd702c47f5479f8f3e08828e2c6cf0e6d470e386870b17511e7e3bb879ea38315ac2b387288483074c12081f4a37f179426987208f2b134c40d432f85fe46ec3d6832f05be0b740fa827f0f461e528ddc7930f4246ea8dec5bf039d46ee0fa82e304fd46e634c8724a36f1fa422251b5800a20022f7c5fb0bde150a8d9c317232b13cc8ca51b1862e1cb28d7c861230146b618486850e392136402884ca337136c27d83271fae1cdc39c85f3233546ae0b7828aa353187439751a784d20a3a8d2c56506d51e9e3d3885ea3471acc08582b2a3433e3c38f519f89b61c923eec7dd07b9467626d918ca337163c08451999ef61cba8cbc76d0fd9213e3a7884ea32b1aec396519382de0a328c8c679051d3e2e20a8f8aa31f19f433f8b10a31b17fc7eb483390661cba1f1c7d707c53dfe18e8f7f0e59462e2ca8378a31303bc09a51879f121eda8c2c2ef0411460e267867d0e39128e25183e2a30319f47c6517f8e9221a28bec7e90881112e22584c0a2f70f7c3ed87688feb1fd443547dd8fba217a8bcc85b0e921bd28bbc3cb098145d622a8614a2e7042c35982b0a2e30634117516f80e63fca8b6c7570ee90a561928295047145ae2ac8030a2d316140c45167a0be1ab28a6d14d05f545960358116a2c708b40615157882a455a8b0c4fb0e6d457e037910c9be310fc6f8437186e243e28aec56d076621028adc27302d5456629c86aca1cf14cc873515786b242cc832446f8ada11ba7f1c4751fc5455602383668e7b0e8c39e51538a9a00c28a8c56d009a0db280fc087203d453e0f082faa29b174c0f0514b8a9a15cc3219113006111be026836a88d711bc23584c0a2930e8442050fd8ae6190487e51478a2e109a892c04b2249210602388408ff31f6c3fc50a78afe429a8a0c279228145160398ff8a28715641ac43ab8b160eaa8a0c55702d544fe1e385d4a27b09a4158513b80d641b21d5c3ab212944e6325838b0b4944de1c28e32a26b01643da90b8a267116c28b8496a1fb43f4831513186b23f242d240318062079c823512f80ba43e2896c4751f8944ae3f487faa25300e41c3816b1ffe4222893c269064a))) (q (q (ReplayFast.packedGroup 6 0xbbc0b7820898d746148c94c698606460a3aac4d7026d128e26a809301b61d4c3aa8f810fae128c0a24c5f8c12408a62cc093026d315e19486290e693156022820503010fde1f583f7098130fe2b19238986b0ca405f44578096115a3e1c12b025a1f0a619c5cb18571644317465d8ac6432225dc5750dce169a25ac27d02d512be03090fc82ab1eec93940c3a16e3fc2050d105031100be1f8860a805315640614025986a009403483af095d009661a80a1095e489401280a100c600a40178d2b019e31aa017c06318ee028401292250052019c032804f096a357c094812d005e30740678f95014a029c62a8d1503c60f34770854b018500be1a18d5f070e0e2c68a8cc9194615948268f9502aa43d42298c450f1200bc646402985d6019c17a8063045e338c6738c5f071602dc5584025a44a00a46978025185633ac0508d43095e018c25d80cf186512be86e922a814300a41c180a1186a0ee41df84b5095e33ac6978d4309763f1c0678c6e8977019c0318ccd1c6631ba25ac007007648aa257c4af1abe04a40968c5718d912be63683831abe0bd409484b505d612ec09680a5014e078c1e685f50cba30fc027806700c60194257822f24c611ec15a854d018634446608e3318d130fe094812d014e0f3405281e318b2152c0618fc7187d31667e38c58818700e4061465d9962337c01c865c8143009461780a118db01f491540a19abe00ec0504c5b8b0a018431b9069031112be2578d5f025204b4052820518b512be25f84b5095e12ec6698d1d1a8e34d489b8c7298b730fc62c822d0ef618dc853922f019e316a62ccd15019e31a261fcee1019e316261ac025185d08b601c8559208d0286094812d014a014630080a68053009461782eb0252070c91b40259abe00a40128383244a32047ca8c1c804b00a41c18025228a0d2c050925905d600a41c182f121220ada014c0a10052331460e4029805234f460e805120da31b467c405199f201bc6364029804a08b4013802900a230fc85d8c3480a3357c050822d005600b46388051196931c66af80a118ab04a40968c56845b02846af8c1d24ce08b460e8cf918aa31b4631c06d20d9315617a82eb046202fc636422d983a33e46af80250ab6172c3288c550c1618341fa820518c6357c1fa85870ca2172c319821118e208b4636c0d718d931c66af83f5079a015406b8cc924f645a47d8914298c7035c7704c559abe30740508129025a029c30480a48e8b005c833465d9abe04a409680a7014a0f340f1820519621564061c3591f96411a050ccf9004a028406181ad0cba047c003922b0086315232ec0cb18c5030e003906d2455028632e80072456357c012855b0142001c06180cb18b519763a280072456357c012855b0cba31c4050c5cb0ca2161c05085cb001a003c25792750c5d31c60c180070186032c6358ecf18e11976003922b008e0e0c32e8c8199020e241c98d2a990334441c68d148cbb19741fa84288143182c050860c8e8b009400390be804b01dc6af8c1d004a0e0c7ca8745071e0e549218d11198a001c0218c9c8f87056c0228022804b00943a2cc1d19d61d1400380cb20da31ba3a2cd5f01ae499c6a1405187f641ba012c051004a30743e18c810e8a33c4640834b06de496402392411a291d1660e80250f860d2c6439259008e010c0228cdf1a3a190c3a24c87983a009402887c31902357c095812d19fa400c6438ee11a8e339c664854d196d33f67e38cdf019631a2643c565229132066af927b000e41ba3e1c051004a30746af87c3000e01bc9338c808f87321c02880250f8633c667e8cf11f8e31b2678cd5f05ea0bac6784cfd9abe0bd41758ce719e3485c93847c3990e152c0288c1d00ee1f0c6738cc5008a0722662d2671abd1f0e7e380cb18b61f0c65bc05310c9321e012834b183a496402280770252073c16481489903339c636c0cb18d9315664080cb18a91f0e25f84b5095e12ec9274745996a321c2a68d1d0ae61694410877d207a046467e405180a2001c06b80cd1fd901460288c1d0e8a357c094812d01ae02948898fcb24611d168378c1c80a330746af80d71c61009660e8cb719e20144012802d01ae49f46af40519abe04a4096805101ae029c93380a5198a078c10287c30e8a3b82662c3cd24e649ea62bc205014901466af80070086315c93683cd00a21eec93980d724f5315e0228043000e078c028877d103a032c919405180a204ac3e380cb198a15dc1b9845b1f8e045c62a811918ad33167e38c6a80a304b402a805300a23312936c1290155497e079816a99e333c46715231879a0fd41fd8ce72082337a889cd5f03c6081440e8cb09c6304a4096927899e301546af8129025a49e46af8129025a33c40539267014a0f341fd8ce703c6081466f904119621f0c3a2c745103933c62bb8129008a32c4889804719be48c42bb83cd06b238c43dc4cb7983a01dc6af8cb719c633c402a926d004a497a936ccf1025204b40539267014a0fec67383c30c0249b292fc5771abe04a40229231196243f467383f5222702ac0f1881d1c621dea65bcd5f097e12d425784bb0196035c65b911318e6351c93b9266a22715dc6af81290c86497c93d906f01560094023804503c632d42a69112a4bf15dc02a90ab213532de6af81291a6a34ac1fa926724be02ac01280451a22) (ReplayFast.packedGroup 6 0x8842ef82410e420234267916917b10886191833f0476074c05b87990fca0c641868ac70ee21dd48e5879d01da03fc1108c010c2e133c8158f9f09fa301a563d11d206e301a42ec30d02960c8c19f823b0cf22bbc2ef91a910b621743f4879718220b7c69581f5158e023481b84e722d204f4574923315bd30468d488551f02321c81b8ae89523435c96b8a390cf22a4411f81d3063202dc18f8c111826303c3cfc79f2311304605b831921ae28e40e9823f0cf209a487887710eea3e243ce821f03060abc35991d71efe30428ebc30d0cf24b2a878c30d016e074c11f9189028a04fc608849b0216177c95287210306475c42a4a9195e22bcc577830d09ee0c742ef871b10aa3e047bd814319c6042c35990f094732a4451c52d9861a460a53cd0d714f148ce0769232a35b46b417d52d784c638aa96ac86b0eee321a969d24303e940660c182ae8f370c64191870b061a074c3cc902b0f22185c92d822102c61e6c80c828ca5a30c5c19952cf9f1e0cca223c4d101e2111a966c41901bd4a8e03d8a60a53f1684327508781e24a8a695c30d1a56422c843479986323e043cc8145044213ac94f50f184d243c2965c5df0e352a4654892a115194b26191833ea58f16fc3344d7f81a635fa962c5ff23dd4b0e3b28330a58310cc64ec4f519394afe0eb825104114ae626892b8a57b014c87c52bb89a20c0495cc0f102694ade0318067045d435e0a7825d059e0cfc0b782cf04ba435a95ad1ef02954ace0788f9ea5630c84129833ea55f14d429d862ea55b003c0108102a55713dc18e8269055e4a9493cc6b3021649e2251c4150945472604981329f230c3c62c46c9a3921dca21bc30f1f2109b621b86c90d1a09b2849c31d09ee424c8e752a9870e37027bec31d1ef94a9e167833ea54b09a415652758232326271fcda91d0604647574ddd861e135c93a405180a2081a6becd7d1bba034c71f4d739afa35cc0648da6a033099c1724e01a0323802951c30f1f2246be3b691aea5430c6494b428185020bea0bdc17b01f60a2a94fc6170e714a76190833e9efb075c1178fc10162185c7be925498d705f463550d785ce0ba414590d71f494a6e1c185a6a5330cac0a752978c3a46247becf7d239d4a5604e8206a2d3138c8b452938d66042c15b528789a60f6438f40dd816e0372933c26924ce1ea4389928684d709ac146529186061c72947c6df0e754a3634c8d1ca51702c48f9479f8c3a1e7a944c7ab06694a1e13487a9064a1c5485c47318d66185c3985019818a36d2316c62d20314a1636786b10e492f262f08bc8a507097c0b78601041d4a0605b8e46a46348c462c417582ea0a2a93fc5fd204549f61808c58a48b0174922527ba25221b293cd09319c545ce6719173028549663ac824924b1484e0b092129fd7473c7f59254a4ef0f6c78c52758e3e49c64318754a4db1c540ed82faa4cf05f434d828ca31313dc8c451cb8e161e4c172908704ce472c5e3525b8bbe074c0f851f1814647c292cc7ad0665472e14584e702c6472c09e4fa79f4e1dd2929c5bf04be05bc0e347a584ce1e92927c31902893e4e095826b1f25491e26b830f248e04d288ec0b706324472923c8631f19490e3cb8768a4831a9c147523781f203ec0115233899e3e7a918c765066548be7c18332a44b0c54160921f190d0d7e1af8400a42f02dc09f50eb84ca391a86fc52721bd1ece305804321d519de177828c84db09b433b47618ec21eca537c5df14dd485620283b30805484e1358022a3ff19f437851f189ce04f28e4c75f0249450e36e9142a37f0bec0e881f48e9b1d343d951ad878e0f240f041df9f6a077c17d48578492215a8d4c6790e3516f62de8666a32309b417d5189816e0512854d0a90521461605b8ad4a2e3011c1b6516d819237e28b4c0ff0279455e3168542a293090c80351438dae150a843c5e5210d44e60ed913ea26f04e420251298e9e0cc288ec4f50289444e18a8144a20b1d6462c51038146082a42bc3030f2a215c43082df0e9e0cca87ec5dd2391073e0bb81cea193135c8fe50bf901e135c43191fca173150c365819b055d42a6177820ca1230a0410646cb8d961b4c2a15087812a07d2837c16304ce0a32311c6230c4e150a834c41922ad3b361c28ecca03b1c3480e44af871612ba24fc57924a50f3e24f83cea0cf0e2c87e503b8ab244a2813c5772271385e1c88e16a0370e1c8544ceb8d3a33aa65ac5691969405618d91a88aaf13b47ce44bb8a9212ea25ac5570969400e02a925a9fdb0c248f84fcb89ea48527bfc4f71efd3ec618391889c6700e481d4e3180b242e21e2c345078937c61858cf899c713dc6714755861e1d526a3c0392285350e03091689a6b133c8d64d2f806e37c2695c30d237d1cf6025873c8b030d2c848405f80be160262ac56718a9115e2b484569a3b13a43924d1580ea4052688c04d210d33f6191902b22061cda67cc4d5242533c60c98063039103f607e813c99d709a407f924699c70c743964cdf861e135c3ac8f89026a46447c64cd382164472666c4cf01e20c3c09a4cc9831a41f2662c6cb0da617b2660c4fb064e1cda65bc2ff04920cb265ac36509ce47fa658c4d123f9316626a8c5899470b0419a4c9da04e050a646c14522da0372643c4f50222050a639c50720361cb2638c32522e131be34c872298db)) (q (ReplayFast.packedGroup 6 0xa4617382909f0b0f6c52c4edb9fce050a72bc4f103ee050a729c3151f09393e8a1873a9c9b1c441348eda9c773e049444e1b80d601b495248b585fe0c0c45a4aab847e2aaa6f1c4c9098e2d7a6c2c5330a4e1a9a6c1c303259e4a42631cc6906063ea260dc5091fce05125f7c31905b12ef626484c7098a2ef25f6c79b24811d966f8876515dd2cc629f852d0d59090604b85e104812b5627090330e4929be18787591f121d5460d808d25f11d160888ac7190d013e0a792330306053c0278257067a461405f8bef1ca20afc59846c18ad61aa22e1d2fd0e8a150a027cad5009e4bdc0a744b18ace0602027c14f02962b5419182d50306095c12e81290e221b3c42e86ab0d6212c405f918517da146c02782b3056206a40ca926b04e21c2431991ef0a521abc2468451085a318c1fe8a6f1cb5146e00c826f2299013e12b8ad5230a0c8c16a80bf0d9e060c11b825d022e001c027819300ca01cc28d86c10b86123493c87088d8310b46318e3a8a372b54395825d05aa060c3678257017e461472686e51b0a160c86187890f161eec40186c10a3619ac6f192951c36047c6c14de384ae46140a580bf0306097409c8107087a114c22a848d1ca6378c6c192a3006602541ae4d859b0a395c03d90ae9c9b1b947278e391c92160c85e878b10061b043358e4d252b47ac38081ca82e305c494a531b82363a82700ce011ca14c6600480070175128e18c80b709451d163a2801d01714c5e30286950e4503f6271809d01f9323605b8c8ca3130c6c8c453159f02321a989c08d237d4c0e36a81169dcf0c7c92d4bc98bbe4c0a10ec21d1dcd2a3e17e827e94df29bc5e48a8e95ab4a6456a531186061c7a987ce2f21b9412e2ca904a95ab2b54986cb67029d4c2e01f9044a61303cc7cf53078ee24c160e9830505c94c0e33f871a999318048814b6784c648ca56acad516cd2fce1668cc895ab48cc12b8bf317da4a8456a52d5863a4b548ca5031801240c293cc1170922001c03e91eb03954066192818d063a13dc6649279055d2f1e12b9232951b1dc43ba82e50f3a099c80c821e94df2a342ee8a6e951b2f1c5464c07803600546035301859a0aba107c173041d4bfe10385cb0ace182a97ec01b002a02e2045c08b07954bee00c801301794be62eb820e9f230c3c7c852f78646496a8d4c253064246a27bec251031a0c947be52f384a206341928fc09bf34bcc6d48df901a63c42979d2f301aa035c6bc52f59cba3c440658dd095bf2b7c0e252f39c2203446e852f19ba23a8408c8ec0a5df14dc29e862e9fd73e047bd8feaa5bf0bf496f479f848e1e7a976c24324630c0491852eb8d2e3eb2974c30921f9218e8ab88631a694b9e15d92c31f614b960ad815d038d47d627091f4a5c7097491952e184de0ac28e2d1c50f554b7e18b92dd857a0cc296dc11102454b5e7c08f7b1a56473c05892d6a4ab139492a51d7838e475c0e652d78c2e08e2965c19b1f6d4aae12b8232a51f0c8412b925b85aa0cfa92ac6030d2a1ca2921c327251d0ec627290230e4a17c430183b0a4670c7c67cc2c9067d0906120924319f1483e0c68fb6a3c30c940c682570592483c3bb886b19c6473c359861723c1483e1648257063a13dc69581430162042c63882ef19912a465488766908f216c15f8846a3af00fc8f55173a2e6459a8e6c3150659472e33c8708a22f066411742a3854608ba111c223222d47167c08d2aa353075c41b88670ee23faa8c8c561041d0d7e210835ea2e71db44308faaa2cf135c7d85157860e134407a8134906f0c3c26b87591f1220da7f5c31d1fd53e467c8886321f920de3aa88370e3d43c612d929ca1af006c00680a6a18b0114021828a9c9737f46d780c51c9518ae3159156a11715340b5506f800e040a717c011000e02a26bec01d001e02926b9c4f7063a050a6a3c6a309c21ca2695c31d24a912de26f8405096e1162631cbed08322e2a5f8c3831a8d2f1e2f28bc68307053c5f882570305304e3a5877497e32fc40a74c11a39a1dd25f8c2cf17e10a4e30b80b1046505fe2b1860c81f703ec0bf829297e32fc40a74c0f861a09342ef884921161c6a606c23518c608c2603c0bb241d1a6e2b3860c8d1b09a434d868d2171300638a90c497e34a740c14bd98b7610b2579c71323212bc66b98d7d018a03346fb418383060b3c0a7417581f605d2577c2ff06652ba6351907695bf170c03f4ac78ee62a463af812294f319e40768f9e947313dc18e8f811ef645ca42ec32723891e6e145856b051d08862078b8a8307060c0a741f189fa124a0c1d0d70306052c68e86910d3247bc2b184e910321c3c094831f1f6a09a48b38e2f0b9e078409e8011003a150c0ca92a5055e1b8483d418397e2052c96b885d147229e456a8323067e08ec8c2830d0e16074c388812906321e643c8879b0ee21dd4172879d04ce087c83b82fb03e2060c88b85df0d9e0884600867d18191e6e18c8ac7028a13ac3cd41f1851a0bec0b181d103e128e696b90d714722a445788c13181e08fc0e9879f863202dc3cf4a91a5ae2174548831921ae28e40e9823f061a1c2c18f833f17da2b7c3b8879305ca41bc92d4adf816e04fc134810b051a06749524a9190ba2bcc18f833f04d24aac0ce828c90bb2fc40a592d7152229e442e81d3061a0c8c19f823b0cf202dc3cc879110aa) (ReplayFast.packedGroup 6 0x16c2ce81cd1a1e166c6b7838f00aa1c4442c8fbd0a8e152431d8cd101823574128920b1a15324602d8c30985715b41a4805b0e2a12f417c84b305da12b4179815b1856309482582ae98573504687805b0b3a0734615856d06921c5425e82f9096612b40ad904b19b635bc029807b1f7930ae65f863b19a230ac6638d3300a6151c31e8d370b1e34ec42c838308de114c08f8c8a985732fc2c88d1f1856047c6484d1f8c7a30ac685c11f191d33de38786e50dce342c2288d84804f009c2a3916299ab04746544cd18e2a1c3c100869a999f04746534ccb871e0e546894cbd8a8e18f42d14c9b9a520e24618405b80b606dc0d08c8385e60bb41564c2b8ada1cf21d0cd0f06e71bac6b742158e2a1c4465e405b80b60e0c985405b8376016c10a83731a61085602d81bb190618dc0d090bd199d061610a805903090dce0dd81a10366016c6768c830c6e333c1b98ca70702347a1b9c7150e22017489790a70ae206146158d5480b706dc0d082ed05e60ab40d0805b07424de202dcc830c6e016c87c805b034206cc0db8c8319361f1417682f319ee331c1b9845b19960abc38a82f705da1c442c790590c71332e66a901118b930e623a916e87430bcc17681a1036e061e86a82ae80b7347c86a8d1f034206cc6418c9b0c6e1c54388805b00c20e840c38217199634da1d0c211030d016e0d081b71a3e00040d98c8319360e8441087bb05ee0bb47ee82310b1e32fc66192730b1e32fc6618cc700b6317403287150e261c440ad906d017618bc61c801d0c460f6c2b38cd09fbb331c02d80bf18b9347e17982ed034206dc1574cbd8b2218e264dc637197a425c64d90bd19ca33de1d7912c990706dc0d981a103761c3c3dc881f1a3e33b465e8cdd0af2387467a856b26e233dc85186f919c23f742a5843d06b6115401b8c82a6e315e470e8cf50dd6169c2a590a319c144663208ce50b2233ca82cd011045d347e0dd81a1036e207c1d08d589997163c31c4cbf8e2a1c4c0ad83490ada150a615c2110c710e8601f8715097a1c4c17c84b3095a056c665834b185615b482585430ae216449ba88531c3a0e8437590a31ad10e8604090170c96356c1d08d4898571c543888d1f197e33fc2bc909b2232342431d8c2a9a3f0d2c38a84bd0e260be425984ad02b6416482585430ae216449b88d1f1a461bac80b53718a96426c2d386eb1ac943fe6ad909b1a3541662b3856b21d215e46688cd70c8e4162874c8531c3a3572665c7150e2243a4665937926e60844687937719864dc488c858f21fd4dde6a08d430f1a1f2441c845b1a520184388854b22324d9442c863b0dca3eec6b75373a6f21c449bb8cff26e644629bcc5770af2331a9bbc7150e224ddc2c786310c76446469453779ade1c44375808126e718ec0605371998e330c66c86eb26c9332e01f87150e26056c1a4856d0a8615c42c79371197e336442986eb19a202041da864b19954dc69b8806126e64dd668690a30976342a9b9c8531c3a0ee485183691aba35a41f88fbd0c96352a9b8cd011c3a4dc2874d0e91a02331c69b857f213638746899371a14634e2874cd670aee190c84d85a50a9234a476790a319ad33563e2863721ea33548748cc6985b34c468c838918594dbe2a585491a4138c62c28e310f6a08b29b6c52b0875411e0f49046a6d700441e5536985a243c29b3c4110bba49ba9b2c54b070e42229b1c5790b4d02862bc80a085470bbc1514a9181e22a4495c53618c3a40729aec41b016e4d729afc30d0bbe49ba9aec4f10992306a727c3251c9d4d6e26d91b8a6b30c8c39b416d8ab205b2830c3c7080520e62c2906090530f6c0198829107149ee93d91b09703105c2098b8082db05b41ae53579dc23d9413c8f26a0df004c837535589ba04f2854c16f21514d4e26b85031fa63e32863c437218e050a9a8cfb1218e321a8e2d1c50669092e1258aeea69f4a443748330a0934124948534d8606092c2ef91a115dd4d2e326874b10194d262c58378a27f17c489f53478c061a7c3945345863a465296ec2fd25b94d0e2768506a36f34d434291b68443104c11051c989aa4722929c2d324a512d601a84b4a41b0c1c906534185ea00942eb820aa67f00ac770478780c21e1a3d3c3030f4d46ee18291baa4df132493751d380e6474a961c301258531ae2ae8c6aa33313bc8cc8506a65f11d4997533d861a1c7299dc01902054ce61858136a5874b0c09b53218abe4c8299bc75919992fbe05b8beea66b0c54643533380e241ea927c0b7249d35de57880cb018e033c6bb533185520a2a6b8c0d701aa35c2997c07306fd4cb6008800701493b6e76d8508a65716642a14fa987f63ea28ccd199100d4ca6173828ca64f006400580a881cf039c081531f82b64c7a992c4e90e514c8e1e1834906c2150a990c04706d54c7e0af820896b3131c2628b589587131c2628ac2a63b132426289b8a5a30c0c96852f98bae0092852c563214a184a967c55d0ac20a32951c54b24794a562af836aa513132c26384c5142931ce2778c72a4f3484c147828d02b648da93bc4e707f949060ad815d039545360ad914ca45313c43a88140a4330924121889aa30b149c91441f789e207dc0a04a1b862a0cca226c4c90996131c50d444b889a112a8b8d2771e4945360ae81c4a06748646af4fe78aca0d927d4c56522e1)))) (q (q (q (ReplayFast.packedGroup 6 0x43a441087bb023a328408f8c8b015e344c1b9c02d1db902be25e84ad08a6454423780af2429082e0c5820b032a32fa105c20b039e32440c5819f033a0dcc2b3817902ee341c68d8cef1aba43a441087bb05f234bc08e843d191e41e465443738416073c648802f0316067c0ce87150e1e056c1428d0119ca34e4689864b1c3a00b470b882118861eec82083cd198e34ca142c7150e260d2c995420b805e062c0d187150e26056c6988d530696166414241cf992200bc0c5819f033a068c02d87150e26056c2b88cbf039e082c6988d5306960a162b385428417062c0d1819d033e00bc6488571197e016c0ad81cf0e2a1c4c2ba820b0ace150c1a58d408417341c7b8811d055632a20e7c1cf0c92191467641cf897a102425685d707fa15c438a8713050a0f5410581cf0a860d2c1e1893c850b33fc68c85751a4604741558c9e841712f420484ad0bae0ff42b885190a3a00b41ea83590f7a1efc3dd8827107620842f383730aea020437282851a7235a4239820a850b19f433f828486e734146988075023a3f8c65342858a3e14643888689165a2c8458686e50d7211fc1058d570dda3432017c05b005e30c2026c18b033e067417983b308de1144229828f009900be017818b03463562017c18b033a1c543898577071e0a141a4856d197e416c2cb849f0b560dcc38a870f08e2020431d869b0d82405c6a4802f1ab51b0638a870f19de00bc674469b8c96190467945ab871e15dc02a90aa893f062c1428cbf0b2e1c54389856d0692416c1c7857700aa067c0ce8cdd1a1234343218cf70b550a160c5819f050a343a144c02d10421eec93983cd01a2032c61e907318cd0a1614280550316127c144811d1956406c37286eb1ad211dc105428983161a6c1448055023e047463d82ab192a1bac80d469b8ad61c4c38786c10d5e1b9421e93651f920be224fc2851a42047c08e8c89193e11543c242858316067c1c7857700aa42ac142420b8e261c4410542858aee3874687420b8b2e1b8a0c5c18b19b5081638987110dfe08120c5c05b031630c2102c59508e61b8a0c5cc7f0316324c3c487bb19860a1463f8c930c6e207c105838f031606c46618cfb093e03442bc87150e1e4dbc2d2863b0d3612ec62682051ab91a6e63f8c930c6e207c105838f0af2169431d90890dca014c0c581b1198633ec432849f01a2334434d858f058a43fc62a8c4a8d371c543878f71189e0816102869a99a31c54388862f10b23592661c18b036233ec0c58c7f192618dc40f820b071e330c068849f18fe062c0d88cd1058a062a668c04d19a2409c2a48c4d18aa3572668cd4518aa311a142c7130e1e0a142b586af087a34a417cc54b072a433a105cc930c6e207c63f8579031606c40ad8cc304160d242b68cbf19a20be4162804c99a3151c2a48cf51a72357406883a31f2a313217cc2f9072e1694325911885f31c5425e82f9096612b46748d2d1a96412c2c88d4d1a921b9c32185a28417062c6618c930c6e207c3c487bb18fe06c49b7820b19a20e5c1ca8d1699a315e42d28cd119c2192c68b4cd18af2169431d80530e2200b4939841519d234b4432849f1a9230cc6a2420b8316330c6498637103e1e243dd8c7f0af206c438a870f04160e0c1d48ce51a26034424f802d24e6310c69983cd0ace331e102861284174dbc6948395219e169c21e86e50a2e1262026cd11009a0bdc1054cc38e261c3c14287050d81324e63f85792579127e323849e99071c5417b82ed0e2216448af822f0c71082e8ae922d041531fe0c581b91ab1216638987110dc6116c1c0473f8e7e45920c5c18b1ab20bb417988590b120aba615c6bb1add216664182ed05e60abc37e87130e220dc21c0d09d10710dc623b86e28317324442c805b0b3a07341b8818b00aa406c1c7857719860e046158080870301542bb881f0c6e43e20c5c37110b2016c2ce81cd1a1e320c0ad83811986344c029818b218218dc40f8c7f072e0dec68b4c7f8af23ef4615c4710c76334468d418b9a26348c68f84790a8a0e0c0c5438186e2320c2a58395192630ac3dd88210b4e4d8c9bc838119b130ae687837118560e546638d0b19ae34bc63f4d0b872a152c6854cc78a960e54867843d19060dc46498cc71a17014c0c54cc781c6012438a84bd05f212cc256815b198e33641a5904b02ee041a649c2ed05e61acc1574c2b872a152c389870f0ad6324c2ba85a71042207c3dd8637219e430421e86af051230aa649c56b072a152c38a84bd0e260be425984ad0e1e056c649834b0a86412c2b885a710421eec8678d37087a0a243574c93872a152c389870f198e34ec9b188210f76433c21e8d0a86e321646878c830e261c3c388815b0dca1bac3768d6d0ad61a9c360843d0512324c1b88d1f072a433c3dc86371a6e11dc37185710b2a4af46634d37823e325268fc715097a0be425984ad1a46344c1a5904a9927152c69443718dca343c3768d6d0e261c3c360828918560e3c02a857706e1216642c8cda9857047c63f4859992230ac65f856d1a1e1c4c38788590b1e324c2288d0b8df21a9a649ccbf0ae2342c1c78c931c3a3b6440f4c93823e324a685c38f197e15c42b6804d08a60db423783b31a16352c2a486ed0f0d342e1c78d0b103e38746b1864101a6127c62683fb1ab9342e3e2906490b330ac648836f197e) (ReplayFast.packedGroup 6 0x23da476cf4107b63842147c26905860a3a43ec31f05590506058814082070084007834911da3e840948d250e4a21f408188fd192d21f609492490c92122443e48fd887e222e4dc8337111523b601382f311da10f4010800f069234a421f8c99020e0b1414648ed869234a42aa88ed12fa23f41c189a891fb0d246948027197600e448a48ed930a0d246948027197600e42aa82f3069e11644768273051a03fc47e8383122b442c0e748fd8e1e21f41a58d41069234a41c38c9b03863562476c95311fa11fc4d488ec91fb1c4448a89090a6a14fc3718c2b11f9254e0138cbb069234a42aa834b1a821c4429a853f04f2343c4a9838308fe073c37187b91ade1f1402f8caf053a419466d49538e1e26a44ab867f12a526160138cbb132a12344c289a911da09e41668d0e93530d2c6a08349002e003c03f8c9a930b009c1798984932b009c179897d11ee2616169828c92fb009c65d8021001e09cc13e8107193125ce1a6834f1ad635b4260496b88261422487c2ff24491e7e4c689a10f3e2332480c12909ba147a431c8ad10c521f64ab833710f922e605b88da90c7278c4318976915b22b44b785e5116522b62ee85df114d218e2ee899a90770c8482a47bf83d208b23dec43d06b918fe0f4863f116505b601c816c8f0b26e4340890e8e0703c41a68349257204cc185808d1faa22e234dc4d924110cde19b8fe50c93190c1a5834d069e12dc2878515070a34f46a084c08c870d2428785151a5234947d045e9871237422f3c3952551165e1c28dc68a3b0e4c1c68f368a2709a48d542e5849e0cd20acc017001e01fa0abc15702b20b92210c31926b9101e1229006866f101c19b84211352218c3244337866e12de28b850f0a2a353c6a88fa08843101c4a184891311101e19b850b08422584203834910121d647c48597086e1d547c6922301da023433c85d7096e25f2210c407084220243ac8f890eaa0f6c9114421866e142a203c4071286123421044df812645ea210c4210c86101c19b84df12860c3c26b89a912ca17a428985088843179c4a184210c86101c19b830f09ae04bc010800f091a1a6c2858103135a17a440490bf24de4d4c3ac88ad0bae19e43aa8fb1011a1472321c407066e137c4a184d710c619242f48509266e20222f3c3370bcd17a627684871309101e19b84070bcd147685488f6880f0d2419b84df0a3a250c09783bf077a142c6df8f4310121d647c487551f1a488c20386ed1e3e054419e80d11e05101e00b8349003a17a406280d10842395478189dd080e18f47a345e9825e003c1a4801d014e25cc0498e048bcf0d247a0451d866e1c5c296853f09be274c32481830cfe1aa40978021001e0d2407781011d2514463ed83dc89bf0d242888f40866f250c18784d70bce17a434d833709be1c0c28e44df89ae0c3c2f4869b066e102432184de8d37121c247848d137e1e144d443378bd2190c19b869b13510cde2f486430f7a0c3c24487bf10be0cdc62c47bf89ae1edc32447bd93a612244d946438bd2190c18784d7210e27143c2c433257203c4344c7670fd2110a321c48308fe274c84389a88bd3135c34485e90c851a2626b87bd0c8720243448643090e1e123dec4090f7d179e4a185e708121ef428e84df09ae1a2440487bf9f12488c1a487590eaa02342eb840112c11a26321847f12f9147620484890d12259226fc9a912d6137c28e47bd8bce250c26b88630b2e20243818785090e190c3244785a10e2652321c6430a0d1c0e204848f0d12421c4b946c1862e0cc234dc00f025e00742048689014e0d244b280930bce3812344c4d90a3919260c189008c8713b44c245e9861e1d647c492870ea9179e1eb83d51bb9165e3ac8f89086e10fc7c6456b8cf203b4923451f8e2213ec7d04513a20a2022288c5130a2114761a6834924120ffc2eb808d1bb914461a48d251a5214447d045198e061aa224fc5270a62183a238c54d0b490dce7d4845702790a2618685df09921c7a10ac3d724a1082e2a99046839f00e41ad41a384520852017c7150e221644017404d9fd201320cfc3d712c1062e202842a82f335643738d6c82ef2e4c30e8b8c815f02bc1c683891a2d02be614838518410206383849880eb332c61283871841016e2e3863d0bd1013638a87110b22320c017c65b0c5d009e0c5802707063fa4013802f0316068c02d8c251a620e5c1ca8d2d009a344a013c02f1a82056c0c5828502ee15ac2b38599039e02bc648819f033a068c03a8ced19ba33d46778ce901023fdc01340818e2a1c4431d863d0c5e33ca03ac15b03160a140bb817902e615ac2b380750b32073c0578c91033e1c543888fe306e60a2410580808513062c0d1819f1922166403a8fe3199e3412040c0750512020466a42898512426c8868d088103009c08e8caa804f1bb404088210f760be46978027023a10f463d8e2d186d0dce681811d1949082e31d86470c8618bc6ad41cf839e02bc648802f0316067c6898d1719fe166408e8ff7193d073e057802f0316056c2b68285009a34b2057c15b031602bc2b58285005e067467280d7192102be648818b033e06740d1815b039e082c0578599050a32fc2a28471093e19142d288210f760dcc67f811d193d127e06b8cec88e301d42cc8fe2815f082c2eb81cf192200bc0c5819f033a068c6808d3119ca)) (q (ReplayFast.packedGroup 6 0x140c15288ac815b003c1a4801d23de3d8405688ed096e3842414c53b0a5a140c30782a5002e003c00e83c1015222b43918fd709c2322434d80bd0e8f38446e880c51cb91a6e1908fcc8c87007400b80bd132a39721fec26307f915462a888288a07098c2e083fc854b01d4152898887fb0084333419f8966067c20484ad0e1e1c4403a89891342266c45484ef0992140c4048f89267a19e4081419f8e1e12b41a4834d033e0ff42eb871100ea26244d0899b115213bc28fc4c9061a0cde3a3871e833f1c3c29d852d001e0d2400e861301520cdc68d8d45033e312219bc70f066d12de0f688a6866f266c4b085e511510bc617b8c6680eb14542878074815f0e2c1cb8db680eb145c0578fd90bae467c3878147002e003c7d082f100ea00947e390a10912123c93492ad16620a2c0d98c18815f051c442407582b2250c1a583491902309c6118c1e804323dc4c48337028e01d425b88f713120cdc26e8129015e3e8401087170a5a0d2c29f8349020634a46a08d51070a190c48b4075896e23dc4c4833709ba04a40578fa10a3e109403a8916896f12dc05780210e2e23dc4c4833709ba2404296853f0c92257408186438912123c35344b7804202bc47b8989066e137430b85170c9212dc32181030cf21a6c42a8f7b239d1a6e181871b2522175c1ea84cf0d3624f42448964815f23dc287898880430cdc47b898911fa23dc4c48935090a123c28789cb12ae23dc4c4833709ba04a41a58021002e003c1a48fa100ea045c03f8111015d01d628f834b002e003c1a4865700fe01d249ac8f713120cdc480897312ee24d44fa89eb12ae0c5c24189cb232a21ac3bb8a8c92ef23dc4c4833711fb143c47e497391ee19244c44103820625ca19bc8f713120cdc26c851f08461a6c3008349069a35f41ff433792ee328419b8ca512ee052447b89890a3e14ec296800f0692007428a850f014e311c30990331f42024c1a48c4518920f546204ca592ee052447b89890a3e003c00e8ca10a2a143c0538ca5188f09846234ca5912e14ec29683490c2621c481985e5012a31247d04ca191ee145c4c44c47802e48ac7d082f7004e081a4bbc8f71312143c28a851f002e003c00e870f233a3e84056922b110319547eb433791020cdc4bb43cf886603c41e787d2988b145c6228c470a2a327e2878fa0992f0b248784c918826105c49e45e99e8217a47a84c2182b23082644c2d5059e2cc2626c0b7047e387a47bc8db0a3f23dc6268409255e3224007834d0692136434d851f07fe175c9348024991331344c6841512c131366268c89255e003c00e88f712023f640528c9699170c5412548f79916053a375c6eb11ee3db43748f2891ef1b9c3768f2c8dd73cac7ba86eb1ed51e1647b8784989b4abc6458c91191214ec296860f193e31344c44c9f99163dda625c53b0a5a312c3074c978e2213ec28a853b0a5a18341a683491f4210144318d5e989b145c6264c9584ae33e2456c53b0a5a183c4cd88ad1ec1322e29d85350c66095c957832319f13226957853b0a6a322c1918c890c65324e62d877b0f7d322e9578c8b192324040a74c8f89e21412646c3130665322e25b92af0a7614d43198151065232261298cf899074d2c2854c7f85be0b5c0fa4c7b849a1932057c0af1941319e013820898cb0c748cc4c4f9ea20e1c7ae4c2da3f647e203ac07518590906185824091c7272c88e88e29077094c41d4c4d8a7614b41a683491afa0ffc2008c4b89ca1832621c31506023e6a4eed3351f06486a48fc2cd23c9089e4ee88db0042005c48f8323046e045c1134c3d88362632113c53b0a6a1b3c35582cb1dce0acc11386329703106c5c04c2186960d246108dc9070e30de1c78db898430d2c1a48f2f0bce3d22608c1111cad2a3699a89ca91b7236c4eec32b1da5240e8178330910b221419b899a91bf461c40448db909a098c48f484da4663b4a3cfc5c100fd124613192f687eb04a42738fa0850f098c14342a588262582143c2c32591048e077812281bb347414391ef1312308491982c9063e1c3c09484e911fa19e462f80dd001e008400e853b03c20bec13491f5020e04f41fa82a506960d2438083c3092240dc466879f03a622a2152c021002e003c03f81a70df2121c08b82b281bb007429d81e105f609a4133823b002e003c42682a500fe069c1c188db00ee13ac20d80dd11be230618c8c8c81bb106c03b80dd11820afc1df8f2681bb106c285880d0eae037246dc017003a02e41a588db1206277405b82bf1c7242bc72442a5801e14b400e853b03c20bec1348181002e02e427581cb054a304461b88b31206277418c80b703a60c1415f814518ca2a3261bc41b09d630a62858807184b3e049274c119182237c46d841b057e3c9c1fa8e00909b167460888c111be213446d4c11802e007405c84eb182222cc48189dd063202dc15f814518ca4c1a426c2bf0836142c42686f49823175c2ce84eb0632106c05b8c110289308614391ef0a7614b4971860e93c70f042e2428784c60a1c71549d3828a265605b88cc850f34742748995027a14b429f8286938b17f48f749bfa2ae465c22249b9824e1d7c3d78330935b4cd40888ac693530aec1984995801e007493f92c5015126161618e2a92fb0c0c912495389ca46e248ad221039523f6387812909d23e8247bc67d0cfe) (ReplayFast.packedGroup 6 0x116c08b43719a1e009c65d8187186200ac176871105e6336c15782ad08f2350485e87890efa45046b6852d08ee05ac2d4854d1ab10ac668780271976061c618802b05da1c4417982b10326336c156811500e6350485e87890efa45046b685a90a5a422c6ac42b185da0bcc1578071056108f608e8cae830f0bb4179818700ce0194156418785da0bcc0c3823d0dfa06bc157423d830e06bc38982ed0e220bcc15782ad0b120dc20c3cd0f047a061c296c02719761c3c139827904ee35b464c86f922e9061e6ac823d21aa35042bb8027197615340c38cfb0e1e14d429690a31a5200e41c3816b0f061df47fd8821039e0d642d28853087a0f3431d865d1ac114b66ac823d21aa35042bb818719f6343c01382f31ada0a34376852d16320e2c6a84535801e356411e90d51a8215dc0138cbb1a1e061c67d82f30dca1be4296903b051a3544694864b0716010458b88e90cd23314821423d9ab2009c65d8d0f05da0bcc1d0823d0e12428c6948535056214ec81d8d410b324cba29dc027197609cc13b8c99007a115483c4535804e061c0e3423d804e061c0e3800f1ab235bc2ba83a105da061c19f8cfb1a1e1c4c7f48d410a5a35440c6864b07162aec5d18b53047a19a43338a650bf648e2296c02719761534296877d1042168c9b286471a520ed46b0452d804e32ec81e90e51931147e05f8c78830f14b40e08d59034e336c28f8d0f004e32ec17682f321ca326481e877b0c6e425c6579045008234a41c381871a8114b60e08d59034e336c28f8d0f004e32ec1798013000e01a46a08387217a34a43c490b70efa0a3481e8c9908a6041a28fc51f0a5a07046ac452d8af2009c65d854d1a1e1c4c387871105e614b464c828b207a1dec3be86371042425c70e9363195e35b437283a108ee421429386e28a5b439403490af1a81147e0d38cda880b34a46b0802719760bdc25e84ad18a6083420281ed1f0913fe8ec918f16350fd615d89dc826703c4099434fa2923e0c8c4434d801e0c940eb82690f523e4c0969341218a008c70d91168697003c2b392388693003c3e1922a8017002c84c42a582a6156401c91b4844f0924577418b84d228e2081c7e90fb1003e0c589890c92250c0c58989001e04a426e88fd0912123c296853f0d4e327c2598102801f003c0a4419f849e193a0c5c501001e053a09dc6b30aad037620d850a815b3a9c404407585fa26a2010c4fb0e65007618086c0802f0c9c39c400f8276062c03a89890992130c09480ad001e008400b801d187a02ec1f3819f0e223e8427e850b100e3e0406e88e2833f01d44c480ad187a067c285418b815a003c03a89890042005c00e8c3d017613c428483e7100e3e040c589950a12201c7c0834b069e274c914831902163f2c46a84fd246900c618f8030843b0b0c80541f186364d820d0ce47043a3c520cfc8071f02062e0078021002e007405d83e713424624466415989de25aa09dc0750295003e03a800f029500c6161913c801f0a940568665033e0fd42a3822700ea07c403a89890a8e4c740cf866507ea13ac01884090a1220343ab88071ef60d341a4853b0a5a18342738405011a003c11d82570a6a147c0ac88bc801f01d4113853b0a5a18342a38031069a14fc1a4800f059e0cfc1738bed027204ec0c5400f8a5a14fc353853b0c1a0084007818103423dcc78b8ee50c7e3dba113c665006201d44c48227033e0fd4216848709fd199603a842b0061151e2a38075131200c446d842a8c870c746434547854a00c420480751312151c454455184c60b548de45478a1620247c4899b09c60d341a4834f09920c3499e871f0cf2175c89b84588a6b26349af899a8a3f22e406d4503847e4a0225bc3230e690ff67f0828883431e144f589090d0a26ca018c075131200c405688b308362f1c3214159a02a478444e40ad80ea236c4c44031815a00c403a8989069a0d241fe83ff080240e40d084c309ce13942eb84f11116141c40487591f120564381889687fb0ff403a8989006249fc1a68349001e007405292770bae067c1fa84eb0a3e266a1fec00f003a02941a68031069249dc29d852d0c1a0a9603a8bc701b907ae0c692aa83430d341a483ff189610020acc71f24460c3443840ad928601d44c4841702b20d2c1a485e8806301d44c481a119220d2405683fd1e760d2c7a582a5034200c40d781ea806302b41fe83491e7612dc770855900423d7c1a58f4b054a3bd4030850303823c3410b90a70f121df40188e0d213e08cc4664503869202b41fe8f3b06963d2c0d081ea896f02b41fe834b1e960d2479d82a5034206ec0f5cdcb071207aa1fec53b054a499491942a58a7614b415283fd0c1d0a9605681a106960d247a58f3b1eb60e1c0f5c93d1146003c00e80a920fd02b60d080210bae02b43318c2103d502b62eb8021015a19942eb81a10a6a14b443185c50e021c8a056c5d704c6218c0da80ad1dc107ae451893d0bc2253a0d0c53b0a5a0d2c0078349003a0e0c15285030c1e20a41e184b71dc206840d980a9114e07ac2a38f391c16154478541eb8042383c78781eb1109151e2a3800f003a02a41a5863d12de22cc04a8e071bee48f46fa48a780420d2c1a48f4b1ebe3cec7ad8ef525463c3225bc53b0a5a140c30782a5015a12da442c02106923cf4007801d114e0f6c0548e0e896f))) (q (q (ReplayFast.packedGroup 6 0xec21b8c00f0d190d9e007862a83bf003c0ef4337801e499a179c00f22850bb60078cc48563003c61f429d801e17ba142c00f217109ee0078622847b003c3654231801e33f210ac00f24210816007920683cb003c2f641cf801e48120d4c00f23350696007906a8347003c82d4189801e1c9a084c00f0211061e00785428047003c011417f89fa1b3439941798aea152488041778b0a01848348ecd08e105a6229900882cf1324277833682cb133c8db40e380820d9a062c0c501c6290c2ee8a4a81c717942ef8b26818b2cac52785e1168102060138081196632e413d8c7c8103414c13c827d1909016e8438b9a809b2fac569861d17c900d60bb8ab0805f038c0178d41006a35640d68cdb0b0a00bc6a08061009a00d46ac80e3004e32ec38881c3037e30c464d8cfb00560e342af90bb1aa2210464c8c5303ce016c3bd86370312429c1088d670cae030202dc02719761c4c38784b502ca35b41398518809b00d46ac80e300b6003c071802f1a8200d46ac804d0e0e1c5438987110102359c2c381bf19f603142a1895908b61c4c38886e318562542062c587004e32ec38a855f0ab616dc6948c931ac1020601a8d59005e350407181bf1d9e33ea026c0351ab200bc6a080e3009a359c04087cb0f1e06b466d8061214e06fc67d40819072016e0d68cda809b00d46ac802f1a82038c2c387150e2206b40e181bf19b630c467d858500c220e43e5878f0312084406b86310cae354201ac02f1a8215dc0138cbb0a9a038c17b870f009a0a7c66d805b186202041c3838b1a52354485181bd076a35b467d8d610412191c0f490bd0f1218dc3be881f006a059c2d18c990cfe1a042298a828103016c61880e3009a1bfc14f8cdb004e32ec2a6802f1a8221642c78d67247a06f467d405b81c6013437f829f19b600bc6a08577004e32ec2a6802b071e2164293858f1ace12bc6a8805b226648ea02dc02719761c5438787c70f921df4411881d08e2078c31d863d0c1a3582026c02f1a8215dc0718027197612cc38784b91ade0134618802b071e016c657847b08ba017c4178b9f0f8e1f2466d81a50efa208c67d9153103a12ec23881e5181d016e0178d41009a30c41c78027197600ac6b785770a9a16741a181530e1e1c4402d8cdb0b56422423886e502f218ec04090bd070235843c4878f0d761adc3be85251752176440e4081804e32ec38a87130e1e158c0bf86a703c610f42288e331a51016e14e80e2809b35bc071804d010206ac02d4081837a038a02dc02f1a82336c0308065004e32ec2a6871505ee33ec02d88651ace020469482151aa243746298207080a49448b58653079a1dec24f8c5a8103009c65d854d0b3a428c0bc878680b700bc6a08387035234a2026c2ed05e60adc0d580e2805f038c040802f1ab220ac85d8caf1932070c08c8c30805f02040c38d6f01c6009c65d859d0a9a15d4062802f193200d43be8821009a35441cb8c31214605e40de85a30c9633ea026c0e30102009c65d854d005e326401a877d10421dfc41381871ade01346b3816907e6016c62941698aea009c65d854d0b3a1c54387923f02f2168c65e863b1d92358202dc027197615341e683f11ac207b402d402f804e32ec2a68081097a12b439e84530a4e15948108d61079a068c629840303da05a484a877f18f2209c02d80c71ace00bc67d41a38102114c81080c507e635441cb8c3100d24372062c0271976153404081871ade038c25e84ad018a068c65781cf006a326439e84530aca408420190b521ba04e461881050056456a0e7c77b0efa18dc41090970976336c6b6815d0ad20a1201ac027197600d4389870f02d612d41398d6d0e0a420a0d1c081030e35bc071802719764cbc23a852721da1cf46b68c9909763ffc25a40c5846230c41bd8caf24ea020439e84530a4e408484a83f318f203146294081830e35bc0718d290102081461881a3047a35640e7837b195d073e2ba80271976156401c8517023232640e786e50b4e20843dd877d06b208b40b5809503c609cc7cb8c52839f009c65d85590932438421e8d6d039e3f2425d423d875606fc63c80cb19f5068e1028c311aa2068c06b8cfa834735441028c31047a314c1028c310102009c65d8d290ab200e40c38d6f01c606940df8cdb1ab2160c15883cd019a44c463c86410346359a158c1871ade038c0d28cdb0b0606fc6ac80811a521c5438782b107aa358410191850c264cbc2b18caf02f2389a158c0271976156401c870f00522e0c89881e30c76177c3088d60847b034c6a84205810208141188d58842b009c65d821521ba314a118c06901c6009c65d910f21ba06f46b38c53229633ea040cd2901c60bdc17680811ab20e546188069221e437462991150b3206f467d8231018e147a040c027197634a42ac803901c60bdc2c5882b0e0e32bc1028c310726354491381bf1ac2082467d87bf0f063fec08c8c990a2e020421e835d079a0f6c6298139015508160e180e2835301048224187840a038e1b880e31a8216640c38c311a1e04749978cae81c7003c1b8815d030e343c0138cbb0e2a0bdc38982f301c635642c685430aba157c2ad92cf035235b464d8d6119f6082413c81e91481038e6878187186208f42bb8027197615340c38c31071e0dc41588d0f05560e84844811f103e32643e280e32476) (ReplayFast.packedGroup 6 0x58437f884106760bec25f919f10ea136c429825707fe4bf48518c1890eb1bfc43a8263108121d641f891a90e30cf44204865862e0c4c47248638a7a003400a801f0a82006c03f8483091210ec8bb4859864a0ada429c53d0a5e3f6412e860e909f4d6c175484182be056c10387d89073230c4959297126d20a605b8664904f05840ad828a9047083433082068c630b14318456b851a15ac145470382ba0b1c38182b2903b13ec8ed479f8d6612ea3c5c4cf0cfa41223c2cfd326851c562978541058a0b3435442939a560a4c8e746f189e21b1626485068cdb1e7c3ec80b905a60bac0a74131812204c228cc6f1109e0cd2281c4230cd1043e29b852f02ba003400a815b00fe17140e440b98f3e0b1408785190fb2227c00a801b0cda0c9405c8503118519b63ec889f11ce24bc29785410d6e24c4354867f180e230c11f8f168a331f64473889f001a007c00d80a510ee040404880ef1bd5043e3cf82c5021d0a6628c871511e5043e08786472431043e08782988cbb02dc72142998f0a33ec7da410f8572005400d831105320a6c19383250cba32dc05c87ab0f5a3e047bd810f1c8a02dc67188e4821f0c94464801500360c9405c8327062205748c48911266a02dc40e8c611c6e043c982858321f219b43c588030d891e7e8a6879f25c9207e274813c903b239400a801b017231323ecc31f0fb1068630b81a10436085c71e47e18fc223ba3ecc7d9005e207492d92a70e1e1c4440f87c3104619fc4c84823920a244496a847f11f1207e953852f0a821f64387925b0d5235b240ec7d90e1e265a3f0c67f12e11f660af81610f0a0bea3e1c7c313d2242c34089b48f871f0c479867d12091f2e1c891308f8719fc34289ae8f3f003400a83c100fd1e1e3cf92e48f0b003400a801b02520294915477f82be058498f92f905f51d364e888ff0cfe27520bcc17920ae425a324c2cb0c910146006815f02b6006c1308051263d1c5607788868e07005400f81168d5f1c54381460b8c164c7a05dc15d02be005400d92ef01760c9411c464982ba005400f8161063e19243a64647864a301a1bfc0b711b10bae1bf852f001a057c00f854102c2191c0a3810109161abc3bf833d06760bac17d871101022444479890b10ea0c7427b8519218e042c3a6477f8c8e0b540ae800d002a056c56f92e48b7b10942de474d82ba058443e4647890a191a38ac01f002a045c0ae82fd05760c5419887ab1f023dec1fa89cd239e34ac671861701621acc4e38fb7069e23421fac2fd07e91c0e00f8015022e05740b088e7121623e4488830313ba0d3c38a4647803e005408b837f0c8e1c0c47388f9266a3e043d588e70e9a11dc488474d860605740b0834f24361c5645f82b920f91c0e381871509162482381c37f0c8e0c243814647803e005408b81611216191c49889c705fa0c5499a8f810f560cb41218bf311c11c5638a800d003e10f4083852f0a820dfc357801511e21d3449886850efe39bc24281168eff05740858111124a0b34871474d8e4e265a399c4f7062a0bf40ae815f00ea17943d588e1064a4b5a360c3170d811c9e18a86c18d8234d238ac0f311e1146607880f310e90dfe28b848f001a005403f87150a6e12141bf848b0a5e0dac00f81070a3223a439380f10e6621d228cc48f090a122c297800d06d6005429b837f00fe145c0798727129210cc39988790a321cd633c919e8e67123c006801500fe136c29b815d02b6347409e80a90e0a2452393c7270e663a5c1c98e8c8e670e241c68e8e8e4f362c6c483851b191c562458485091e268c00a853706fe007c0888117128a14bc006836b002a01fc03d8d931b2a0e1428b8d968e070fd44c040a9801a006c8ce927f01511bfe006801b014a317c86b46e3821635ca365c30725cd1b0643086578e9e01d2175c2eb02ba005400f81610cad1ade094870f1f691a3629b815d0a82058415682b3064e1b8a31fc1290e1e175431f8fb48ce701ec09345d582521752332ce530669197619383251176226c90c80b72389195e1568649a6060aba323c90b057624c231fc32504c9175618f8fb4895717ac255873909523f5a255c2e91fae12ac2ea434b85e6404a11ac32503ae08d409482fb04de09c41a58099013a008a318c18d201503465788d771ae236040688de08c57025404989fe8c47188c6cb8eb3023e39aa311c6231b1a04747434623823604646d746138022001c0534609a43e050a2f7c609220517b638584cf0e81179618a8243245e493a2d5c4170a1516a608f811d1ce1169e2078f408213042439b45a589da100a2d1c4f1249d15d618191a10665155e180809124b24ce2259cf9f0966321a2a4c31700e9151e17d86730e490d2e0eb822f1f660d2c103454389f64d6229fc74d01bd14ee12492d087cf185c1f3453585c2321a296c2c12435149656381428a3f13ec26d873702121ce228cc4d101ea26fa25dc111258112ce3f48772895f00ac029926121f112b61c5841d0fc2446a142c531058e09a42998527050911e692593171fae17cc0c341098b1e3f5c2e5810888ef1b3c660447180de3fca202c5cb0b22061a201c4c50a0d0fce2df866687e313c476d43db9c9a1b8a1dac0471f520db42b48728810f173404383ca801f003c72743b1801e49e21d5c00f24250e860078ad48703003c91b437b801e)) (q (ReplayFast.packedGroup 6 0x792028c00d039d00a600681a8804700340c4401f801a061a00dc00d0045005602e90c2801b00540069233029d003605480150cda00a4006814700a10036297854100360bac3548081002a14f429b80a11262239c1ff8cf5001a221c19288c30b861972006c015001a007c05d810101de3a02050c01b05d600a400a866d107e21cc98f85d7055a028405389f0814302040878f8f0141043e9888de909a61f82053c7331215006e01480150cda057c0ad82090c020b140af80150cda3e9400d82a9104d00a60b080150cda078c29b852f02ba003400f854102b6154c08780a7038a07242e2838305321aa4014429982ba056c00a80a7038a19b42a9810f107e0a62053c0150cda154c087883f05a6029c14cc2cf0531043e00a853d0a5e028c30540a78a5e15040b086a9002a154c087838305a619b40f1800d003e00a600d80a7107e04041e684d905320ce498f84bf07f612e422c80288aa70054336815f02b6081a169c161002a14dc297815d02b6278c0e34161802a19b429e852f02be007c0b0815b05d60b4c8c98209104e3e9434e87b2855b04a415643ff925e19fc4734299815221dc14c892b015224c443b801502be056c1ff8f911f4a082448c85d70dfd0a6649882eb111e239a014c52f0a821aa4006801f0202056c14c87c31cee00a474944afa3f230b47ae83951ba102ee41f887680a7134c2ba4015802a096402940b989e221e2050c33525a20aec4884053802a014c12b801506521c4400a891b0a6e14bc2a08161107e04a40ef4053933a005412880a901720054108853d0a6e14bc0ae860d095e06f40df80bb005e197c66d8d61186235641c1855300a6028431e862f1acd02ee05d83ff025214bc29b854102c2077a257c01502c240621ffc83f10ee227c49590bf126102e612b801590fa09740a7888b10fa078c054815d02b61c0c00a833d037a1c5416281bf029204a405c82ad095e3bec6ec8f6b1dca15341ff44af8f8611f435743ff8af212ba156c711064e3ed205cc3ff0c7e1c44443401582ba005400f816101720c9c15640b98e06222c442814707fe1504297853d0a6e170c43280b910e20b0472848858a7a14dc44585410a5e170c41f888507fd1c0e17582c702c2056c14684850df21c0a447d173125d222e12f887c910f04a47da487381461804439487d8a8214bc29e85370b8621f4442c33b017231dc63c8fb490fb246c054823b116a21f405c888490fb02a445a823b0e560c5419987ab10fa2322442c31506661eac7c08d2b133921f67c0911d133a40dc4c042ad855e0ab436f811690a73dec7c084f710a6050a43cc41b26bd21ce0af815b0419218e7c08f7b1ae6214e8d18ce2909f05cc95f48418cce172c3344839839a00fc0e345778aee400a075c26f01d51e1e12a8fb28eff0afc33f91790c91179e2ae855b0e51017e02f90b31a5d0dc616383708267134409942e78722179a151c2e70545087618f821c8e9b13949a3408787de021a35bc5f52271197e0138cba8a3704ac28d4371864a0dc2324c30517910cde16383368c8f156c63545d584c6496a184c4fd046f0c8c084c1092055086618a822684270c8c11b41a183ae33220acc9030a0d020635b86470cbe02a411d931f0bae00943c3815f02b6081c3bf80a31072020447088bf11ca231418484d30e3e217c402814702b2235a040c5d5047614bc2eb80250f0e05742a0801b028e0aa497e86490d520684040874d016e31d20d0c21304323172040c52f0a821aa40d0808111dd06860ae81a11222020616480808343131c0d048398476057c0ad82070efe028c0b0815b00360b0c998478782be0584388832305f51dfe3bf88e100a2091c4ef477f8476057c0ad8207011a4c7c2eb8ddd10e60144123888e8cbf1adc11d931f0c8e1adc48d877f0622197c11d815b0bae057400680150bfe180412188e1118a0c0c269871f10c21d3c19882b90f0e07123bfc77f0cbf090c32f88d88fb31c3c17d477f8bae17fc300877f048623123bfc23b004a057c0b082fb04761c4401788650486238418184d30b821c7c9728861057244a20d0c23b0826068480e46ff811a028c6ee88768c8f08ec32346e386520bea35bc23b0cd91a36695821b239d0b4e16982ea8c6b135496144bf8efe1f62122c2450c6a47421ffc4bf107102e605b88c8815302a438783ff01723ed4926825d0efd02e618f80b88cbf093c12388c287ff003400d83ff014a1adc05c833b0fb10ffe1ff80b88c7f0c44192832710710ffe054884106761adc0a5437f860e316205cc14f01531c3c26d884f07fe04a41bf919d015249fc09e8d1d23de02e432f863f037a218c00a84f920f61a3231fc15d001a007c0ad90b103950dfe1ff86b706fe02ee19480ba86ff0ffc35b83270dfe214c33c83ff0d6e0c44427887105820dfc127863f0d66146231fc6ff109e0ffc35b831110e20b041bf815d0c7e1b8c159437f93ca236427b837f10eb090c33246e38216093c19a87ab1f021b8c90b88e48dc7093c19a87ab1f021b8a438c9db13da4a5c46e463f858a213c1ff885309b614bc2a086ad08aa122409e810f0c7e080c8f7463f87fe213c31f80b890a734741ff46ff87fe051c48d43ff907e0ffc48d44bf8632230a1ffc8750dfe210443883ff109e14dc297800d002a214c20f85c500fe49021ffc15f0e1e) (ReplayFast.packedGroup 6 0xf1c00f444983960cf40e44405868e0d0c31e413d862204f44a043a58a2e0e9209ec44906220d0409e90ef11061bfc4c1851708fa25ec20289991a3a47bc65a85fd131610647a0413d827a257a253c2c10a5d0e961a083431ea23d041d28f5c88a740942304449889212144c944498dfe260a223c7d107311036810915526a90ce61bc918b088d04f619c840d027a1bfc4e7413d881a04f422486ff1119112620686ff0622252c20784de888f1894010413d89f604f4206831110ba12521ccc341068601ec1cd413d827a103424586ff138504f62068447073213ec26e8311002e0d041a1862506f23cdc094871108a61124260911f02790e6620683990dfe2702223c6e5081a0c4424a440d88fa121419c831106820d0c1a2903712b627bc4dd807b081e133432e8405073622644f987cf0aa647ba1cec40f128d0e06895844286f70c444a68955233a228219cc40d09ee1c341888347068a18fc242833906f6135432f87d30f5600721bdc4f7062e1c341cc8347068a22444448893099a0dec16087d30cda1eac8ce833105fe21ba19cc311081a18fc24284f7062e1c341a0834706860d141c084470fa60ce425387ab0f9a1f94433807519c623d448388eb0882110c37381190739111e1e68311068213342698947136e47bc7f385170b4d0e06188840d0c7e121427b870d079a0d041a3834507021eac3e984cd09a626c44db82c123de3f9c1628f1e87030c44206863f090a0c5c1cc8381099a134c4d589b1136e0b048ce833105fe22aa1c0c311081a18fc24284f7062e1c341cc8347068a1f4c19c84a710aa219c6718447135626c41608381066226dc17f919d1155111e1a283470fa61f943ea84dd06220d0422084430cf203b408d9355088e023439283df081e255231fc6ff09ee0c5c3868341068e0d144d28495099a1f4c3d587e500ea110422188fb0cf203b416391a6881b13dc386848b08fa1bfc4e182c1088e10344e44447868e0d1426991df0a5d103637f89c305820c444a5839913820c5c1a08343233a22bc65b807b081e1ec43e8839a87330c4431f8447091611f41a083430dfe252c4e1840d0b420e643e68f811ef634ac6b991cf19c64744058810b0c2e1acc90788d2888f18fc22384cd06220d041a18947081a1bfc4d28485136216841cc87cd1f023dec6958d73239e338c8e880b10216185c359920f119d111e1a0863f0e1a0d141a384f70fa61f5420a83dd0bae111c7ec8998888f0d1c1a284468c7f105431f89990e2a105441f86571a3a19e44c98341068616841cc87d110960b0437a4657907e105418a831106820d0c9ad91f71a3a1a2c8f78cb50ac6175c79b827b0cae00840bf918a8caf0d041a28913137613341ee86570fbd1cce1ee81038206110238ac311128118fe1a083450c7d1c0e47d91b913851bfe27a8371204a4cd2357c0f31371154e2eb85528d3b093c9184689865208d2336c8950cba26da31fc30309a618fa32fc9b10cbb0d041a384d101e21a2495d463f8bba1f7487e463d86721fc4230462f89ae0d041a380f10d123332306d1972571182e1a08347097d137e1a0834524fa135426f45c38e9e322a2bac12f029114d629a8c868aa71f5c1ee401d858200722a0c10b0c2e14f6359920e8a6f1fe41ef451f89ea0d1c1a285ed0a3d0dee3858347068a1f4c3b18ccd06f6224a253c347068a129c3bc81428a6b1dcc7e783708a5f0c0c90d451f8fe20dc222fc2c118c5014e1278052888f134c2ee87a6826f0d1c1a284a70ef21db40a280c9026d10161a083470cfa133c8288c68866f0cdc3fa934487030c0c18a934e8623120c1c087e7130613d41b887f70ef24cd4202845f09720c4422344bf81e2110a188c4f506e21fdc3bc82350622321a223c3411272467c33c8447028e226225cc4f506e21fdc3bc864288bf10142418489130613d41b887f70ef24cd40888923004635cc4dd4405890612241c0898309ea0dc43fb8779266a101422f89b71246135c23cc1471111117e1a383450bda134449981471129101627a83710fee1de429a833887ff19f4267844087031224241848f10ce1dc43d687f10702126c1b889a51386133c26889c9111a1c3c0948147124e0c5416081450742273c65192df239e486c47d821b05fe234c3d488ae87031224241848f070213d44c143fb828e22321c0c7f1068e0d141b889a513860dec4e483810fca1f4c38689cf07430c9c11a438186820d1c22084430cf203c468e888c86f70d041a383450e1619f48be87fa86e30d1c1a1811108c10d9e05b8ad6869b075c13782090f0e011400d434b8126493c05b82471f4d0ce61a283470e810cde24e849b0d76117a184c5f1003d059669a816510be1284402840285e71c1439242eda6524a92175c25118e10b4e19282570592478a006c32309ca0032156c1831629014e2ee8052853b0a7407780f314210a7650280f1162104262b185cd003d00360068108846f003411b4299801a0c22142c00d069509ee0068404847b003423c4235801a147a118c00d046908560068284840b00341a6400f801a003a0f2c00d2645073e00683a0835300341c04189801a0dea0c3c00d06e10586006836682bf003419b415d801a0bca0adc00d05d9043e006829c8177003413d40a9801a08f2053c00d04610286006821481030034102405d801a))))) (q (q (q (ReplayFast.packedGroup 6 0x40e6b986b3021600c207ac2611dcd000e0018337099613c407a810302fe141c38582e11012395c3ac810b04f624cc0888fb11392243436f8030820703d419b83450006132c4f9870b02fd03d619b84f1068a000c265810302fe141c17082db1012395c3ac813501da03d47d8811b12260dc4351828f127103d607a81030006138414c812f02a1040e07a833709e20d1400184cb025e040c1a1817f0a0e0e6c16d8d3f10120e8c3ac814d0932084c95c89ba81eb0d0419b84f10006132c28388090eb203d42708347241a1c0a1a3c003066e132c0bf82e1182103d60018337099605fc27882e106823044001833709960d0c07a89c3237231bc1cd8d3f074640021a0c6e50682040c249434180060cdc265817f09c20d0439284511a4d0d1619b84ef0006132c1a383450e1a389207ac9a511f60cdc001915701ea1d9c3f483de87ef0c9c36b873a87cb188425543dd86264bb21dac31518c50e960ed81d922ed0e6612583a50f5503761da8cb501ba207a001c003066e0e6438683dc8733000c19b839913320f9493f898b2542478446543e592be1c34263817e87bf0d041a384c508850ed60259125234a4c921b9c195003d04de21a84e308fe1a8c6a380ff22d23e5422c40dd9f524c92001c3370006264c09b8373098603744cc83b507310dce06e8999026e220c2748373076b0a644cf4373923a0b042788370826f04dc4c140dd876a0cda001c883026e040c00180dd04f60dcc1da89bd042624a21eec4c902fd0dce4e48213126509ee195839881bb04dc441800301ba27ca0bfc347068a13c471240dd82060ed44ec400382fe040c1a0834723de34748fa8679000627644bc89bb098a17f422089e70fce202408180dd13b1000e68e867923ea05fc0818341068e09ec00189bd134a259c262844118be49fc3f688af0b862702001cd1d23de47d427491b90e1e04a400184fd027a3ea41fb881f0872402213dd1f502fe040c1ee83e504f613141ef89bd06e624a213dc27b1a3a19e41a3834123ea0f7422087e71012040c4de841b191d0f960bf83e5138227144b343e5a3ea34748f78003042604f493f892c87bb258c4d2892306e713f4006427b842624720bfc3dd079a13a408191ef1a3a47d42eb867906e60f7c0bf8003137a13c41cd417f879a0f7c0818341068e0d144ec89bb13ce110420885110fd5000e34585630dca148c1a080030a420d0c366817f04f60ac479a8eeb0d7e210c3c790f887bb0f340818341068e0d148f791f71a3a02842eb83df0cf20ffc22087eb0fb60f741fd89bd07ca27621ffc9a507ca26ea1fdc40b13060f94243895a87cb18940bf43b589e20ed20a8c10302a10f7e08183df134e13344b443df898a131c4b143b5868a0d1c38584c90e82202436243a5831a214a09bc111026d0dc61a383450a0e0dc440382db0fa50e7626487850f6d0e6e1a08347068a349c71243998206053a1b8c347068a05641708e24826f04dc19b8343068e13b42308fcf10161fdc3bc814305c2101426184c70992220c4bd8143063235cc1b8897913e649fc06e89e686e3266468e8fd70d3e1a3c4af88cb02c217c414243378206261a09ec4e9076a207c025845706da1594992413782060d1c1a284f502220dc428f87f71f9e1de40a182e10ff6131426689d712d249fc0274103820614dc0a38337026e223425c8898826f04f409b84d107320d041a383450e1a1f4c3f284be827b0e6419b8103139e044409e4399866e040c27b84f5139d0cde29b8147066d04f609b84d106820d1c1a18461080a1fc438587e713e61cd42204137827a247409b8147133e0cde011899902060cdc4c1437b84a6261219bc5430d6613d4385834706860d1408884690fe21d0426b8882826f040c09e8347068604dc49384f3063a04442298c86826f0c7409b84f70a6904de09b810307f504de09b810306f60cdc25c89a486f7040c25c89c2866f47d419b84d713310cde3868103068e0d1427b87410ee20c746438982826f04dc1a1833707310c462d086ee826f0dec081896702060c444a586e50e1a13dc18e807b026e272493f89c10b4210641d2413786820d1c1a1834509ae0c3c3a081370f9e0e6a1bdc4d506f60e66386834706860d1427986bb0fe50dee38681030622137c4a541038a6e11f42a98103073a0dec4b183990f9e1f9c30585a686f70e74081853708fa0dec1cc87cf0fae11e41a08345012613541ef437b820614dc242837b07ca1fac0a3860b112a0ffc44943e5873a040c223439d8206154c29b847d062224ec4a3837b0c5e25521bdc4cd06820d1c1a28fd9233e175c33c87328207154c188810306f624ec20a894c86f7103c20c896c82070c4423e8553073a14dc31d863d0206103c4ba8147233a21fc452860b232e32c2081c55306220d041a38345127625541bd84cd1fb2467c04a85d70cf2040c1f2463d862211f42a9839d0a6e18f4317c62f028e21ea31ec31108fa154c1ce8537081e18bc2d3c14710fd0e761ce89628aa711f44bd85a70c5e169c30587ed0eda1fac3e883110aa625541cc841922ae32c409989e1121a22dc04692828aa71fb43b687eb0fa2169c188927f18be32c445085530731182e268860a87ff0d041a383fe8b4f220c0a385368aa722c420c88a08a6f04f448e44df881e13dc26a8341068e0d140498536878f) (q (ReplayFast.packedGroup 6 0x644208824905c22a2a0c8c31517d629dc17f84f717ce0b0430485e50a32042c56986b304d2066c42c4177807215640bb407996ca003c0a780051a3a46749ad80a10b5a01e411d84110c4e06448eb83710df6166a03cc00f23ee4d6c68e867923de175c8ce8075862a29dc59782bb196e2eb45eb87ad012a03cc8dd400597ca2d94002800f049e01e403a831518be077c510830114ee2fac19985570f56126c7c08f7b083e05140a191b10403185c10041df809a030405f84ab04ca390203ccb65001e053c1278075000a01e45f5831503be2f9c2fe82c10f563e047bd841f0c2e01348e28d7319c60806058810b0a79077e62f800e80f30c5424791f726b6093c5978b8900f22f5a03acb65049e003c002814f0d12317c05f84ab21d500165f28bad011e01d45b28beb17ce0c54127897f0009023e00783a1029d01d65f2800f029e2d9403a81df175a4d6c04782dd062e28b459f927d01de0aec3b387a30e6a2a3a0efc477029d023e34e8a2080eb2eb45b2800f029e023c34491ef0bae47dc68e868b0d2a19e4094935b0e1e105418a824f17d62f5c59784f701e60bf415d807510663e1c30487ab0f5a0c9430b80b102163dec3d08ce3151e1acc1338fb70336077a047cbad001e053c25580bf23ee04f48f78b65049e136c20a86e51caa391c72e82650852078c11e8201070616c42b88e351cbe156441e822c80f30bf415d80f3065a1d84339400589ee10541608ca3238a1eac3d880b501663e047bd87570e9635cc3978ce30b3e043430d86190d6a11a40028079011e037a317c203103d182e30b82848bfb2bbc19a82c1150d17be26284c7176d178e16085db848620a204ec09d0035176668e868b0d2a058435545c3812a17840fa45bd8c0a17cc00f459f8b3e176c3274411882228dc1218a568b4f184c836456d8b462b4a2b5c419253d154e00284688a6f02fc2558e4683f307e417d453589e21d442d144538bba177c536400f801e2fa2152c5bf0e11003e00782a502b60ffc29b831514ee092457787ab1f022fac20f861708a614d4124831515de1eb45f58f8905c2154a229c249062a2bbc3d5841f0c2e3e045f584530a6b2f949458d2a88a71b94124831515de1eac20f87ad0eb243245108beb1f123dec2ef85350c32186c671897f1bd233ac3358b2f0d861a0c2294537860629dc1248a1b0f5a1d6429b90c9144114de40e8be5060629dc1248a1b0f5a3e2423b879306521c4429a85370aa72f9c3248b2e8a6f04a48b4826905f602340e888488a6b177c5eb84cf262114862e3857b0cd612e62f1861f105a12e226fc2c105762cf220fcf7b0a41003e1ff815b054a107c007883f0606068418a84df06661eac7bd92f30c2e14868e78bea8a3f1c4c807400f8656052419484fb0e22075c09480a305f609c428f8161001d147e303820d0ada145c200400f8d6e003a20fc15b07fe0a9420f8f7d17d5137e1278f7d1815114e4018452883f207420f831506060ccc3d68f8917ca43f45d6441f849e2f92152c3ff083e056a001c003054912e600187fc88d3000c4004457800640fa229c0030ffd00160018004883f0cac2ba841f017e2b4c8a487ab1f02288405b8521064e4584193871122921eac121812917ce02dc3cc82c11ca20744840441f95a645243d58f8108ee12ac290415b8972137c20f83ff08ae096c28f8423144211a40ad84d70a6a1db4430898508a514d64c2853482b70ffc28f841f08ae096c211846914420c3c26b93690a6a1db443082cb0b7e056a1a3d111022d056e33485d702b60d1a29ac4d71f624324523446984b6180495881d70cd206e410444578a3e0ffc20f8a2108ae11a429a853704c248ca29ac4570846150c05f8535095639741318e4701aa035c6f28d870a9f4cb486e45358d66098430092c90cd20ae42ce81b914de21143798be688af108c22b85350a6f12ac29087710eb2432453b453584c2148e30092c688af108c27d902d0a861b1c31286fd00ba098c334441f88ae107a234c48908d1115e202845688d32f9c8438bd6883f147c51083ff0a6a02fc29180bf09b21c44191902d0a86163c93190cd0ba614dc20f850d102e12ac7308c771cbe397482f864508d114de2a1902d24c6174c294858f219a0c8c38880bf0b8a12ac7308c771cbe417c23486450a2e397229ac477017e148e060804d0956398a290cd2b17d5147e5b38a21175a3e445f2451183a608fc0fa44e384c24b2226fc4b9029112fe03d92cc89730ffc0a38b64895702dc56944999f4e34aa23cc0d51bc911c603d8dd086bf1804051835e834309540d0445788ae2882234cc0922e62cea22ccfd30a15115e5f290bf14ed0f6e57983da88a72f9c3db8b2e87ff0ffc0a7444783ae09547f5444180060c3418e84c90a12407440388091ef63e24671933d0e3e19ac2bd854f0bb22052208c2491555102e1348cde866f0b0c19b43ff97c62f1c1ff440584a610121ffc3ff17d248cc12e84c908162fbc575440b89e2108443c8a3687ff325c1ff440585924a721ffcbe915a60fee2648bee87bf106c5f2439b8992237c378434d821e0d321b8c2330b7a11c21a3d1cb0e410d160b782690ad505f672682c302ba05f433b4343a3063f4c2014341859e1a6a19bc26919be0542170c269058a406213dc1d704a217ba0bfc2e9147105463b8886719c6) (ReplayFast.packedGroup 6 0xc0a740ad8602132c27883150a0e05640568e5681b70bfc2964003800613bc10d4003a06e0c6c280814f0aa2155c00184ef08262fe4406874b0eae2a0404a85e1049a036c32680b10c2e07aa157c6df1036178460b42a394fe177453d4141831a4794157810b02820a8a2a8c5010aa2053a30dc32520bd154664b800289df4784001449f831a448c638447189d247bc24f80508333009c0cc433d858e449a18dc4f1098e141a04bcdf1012e4b4a084cb9922ae2c6a001c00315822fbc26484c300063b4c084833d0636106c24d8c2883e307c45d94197832e113219ed2a1175d0426769800317de132426284c302122eac5d9823f0902206405f8bb1163e02dc15f8e47067a394218dcbcd05322f3a10dd037176907c68fa8baa832f47d494441099766463453540038826000c379903715b9000e00186f309de042440d8ada8213155c519409395fa1e5451f405797ee1e5453d403597fa2cdc8ea8bfe8007104c0498ed30006186c37784c7006a015c8f786611da64a342ab91ef0bee012418d91990c2e028436885ad0aa2065c1bb807e80af186c2ab80ab0a02015a049c4131da61bbc76b91ef0cc2000c7698ed7258a131c30d80350a02347418d9199084e02fc72e90e10436207c7508f11261e0cf46e8811f1e4d015e21382411c2100d601a8003258a186c2808427146602545588e11261e11c201ac61b0a02155c21380568007186c5c0800323ea186c377870f0a02155c2178d4f012613a409e91ef1a3a3d0424f868b0212488401a846b189d024e26380ab00ae38444fe81f10c55015e05580931c21000e30d86ef1da614042ab8b81085e015c8f780030cc114d629a8ae682470afc09146ad849a178404a8c7e8c37104c2438ed30a023b5c8f7861b0d591bce26385348d5b131c76986ef0aae3b5c8f786611a3a158c094870f00061bcc51980951c2207f423f86ed08f21ab2379d1ef0cc20c6c80e861704c61bf2001c0bf1cba131c277850910121f5c3c988071ef63e0406086f306ce3d8c8c480028cc302fc280869f1cba186e21586612465024e049809513ed0906049809513f5015e05584c70a0203042158f631c22015c277850910121bfc3ac86fa80af090456e40038c32186c6b98d2b19c602cc5198057021a1ad404a824d0bc207cc00183e08dff20243ac84c703e2288c6f88a7a8483090404a8a948dfb170433346fb940637c451942418c3a28a41208a808de7131c5fa8ad903e22ff2377ced3053213a476b40ad823602b22e1c24d0b8501e6022807882b71c5c0ad46ed863e417a1d3c3a70ded0bae0eb82ea8c630c943184215864a08522a9c54b0f950146028872486af131c2628bb886ab0d5c1aa85528dc71a8439146df952a177454d46c7979e0a245ea466f8c3a2da20d4c3770cdd06060d4881e809306040248045103d0dde01d83768c5f041c042881e8333075c0cc433b804a1b1c9a041df98be0cec8f781df0c5d1b6674d8e990dda3a120fdc1fb1d6919ce36c86e10ce5085e7888f631d8238447ae8ef71dc2454c2b9821724891a3e05b8ad88d073bdc7a88ec1105e3d9a31fce8f02323ada1bac58506e9155e341884c88f30c7c28f434da5ea18fc06b80cf1b0d0d262ab868f08f2391a0ccc199069a0d2417d423184a620ec0cc82308d9b009460e86c78bae49721a6c27103360d32339c2970ce51b0e26384c517751afe2ad91908d6f13f492140eb813a04e408980ea8d4702dc56d469f816e2b72347c5571cb9073620d8bcc80db01b403181cc8d0b04ac7fa468384ba3b4a08ac199022a438a33bc4c9098e2b32339d26d003d19b64038f810b45039e07383f88cbf19f46c1465d8486323232bc0b7155118fe7888e47019a36a231ec71103ae1b8a313c31525b918262788c1a8c0b02dc56845d18836105c5c6408b8ba2022a2fed2630e7117d608a8113003517562ea8b0716ee1a145b845d596e62c2433e8b048b630bbc84842b784d20ada2cfc6070bea007a2b8c1a1017d15b60eb8251040d155e2ab80cf018e38422abd16d1e21111633e84448a7b106c2098bae806b030401a8f628a6f046c7934281804e0a0228ccdc905ce30dc79744df88262ed20b2c0f302c905c60eb825102e10dde01e881e832f0ddc0cb859a8957041c00d8099103d11a60048107103d027604c809c888f181435643df898a0f7a20fc325088d104613787d887bf131c5df42dd8a02052c03ac075047648cc0024075800a01d464b82dc86e3057462b432186421752197c013000e041a16ec537000a098c03ac00500ea48ca141c819092507ee08c8e8a80eb001412b800f03f6207c0a3804f0476023403a84ab01b61d4c7c0856c83f7001400781fb028e0b720fdc005251e001418f81fb050600140a3800f05bb13a411587248507003c2748129000a1c3c8fa928d1fae062492a8c5f0be20394083800b059602a40ca82b283f702fc2558005028e01d42158e5c81cb0064072914e83bf13a4094870f1fae34742b185f303f61f042a382830d59023e12e925a80f347ac62a932480eb0f7c5f14005801e001493f8149001e053c002919d23de34742eb85eb16ca01e4047807483230af419740758cf2064403a824914ed01d626f8075039e0c545f58a77196e1eac7c08f7b083e185c6958d7319c602c4255810b0d664b2a0c8c67900a2))) (q (q (ReplayFast.packedGroup 6 0x23a062d3430a1613240e6408f900e20247c08f89190e0b5c18c86770e3a2b32004ced3018a3b5c0568501001214f4215808f030e142c4038f81015a04446438ec1063205048fa85d91585023e0568ed7018a00240c38ed7015a14f428588071f02140421580030222044c76081410dca023c0e74141830e3f2c05884e9015a1c9401a80030a0208ac40f8ac103c24c9c7178116801313a417d8008818b3b5c0568035000605040628bad02ce000c01a80ad1dae05045d680c52686201c7c08035266a2d5a062c00f07620314089928f158103169a188091f12201c7c087111822044c7e582d7016205640628bc71599031638f839d018a08c454f415997a22f2c5658289046229c20a0c0ad006a000c12d81590282059e2648de307ea2caa0a0d343100e3e040a086cf18ae059a0a0c26d02820e7499a8b0082b32f0c5ad8b2309920c0c18a84f10576056212dc0ad006a061c24883b1268620247c488071f023f2c058825b055d0dc636b815d01021b8a1abc357140e03cc50a435781de03c459042858c4a0a12136d33516bd059e99a8113154d050699a8b5c815b00d4136816700062f140a0835716c20c541fa80ad18222cb450e828307bd0d5e5e78b6109da14045ea86c51012204c7c4874f0d8e101c5398acf04a2137c215824f1e21065e18c93148283000c01a816704da2f14088831f09da2f3c0cb849d0836142c4038f810fde447423182c902822b3a0cbcbc5063e044c64a8ace82cf059c1368197006a0d5c321841b24010d5e08a92d506ae47d45e54197875200d40c381150996065c1b84167806a059c1d8c4c91765059e08a800300ea11341368115089a00d40018a1717862f040568b5b061e31940b3861d08a646a4562426d806a0ec476b826d09922f541ef8003178a0a0c59683f516ce2d821d8c3b104da13142618ed7006a000c1de91b923ee2c842f786431f021eac2a48b6716b10ef676b83b104da000c01a8075077e2d9c1de828325aa0fd459443bfa5aa1b0a1ded2d516b90ec613684c9177a127476b8003006a2f0c0888643063a3e0464e87ab0d762f446758b2b0a922d9c5af426d800600d41368bc52686201c7c083b1266a2d821d8c26d006a2fbc64b8ace8753000c03a426d84da3b5a190c3210ec50e06163840a86e34b5450c432d85760bf41964237846e04cc1eb83d107010c863f78f9c846f1d8c1908766811f01d4274823709d614144038f811f9602c408883f106320c8c0f0808f15b107863888230839f217494286ab09521a548688fd6801347bc2fb83e5258a04a41918711050a189428d81cf010211e40f080090c5d0cf614286250a36073c040851f211a11a40f043218fd20f3a152c69918de0b1c2fb85eb01520a920c0c43b0032004c993818086370b1495242fb87ca0dc42fb8fd6854f000c007429f858a469a14bd2630c66164c10e405785863b2a01ac501029e104c01a80030a02155c02b8b6706461c44215814b053e353c68e91ef0ac6183c2e785cb05f612dc37c822b1d420a5c29b429f86461c44215814b1a9e3b0468e91ef0ac6183c2e785cb05f60a9c25b425b8c52315c12d90f1053e08ca0c3c00305b9015e2ab831b0006003c263841309da14144048f890f26304416f82d700ae170c0c3431b8aae000c0078035063618a412d90f1098e104c2768505100e3e047e580b11f310c6e001800f098e104c2768505100e3e0488e8adb103628ca157d11d15b6447455091d515b10a0e13482c515d1076668e86a123de04a472689850b9e11c432a828482fb04447604071864e1c44134812905f6076493682c302f605f41d8803100e2402a10dc58f07b507760ee861a842b09a4162816f051629e48c94187a6ce29fa09dc16f0ad9024e83c92e1020d01e63428106806b3b4c00182151dae01d4971803500f2131c27684130a0a20243f38093251a47d468e831b0cf24a3c98485348127131c27684130a0a20247c48793055e304416f82d70e3e2a6c2e18c1680f33b5c01a800300ea4b8c20984c709da14144048f8900f247bc947866080f30c84049403580f200d40018ed700ea4b8c10d82cf0e1e04a413486ed15d2074418f84c709da104c28288090f26201c3f78f81223a304408882d7030e170c542813b147d050612b86b30281061e088831f09da061c601813b84ae04ec0a0421b89da104c00185010c220abc10d4079806a000c76b807525c614041418413098e13b428288091f12024c12d8984806b000c76b807525c600d45b380790637131c27684130a0a20243c98a5116861ab46084079898e104c276850510161d7c18d82bf067a0b2426384ed08261414405875f10121e4c4038f81223a304408892db05be0b5c09280ed0b8601dc40f8a3f00f2095c8f6433d8592061c08892db04ae063409280ed00ee207c03c81c48637131c27684130a0a20243c98a99182a09342f08095060a1dac608428d8222049201ac4c709da104c28288091f1200d2140c6b30c61085610a8ed684db000c08a807484373d8421783bd09260efc1d483b31ed210f46ea8f551e8a15dc85982f8842b000c03a84c7022907ae1e984428127131c049418782262be2049c1130125045618e8c1082270c6460840fb8daa0c9409482c7042a09a4136833d022a300400f8113030e1e6c07d801b051a077414040038a02) (ReplayFast.packedGroup 6 0x2e4280800906be125a038c11700e22b44018816515b501c60388117801249fc05cc19d04622b5c158831d0462155c08b83cf0836182435180b91465045e08b841b05620024001874d01823b4c2858807063e0b2451c817f10c609c489f8372822f0024158823105a2106c27885010a12201c40487a10296155c01885010092053c5198ad101e60c141648117063e28e456c82670d0209fa168c4c515a10ac6118828d80062b72118c2b10b4608c49508bef051a3e04403850b17ca11fc2e842b184624a845f784c917ee00242d1877710d608c49508bef051a0c648ca82b125d62fd2158c23125422fbc146849d23ea168c7c088070b561ddc43587731f9e1dd43ce80b7063213c400182d1022208fc0e9814508c10a362628bda84630f6c0018bf8843b187411842138b7a4afa0cbc10b123d0036088800480073b4c5e382130062000c5b3850100120674006814b09fa01d41d8850b032e201a109c21d0836000c004800d017e13f4280814b00ea317c1398049043a084c81186030be2175c519824d0c16320a10ec0030012317c13985010296012400684fd00ea02fc5b38ad704270444001800909ca1c9400684fd20462d9c0898319093a321c64e87731f021acc3af8807096e142c87390cb056210242248077056a0a3413b81208007084c018800316ce0fec1ed8b408427155c1e88213001e0f7c26483d3099213b410e842114650f4e5b39343100e3e042d18ad687a32d9c1ef83e508360f4405c83d287cb0e6c5fa43df96ce2fdc56d83db883619b428543d3884228ea1e8c45923a90f1e2c682b2822f06242d982d5063e1b4c0ca83ab26021124032826f06ee41142438116878b019408b43bd84aa3f021d5c2b3032a06221cec6250ccd0dee58392d516150dc63378b6e85170eac1454159a2aa05620ecc4cf03b10d2e20a834a8687134495941f9804e07e20e6d19d0399087e18a821e828304ac0a0400384e6000a188c4f708810a6e14d867285bb133c32f40e58256039216cc7130a8d0b46549934515290ade54b93451535077e12c81de8533172430f83c51061087e18e83191559087620d83fc83f713a48f785eb00a1077609681dc83ef066c15b402b805605aa0cec501029e09cc1a08002831707ec1ce415b9d82045698d8f268007000c769803106320444089849d193a1acc18f82690586045410e8985033a0a2a0a2d0af043d0456076831909da116c0898111093a149464e82b90d6644f4999900a8007000c16e410399622a02001ced30062040c0188115000649fc278924f1f02201c09bcbef099216ac23f8b90822b00c4001927f00e1040e08a810280e301c45f74103817e1404081847f0ba210b405b8e5c822b14040a58137022a2fbc2628bdb25422f8208ac50106f6052a081c10309920c64210836705b1040e18c84f1016e05147c0880708062f7a038c4c9098a2f7a018caa105323b4c038803100120cac0c5815b0992044408a869f03ed00c6280814b001204a42738557063e09a424386d506e200bc236803080e30a64769849100e200244a9818b0aae13c42648507100e3e041e3831d020631ca0c5c4f112a60b4457e818b100e100c1888ae509022bb20c5c31f031501c6280814b0e2204a403886ec85333b4c004850102960a6456c8557077a1bc44048f89100e13c418f8269058628e414384c9147e0c3499e83430cf241dc57343bda4fe2b6a14cc0091dae0a641de8af515f613c443c855714750ef62ab84f1077a0f1c18f8269058628e440386f10a16106c57b43c7947e2be443c8afc877b1c440948501077a45a407f808d06f60ffc16186ed051e3b2c0e8867902c60f1c1e7c4c915b50f1e27885071822202416b87931f121c7457b8a3d049a07ba1dec4f10a020ef428388071f020dec1ff8c8705ae2b6c1a18ae109e202e41a18a3486f704a4388837b0d6d0ef626484c515c90a66280814b103213c414c84030a16106c57042998a020a64094870f100e0ef42628ae7058605fc37643bd8a020a641678807077a0c7456e43bf8dc2065410e43bd85b20c7c1348a390d3d0a66272829909250ec620d8b3283f716a40fd43a9838e20e4258439d9b3636d408d8d9086430c8495c437b852e174c3764371897a46b219ed26d01510c462d585a5157a123457242fb8f4a28e202ec6dd0dae0174144427f857e09fa157d0cd0a4e3f0a153c31509ae4d32144c401201a0d8c1e3428580e6045a080c007020105667f3815884db0c7435d84ba84b7219c3b8868c848b074c04bc30b012d077e18e8f811ef634ac6b980b1021647cc39881de84630444849422ba1ce0fda111c1431f021eac125420d85763e8c19641e1858209120efc325093d012627491c1009100d61f280350d621b741b8417f85de05fa0ecc4330889073e9a286bb10d21d2418841cd9fb2467c34580810b5a17ac2fb935b05aa098c8eb81a30a2e0fca0c3c15d1981059e98c910682b34544106414183ae0c9420840c58b223fa411940ad825218f2047d1ef0bee4b1427483e502521c44193803505f60cf201ac3e500a2149c14240099da600241618ed7025202b47268b6700e200d414181d903be4b22038c2c30d9e3b9c35582230ba60a5a01acb67006a02b476b800905860a9c0628071100e3e0464383190d362b3456480b9146101c6038837b0cf2)) (q (ReplayFast.packedGroup 6 0x2a740118b1d09ee0d2a0afd35b02be4a3c57f415f941e13448ab87670fd202848cf84050cf24c242428b4c82af2c348ab8b7c829f4d6c58740a9828e0a72044ca5f25aa2992038c32b1726001403883d1005e1c3418e8c870ee20c0c0ab8f810f564b443bb886b232a3e24094853b069e02a45c7808901f729041708a2e811308ec38b832b01f6022459987a905e503ee0048aae8113108c2914071863a321c3bb886b232a3e043d581112126086430b8b8f01124a840388a4125e62a72038c07126b62af2044c02f0252053c07d8b1b174a1ea42df825f24a60ec40b78abd0cce05940448139104503ee0248c5f01f5053e5318a650092299a055c3810ee102a627a831509a61cbc671834f262215ec2e386bd09710286055810d1bd501260a782410bee17ac05485ff054a057c0e68049014216b416681950b36072c24781a8839b053c0e68148829f053c1318ee684833f5c26d92b482bf057c95a815f0caa3b9c0a7415f82be19443808ed48347399c73580cf1c29057e8cf84db1102057c34586950e0a46749ad88410cd2068c1d4415f8ca647bc32d8ee70291043612089f881f72ebc5c680b5816a0c540298b9080e304a431d80fb058e057c0a28070816b0b6c1d082db016a04349ad832b163a0fd414ac4850009043695083150d3a283c09480b50e1e093c08682bb00064d6c54e82951efa0ac2086c31506560cd43d58f81190e0014242814e816b18ec0278b8f07ba0cac18a869d141e093c16083350f563e0464380051ef610542148b93127e11f427b8d2b1ae646c48e7840d170e02d4059810d0d721ad430c835487bb0c5402983dd07cb0ca41efc23517210f765c782c115620f6e19585db206e13d4002429589ee1054127831505fe178464581451f0e20cc3d680b10c2e1e4c14a81d10b850f5e1ee8ab0854f2e445c682a714b50d7e279835e87a704a4134931322d101c623b807114d10f461958005062a0c0c99a8f810f563e6a1aac3551e810b6e31d804e83d713543f38759257203c421982db03d61d021e7c06f1ce90c4600884e90e1e47bc4e285eb1c5e0f2c40f83110981031606291148483078c120809114190ef62bf90fa86e72ccc0778372851b0a342f485971b7d0eee2078419175d0b663928fd705b2111a11fc0bb047e03aa184c60306110ec61628512874b3b0c6e981191d450dc63038361211d0b9e1d78fc4815f0dc428c82e7015d0e6e78e8f2507ae37fa036c06d1ff90e662b48ed486e314641b88393070a370a1b8cdbb071a3cc207ac0f506e22ab217ac2f507490dee15f874483b713ec17481d703b617f48b0415d82ba45821b9cb3301e628aa1afc2c10d760c5c93d4311886a10e408342f39572090c5a842d194b62e443248b0e85630b84522421da6b647dc083407194f601c4170811326b62a2410e8a3c80e329ec1958005049e4b4403887aa84af13dc18e86c90285073e15d80f313590136131804f04ae0b4456d825704c60bcc158823b009a051c501404d80462b740488fd90bae467c33c8023063a13dc1888ad906be2ac420c81cf0ad620cc02688350eb232c423e8ad086bf120c96a8ad28623467c9ad869715422b448ab87690eae12fc2478ab085e7097412b8a3285a3095c12e8a330562095c0a390bf14050ade40c8b328563095c1318ad6855b3a8c761829b82363ca2146c0770a2e14742f4427f8abe15943344271877601041b541f7864a1b840fb400380060ab212ac003095908f60018b4e846f000c524423180062c92107c00316710826001841c82e7000c5d0415980062e2a098c003162903ae0018ab68177000c5304083861604c202fc06d07850026128800900be08c4979406d8912454202fc25100120c949a081d725e6017c28f80ba80bf17ec107400984a20bac041823d0252017c11b884f0011017e11e806d00be0b34175906d00d6018c09c818a80db0c940eb81290a3e094497982eb02c241b40b9884f0ab633c202fc2eb22760634192831b04a248cc02f800f00da0fd417580b11efa2de45ba8b6125d21dbc7e5406d86f63df45a3897d1689017e11e832503ae04a428f817105d6020c12892f3031a17d418d907101d6018c7dc90050d52082402f81b90315017e031806f00da0b2414d814f1c7e11f4241851702b212bc34180d71b36371c6df8dd91b22017c6ed423d8b4e0baa11bc5d70bf60094004423183ae4bfc7d941d98db618b20d2c0f109a210cc27a8236833b12ec25986e90e89066e2ad90048333136c11e4183865245820bfc1a5013a081a0b2c243250104de0018136809f000c0274145862e0e6209bd18d009d020627481291a3a47bc90180870101045e82781d88227000c0c140818ce2020207ac66f155102e611d883680e33e04321403185e60aca001ced3178e000a004c1d7064a147c05d825503ae0c9428f83bd03360664087820880073b5c08b8071017218ec0018557001200c42468adb1466231c5588417062100c60188adb07362b62004c28d0007000c03a85a31f02201c08b813700e1000e18c811700e213c400480030b4602dc3ba87731f021e747e788070b5612340898111093a132423080f514cd000e08b85a30eee21ac7c088070b561dcc7e787750f3a02dc18c84f10006044c088849d0992118415b80f5847e074c0a2400981723b4c07a845b00e2) (ReplayFast.packedGroup 6 0x1e5c0508a0f18be016c1858089157e024428840898eb2054202dc1590092008c3ac815114d101263b18f810092003c88e8003161e0d04558404982b211f402d804900062c443b18f81029e0d0455940498142283c5c88049235e2e3a02dc049171e000c3ac80a1141e016c044908702a22c42044c0030eb2054458d405b8142283c02d8ba8809305643b18f810092003c242815880071d8c7c0815901720224001800f0093190c23b8b92800702243b18f8102b2008c5c991f50142000c6b9810b00920b2c0c486d30755022605c81590ece1d7c5c780f901b6008c5c987631f02022207cc76d10c202847d58a0e81b702845078b9f0222048a05cc159090a09cc05080b5020a05640548b8f057e0b2474540b588fa0562059c6490cfe211a050c01d028e056200ecb490007000c5c9929908ee2e3c16083db003a2ac2038d0370009007694c80b3103a00740f180710e2e02841538a0e814301c419580a1000a02cc94c847712fa2e3a050c071253202cc40e801d03c63ebc18a91e9171e0b745c38315003a01c4059929923d22e3c11387ad1f121e4c38b881d03c63ebc194871105fe2e342ef83d305a101c6059832907be4a6200eca5b253202cc40e8071141e2e3494c8329046a2e4412783150606014c19987ab0f5a3e043d08b7b015a04a494c832909f6075c19591f10146007457985b1266a167c0ec8004803b03b41339299003a0b04050867f161d02865478b0e80e34a640598329046a20741958071000a0c5418093350ee23e043d58c43066602e45d24071a5320ca411a8071014211f405a40a1862a0c04017921b06660ae405040b5a53247a45c787ad1f120f946348b8680e34a648f48b8f103a01c43d687591f1202d427f8f8d021101c66218071166502d623e92988167000c5c940a184760812038d2990c4e007623b8b8e800700740018ce310da1d3c10c8a5a803b4a64359801d016a0c5c27b834f00e2215c29d87ab0f5a2ac47c08f7b011234ac6b9872f09f202c4059810b0c2e15ec7db829908fa3fa45c3847b086217b2038c00314b500760508b90800702845c8801d2532036c0388003090a2e3a00ec01d141e03e418180db016a2c5c0d084f70bca2a7207cc01d141e0c5c07d816f04d20b141d8817b232603e407f867902624a446c18855047605fc0c988628263133c2698b7c81f7036c0f180b5069e04c200ec14301b64a6412f80fb003a2e3c2df8145026a2c320a2c6010a05007607d801d062e4a6419587ab0f5a3dec7c491951f1a001423e918e8287036c05a8b3301f70b141a240db81422e443939299170e02ae19583f501b501c6181832b000a0d7c5c783170e564a6464380ab00e2283a050c1430602283c94c812905fa0bfc38780b509ee02845c785e3028a467407d414594c62ccc3d48ab8828702d45c69299233a050c26d870f028a3f5c2eb831714b62dec27b85e504320254124876515621eb45078269064a1e4c09491be828b4a648ce814301422e3c0a28d1d23de19e42eb8b0f14b62dec0ca809504922e1c0798190828b04345878a0f062e0af431a8b7a828749fc5c680b5816a051462f8a5b062e089c3d58f7b1f0213dc9508142828b2e4412792d10f563dec7c0831709ee0d3c0a1d1130286338c8e78201156102d60b980b51706093c96887ab1f020c5c1e884f7028a0d3c0a186d5032e2aba0b9d299014205165c7814503c202d455741459efa13dc18b832505c206340a281730f563e047bd92d70286338c1779292828b0ae415e81451481065694c80a10099000e1398003062e0c0c16083310f56318c19580eb170d05ce90d92df05fe290209bd2d5162502ee520919d166502263218b88809b04dc05d804d08fa2e3c96a800f011246742028b9d25422ad209bcb8f017604dc05b8f7f0d76036a09bcb8f0176013407587ab026e2a941eb8a2f0c4e283c54e80ff076104de026802f026e05cc57f8a5318761ea20b9c3cd016a0b840984137817601345c780eb0f564b7c7be8a5281d73dec9a280db88fa001205dc04d09ee2e3c05d800301b608f4027862705fa17943d5841f01d5036e00184f701b605cc26987b710aa3e047bd8d2b249e473c05883e701d5036e2708136809b13dc5c780db10ce1dc43d6819500064b7c927823d009a13dc92780eb031a0a4a0cac0db0ee2219c27b831d171e4d1439691cf0d66185c23e8005249e0b4c55a40db879a1d646f88a0f171e3e243ca81951f021eac0e681e301b6000c96f8095047a0afc110881f1c5e000c182879303c60c7438682c923c203ac11f9075016e074c98281ef04ea3862110cb8f0eb237c450783cd032a3e043d580db00064b7c11e82bf012a04e42138221059237f206dc7591be2283c0a38b8f032a3e043d580db1691073618e8173028e089c5aa41958eb237c450781590c8611f403a415f8bc2105463d414fa23a40dc0074135860231643ac87ad062e1a74113865d09aa1b2c098c13116662a74520919d0011028618b832b029e0bf415d83310f563e0464382948093283c9ad829d020a01245a58b1116fa008c18384d5173604d418e876326a23e0477381cd04a60282024ca0f02be06545a491570ece1fa43b18f8109a201247ec919f0046175c33c93091dce08ec0e68ba7157e128c5c241cda312121455a4195a6b601245998aff161a)))) (q (q (q (ReplayFast.packedGroup 6 0xf3421480d1054607a40c1cda7025a3c12068d0951fe238bc06840cb9e1a372c05390950196396a053cf4b025a372a010c0210306437a01dc21b0b6e16ec01d809782a22eba01dc55f0b76149c01d8097222a01ec6df40978076157c2dd80971e0607040ff4097807616ec10d85b70ab6157c20484010ac2033c06b8f45012e29ec0f48d9d215a38a204bc21b0b6e08ec2dc855b0abe10245fa8401011a15740518fad14462fdc3aa876d10c23eac59982c50c8d00ee2dc855b0abe10242db821b0b762fd420085610aba149c2a28145021a00ec06780a7012e088488a8f54814f3b7c88a90951af5025e04683cd007207a43df8a7b0f06028c7d68ffb14462fdc1ae9271230100ee2dd810d028a16e42ad855f081216dc10d8bf508020f342b0855d0a4e151404b803b1da207046cf4097828a013c88a83791fd2451423e8bdb012e06fc6d4409785da2ccc34082bf1b6500ee01c803b037e07046d680a704f245045998783012e3fec5fb867d06b900ee7838da5038606bc01d90451dfa09e41768b32844305146ea421b8b76053a106cd8f0262362a104c20d041205140a18db0841b3c646d781551e4508266d581091e35081675f81451d71080609681451e9907fe0ff810d026a36fa0ffcdc7028a3cda053c0a71e9e373c0968f3e83b33b8499f80391b71029e0538f33026a36f2053c14503b1016e1cd80a700b5045e5d88bad1756045c5d9417782ee1cda0fdc07b024907e60f0866883ef37440968f5080f3075c19287a900f107be0808f5c83c3109498641df821607dc0fd41d99b8a04346e741d3830e188400b4197a1aa065a0e6cb63009a2d5a0cdc5730aa5065e68a82b2802b434c00a4195827241ba0c9c00706d5064617e86ae8313002c9968346830315c4051825f0691045e08b918282f70c3c18689fa82ef086c39c417387060d6a0acc38306b1055e1c1906280070e7c0014155872a000a0a8c40f0005053e20c8002828b0e4c00141438722000a09bc38f000504d61c6800282630e2c001412d8712000a091c387000504361c2800282130e5c00141018b42000a042cfef010900061c5800081f715e441240f985ee0bd2077c38b02ed016602c83bc81b719440cd40bb8abe09c204bc0970e5102e69ad8112816b0bf410640af89ee077a054c013020102060028023001d01ee03d800280bb392c02e8d7f1bbd014626d85e70a1e347438080af00a20eb42c585c503f602041d6858b26aa0cbc7f84051815e347438091ef09b6179c287870f016a120c2e085b500a2183c8ac85390b9a0604260405189b634748f785bd0ce202a426d91ef0be6014405c40b59a3a1c0405784950006136c2f3850f0a2e02d405d83770382441c822807f01b616bc1a483bb0272056a06dd1ef0b8a17fc0fd83108177145c00180af027a0a3205cd031079502d60578003027a145c0e1828c815f34748f7850f0e1e115422580a9810e4d52053c3d922e10286821839906d1025e26d81128113159482640859fbe43cc1174001841209543f1800102a9017606680c91ae9016e1cd8dfb07aa37f202bc3c3015e000a026c3530005012623384a108c9011627986bb22fd007602e8cc0800700740ac80490046011402b91f50006317c23e805a80070284507800302b201247ec85d7009a02240118045010a290493f837f14b10226185809123fa144424d8c250f21021653192a114d1015e0ac8049008a000c0508a0f01524724041805702ad01360ac8049008a000c0508a0f009a02a4041808500af317c52e9157148101360ac8049004601140508a0f23ea015c04280ef163a013458640858006028450791c901062abc2028a5880b72e3c0508a0f17260c740268b0d16fe03bc1bd4057809247d45c781590046011400180a1141e317c05a8b93063a015c077813680af0284507808314820dec52f4049808a2c3c00180a1141e459c5c84045808a000c0ac80a1141e01240118057173603c465891c914d2317c5c2405782b2136c8dc8b8f233e1a447ec80030142283c02b8cb1026609b402d8c5f06120efc52f405b930a028412e810c80af056400180a1141e015c5be8df114ba46742028b9725422aca02bc15909b646e45c7919f0d223f6418492d5077e2e52024c0450142283c0018b91199a2e1a022c05b1032261400180a1141e01140428056808b206402d898500060284507804500920216076808301110116013804503fe029409680850dd901261478693058609a43cd805b103226140ac80971706028450780491752029c0488a6704a6098455e92a11749029e02d881917520c748e1802702c6261411d82c304d20c7c0508a0f014e299c1858c510dda07440f782fb0f21029e62881f8812f000c0508a0f1be2022612e8a6680b70b0c13480030142283c21b875501da0a3c02b879b0d260cdc02d816f0219016e0508a0f00061d5404681591726012627d8543014e1b7428b82888007000c587834102b201247ec85d700461d640508a0f0112467493f80b900b6054455f8b8503a6025c11d898481730124044927f0c7605647ec85d70046000c3ac80a1141e2c7454e80bb161a096c122408982b2012401180030ec63e040448b1d23122a72044c15900923f642eb80230eb20284507808902a22e9c55f8b85048e128a044c15900923f642eb80230ed2) (ReplayFast.packedGroup 6 0x3ec0e5802702c20134105d0bb0315065e1088ebc81f7072c18f80fb254a069c4c240fb863e0cfc07b817f020a072c0b08171032e009c11d8263034e056c10580fb0446089a105c14f06e5072e0b88161224205c4013811f02c20c7c105804c823f05c4005816102fe4a5408f41198232083208fc17f08de072c00582ab1ef21c2208cc2210c46046408f81351d61088610682350c46046c6cc81311b29083610682211d3204d474f4221841a08840848e96846f048c118c231021a050c7a941239e82048c7ae420b850a09bc8e94205841608140aa81091d6d05de0ac8176826f04dc10ec21d046e04d46e941379eba3d4409b8dd0846f04c410e42359b5e36b40988db084633d0479b81311e85048e0918f50845f1ed425a40158dce00520c9cff306f2149c0c9422d8772038a111ce8306de07040d38e9f1cf6088c2c28041208a39b4897878d0f92044403042279d32070473e40fb8b3a089c73e8e971cd239e40d981bd044639cc851854d0db2053c07d422782623a82111c2230262050c74642239d320434748420d841a3632110c1370262363210ecf530212371a10dc1311d85005633580148427161c09942119d760434760420f80ee4bc408483a48417365c6c981431b31013e5ab841516d1007600e804e83a7074c02740eb81d6013a055c0ab009d0146028804e840f3f6c0274187830e013a040c081009d01b6036804e82bb0574027420186e2013a0edc1db009d07fe11a804e83f30ce402741f78742013a0f5c689009d07a68b0804e83b3207402741b98a86013a0d6d19f009d06869aa804e83333304027418fa33a013a014c029009d008e011804e830740b4027417f8916013a0b9c489009d05c6242804e82db120c0274161891e013a0acc4fb009d053628a804e82971374027414189b6013a050c4d9009d024e27b8bea810b143c0274079809e13642c390cb0a1a18ca035ce8900b60d5a004c18d0011017e098815a806301a473a40278a2e013a004c04f03ae0c94004827b004e47dc0cc813d00620ddc98c82390b0e164428b80568063013c013800903321b4c8fb91ef02820c940eb84dd043a12ac9aa8203045e01ac0184027809e00240a083250252075c26e817105d6009c16c804f028205c417592f304f60944344919d0252075c192851f028e02147dd82b30126017c03c40938372161c109405f809e018c02f8cf080f3013c0bf81b9036e017e28b804f00ae017c0504027809e01ac8b2847d0955002601391f10011009e0b8802700f2013c094832500122044245809280f30b34013c04f0252075c192851f00124bcc0b882eb04a20684051881102c23ecc1038c33004e01e4244847d02ce145c87b804c828f11f4027413380421712096c5af0739013e986804e822701ec0a780de81fb01bc7e840f7828e2d9c027401b82e2063c00d40e184c60522068c25f03f1019602c83c70b8901660108fbe809b07fc02c403d862a088a008c01100f6371a008cf2100223a7408d8ebd00ca411486e803f1c123b7c13b80411e6e00f428b8f51028603547a981c11e1100f60a581130462013404a820f01fa08da008c03d21ca441c0088e590552382406491471ea1024e083809304de0cf2019c4d101e210cc2798111063a190c9a884bb09661dc43b986bd0eb21f9c3af8fcf0266110c090846103d61554019812d02b21d0c3434003887e000a053c03710421eec3be925f02e5025e0a78096807701ec4604021807608842af85b70b76013c01081af1fd201660fb8f4080430884053803b0b6e16ec2dc85611dc2157c2ae85451e823bdc9ab803902d61dec31b80d10042016486f82111a8616047a84059a3ba3d8c05f80591cb9034631b8527206a3d8c02c8e5d212a42f47a840cb8d46195c6318604802b160c00a40a78196086c05340cb8a2e029a030c06106e9029e0a681ad038600ec2b0855f0ab616dc2dd8ee103b2032c053820b0ef618dc06840cb830600ec0e1855f1056032c31f8db8819720ac06585bb00f5032e0c185610076070c2af81d91dc205342ad855d1b96373c6c68d97041607a413e843f01c21e040b6875b01963f9407b41838306158401d8ee1029a070c2af81d90b76156c053820b0ef618dc10040a7814e3cea100c14d035a070c01d855f0b6e16ec068c0d10b7616dc01d855f029a06b41008eed025a3bc2100d21d0402437c1088d431ea108061008f3c81a336e46e08da101a2350c10890de830716ec2dc844f0abe156c2db85bb0a4e060c20093491fe2013c23e8194830716ec0178183037e1b320c1c5bb044d05360df81c30076157c2dd85b904423c046738da719d2060c4158ead023239fc227823d0abe06fc0e185bb044200ec7808da7030620ac75681191cfe156c293840102724d247f880a920de0b3c23e814c8443145c10dc5b717b1032e1e681ad037e070c01d85610ab616dc2dd84291dc2032c0f182f1067608b43bd8637044208f410d82278a52149c113423d8a52149c6d3812d1e0a089e9a48ff126d611aa110c5bb0b6e00ec0e181bf01961afc1e684290a4e13743098ff1030616ec2db83cd0852070c29381bf0d7e184c7f8856100763b840f1822d0ef618dc0d6855b0437034442790de81a303446e08da121b63732068c12d0402487477840cb8ac20f342148ee10ab6157429380cb1daa)) (q (ReplayFast.packedGroup 6 0x13e0138f271ba2070c0de80fb0cce443c0914019804e00ec00e804525aa01d40b6807b062e0b040278f271ba213dc2ed81c30032059c0de806f018a048a022c03b062e00741608129004e271468e813d00a2013c33c804500ea05b403d81230352374201dc01d00762db496a8075028e05b45b1807b099e19f4039802709ee060452a933d10aa3e04057924f155101de32b8e5c80e7009c02781cd1ba23d948518f408077009c00e818f138a47bc52a804f16ae175c04a803b00ea051c0b6813d039a01ec6dc930f1c0500ee18e86bb0222190c64e8771094a12741f1401d801a00745b38b6a803b01cc5fe81d915b20c4c00e8bdd206e06643cf8be6803b01cc5fe81d915b2002c013814717ce4cd427a87750eae1a3c03d8243007603640a8808d003a2ec2039c32b029201cc5fd818f14fa09244e291ef1762013c2eb809509321a3c057807317f6063c53e809504920c5c3a987910f56037c0f98cb700ee058c15c818d04b20712039c073166a1b040558bdc80e70d3c1708ad880df2b6c22f8ad080d7016c030d2d516dd016e96a897d17fd01261da8be0806b1e343e48060804b3fa40378259046500660a380e2802f3ea40b98f948017006400580350bae056400b8655004a06640ec81fd02c100d60f0801902b2076400b8655017e0d22005c16d0102076405f8035001600640ac8173001a074c0cc85f70ac61acc024806b00b61754732406b8d1e0b0432b4049817e394434786a30c0a1e2c32b40358032056401a85f903a500d60a680350032078412f812d021e175c012816f02da002c0ac800d009205dc7d2808721b219c4148404982b20ba407c867503d100d600c8049006a05cc00690a500bb0b146f940498032159c0ac81d280170a1c0ec80bf03721acc00c85d704c6009407b815902e61c440f0800b02da05340408049205210c426080870691012630280f101e602dc500400b83b202fc0b980f7020a07841318019030619440dc816d010204440d182a100160aac27184b1038d00662e0816d0102044403981e100d60394331866903b202fc02e83b90802069c03b816d010218840ac81730e22026c1e28ea503a6066400c812b01d2151435983cb04be06cc26082b50296012204dcded1d660324710406b83c219a40b6808104c605cc0ec800d03321acc02d8657205210cc5b1405b85820c5425d8bdc80932144092805b0eba29ac3f78049013605ac139806b06ae07b46f3409b8ef61e0c31b8ffb217a2fc4774407d8e8e03240668d7880e7078433480e103c219a413180d10cc6495c072816d0c4a18840b9800d029643640b8809b02fa01f40f081e500e6062a04dc09f013647bc73a817d003e07941b081b30ade0a2c30a417d8a56061a0b8c1590e22407c99384c1238e0662072c0e503c219a433181d90e22097c92b908d210206620b0c711210103960f086690cc618840ac817303b21c44006825f036205848f781d3064e0b1430a856f03420394804416183c20384334411798c62ffa05cc04f02f9025e7ac8f67026a376a027c04f02922d9c019404f8066013c006814702da0c7427b80f700f605445ab8bab17620b040c885db18c6095c58f8ac103be2eca027c0f700ea013c00692d516d5013e03a84f3025200cc31d8317001a044499a87711f021ddc3c98f890f5621ac8d98bb1131e013c5fd870f031e47bc53e85d7012a092417f91e703ea0cb456c81d10c362cd2027c4d3069e4c4494890930a4246c2019c117006607dc5fc8097144603dc027819317ca4b545fa80b923ee2ccc0e78bda812f00cc04b816102da2f920b0c033175e135408b81f717f21c340d2831d17b64d4415b4033882a045c04b8033142603dc02781f702c24a8456080b1176202e40b88b1f07ea2eb2058c4f7062a093c1608ca30cca1eac0588f811ef635cc8d885410e5d00ce0978033176a008c0a440338e2e05b45d692d5006607c45d84161882a2ed208bc117082a058408b809717ee288c3858193001e06940b98bda832705b404b4161812e05fc0c9809701ee013c5fb897d02c22fd20c9c415022f025c0c9804f1766003407b8a13061e045a0c9cbaf1766025c1278303062a286c3d58f81190e05fe0b6800e822f05cc0b68bab01e2045a08cc0271eb903ee0de80890cd10036013800d0e0e05840b8817f01f6072c08c8f5d1ba205540c98f40823308140c98118840b05140a18dd2823336fc0848f4281f700340b080270e0e04dc0de802f02e205fc042823701f608b4020852b00fe441c00982d5069210ec61d83f881f704dc8268236801b03ec006811881f703ec0b08c38839705c4173411d9d82050c761411982c205c407d811904120b9c013820481f704640b0811d004e065c006c0fb02e2003208ec11902c2009c08e804c82fb05445da411d82e2002c0b090448233009c08c80fb02c205c408e8005026e0104822817d0222086c75e411f96d22db42ef8a54823b05fc85d80bb023e062a08cc17102fe05840c940fb82c205c40bf81190326083407d81cb004e058408e8204841305c40b09348823b03ec0e5802702c205fc10581ad01721c04104811b023a08443118d890286363a108c0f70209082e0b88111001d046607d802702c2013407d81cb041605840bf846f01f6072c0138119224a03dc082826b20b908360b881612692) (ReplayFast.packedGroup 6 0x5840dc404f8252013a028c25d067d013e3d48008809b38ec99a404b8012028c09d404982da001a023c559014d00b6192802c808b002c08f404389ea024a020c0a10a1900fe03a8a208077002c5ed4039801629ea01bc00b15ad00d60058a228063002c5fb402f80162fd2016c18d06360b1413481dd02ea17d2015c00b17f1008618a93351f021eac65b82e51529005e00b807d0e8e034c6c3401780fa3792001c2c1066a1ec43d787d10ebe1d2403d814f0202049c00186f4802b34748f785630252001c0a0870f028e11d423680dd0b9a183c1f483ef009a44240d0401389ea044407884d1033a0b5c0228a910dd20c82008c00b16d1001e0138013000e000400a81c1037606bc0e1801721ca01a4031801121ca018c0348f511e823b847888ef71cba38c40f181e7006a3842008c0111e6e3bbc0888020802304347848edf1de6004472c855900720f3406381851c121e240ca87bb0f79005e00380150386004c000815b06fa005c08d8e9d021a3a5200bcf21021a3c7a00ac007002608dc034807f21ca437401f801502b6443c0de81ab042d00560098001000e08dc03490e521ba005408d80170286381478f81bd01aa3c0a00bc013000e08dc03490e521ba0ab470981bd01aa3c4a00ace9502863a8a009c015000e009c02083a700fe441c0338017037a070c016802b037a010403f8013220e05a416790d9069100b60038041216e01fa015c02b1dbe3a747798e591eae3d4c0168f08805700ac0988e5d1d423bdc7b28ee11e2200b611790f480573dac72f8ef91dc63a8c78984b50b0a44d200bc007008201fc03383a7002a009c000802d0056051c05d81c70476005c02f829b044500ae003800121460444015402da24a001c020807f00ce004c00a802d028e0bb4083402d801a43da00ac007008211bc0a381b7005a01fc00a803a805b001c0dd83a7004e000408a8001055a04c400bce9d02363c8200ac1110001001e0138001000e167409b8017005e37440a18dbf0b3a04dc006802d092a116c2398ddb1fd23fc46d190b7002a3762017c00102aa04247a085811ece00bc0618f64805f0424016800d092a116c7f480151ded00b60a38378802f001c2ce81370002149c00b815502123d0439e820e802f167409b85950b3216440178dd1185e375c6d18ddb028619046df801702f2376200bc5270a66003422886a7092a0d940a0824107d611aa003c00100f6374c003800d00f6374c0058132800f16342c585891b46371c04b845d0041000600080271d8100060008ebb002e00b42af80071d7a04d46cd800d0016070c0324007805a005c0008ebb1ff24d240038147252900b600b80011d763b0c08481311b361bdc75e40178002005c75d4001805a00041a88409028a065c1be8d9a805b00b46cd8001075a3af40188ec700aa00cc1e6800106a210240058079006e3aa45f887b90f8a055c066858501ae388c75582251d5d00de00081b501ae3aba018c033079a00042be900301ae1f1c75787bb036a2fc4754402d878200060198409023a3b0c1a880011bde081c06980d501920f246cd8eaf1c4606cc1d78063017a3aa475e822501de3aaa000c409023a05b4761854b0002191432586411d8a3abc7638203005a39c401b926b1d5641a475e83cf0062388c0668d9a805b04e40b9804326760292000c409023a3b0c1a88033079a05b40008d9b00ae00b40668e23079e066c763400180660f347618409023a0ebc0008ebc8067002c01940178772366c1d18ebd00aa0ecc76083b71d86011c1e680d31bde005c762864504a9011e1dc8d9b009202140a683a31d7a01541db8ec307663b040b9816d195a32bc0368ea90a9a03348338e231d8e022c2608d9b01a6035c6f78e3f008e08a41b692fb26d901261d98ec10092034c0668def20e2388a024c04b010a0ecc7608173195a32bc0698def0272039a022c60d068500ee03a800f0152206483740358272153a015c1ad001d008601a90bc803f028400f859f20c100762a6802a80330164109901280172d9c010803b028e2d9400c8b6f03b22aa4005807b02b2007488e81110ee61d7c0928121004a03b40e986a5053d00ee00c802116de002c00e86e5009d0086022800b004216040cc4021808a002c013801d00760564372903703a612540108363046d01160a4801d00320b0401d89c517fe016c024814700e900ee00e814900a201140a3807500de00ec035406f804e05240ec80bf00a201140b9814703f201d400e82c1007601ec037897d0d4501be6c38e5d1ca2396409881c31cbd0146013801916de2d5c00581d902a202fc03b4045803a1b94022800b009f40dc24a4045803a0b040a4801917c20c5408b803b803200740c7803b001605b45b78a81121e01d201dc18f011e01ec00c801d16de2ed405c8a810582025417f82490a7e4732012c2c1057e2c0a00cc01916ce052200cc0f7003a00640a392d50009006601d8317003a0b04013872b008a4b5403a816d00f60064027802500a2413404480bb0a4e14a413f866304b218e2028c14b02da00bc0948db500a2087423580fd07da01f46c34051a64206fc6fc4025804e052c0b6804f005e04a4028804d1b7e08142358ff901fa0d346c38659004a032a028c16700a2070c0e08e51019e3bfa028c6e5004e08c42c09115221e361433381bd0dd5))) (q (q (ReplayFast.packedGroup 5 0x5b40008031049e000c0a38bde800f004c00b8023003a000400980f7048228a401a80070bae0934080814f0216193c6098d72804700040098017004603dc5148a1f04da05b401f403b80260072011c0010026005c07b8a2925aa051c01f401d81ee289a00bc0f70046289a009c013008e04bc0b98147000e0624890873f004e005a009c001008e007401d80511962010c009817e80a300048438a7e807700ec53a90bf17bd010e00087690eda1d5c4308043061e460c01d880f14e9010e018805314fd00762ba80230086001c08580510ec61d9c7c0875f1ae600745f04051808e01446b987750ee61d5c3af801d007629d4029c07b029e024412680de808700042ba8023008e05b4029801301e2010c0418a7680a700045f092d517ad010e00080430aea1d8c7c0924f00262fac8f08ad280a3040c5f04019801a006408c400f828e003a023c12f007b4b8c0a4402f801a00040b980270032053c0f74029821607ea010c1470075007603d80f102410006010801d001a0144017824f0656000462f81ff03d630d434780591c8d0006010801d001a317c02a802902160002014c00d005e014427b803d14f900860068051005e093c010831517f60c0c50d8bfd00021eac27b8cd280430084028832b00e100860288315001a00bc12793351f021eac199830317f500760288315005200bc029801d001a0cac0a4802117f500a60068bb0803b00345d88051062a0034017805317f6014418a802f0d3a0034512801d005200340048bfd001a01a4017401d801a2ec40288315003a003453e401d805e1054028824f05fe092c2f080950f5a1ec43c987d70eae1d2c0f985c307c2037c0af819f02a60b8c0ea854b02aa15cc94d8821008e1eec3be845705f2007433d80b4804300bc028832b0042001400681f70e1e00b402a8069a5422b6202ac00d17f900860fb870f02220084141805500a24cd43b887e7005e044427a803d001a01ac6028069153101ae02893350ee21f9c017811109ea00f400682e1254228ec5718069899a085202ac00d005e2f4c170805480430034017805107ea13d45a2803d254229340278aa28017002c01040158016005200cc00b0031019e00580f480cb002c042822a80c7002c157405f80160a5a02dc00b06cd0166005826480af002c060405180a200be006802e80a3003402880f716d501565e992a1159501460a4805500a200345fe92a1080a2b6202ac051001a289453e8bfd061609340488001021635cc3b887750eb21d5c95c811302e62f72000c001009204445f34051801a008c0288bfb144a42fc53e405180160c8c00681db178e02fc3478c7700a2) (ReplayFast.packedGroup 4 0x2dba00ac00100060cac16080150a5e005e00287af0ebe002e0b680290091001e3888007001202b41948f9303ae00240018717009604ec128816f18da0264606809d01b6006c95b81c8800f000407b800b0006001c7c087ab094e03dc00580070ee23e240328327017e000c32b80170146009c00c814f0402007c298815c8033009c72e401796ae177426992e90e322c0c0b7867900b9002e18a83191551001e07b8c8700e1000e003800300622db400a801c800f00ec001c0070026000c00b80f7145200d44fd92a1080a280a001c00b00060004009803f008e005600082c1049e0132005c0010016004c001803f09ea0062005c0010026000c01f92d5001607ac009870f009e28a2005c0010026000c01f8a5525aa0b040f5800a800700040a4800303d6005401c8a5501622a0200ac70f009d000e000801509ee000c00cc01100b600dc1608874800700049508aa90582093c17287ab01d62b440b68002802b02fc00c801514aa01640b28a32803340dc01540158002005410f8b6f0d3e0b0417287ab1f0204fc0858048802b000462f803302da040400c4007800e008c000805102da004c00a8a0b006a09240a38003143d0056028816d03c60052028c001002600fc021804783ee0182021c90f0001008e000800716da0bfc912801d800a)) (q (ReplayFast.packedGroup 3 0x2600080030e2e4b5400740078002001400380390022086402182c1002d001e00381470002001c00a8003000a2954009803f00122c0c3bf8173020100260a480030e2e00140228a5501fe45a404680090cf20a7a004c30d0e36303c42a82df2629001e0008005002a29541268003061a1c5c022801316c6460c42a87ef0012001c01f84f502223fb47ce82811605001e0008003000a29541868b632306216c3af8007004a002a004c0bf00b2195c723400780320524388802c800b00f407b8001000e000c008831512fa117c0108004800f001c00a8009017e015c07b865700ce398a004c0f70012001c00a801985c2) (ReplayFast.packedGroup 2 0x13000e000407b80348003001c0028003002603dc004800114524a848f08a028003000400680f713f6287c96c885b0e9205ec12687170e220c8c0dc81830d66185c01391ff01663e2c15c8a09142609a41a0806500be2fb4031851b20ba0102004c013000e03dc004802f1451))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26815 : (runProg 6 (evenMask 217) (s26815,get4 s26815 0) p26815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h91 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s26815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,Z5102,Z1134,Z1134⟩,⟨Z1973,Z5843,Z1973,Z1973⟩,⟨Z2776,(R (R Z6991 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R Z5487 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2271 108),Z6186,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2962,Z7235,Z2962,Z2962⟩⟩,⟨⟨(R Z506 u76 76),Z4452,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1503 29),Z5599,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z6500,Z2435,Z2435⟩,⟨(R u108 Z3092 108),Z7644,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z934,(R (R Z4626 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1817 u103 103),Z5757,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6740,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,(R (R Z5166 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2068,Z5992,Z2068,Z2068⟩,⟨Z2815,Z7057,Z2815,Z2815⟩⟩,⟨⟨Z292,Z4331,Z292,Z292⟩,⟨(R u91 Z1396 91),(R (R Z5513 u39 39) u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2302 45),Z6260,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,(R (R Z7271 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4526,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1581 93),Z5618,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6560,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3183,(R (R Z7704 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4648 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1845,Z5781,Z1845,Z1845⟩,⟨Z2645,Z6810,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1205,Z5433,Z1205,Z1205⟩,⟨(R Z2157 u44 44),Z6064,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2846,Z7114,Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4372,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1432 12),(R (R Z5551 u39 39) u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2328 109),Z6410,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3021 u27 27),(R (R Z7376 u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4559 u39 39) u103 103),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R (R Z7747 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1034 84),Z4679,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u108 Z1864 108),Z5803,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2673 84),Z6848,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1242,Z5468,Z1242,Z1242⟩,⟨(R Z2211 u44 44),Z6123,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2882,(R (R Z7166 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),Z4414,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),Z5568,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),Z6456,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u91 Z3045 91),(R (R Z7545 u64 64) u128 128),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4592 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5724,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,(R (R Z7811 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1091,Z4715,Z1091,Z1091⟩,⟨Z1947,(R (R Z5822 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2750,Z6893,Z2750,Z2750⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u94 94),(R (R Z5119 u39 39) u103 103),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2030,Z5857,Z2030,Z2030⟩,⟨Z2780,(R (R Z7008 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5497,Z1353,Z1353⟩,⟨(R u108 Z2279 108),Z6196,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2970,Z7243,Z2970,Z2970⟩⟩,⟨⟨(R Z511 u76 76),Z4460,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1507 29),Z5606,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6520,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3100 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4632 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1822,(R (R Z5762 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6754,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,(R (R Z5171 u39 39) u103 103),Z1184,Z1184⟩,⟨(R (R Z2079 u72 72) u103 103),Z6000,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2822,Z7085,Z2822,Z2822⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4340 u39 39) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1404 91),(R (R Z5534 u39 39) u103 103),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u109 Z2313 109),Z6276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R (R Z7319 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4535,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z5622,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3209 u94 94),(R (R Z7722 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u84 Z1022 84),Z4656,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 Z1849 108),Z5788,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2653 u20 20),(R (R Z6828 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1215 8),Z5438,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2164 108),Z6084,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2856,Z7119,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4390 u39 39) u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5555,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u45 Z2332 45),Z6418,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,(R (R Z7500 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4566,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5709 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6616,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1038 84),Z4687,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1906 109),Z5809,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2693 49),Z6857,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5472,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2215,Z6130,Z2215,Z2215⟩,⟨(R Z2892 u128 128),Z7179,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4430,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6464,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3056,Z7578,Z3056,Z3056⟩⟩,⟨⟨(R Z906 u20 20),Z4603,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,(R (R Z5728 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R (R Z7836 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1108,Z4722,Z1108,Z1108⟩,⟨Z1953,(R (R Z5826 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2757,Z6907,Z2757,Z2757⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5150,Z1148,Z1148⟩,⟨Z2044,Z5865,Z2044,Z2044⟩,⟨Z2784,(R (R Z7015 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z261 8),Z4175,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1358 u94 94),Z5502,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6220,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2979,Z7251,Z2979,Z2979⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4466,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z6534,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7666 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4638 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1830,(R (R Z5766 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,Z5422,Z1196,Z1196⟩,⟨Z2083,(R (R Z6028 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2835,Z7092,Z2835,Z2835⟩⟩,⟨⟨Z300,Z4355,Z300,Z300⟩,⟨(R u91 Z1409 91),(R (R Z5543 u39 39) u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2998,Z7344,Z2998,Z2998⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4546,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5627 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z7735,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1026 84),Z4663,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1854,(R (R Z5793 u39 39) u103 103),Z1854,Z1854⟩,⟨Z2662,Z6833,Z2662,Z2662⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1228 84),Z5442,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u108 Z2176 108),(R (R Z6098 u64 64) u128 128),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2867,(R (R Z7127 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u8 Z365 8),Z4398,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1452,(R (R Z5559 u39 39) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2336 45),Z6432,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3033,(R (R Z7511 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4578,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,(R (R Z7775 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z1042,Z4698,Z1042,Z1042⟩,⟨Z1928,Z5814,Z1928,Z1928⟩,⟨(R u113 Z2719 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5478,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u108 Z2222 108),Z6154,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u113 Z2927 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4438 u39 39) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1494 93),Z5579,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6478,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7597,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4610,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1788 u39 39),Z5735,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z6713,Z2575,Z2575⟩,⟨Z3462,(R (R Z7848 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1117,Z4730,Z1117,Z1117⟩,⟨Z1962,(R (R Z5830 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2768,Z6950,Z2768,Z2768⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1156,Z5162,Z1156,Z1156⟩,⟨(R u8 Z2049 8),Z5954,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2789,Z7042,Z2789,Z2789⟩⟩,⟨⟨Z281,Z4187,Z281,Z281⟩,⟨(R u91 Z1392 91),Z5507,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z6232 u64 64) u128 128),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2985,Z7259,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z567 12),Z4518,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5614,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3179 u64 64),Z7689,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u91 Z979 91),(R (R Z4643 u39 39) u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1839 u44 44),Z5772,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),Z6773,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,Z5426,Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2839 u103 103),Z7096,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4364,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1413,Z5547,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6392,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3004,Z7356,Z3004,Z3004⟩⟩,⟨⟨(R u80 Z708 80),Z4551,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1638 80),Z5633,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3261 u128 128),Z7742,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),Z4668,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1859 108),Z5798,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2669 84),Z6840,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1234 84),Z5464,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨Z2873,(R (R Z7144 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4406,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5563 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6444,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u91 Z3041 91),Z7525,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4586,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5718,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3397,(R (R Z7796 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1076 93),Z4707,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R (R Z5818 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2743,(R (R Z6882 u64 64) u128 128),Z2743,Z2743⟩,Z3674⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4150,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1322,(R (R Z5483 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2235,(R (R Z6168 u64 64) u128 128),Z2235,Z2235⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩,⟨⟨Z491,Z4446,Z491,Z491⟩,⟨(R u93 Z1498 93),Z5583,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u108 Z3081 108),(R (R Z7622 u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u84 Z925 84),Z4619,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1812 u103 103),Z5752,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨Z1122,Z5092,Z1122,Z1122⟩,⟨Z1968,(R (R Z5834 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2772,(R (R Z6981 u64 64) u128 128),Z2772,Z2772⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,(R (R Z5107 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1974,Z5849,Z1974,Z1974⟩,⟨Z2777,Z6993,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4159 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5492,Z1343,Z1343⟩,⟨(R u108 Z2273 108),Z6188,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2964,(R (R Z7237 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R Z507 u76 76),Z4456,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6504,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3093,(R (R Z7651 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z936,(R (R Z4627 u39 39) u103 103),Z936,Z936⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1175,(R (R Z5168 u39 39) u103 103),Z1175,Z1175⟩,⟨Z2070,Z5994,Z2070,Z2070⟩,⟨Z2817,(R (R Z7067 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z293,Z4332,Z293,Z293⟩,⟨(R u91 Z1400 91),Z5518,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2303 45),Z6262,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,(R (R Z7282 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4527,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1583 93),Z5619,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6564,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7706,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1019 84),Z4650,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1846 108),Z5783,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2650 u20 20),(R (R Z6817 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1209 8),Z5434,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2158 u44 44),Z6068,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2847,Z7115,Z2847,Z2847⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4378,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u91 Z1440 91),Z5552,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2329,Z6412,Z2329,Z2329⟩,⟨(R Z3023 u27 27),(R (R Z7387 u64 64) u128 128),(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4560 u39 39) u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5649,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,(R (R Z7758 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1035 84),Z4683,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1867,Z5805,Z1867,Z1867⟩,⟨(R u84 Z2674 84),Z6850,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1245 84),Z5469,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2212 u44 44),Z6126,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2887 u128 128),(R (R Z7169 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4416,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z5569,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6458,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3046,(R (R Z7556 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z883,Z4595,Z883,Z883⟩,⟨Z1755,(R (R Z5725 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6692,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,(R (R Z7814 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z1948,(R (R Z5823 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2751,Z6898,Z2751,Z2751⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u94 94),(R (R Z5140 u39 39) u103 103),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2041,Z5859,Z2041,Z2041⟩,⟨Z2781,Z7010,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z4164,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1354 u94 94),Z5498,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2280 108),Z6200,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2973,(R (R Z7247 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u29 Z1508 29),Z5607,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6524,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7661,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z4635 u39 39) u103 103),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1824,(R (R Z5763 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6755,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,Z5174,Z1186,Z1186⟩,⟨(R (R Z2080 u72 72) u103 103),Z6006,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2828,Z7086,Z2828,Z2828⟩⟩,⟨⟨(R Z297 u72 72),Z4343,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1406 91),Z5536,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2315 109),Z6284,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2995,(R (R Z7331 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4538,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6570,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R Z7731 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1023 84),Z4659,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1850,(R (R Z5789 u39 39) u103 103),Z1850,Z1850⟩,⟨(R Z2654 u20 20),Z6829,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1216,Z5439,Z1216,Z1216⟩,⟨(R u108 Z2165 108),Z6088,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2859,Z7120,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4391 u39 39) u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u91 Z1446 91),Z5556,(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u91 Z3029 91),Z7502,(R u91 Z3029 91),(R u91 Z3029 91)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4567,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5710,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6620,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1039 84),Z4688,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1920 u103 103),Z5811,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6858,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u49 Z2895 49),Z7180,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4431,Z455,Z455⟩,⟨(R u93 Z1491 93),Z5573,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨Z3061,Z7588,Z3061,Z3061⟩⟩,⟨⟨(R Z907 u20 20),Z4604,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1762,(R (R Z5729 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R (R Z7841 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z1111,Z4724,Z1111,Z1111⟩,⟨Z1956,(R (R Z5827 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2762,(R (R Z6916 u64 64) u128 128),Z2762,Z2762⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R (R Z5157 u39 39) u103 103),Z1153,Z1153⟩,⟨(R u8 Z2045 8),Z5868,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2785,(R (R Z7026 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z262 8),Z4179,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1359 u94 94),Z5503,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6224,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2982,Z7254,Z2982,Z2982⟩⟩,⟨⟨(R u91 Z554 91),Z4467,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1555 29),Z5611,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2472 108),Z6536,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7677 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u91 (R u84 Z970 84) 91),(R (R Z4639 u39 39) u103 103),(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z1831,(R (R Z5767 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R (R Z5423 u39 39) u103 103),Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),Z7093,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4356,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u91 Z1410 91),Z5544,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,Z7345,Z2999,Z2999⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4547,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5628 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),Z7738,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4664,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u108 Z1855 108),(R (R Z5794 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2663 84),Z6836,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1229,Z5454,Z1229,Z1229⟩,⟨(R u108 Z2177 108),(R (R Z6100 u64 64) u128 128),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2869,Z7134,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z366 8),Z4399,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1454 84),(R (R Z5560 u39 39) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2337 45),Z6434,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u91 Z3034 91),Z7513,(R u91 Z3034 91),(R u91 Z3034 91)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4580,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5714,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3392,(R (R Z7786 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1044 29),Z4700,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,Z5815,Z1931,Z1931⟩,⟨(R u113 Z2720 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R u108 Z2223 108),Z6156,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2928 113),Z7206,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4442,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),Z5580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6480,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7604 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),Z4612,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1789,Z5736,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6719,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3463,(R (R Z7850 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1118,Z4731,Z1118,Z1118⟩,⟨Z1963,(R (R Z5831 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2769,Z6953,Z2769,Z2769⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,Z5163,Z1158,Z1158⟩,⟨(R u8 Z2050 8),Z5958,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2792,Z7050,Z2792,Z2792⟩⟩,⟨⟨Z282,Z4314,Z282,Z282⟩,⟨(R u91 Z1393 91),Z5508,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 Z2297 45),Z6248,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z7262,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4522 u39 39) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1568 29),Z5615,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6552,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3180 u64 64),Z7691,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u91 Z980 91),(R (R Z4644 u39 39) u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1840 u44 44),Z5773,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,(R (R Z6778 u64 64) u128 128),Z2626,Z2626⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,Z5428,Z1201,Z1201⟩,⟨Z2133,Z6054,Z2133,Z2133⟩,⟨Z2840,Z7099,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4366,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1425 12),Z5548,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3005,(R (R Z7361 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z710 80),Z4555,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1640 80),Z5639,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z6596,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,Z7743,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1031 84),Z4671,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1860,Z5799,Z1860,Z1860⟩,⟨(R u84 Z2670 84),Z6842,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,(R (R Z5465 u39 39) u103 103),Z1236,Z1236⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨Z2876,Z7147,Z2876,Z2876⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4408,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3042,(R (R Z7530 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4587,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5719,Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6676,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3417,Z7803,Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1077 93),Z4710,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5819 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2746,(R (R Z6883 u64 64) u128 128),Z2746,Z2746⟩,Z3675⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4151,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1323,(R (R Z5484 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2241,Z6172,Z2241,Z2241⟩,⟨Z2956,Z7221,Z2956,Z2956⟩⟩,⟨⟨Z502,Z4447,Z502,Z502⟩,⟨(R (R u93 Z1499 93) u94 94),Z5584,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2411 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,(R (R Z7631 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z926,(R (R Z4623 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1813 u103 103),(R (R Z5753 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6734,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3488⟩,⟨⟨Z1125,(R (R Z5094 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1969,(R (R Z5835 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2773,Z6982,Z2773,Z2773⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨Z1975,Z5851,Z1975,Z1975⟩,⟨Z2778,(R (R Z7000 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4160 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,Z5493,Z1348,Z1348⟩,⟨(R u108 Z2274 108),Z6192,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2965,Z7239,Z2965,Z2965⟩⟩,⟨⟨(R Z508 u76 76),Z4458,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6512,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3094 108),Z7652,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z4628 u39 39) u103 103),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1819,Z5760,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6746,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨Z1180,(R (R Z5169 u39 39) u103 103),Z1180,Z1180⟩,⟨Z2073,Z5996,Z2073,Z2073⟩,⟨Z2818,Z7082,Z2818,Z2818⟩⟩,⟨⟨(R Z294 u72 72),Z4335,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1401 91),Z5532,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2306 45),Z6264,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2992,Z7311,Z2992,Z2992⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4530,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5620,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7707,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1020 84),Z4651,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1847,Z5784,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6820,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,(R (R Z5435 u39 39) u103 103),Z1210,Z1210⟩,⟨(R Z2159 u44 44),Z6070,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2852,Z7116,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z354 8),Z4386,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5553,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u45 Z2330 45),Z6414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3025 u27 27),(R (R Z7391 u64 64) u128 128),(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4562,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5651,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6612,Z2522,Z2522⟩,⟨Z3328,(R (R Z7762 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1036 84),Z4684,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1894 u39 39),Z5806,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2675,Z6853,Z2675,Z2675⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1251 u72 72),Z5470,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2213 u44 44),Z6127,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2890 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5570,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2363 109),Z6460,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3052,(R (R Z7565 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z904 u20 20),Z4596,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1759,(R (R Z5726 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z6696,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R (R Z7816 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1096,Z4718,Z1096,Z1096⟩,⟨Z1949,(R (R Z5824 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2754,(R (R Z6900 u64 64) u128 128),Z2754,Z2754⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1146 u94 94),Z5148,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2042,Z5863,Z2042,Z2042⟩,⟨Z2782,Z7011,Z2782,Z2782⟩⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨(R Z1355 u94 94),Z5499,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2282 108),Z6202,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2976,Z7248,Z2976,Z2976⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4463,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1509 29),Z5608,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6528,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7662,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u91 (R u84 Z967 84) 91),(R (R Z4636 u39 39) u103 103),(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z1825,(R (R Z5764 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6756,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5182,Z1193,Z1193⟩,⟨(R (R Z2081 u72 72) u103 103),Z6008,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2831,Z7089,Z2831,Z2831⟩⟩,⟨⟨Z298,Z4344,Z298,Z298⟩,⟨(R u91 Z1407 91),Z5541,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2316 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2996,Z7335,Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4539,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),Z5624,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2509 113),Z6572,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1024 84),Z4660,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1852 108),(R (R Z5790 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2659,Z6830,Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1217 8),Z5440,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2174 108),Z6092,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2864 u64 64),Z7125,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4392 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u91 (R u84 Z1448 84) 91),Z5557,(R u91 (R u84 Z1448 84) 91),(R u91 (R u84 Z1448 84) 91)⟩,⟨(R u45 Z2334 45),Z6426,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,Z7503,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4575,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5711,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6624,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1040 84),Z4690,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6859,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5475,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2219 108),Z6138,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u49 Z2908 49),Z7182,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨(R u93 Z1492 93),Z5575,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6472,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3067,Z7589,Z3067,Z3067⟩⟩,⟨⟨Z908,Z4607,Z908,Z908⟩,⟨Z1763,(R (R Z5730 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R (R Z7842 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z1114,Z4726,Z1114,Z1114⟩,⟨Z1957,(R (R Z5828 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2763,Z6921,Z2763,Z2763⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z5158,Z1154,Z1154⟩,⟨(R u8 Z2046 8),Z5870,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2786,Z7037,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z263 8),Z4183,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u91 Z1388 91),Z5505,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6228,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2983,(R (R Z7256 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u91 Z558 91),Z4468,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5612,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6538,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7684 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),(R (R Z4640 u39 39) u103 103),(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z1834,Z5768,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,Z5424,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6034,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2837 u103 103),(R (R Z7094 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4362,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u91 Z1411 91),Z5545,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3000,(R (R Z7352 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4548,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5629 u39 39) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3259 u128 128),Z7739,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),Z4666,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1857,(R (R Z5795 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u84 Z2664 84),(R (R Z6838 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1231,(R (R Z5456 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u108 Z2178 108),Z6102,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2870,(R (R Z7136 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z369 8),Z4400,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u84 Z1457 84),(R (R Z5561 u39 39) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2338 45),Z6436,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u91 Z3035 91),Z7516,(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4583,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,(R (R Z7790 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨(R u29 Z1051 29),Z4702,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,Z5816,Z1936,Z1936⟩,⟨Z2731,(R (R Z6877 u64 64) u128 128),Z2731,Z2731⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R (R Z5481 u39 39) u103 103),Z1315,Z1315⟩,⟨(R u108 Z2224 108),Z6160,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2933 113),Z7209,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4443,Z478,Z478⟩,⟨(R u93 Z1496 93),Z5581,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6484,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7607,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),Z4615,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1791 u39 39),Z5749,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6720,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3464,(R (R Z7852 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z1119,Z4732,Z1119,Z1119⟩,⟨Z1966,(R (R Z5832 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2770,Z6963,Z2770,Z2770⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5164,Z1167,Z1167⟩,⟨(R Z2051 u39 39),Z5982,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,Z7054,Z2796,Z2796⟩⟩,⟨⟨Z290,Z4316,Z290,Z290⟩,⟨(R u91 Z1394 91),Z5511,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2298 45),Z6254,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,(R (R Z7264 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4523 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5616,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2495 49),Z6554,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3181 u64 64),Z7692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4646 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1842 u44 44),Z5775,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,Z6796,Z2628,Z2628⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,Z5429,Z1203,Z1203⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨Z2841,(R (R Z7106 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4368,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1426,Z5549,Z1426,Z1426⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,(R (R Z7369 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z722 u94 94),Z4556,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u80 Z1649 80),Z5640,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2517 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,Z7744,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1032 84),Z4675,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u108 Z1861 108),Z5800,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2671,Z6845,Z2671,Z2671⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1238 84),Z5466,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2209,Z6120,Z2209,Z2209⟩,⟨Z2878,(R (R Z7151 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4410,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6452,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u91 Z3043 91),Z7533,(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5722,Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6680,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R (R Z7807 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1082 93),Z4712,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R (R Z5820 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2748,Z6889,Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4152,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1327,(R (R Z5485 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u108 Z2269 108),Z6180,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2958,Z7229,Z2958,Z2958⟩⟩,⟨⟨Z503,Z4448,Z503,Z503⟩,⟨(R u29 Z1501 29),Z5586,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z6494,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u108 Z3086 108),Z7634,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z927,(R (R Z4624 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1814 u103 103),Z5754,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3489⟩,⟨⟨Z1131,Z5098,Z1131,Z1131⟩,⟨Z1971,(R (R Z5836 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2774,Z6984,Z2774,Z2774⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u94 94),Z5118,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1976,Z5853,Z1976,Z1976⟩,⟨Z2779,Z7001,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z5496,Z1349,Z1349⟩,⟨(R u108 Z2276 108),Z6194,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2968,Z7240,Z2968,Z2968⟩⟩,⟨⟨(R Z509 u76 76),Z4459,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),Z5605,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6516,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3098 108),Z7657,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z4631 u39 39) u103 103),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1821,(R (R Z5761 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R (R Z5170 u39 39) u103 103),Z1181,Z1181⟩,⟨(R (R Z2078 u72 72) u103 103),Z5998,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2820,Z7084,Z2820,Z2820⟩⟩,⟨⟨(R Z295 u72 72),Z4336,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1402 91),Z5533,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6272,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2993,Z7314,Z2993,Z2993⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4531,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5621,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2506 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u84 Z1021 84),Z4655,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1848,Z5785,Z1848,Z1848⟩,⟨(R Z2652 u20 20),Z6821,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1211 8),Z5437,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2162 u44 44),Z6072,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2853,(R (R Z7117 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4389 u39 39) u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1443 91),Z5554,(R u91 Z1443 91),(R u91 Z1443 91)⟩,⟨(R u45 Z2331 45),Z6416,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,(R (R Z7394 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z819 80),Z4563,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6614,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R (R Z7765 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1037 84),Z4686,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1905 109),Z5807,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5471,Z1254,Z1254⟩,⟨(R Z2214 u44 44),Z6128,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2891 u128 128),Z7176,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),Z5571,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6462,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3054,(R (R Z7577 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z905 u20 20),Z4599,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1760,(R (R Z5727 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,(R (R Z7817 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1107,Z4719,Z1107,Z1107⟩,⟨Z1950,(R (R Z5825 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2755,Z6906,Z2755,Z2755⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1147 u94 94),(R (R Z5149 u39 39) u103 103),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u8 Z2043 8),Z5864,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2783,Z7012,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z260 8),Z4174,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1356 u94 94),Z5501,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2285 108),Z6216,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2978,Z7249,Z2978,Z2978⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4464,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1510 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z6532 u64 64) u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7663,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4637 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,(R (R Z5765 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6758,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,Z5421,Z1195,Z1195⟩,⟨(R Z2082 u72 72),(R (R Z6026 u64 64) u128 128),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2834 u103 103),Z7091,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4347,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u91 Z1408 91),Z5542,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2317 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,(R (R Z7342 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R Z1628 u64 64),(R (R Z5626 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z7733,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),Z4662,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1853 108),(R (R Z5792 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2661 84),Z6831,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R u8 Z1221 8),Z5441,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2175 108),Z6096,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2866 u64 64),Z7126,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z363 8),Z4395,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u84 Z1450 84),Z5558,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),Z6428,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u91 Z3032 91),Z7506,(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4576,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5712,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,Z7773,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1041 84),Z4691,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1925,Z5813,Z1925,Z1925⟩,⟨(R u113 Z2714 113),Z6860,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5476,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u108 Z2220 108),Z6146,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u113 Z2921 113),Z7185,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4434,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1493 93),Z5577,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6476,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7596 u64 64) u128 128),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z920 84),Z4608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,(R (R Z5731 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2574,(R (R Z6712 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3460,(R (R Z7847 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z1116,Z4727,Z1116,Z1116⟩,⟨Z1960,(R (R Z5829 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2764,(R (R Z6931 u64 64) u128 128),Z2764,Z2764⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,Z5159,Z1155,Z1155⟩,⟨(R u8 Z2048 8),Z5871,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z7039,Z2787,Z2787⟩⟩,⟨⟨Z267,Z4184,Z267,Z267⟩,⟨(R u91 Z1390 91),Z5506,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R (R Z6230 u64 64) u128 128),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2984,Z7257,Z2984,Z2984⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4516,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z5613,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6540,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3158,(R (R Z7686 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4642 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6771,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,Z5425,Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z6040,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2838 u103 103),Z7095,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4363,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u91 Z1412 91),Z5546,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3002,Z7354,Z3002,Z3002⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4550,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5631 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3260 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4667,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1858 108),Z5796,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2667 84),Z6839,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1232 84),Z5458,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨Z2872,Z7143,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z372 8),Z4402,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1468 29),(R (R Z5562 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u91 Z3038 91),Z7522,(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4584,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z5717 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2531 49),Z6668,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,(R (R Z7795 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u93 Z1070 93),Z4703,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R (R Z5817 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2734,(R (R Z6880 u64 64) u128 128),Z2734,Z2734⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨Z1321,(R (R Z5482 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u108 Z2225 108),(R (R Z6166 u64 64) u128 128),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2942,Z7212,Z2942,Z2942⟩⟩,⟨⟨Z484,Z4444,Z484,Z484⟩,⟨(R u93 Z1497 93),Z5582,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6488,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3080,(R (R Z7611 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z924 84),Z4616,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1811,Z5750,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z6723,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩,⟨⟨Z1121,Z5088,Z1121,Z1121⟩,⟨Z1967,(R (R Z5833 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2771,Z6974,Z2771,Z2771⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R (R Z5165 u39 39) u103 103),Z1169,Z1169⟩,⟨Z2067,Z5990,Z2067,Z2067⟩,⟨(R Z2810 u39 39),Z7056,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z291,Z4326,Z291,Z291⟩,⟨(R u91 Z1395 91),Z5512,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2299 45),Z6256,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,Z7266,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4524 u39 39) u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5617 u39 39) u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2496 49),Z6556,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4647 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u44 44),Z5777,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2639,Z6797,Z2639,Z2639⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1204 8),Z5430,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z2844,Z7110,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4370,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u12 Z1429 12),Z5550,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2326 109),Z6408,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3020,Z7371,Z3020,Z3020⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4557 u39 39) u103 103),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5642,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,Z7745,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z1033 84),Z4676,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u108 Z1862 108),Z5801,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2672 84),(R (R Z6847 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1240 84),Z5467,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2210 u44 44),Z6122,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2879,(R (R Z7162 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4412,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1474 29),Z5567,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z6454,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u91 Z3044 91),(R (R Z7538 u64 64) u128 128),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5723,Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,Z7808,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1083 93),Z4714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R (R Z5821 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2749,Z6890,Z2749,Z2749⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4155,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1330,(R (R Z5486 u39 39) u103 103),Z1330,Z1330⟩,⟨(R u108 Z2270 108),Z6184,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2959,Z7230,Z2959,Z2959⟩⟩,⟨⟨Z504,Z4450,Z504,Z504⟩,⟨(R u29 Z1502 29),Z5598,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6496,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u108 Z3088 108),(R (R Z7642 u64 64) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨Z929,(R (R Z4625 u39 39) u103 103),Z929,Z929⟩,⟨Z1815,Z5755,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6737,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩,⟨⟨Z1133,Z5101,Z1133,Z1133⟩,⟨Z1972,(R (R Z5837 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2775,Z6987,Z2775,Z2775⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26815 ok26815)
