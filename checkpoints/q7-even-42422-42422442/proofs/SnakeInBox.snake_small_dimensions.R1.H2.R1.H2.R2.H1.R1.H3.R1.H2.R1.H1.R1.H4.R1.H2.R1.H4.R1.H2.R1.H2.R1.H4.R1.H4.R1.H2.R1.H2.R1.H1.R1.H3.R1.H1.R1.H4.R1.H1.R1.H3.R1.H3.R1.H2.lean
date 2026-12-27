import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s31876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 127554355527716) (lf 57349)) (node (lf 1035927981531652258) (lf 810734797835190288) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953940565910847266882) (lf 12885426216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781959) (lf 16845684774) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 10200834072) (lf 9076680879959936892964) (lf 1122313)) (node (lf 97318524510375) (lf 6346391613663047041048) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 7822239238048180518958) (lf 1925323) (lf 1925323)) (node (lf 69826975260727) (lf 138004279984232) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1225023080250851336) (lf 1597480) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 6715326497336932417564) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 8265096213702441074752) (lf 6510272597) (lf 6510272597)) (node (lf 3375365) (lf 747672307484508168) (lf 3375365) (lf 3375365))) (node (node (lf 101165338624136) (lf 900825483422752832) (lf 101165338624136) (lf 101165338624136)) (node (lf 1400987) (lf 6641602572536254922782) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 10403037198) (lf 15101305041) (lf 15101305041)) (node (lf 3424567) (lf 114358739402766) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3375485) (lf 15570698344) (lf 1335431)) (node (lf 10920940896786378424328) (lf 954857684640038928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 98531217821732469624815622) (lf 1144031961552699432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 16846225512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109961364447366) (lf 878296495806578716) (lf 1044936280431722552) (lf 109961364447366)) (node (lf 8781505959233624260750) (lf 6641602569237720039448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472298791052) (lf 9371909855430677545006) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 140204310421687) (lf 1130538758749208632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7084324429206577840156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 9371954912317672259668) (lf 778267) (lf 778267)) (node (lf 3408145) (lf 792723703497785352) (lf 3408145) (lf 3408145))) (node (node (lf 990895282651873428) (lf 14228414548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 8264952079822667284510) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 9932333076) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 11812372500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 83567380201488) (lf 130855037943876) (lf 2483200005)) (node (lf 59926403915789) (lf 12214255632) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 9371756731943835041836) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144045712696983726) (lf 1130511269615927332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887580933094851559428) (lf 774708756708950046) (lf 9076843028238220197958) (lf 9887580933094851559428)) (node (lf 16308920467) (lf 7379508360984463310872) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 117659824472116) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1071965573368102982) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 1008901984982138926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11511025036863824265240) (lf 98966515908636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 96767426232328) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 936845488643768328) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 117658348077086) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 1130533258775068692) (lf 7852564517) (lf 7852564517)) (node (lf 3293515) (lf 9003056024455457079316) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 117653516083216) (lf 135255768875116) (lf 1543577607)) (node (lf 130303739076749) (lf 15033171984) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880243) (lf 891803996086911014) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 963859941058854942) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973740197) (lf 7822320290746845429784) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 117659958689846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9408965512754617893054) (lf 1108016360619688046) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 116558702215196) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 698139315498287116) (lf 8523620447) (lf 8523620447)) (node (lf 3457321) (lf 78074720927756) (lf 3457321) (lf 3457321))) (node (node (lf 1026915284114751620) (lf 900803493189845008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028280) (lf 954858784151683112) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274567) (lf 138001863180310) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 1107975676205760534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3195253) (lf 135250937036836) (lf 155655)) (node (lf 31338833174565) (lf 954849988058529808) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910645915652) (lf 13422362664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 12349300792) (lf 1908841) (lf 1908841))) (node (node (lf 40134926082057) (lf 954852741401444376) (lf 882802295128490022) (lf 40134926082057)) (node (lf 131403519221927) (lf 7084261376612771282968) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906463941) (lf 7379562416274619760686) (lf 15906463941) (lf 15906463941)) (node (lf 13798732086116386390102) (lf 138005085290612) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 117660831105064) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 7895918118056491204636) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 117661166649416) (lf 6510272537) (lf 6510272537)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 138000521609230) (lf 827427) (lf 827427)) (node (lf 3309881) (lf 6125057700878335901710) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3473789) (lf 16510222454) (lf 1597579)) (node (lf 7181033515) (lf 819750793317302288) (lf 7181033515) (lf 7181033515)) (node (lf 127007083520135) (lf 7379481350381815316524) (lf 127007083520135) (lf 127007083520135)) (node (lf 892973) (lf 15973179502) (lf 892973) (lf 892973))) (node (node (lf 5033287691) (lf 864780749122306076) (lf 1044943977013116998) (lf 5033287691)) (node (lf 11879694508) (lf 7895981166252251250712) (lf 11879694508) (lf 11879694508)) (node (lf 6510223433) (lf 7822239241346715402292) (lf 6510223433) (lf 6510223433)) (node (lf 16577896681) (lf 1130531062973005892) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525670547) (lf 954870334929666092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 7895981168451274506268) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 698136016694919176) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 8707601867903835865096) (lf 3178773) (lf 3178773))) (node (node (lf 34636696838159) (lf 14362001475) (lf 34636696838159) (lf 34636696838159)) (node (lf 12684992669) (lf 8264961087021922041886) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 747682760227078164) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 114359142055956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 98966985670672) (lf 127556637229126) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 900825483422728208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 8264961094718503436332) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 1130533259848810532) (lf 7449976937) (lf 7449976937))) (node (node (lf 95118293049483) (lf 810734798842003486) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 7084369463003828371480) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433477) (lf 8265096207105371308084) (lf 7852433477) (lf 7852433477)) (node (lf 208914994659388) (lf 1130538759688732742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7822230220957683957892) (lf 864790095440904244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 7084369465202851627036) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 882790748243132424) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 7674674271766769500168) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 1144031964036055126) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 8265096195010743402526) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 1130537656821645332) (lf 15638241477) (lf 15638241477)) (node (lf 3211609) (lf 12348489750) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617368583) (lf 139651063988240) (lf 792724804888477732) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 1144037459110920208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 9371900847131911159852) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852679221) (lf 1130533259983028262) (lf 7852679221) (lf 7852679221))) (node (node (lf 96217938911367) (lf 1144003926154002462) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667591) (lf 9371900852629469298742) (lf 7986667591) (lf 7986667591)) (node (lf 17047486656) (lf 8559919828922833928200) (lf 17047486656) (lf 17047486656))) (node (node (lf 31337759301641) (lf 12215148598) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 8265096193911231774748) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 138000521592844) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 101164465455116) (lf 3375405) (lf 3375405))) (node (node (lf 30239724216359) (lf 1008889885857349648) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559217) (lf 864790088797028392) (lf 12953559217) (lf 12953559217)) (node (lf 7449927719) (lf 138004279394326) (lf 7449927719) (lf 7449927719)) (node (lf 3228003) (lf 1044926379994693654) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 105557411561488) (lf 57728185999399) (lf 57728185999399)) (node (lf 15369674949) (lf 1144024264971190312) (lf 15369674949) (lf 15369674949)) (node (lf 15638241481) (lf 16845930564) (lf 15638241481) (lf 15638241481))) (node (node (lf 79791760605869320014209030) (lf 1008895936929988632) (lf 7674674288259443916838) (lf 79791760605869320014209030)) (node (lf 131403384971407) (lf 8264852997332330070040) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027366541) (lf 9371810776238875213870) (lf 14027366541) (lf 14027366541)) (node (lf 16577880279) (lf 891813891691561016) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 139646432993320) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 819740897712603164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704851481) (lf 117661971955796) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 107761266884616) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 95668115193886) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 1044920335231418382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 828759097989333006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3383707) (lf 127555697705016) (lf 1089541)) (node (lf 15772000427) (lf 1008901980485435408) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 16510050422) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 954852741669879836) (lf 1071971072335528016) (lf 13624270987)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 7822284277342989189172) (lf 15101206729) (lf 15101206729)) (node (lf 16577798329) (lf 1098986071620747332) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525703317) (lf 1008900885470511148) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772813337) (lf 7084333436405832597532) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 137997836271624) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 7305658325498614562824) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572064459407374) (lf 17046986878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 7822284265248361283614) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 138000521658388) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 7231862348601457147924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 109955995164688) (lf 135253218738246) (lf 10000375941)) (node (lf 130304007577771) (lf 1144019866924613648) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028805) (lf 8265006130714777223212) (lf 7047028805) (lf 7047028805)) (node (lf 202317522370664) (lf 1130537657895387172) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10537246853) (lf 900806791725080606) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9371954894725486215220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1720444884563640382) (lf 1130534363923857512) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47832447000599) (lf 12080930868) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 105563585773596) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1130517864806744072) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 7305793433487435923464) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9371954882630858309662) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 90170355646486) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 15570108438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 25841409253391) (lf 6641530511643681980440) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 6715425586424339398702) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662549) (lf 1130538757541249062) (lf 16443662549) (lf 16443662549))) (node (node (lf 95668115988618) (lf 95668450738216) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915996881045) (lf 8265096191712208519192) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 109964048269376) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 792711608869699592) (lf 3219847) (lf 3219847))) (node (node (lf 1677893641) (lf 954870335600754742) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 9371954881531346681884) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 3359023) (lf 8781388846397831544844) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 810733698323546128) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 963869282075574312) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 134150821412886) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424615) (lf 1044936275599491094) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 135251071254566) (lf 1335429)) (node (lf 57727112224777) (lf 123151745089552) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 17046683688) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 13959913552) (lf 16040960235) (lf 16040960235))) (node (node (lf 83572078723204) (lf 1143997876692082712) (lf 8560226090190170095654) (lf 83572078723204)) (node (lf 8781505959783715651750) (lf 900803493189976088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906414733) (lf 123156980039726) (lf 15906414733) (lf 15906414733)) (node (lf 17114783927) (lf 1130533261190987832) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 878300894926897196) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 1144000075715117084) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145536024) (lf 139652339056726) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3244301) (lf 129751499767816) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038606868) (lf 954873077803057219) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 9371729702649489375262) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1098963530759962638) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 9932292116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 135252279214136) (lf 4630585349)) (node (lf 1417261) (lf 12080021520) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 98967589650476) (lf 4899528773) (lf 4899528773)) (node (lf 8523735087) (lf 138000521789476) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944059559941) (lf 1008895937198424092) (lf 8560181064089500958776) (lf 15944059559941)) (node (lf 12148170899) (lf 7895990173451506008088) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 7822320306140008218676) (lf 14430150867) (lf 14430150867)) (node (lf 1908921) (lf 1130517868967493702) (lf 1908921) (lf 1908921))) (node (node (lf 99516339626117) (lf 11678277678) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 7895990175650529263644) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 738675560167014408) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 9076545756577952743432) (lf 3391773) (lf 3391773))) (node (node (lf 999903581552459918) (lf 963886879429279828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 7896107270340352737310) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 1130511268542185492) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 9002758786880050085908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 1597456) (lf 135253889826896) (lf 13221666949)) (node (lf 130304007577765) (lf 1008916274136809488) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416009) (lf 8265042159511796252716) (lf 5436416009) (lf 5436416009)) (node (lf 7718199347) (lf 828753601303609382) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 954852741804097566) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 7896071238244798824472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 7896107283534492270646) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783967) (lf 1130534364192292972) (lf 17114783967) (lf 17114783967))) (node (node (lf 47832447049751) (lf 963869287243235380) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992472) (lf 109961632350236) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832803997) (lf 1130534357481406472) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 7674737322161552801800) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499013) (lf 774702701744422928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1008900880973791272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 16845766678) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375457) (lf 747687700647411734) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 7822122132363240767512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 9371756733043346669614) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443416757) (lf 108863463579718) (lf 16443416757) (lf 16443416757))) (node (node (lf 44531361898509) (lf 109962102112296) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 9371954879332323426328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254830145746) (lf 117660629778496) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293443) (lf 8559955857719852957704) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1008913531129298998) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 10603528222) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 91268994875406) (lf 3277107) (lf 3277107))) (node (node (lf 88859811120685952352403462) (lf 1144000075715018768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 12214255656) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 11006148635) (lf 15638257831) (lf 15638257831)) (node (lf 3309929) (lf 101166076067876) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 129753378816036) (lf 90117)) (node (lf 1035923583015338118) (lf 819741997224149008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953868501719538221060) (lf 954868679756480552) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 1441819) (lf 16577781927) (lf 16577781927))) (node (node (lf 22541666230281) (lf 10939990040) (lf 8560181053094384680996) (lf 22541666230281)) (node (lf 97318524510351) (lf 6420178589958019465240) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663115) (lf 7896026214343152943150) (lf 1663115) (lf 1663115)) (node (lf 69826975162423) (lf 138004548419692) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1225023080250834952) (lf 116559171977256) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772698647) (lf 7379409283991684235292) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 9371900858127027437632) (lf 5839167561) (lf 5839167561)) (node (lf 3416479) (lf 96766150230024) (lf 3416479) (lf 3416479))) (node (node (lf 12349284488) (lf 12886237248) (lf 12349284488) (lf 12349284488)) (node (lf 2056363) (lf 7379472335485979164702) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 16845488142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178809) (lf 127552879132686) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3391869) (lf 15839133804) (lf 1597575)) (node (lf 1400875) (lf 1008900880973791248) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1144037459110920232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 15838961772) (lf 1941613) (lf 1941613))) (node (node (lf 109961364447364) (lf 783715955829489692) (lf 1107986675215024184) (lf 109961364447364)) (node (lf 106114751783085) (lf 7084324427007554584600) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970471896088716) (lf 9371954891426951331886) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140204310192311) (lf 1130512371275055172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190675) (lf 954857684640038947) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974287311026) (lf 7379472334386467536924) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12765570287955020955674) (lf 9371954913417183887446) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3457297) (lf 6789140484234552836104) (lf 3457297) (lf 3457297))) (node (node (lf 990895282651873420) (lf 14227767363) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 9371756724247253647390) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 10403086356) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 107212852920336) (lf 134153572876356) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 954863182198259728) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 7084369473998944649260) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407344877742) (lf 891802896575283236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652990688889487364) (lf 878296495940796446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 98966247473176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 123157382692916) (lf 16309182611) (lf 16309182611)) (node (lf 7852630109) (lf 1130534361642156102) (lf 7852630109) (lf 7852630109))) (node (node (lf 7822122132367603810436) (lf 1008913530592428078) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11511056563710483300376) (lf 7822230220953321111580) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810525) (lf 138000521560072) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 1044931879700856840) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 1144030864524427348) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 123155906297886) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1071941933398343700) (lf 6778560549) (lf 6778560549)) (node (lf 3342667) (lf 11006148630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 117660831105040) (lf 134156391448686) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 17046683664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 1130512369261789222) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 963857187447791646) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740181) (lf 8265042148516679974936) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 123157516910646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089185) (lf 1130538762373087342) (lf 2089185) (lf 2089185))) (node (node (lf 13745439023113) (lf 1144013272338382900) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 117658213859356) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 10403020812) (lf 6510338079) (lf 6510338079)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411))) (node (node (lf 1026919682161262724) (lf 10200743952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 175926223011896) (lf 963865983540641832) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274535) (lf 108862053597206) (lf 7047274535) (lf 7047274535)) (node (lf 3539297) (lf 96768163627030) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3228021) (lf 11812519974) (lf 548871)) (node (lf 22542605918217) (lf 1008893184392282128) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295834821) (lf 954873077803057192) (lf 14295834821) (lf 14295834821)) (node (lf 7047028777) (lf 16845832248) (lf 7047028777) (lf 7047028777))) (node (node (lf 79791760533807327459983364) (lf 954846689523949592) (lf 1044931881714122790) (lf 79791760533807327459983364)) (node (lf 105015240155279) (lf 7379409281792660979736) (lf 105015240155279) (lf 105015240155279)) (node (lf 13624713357) (lf 105564793733166) (lf 13624713357) (lf 13624713357)) (node (lf 13798732086116386390070) (lf 138005219508342) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 945853788618653843) (lf 123156241842216) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 65424633258023) (lf 8264852999531353325596) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839069209) (lf 123158724870216) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 91268592222216) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 954868679756505152) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 8264916051025648255006) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 828747553117241358) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 8560027918612425900046) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3506557) (lf 107764488110136) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 900815587817930768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023044231) (lf 95669054717996) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726061) (lf 16846274670) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 10940022812) (lf 1107994371796418630) (lf 9597722763)) (node (lf 105564995961004) (lf 8264916047727113371672) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750363153) (lf 7896026217641687826484) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896633) (lf 1130533261996294212) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136283283) (lf 963864884028997667) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 698139315229851656) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 9076536749378697986056) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850382935736334) (lf 14362894422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864795044384964764) (lf 9371765731446508404766) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990851) (lf 1130494775867523092) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 129752305074196) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 100066497314832) (lf 129755660517446) (lf 10000343173)) (node (lf 11068532865973856010252) (lf 12885426192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416069) (lf 105564659515436) (lf 5436416069) (lf 5436416069)) (node (lf 7449976913) (lf 1071946881670430756) (lf 7449976913) (lf 7449976913))) (node (node (lf 10537246859) (lf 819741997224189982) (lf 10537246859) (lf 10537246859)) (node (lf 29140480991253) (lf 100065759117336) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 9371900851529957670964) (lf 5704818709) (lf 5704818709)) (node (lf 208914457788476) (lf 1044949473161969744) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822230220957885309060) (lf 864790088998453300) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 100066027552796) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 1130511267736879112) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 8560117987306438590472) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 1144031961552699459) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9371900839435329765406) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 1107970730417373204) (lf 15638241445) (lf 15638241445)) (node (lf 3277145) (lf 13153894422) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764852231) (lf 734172511369134104) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 5829873772398985314328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8265105209906579554348) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564533) (lf 1071947981182058534) (lf 7852564533) (lf 7852564533))) (node (node (lf 783713206178758790) (lf 1144001175226966046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 123155503644696) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 8265105215404137693238) (lf 5839052823) (lf 5839052823)) (node (lf 3162371) (lf 78074452492296) (lf 3162371) (lf 3162371))) (node (node (lf 1677910025) (lf 12214362166) (lf 1677910025) (lf 1677910025)) (node (lf 1548467) (lf 9371900838335818137628) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 108861046964236) (lf 3391789) (lf 3391789))) (node (node (lf 56628003282983) (lf 1143997876691730448) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953526449) (lf 900818886352863272) (lf 12953526449) (lf 12953526449)) (node (lf 7986798663) (lf 138004547862550) (lf 7986798663) (lf 7986798663)) (node (lf 3260771) (lf 101166881374230) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3211639) (lf 127554489745446) (lf 1106053)) (node (lf 57727112241161) (lf 109955994943504) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295801989) (lf 14227767336) (lf 14295801989) (lf 14295801989)) (node (lf 128108541542600) (lf 13288128539) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79791760605869320014209028) (lf 1008889885857701912) (lf 8560118003799113007142) (lf 79791760605869320014209028)) (node (lf 131403384938639) (lf 9371657641756916432920) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611409) (lf 109962840309806) (lf 15906611409) (lf 15906611409)) (node (lf 16577880247) (lf 1130512370469748792) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 139651063988264) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 864776894657396764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 123159530176596) (lf 6510157849) (lf 6510157849)) (node (lf 3326217) (lf 108860778528776) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 7822203200455068467230) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130533258372415502) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 1044931880103510030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3408255) (lf 129754720993336) (lf 872488965)) (node (lf 11745452171) (lf 1144009971319816208) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9371729710346070769708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735147) (lf 16846340214) (lf 8523735147) (lf 8523735147))) (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 1062977067220303976) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 15034097864) (lf 8265006135112823734324) (lf 15034097864) (lf 15034097864)) (node (lf 2007273) (lf 1130537660042870852) (lf 2007273) (lf 2007273))) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558569) (lf 7379481341585722294300) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 9127026696) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 7674593206973476683784) (lf 3326231) (lf 3326231))) (node (node (lf 104464276209806) (lf 17046683715) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592287) (lf 8265006123018195828766) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 828747553519894548) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 8560027921910960783380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 286736) (lf 127557308317776) (lf 11074117765)) (node (lf 95119232770189) (lf 13422362640) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 9371810775139363586092) (lf 4899512329) (lf 4899512329)) (node (lf 202317522370640) (lf 1107975678689460260) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11610988677) (lf 10940039198) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864357) (lf 7379562404179991855128) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 105565330604086) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 1130537662458789992) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 30238650327059) (lf 12080144436) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 1044920334828765192) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 7674728314962298044424) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 702645106632753168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 810742494416699432) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 137999715434518) (lf 16443547845) (lf 16443547845)) (node (lf 3490139) (lf 15972810774) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 774702703288090648) (lf 828759099465728036) (lf 9597689991)) (node (lf 61026049810447) (lf 7084252369413516525592) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 98967723868206) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662517) (lf 101166882185272) (lf 16443662517) (lf 16443662517))) (node (node (lf 95668115988614) (lf 98966985670696) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 9371900836136794882072) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 7822320312737077985344) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 8559928836122088685576) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 963870386754863158) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 783713199668396062) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1071941932861472780) (lf 14967038111) (lf 14967038111)) (node (lf 3408175) (lf 9529638926) (lf 3408175) (lf 3408175))) (node (node (lf 56628003266567) (lf 819740897712504848) (lf 56628003266567) (lf 56628003266567)) (node (lf 614467) (lf 1008905279020367912) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 138005084798998) (lf 16040927463) (lf 16040927463)) (node (lf 3178857) (lf 1071957873766367254) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 12349472824) (lf 1597573)) (node (lf 57728185999369) (lf 139646432772112) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504451858498) (lf 1008922871206674472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 16846028880) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 878288799225069596) (lf 9076843010646034153510) (lf 900803497552822404)) (node (lf 8781442908838841073806) (lf 10200875032) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472298791108) (lf 139649654702126) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577781975) (lf 1071957876786708536) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 819749701120606252) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054011318296) (lf 139653010145376) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3326221) (lf 130851011411976) (lf 3326221) (lf 3326221))) (node (node (lf 10478164998020038606860) (lf 1008916280780783688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499757) (lf 7379508364282998194206) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1107970730014720014) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 738671705165316116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 108864805060676) (lf 1409392645)) (node (lf 24741897609229) (lf 954862082686615568) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485231) (lf 828752501791981604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 24740152582149) (lf 1008913529384468508) (lf 7674737355146901635140) (lf 24740152582149)) (node (lf 16308936883) (lf 8264925054926368129048) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 7896107282434980642868) (lf 16309199059) (lf 16309199059)) (node (lf 135256306679992) (lf 1044943975603830854) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117108525670533) (lf 11677491246) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 8264925057125391384604) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1130493675550572552) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 828759097586679816) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459918) (lf 963886874261880899) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 8265042151815214858270) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 1130512368053829652) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 828759098391986196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 116553869975568) (lf 130857453863016) (lf 13221798021)) (node (lf 103915728511117) (lf 1144024264971190288) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 9371846803936382615596) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577896691) (lf 1130504672680280102) (lf 16577896691) (lf 16577896691))) (node (node (lf 17043571204107) (lf 954849988058832926) (lf 17043571204107) (lf 17043571204107)) (node (lf 93091568025198314593337380) (lf 8265006119719660945432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783935) (lf 1130537662727225452) (lf 17114783935) (lf 17114783935))) (node (node (lf 47832446984199) (lf 963869282075697204) (lf 47832446984199) (lf 47832446984199)) (node (lf 516157) (lf 7822320292945868685340) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 1130537656016338952) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 8560181037701221892104) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 810731499300257808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 810743593928343592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 101165472088086) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 828752495148040214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355835527) (lf 819738699561877528) (lf 8707691955289546227748) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 8264843990133075312664) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249747592) (lf 7084369475098456277038) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1103514964915290292) (lf 138001998282822) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 44531361898505) (lf 109955995164712) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254360342726) (lf 123158187999296) (lf 135254360342726) (lf 135254360342726)) (node (lf 3318163) (lf 9002677715489687502856) (lf 3318163) (lf 3318163))) (node (node (lf 101165338624136) (lf 1144014371850010678) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 1008893184392364062) (lf 1466539) (lf 1466539)) (node (lf 6510338129) (lf 698139315632504846) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 11812323342) (lf 3391797) (lf 3391797))) (node (node (lf 100617059360903) (lf 86864103194640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 963870381587218472) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 11007123492) (lf 16577847527) (lf 16577847527)) (node (lf 3342697) (lf 107763145932836) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 130852890460196) (lf 155653)) (node (lf 1035927981061849222) (lf 900806791724777488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940559313576148996) (lf 1008911876090232872) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 1441947) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133852274697) (lf 10201096216) (lf 9076843009546522525732) (lf 40133852274697)) (node (lf 105015240155303) (lf 6641539518842936737816) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027415749) (lf 8264961095818015064110) (lf 14027415749) (lf 14027415749)) (node (lf 69826975031351) (lf 130853695766555) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675923) (lf 116561319460904) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 86871887822876) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 8265105220901695832128) (lf 5839167513) (lf 5839167513)) (node (lf 3482023) (lf 882780298318888968) (lf 3482023) (lf 3482023))) (node (node (lf 101165338624136) (lf 12885450816) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056347) (lf 94568603549726) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877)) (node (lf 3211577) (lf 130851414065166) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3416479) (lf 15973351534) (lf 1204363)) (node (lf 3154485291) (lf 1144008871808172048) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 6641611587432091074604) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 16846258284) (lf 893035) (lf 893035))) (node (node (lf 1006739467) (lf 878300893853155356) (lf 891820490170613828) (lf 1006739467)) (node (lf 105564995961004) (lf 94568200896536) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062970472298741900) (lf 7379517383576880857140) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9372058511608756486326) (lf 1130517868833275972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 954857689941966892) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986675685277862) (lf 94568469331996) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827037) (lf 698134917183275016) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 7305649318299359805448) (lf 3490065) (lf 3490065))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 7084369466302363254814) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 16845537300) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 107762072190996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 86865915133968) (lf 135253084520516) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 1008906378532012048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047028807) (lf 100067101294636) (lf 7047028807) (lf 7047028807)) (node (lf 139654017663150) (lf 1130512369127571492) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9887652997286160605194) (lf 783715955963707422) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1482805) (lf 7896017195049270280216) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 139650057355316) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 208914994790492) (lf 1130537660177088582) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7822230220957885309074) (lf 1144021519413788718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 8264952078723155656732) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 828747552714588168) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 1071953477465128968) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 1144030862041055299) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 139648580960286) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733)) (node (lf 3424597) (lf 11140382742) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764803079) (lf 123158389325840) (lf 135255903092846) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 1008922871206674448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 7896161321232462676012) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056519836713138) (lf 1044926383417786406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448974183116652550) (lf 1008893184392323102) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 9371846792941266337816) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 139650191573046) (lf 1761367) (lf 1761367)) (node (lf 2089153) (lf 1130538762775740532) (lf 2089153) (lf 2089153))) (node (node (lf 31337759301653) (lf 1144013269854871604) (lf 31337759301653) (lf 31337759301653)) (node (lf 417835) (lf 123155772080156) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 738675560435449868) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 90169349013516) (lf 3244331) (lf 3244331))) (node (node (lf 8412526040113556504708) (lf 954846689523597328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389105) (lf 1008901980485435432) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986864231) (lf 138001997414422) (lf 7986864231) (lf 7986864231)) (node (lf 3162467) (lf 828753594659684374) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548875) (lf 3277173) (lf 101166210285606) (lf 548875)) (node (lf 57727112241189) (lf 1144001175226662928) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576645) (lf 963880277192015912) (lf 15369576645) (lf 15369576645)) (node (lf 13282128667113555558440) (lf 13153894427) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 963853888912908312) (lf 1107982276497424422) (lf 79791760605864921497911300)) (node (lf 131404458762415) (lf 86871619387416) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832771269) (lf 7822284274044454305838) (lf 14832771269) (lf 14832771269)) (node (lf 13798700558169410289718) (lf 882806692436803640) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1220629) (lf 123158389325864) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 9371657643955939688476) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 139651399532616) (lf 6510256201) (lf 6510256201)) (node (lf 3211529) (lf 11812274184) (lf 3211529) (lf 3211529))) (node (node (lf 1286299) (lf 963875879145463872) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 9371720695450234617886) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843)) (node (lf 3391803) (lf 792724803412082702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3539325) (lf 108863999754296) (lf 1597587)) (node (lf 11745468587) (lf 11677319184) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 7822203208151649861676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676909) (lf 16846323828) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 10469531676) (lf 1044949474571255888) (lf 11476770955)) (node (lf 12886352046) (lf 9371720692151699734552) (lf 12886352046) (lf 12886352046)) (node (lf 5436416017) (lf 8264961099116549947444) (lf 5436416017) (lf 5436416017)) (node (lf 2023657) (lf 1071964473856475204) (lf 2023657) (lf 2023657))) (node (node (lf 86321931657349) (lf 963864889196724268) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 9371720694350722990108) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1130484879457419272) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 792724803009429512) (lf 3277077) (lf 3277077))) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 96766955577364) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 134150351650836) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 105557613084688) (lf 130855172161606) (lf 11074084997)) (node (lf 97318390292645) (lf 954868679756480528) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 7822284272944942678060) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 1130534359360454692) (lf 7449944145) (lf 7449944145))) (node (node (lf 11610988683) (lf 819744752982736926) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412517) (lf 7822239225953552613400) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433429) (lf 8265105214304626065460) (lf 7852433429) (lf 7852433429)) (node (lf 1711431637323710524) (lf 1130533264412213352) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 30238650343447) (lf 900818892459933748) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526455) (lf 7822239228152575868956) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 891797947497889800) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 8707691939896383438856) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 1144031966183538774) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1269782) (lf 16443613413) (lf 16443613413)) (node (lf 3342681) (lf 13288128534) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617434119) (lf 734173610880778264) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 702645107438092312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 9371909854331165917228) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852433461) (lf 1130534359494672422) (lf 7852433461) (lf 7852433461))) (node (node (lf 86871016292486) (lf 94568939094056) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 139648178307096) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 9371909859828724056118) (lf 7986667543) (lf 7986667543)) (node (lf 3187075) (lf 6051171642093026263048) (lf 3187075) (lf 3187075))) (node (node (lf 3825410071) (lf 954863187500105782) (lf 3825410071) (lf 3825410071)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 882790748511567884) (lf 17114603743) (lf 17114603743)) (node (lf 3440941) (lf 114358605185036) (lf 3440941) (lf 3440941))) (node (node (lf 30239321546759) (lf 711654505045000208) (lf 30239321546759) (lf 30239321546759)) (node (lf 869299194305118384) (lf 12080021544) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 130852286480406) (lf 7986798631) (lf 7986798631)) (node (lf 3309923) (lf 108863462883350) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 129753513033766) (lf 1138821)) (node (lf 31338833158153) (lf 327696) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 14362001448) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 8707691956389057855526) (lf 110511187370119)) (node (lf 131404458745999) (lf 774702701744554008) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906513037) (lf 116559910174766) (lf 15906513037) (lf 15906513037)) (node (lf 17114783975) (lf 1044936279022436408) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 783720896249823267) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 10469310492) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054145634376) (lf 139652204838996) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3178765) (lf 114358336749576) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1071941932995690510) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1071953477867782158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 130854232637496) (lf 1409359877)) (node (lf 15772016811) (lf 864790088797028368) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 7084360466799689891884) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735143) (lf 747687708499165220) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 963856087935901724) (lf 1071984266475061352) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 95667712540696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 9371810779537410097204) (lf 1728595) (lf 1728595)) (node (lf 2007225) (lf 1107993270875504708) (lf 2007225) (lf 2007225))) (node (node (lf 117108257235077) (lf 1144008874291871788) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 95667980976156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 10402988040) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 8560036922513145774088) (lf 3408153) (lf 3408153))) (node (node (lf 122056462254222) (lf 17047249022) (lf 122056462254222) (lf 122056462254222)) (node (lf 8523358271) (lf 9371810767442782191646) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 1130504671472320532) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 9002749779680795328532) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 1335312) (lf 130855843250256) (lf 13221601413)) (node (lf 103915728511141) (lf 954873077803057168) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 109962706092076) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317388120144) (lf 96768164585510) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11611119757) (lf 10603749406) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864341) (lf 105563317338136) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 8265006136212335362102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884026638398) (lf 1108013062084804712) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47830836371475) (lf 954862087988478004) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 8560172030501967134728) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 711652306021711888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325151) (lf 11543085096) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 91269867290646) (lf 16443547813) (lf 16443547813)) (node (lf 3539291) (lf 16375513110) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 878296495538143256) (lf 1044931881579905060) (lf 11208302727)) (node (lf 61026049777679) (lf 7379400274593406222360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 7822230230848925761582) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547861) (lf 138001058758712) (lf 16443547861) (lf 16443547861))) (node (node (lf 783713206178758790) (lf 98960543219752) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 8265105198911463276568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 7896107289032050409536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260675) (lf 81372987424776) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 963877534855512118) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 864777994169024542) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1098963530625744908) (lf 17114587295) (lf 17114587295)) (node (lf 3457327) (lf 96766552883214) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 10469212176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 864791188308672552) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 135250333057046) (lf 16577798375) (lf 16577798375)) (node (lf 3211625) (lf 91270471270436) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 13288996934) (lf 1138823)) (node (lf 10920724715757726105608) (lf 783720896249823248) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027664485213765386246) (lf 1144030862041055272) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943819) (lf 15570108443) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960357789828) (lf 107212853018652) (lf 882806693846089784) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 1008889885857480728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990906280788394124) (lf 8265096203806836424750) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577781943) (lf 1130534360702631992) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 864785690951942188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 8265105231896812109908) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 135249057988616) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 1144024264971190339) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499741) (lf 98966650126366) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 85222083444756) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 90169885884436) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 98966985793588) (lf 114362363281476) (lf 2483134469)) (node (lf 59926403964965) (lf 1008905279020367888) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 7896017206044386557996) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 1130504672546062372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957921293) (lf 1144021518205829148) (lf 8560226106682844512324) (lf 24740957921293)) (node (lf 12282388627) (lf 9371729699350954491928) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 8265042163909842763828) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 1130531063107223622) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 954870335063883822) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638497305) (lf 9371729701549977747484) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 747682759421771784) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 882802293115224072) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 9371846796239801221150) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 1044920335634071572) (lf 7315693605) (lf 7315693605)) (node (lf 3457353) (lf 9002839851673342902292) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 116561319460880) (lf 135255500439656) (lf 1105927)) (node (lf 130304812916909) (lf 14227767312) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028745) (lf 116559775957036) (lf 7047028745) (lf 7047028745)) (node (lf 16443662515) (lf 882796796832153638) (lf 16443662515) (lf 16443662515))) (node (node (lf 17043571204103) (lf 954870333990141982) (lf 17043571204103) (lf 17043571204103)) (node (lf 93091568025198314593337364) (lf 9371810764144247308312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 9371846809433940754486) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114718431) (lf 1099009161364930670) (lf 17114718431) (lf 17114718431))) (node (node (lf 84023517546404981246148614) (lf 963877534721294388) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 8265042150715703230492) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 1107970729612066824) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8560226073697495678984) (lf 3309863) (lf 3309863))) (node (node (lf 810742502000967812) (lf 819738698689216528) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702584) (lf 900815587817930792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 138001057775638) (lf 7449944167) (lf 7449944167)) (node (lf 3473761) (lf 882795691481792534) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 864774695835664408) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 9371648634557661675544) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249731208) (lf 7379517380278345973806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023543) (lf 138002669371472) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 1335336) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135254830145734) (lf 139650862661696) (lf 135254830145734) (lf 135254830145734)) (node (lf 3326211) (lf 9126985736) (lf 3326211) (lf 3326211))) (node (node (lf 10268868744) (lf 1144014369366499382) (lf 10268868744) (lf 10268868744)) (node (lf 1466523) (lf 1144001175226744862) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 85221680791566) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424565) (lf 101164599672846) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 774706000279355408) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 1008906378532012072) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 16845668388) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 108862657576996) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 134151425392676) (lf 548869)) (node (lf 8486322024707295297670) (lf 10603446288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1144019866924613672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 2056368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40134926016521) (lf 13087473688) (lf 828759099599945766) (lf 40134926016521)) (node (lf 97318524477583) (lf 6715326495137909162008) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415693) (lf 9371765740242601426990) (lf 14027415693) (lf 14027415693)) (node (lf 65427854778423) (lf 138004682637422) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013707411) (lf 117653516083240) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 7822131141761518780444) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 116561655005256) (lf 6510272585) (lf 6510272585)) (node (lf 3514795) (lf 1044909887320145928) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 7822194193255813709854) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 96767426281486) (lf 942181) (lf 942181)) (node (lf 3277113) (lf 135249460641806) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3441021) (lf 16376004724) (lf 1335435)) (node (lf 7181017131) (lf 810743593928343568) (lf 7181017131) (lf 7181017131)) (node (lf 118210990497927) (lf 6715398563727063498796) (lf 118210990497927) (lf 118210990497927)) (node (lf 893029) (lf 15972810779) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 878301993364799516) (lf 936857585956028486) (lf 2885787659)) (node (lf 105564995961004) (lf 7822194189957278826520) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 100067638165556) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1044942876092203076) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 954857684640227372) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287311014) (lf 7822194192156302082076) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810643) (lf 1130480481410842632) (lf 1810643) (lf 1810643)) (node (lf 3522833) (lf 8560027915313891016712) (lf 3522833) (lf 3522833))) (node (node (lf 1302559) (lf 14362001443) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 100066161770526) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 738675560972320788) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 108861583835156) (lf 3195205) (lf 3195205)))) (node (node (node (lf 78582687194285503361908741) (lf 107212987154448) (lf 114362497499206) (lf 78582687194285503361908741)) (node (lf 11068532857727317475340) (lf 1144014369366392848) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 4899528713) (lf 7822239236948668891180) (lf 4899528713) (lf 4899528713)) (node (lf 139654017630382) (lf 1044925283906158628) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9887652997286160605188) (lf 810737553727979550) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 31339638579237) (lf 8264952076524132401176) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 7896161325630509187124) (lf 1744981) (lf 1744981)) (node (lf 208914994790460) (lf 1107994370387132486) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 9371756723147742019612) (lf 101717107974297) (lf 101717107974297)) (node (lf 794717) (lf 1130504670667014152) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 7305739390291907379208) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1098963531162615828) (lf 16443580645) (lf 16443580645)) (node (lf 3178841) (lf 1441814) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1543626759) (lf 139648916504592) (lf 135256305746036) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 1144030862041055248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035271) (lf 8265096202707324796972) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 1130531060959739942) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151127) (lf 8265096208204882935862) (lf 5839151127) (lf 5839151127)) (node (lf 1843393) (lf 76974940848136) (lf 1843393) (lf 1843393))) (node (node (lf 1677910037) (lf 900819985864613942) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455200006170) (lf 139648446742556) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 96767426265100) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 11812306956) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 963853888912556048) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 819754091852234792) (lf 12953575601) (lf 12953575601)) (node (lf 7449927751) (lf 127553751547926) (lf 7449927751) (lf 7449927751)) (node (lf 3195235) (lf 882796790993436694) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548883) (lf 3309941) (lf 108862791794726) (lf 548883)) (node (lf 31338833174537) (lf 94560953106448) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495621) (lf 1008916274136809512) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 13154607172) (lf 15638257865) (lf 15638257865))) (node (node (lf 79791760605869319544422404) (lf 1008889885857439768) (lf 7305739406784581795878) (lf 79791760605869319544422404)) (node (lf 131403519221903) (lf 7822131139562495524888) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906513093) (lf 8265006131814288850990) (lf 15906513093) (lf 15906513093)) (node (lf 17114783987) (lf 1130511270958104632) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004465171) (lf 139648916504616) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 783712100156768284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 7896161336625625464904) (lf 6510256153) (lf 6510256153)) (node (lf 3260681) (lf 101164197019656) (lf 3260681) (lf 3260681))) (node (node (lf 1302683) (lf 1144019866924638272) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 6715398556030482104350) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 891797947900542990) (lf 942147) (lf 942147)) (node (lf 3473723) (lf 8560036925811680657422) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 114361557975096) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 954858784151683088) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 7895990184446622285868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307833233580) (lf 16509747227) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 13087506460) (lf 1062963873080770640) (lf 11476787339)) (node (lf 12886352044) (lf 6641611576436974796824) (lf 12886352044) (lf 12886352044)) (node (lf 6510223377) (lf 105565196386356) (lf 6510223377) (lf 6510223377)) (node (lf 2023609) (lf 1130534361507938372) (lf 2023609) (lf 2023609))) (node (node (lf 99516339658901) (lf 963877534184423468) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 6715398554930970476572) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 85221278138376) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 6789149491433807593480) (lf 3162391) (lf 3162391))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 105563719991326) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 96767426330644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 135249863294996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 109955994902544) (lf 134153707094086) (lf 13221568645)) (node (lf 97318390292621) (lf 1008911876090232848) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7896071249239915102252) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726417) (lf 1098968479434702884) (lf 7315726417) (lf 7315726417))) (node (node (lf 95118293049477) (lf 864777994370547742) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 7896026202248525037592) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 9371909858729212428340) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 1071984265065775208) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 900818886352986164) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 8264961085922410414108) (lf 12416639129) (lf 12416639129)) (node (lf 761885) (lf 1130512367248523272) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 9076626821371245559816) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 1144037461594194016) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 2056214) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 13959299094) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764917767) (lf 711652308504789016) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 1433647) (lf 6346382606463792283672) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 9371954890327439704108) (lf 114912455598217) (lf 114912455598217)) (node (lf 13724904574675183108148) (lf 1130537658029604902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95667109314694) (lf 107213926793256) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 7896161310237346398232) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 9371954895824997842998) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195139) (lf 6124958618387998687240) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 954863182198366262) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 9371909845535072895004) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 1044920335097200652) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 135249326424076) (lf 3457325) (lf 3457325))) (node (node (lf 30239724199943) (lf 783712100156669968) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 954862082686615592) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 138004682096662) (lf 6912794663) (lf 6912794663)) (node (lf 3342691) (lf 135251742343190) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3277175) (lf 130853024677926) (lf 1204357)) (node (lf 57728185999397) (lf 116553870016528) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 15033172008) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 16845946950) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 1144003925751349272) (lf 8560181054193896308774) (lf 110511187370117)) (node (lf 7010555477762724118670) (lf 783709901133512728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832672909) (lf 117659421818926) (lf 14832672909) (lf 14832672909)) (node (lf 17114783959) (lf 1130531062167699512) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801155093) (lf 783720904101576748) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 1008892084880736284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549285556453179416) (lf 123159664394326) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3195149) (lf 127552476479496) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 954873077803057187) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 8264925058224903012382) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 1130534357884059662) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 1107982274886811662) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 134152767569976) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 900818886352863248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 1130494776941264932) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 963877533110681628) (lf 1071986465498316908) (lf 15944059559947)) (node (lf 12282405043) (lf 7822203197156533583896) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 109963242962996) (lf 5839151123) (lf 5839151123)) (node (lf 16443580601) (lf 1130538759554515012) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136316053) (lf 810743601377476654) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772715033) (lf 7822203199355556839452) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 16845438984) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 8707610875103090622472) (lf 3375389) (lf 3375389))) (node (node (lf 122058542669978) (lf 963886874261880867) (lf 122058542669978) (lf 122058542669978)) (node (lf 4228309039) (lf 109961766567966) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 882790749048438804) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 9076536755975767752724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 548880) (lf 134154378182736) (lf 11074183301)) (node (lf 97318390243469) (lf 963880277192015888) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 7822320301741961707564) (lf 7047094345) (lf 7047094345)) (node (lf 7986913395) (lf 138000521805862) (lf 7986913395) (lf 7986913395))) (node (node (lf 774704907278172292) (lf 13087522846) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 109963377180726) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783983) (lf 1130538761970434152) (lf 17114783983) (lf 17114783983))) (node (node (lf 47830836371463) (lf 954862082686738484) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526425) (lf 9371810766343270563868) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 1130533257969762312) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 9076680864566774104072) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044026257412) (lf 83565568262160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 963864884028997672) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 137999849668630) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 16509747222) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 7305739405685070168100) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 85772107743256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 936859236700815496) (lf 7896017207143898185774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547829) (lf 138001864065092) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 105564055535656) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 9371909843336049639448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060220809414) (lf 116561118134336) (lf 122060220809414) (lf 122060220809414)) (node (lf 3285391) (lf 7305577260705321746440) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 1008906383028650038) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564827) (lf 900806791724859422) (lf 1564827) (lf 1564827)) (node (lf 1144037465621446814) (lf 1130537656284774412) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3506479) (lf 90169483231246) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120682653817520134) (lf 954848888546885648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 900819985864507432) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 138005219033110) (lf 15638257863) (lf 15638257863)) (node (lf 3260777) (lf 11812503588) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 13960085584) (lf 1204359)) (node (lf 10920940896786378440712) (lf 11543085072) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027736542807803314182) (lf 1008923970718318632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 15570526312) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803497552822404) (lf 774708756574732316) (lf 891813893100847160) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 6420241640352802766872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963874826322060) (lf 9371900848231422787630) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16577650871) (lf 1130537659237564472) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 900827139401121836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855785096552530086) (lf 6715389547731715719196) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 761883) (lf 9371909876321398472788) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 6125057697579801018376) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 1144024269602144328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 7896017198347805163550) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 137998641578004) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 91269397528596) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 116559171977283) (lf 127556503011396) (lf 4630618117)) (node (lf 59926403964941) (lf 1144013269854748688) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416071) (lf 8264952087519248678956) (lf 5436416071) (lf 5436416071)) (node (lf 139654017663206) (lf 882795697320525860) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 24740957888517) (lf 89620801191966) (lf 8560226107782356140102) (lf 24740957888517)) (node (lf 16308953267) (lf 6715425574329711493144) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 116560312827956) (lf 16309215443) (lf 16309215443)) (node (lf 2056435) (lf 1130533262130511942) (lf 2056435) (lf 2056435))) (node (node (lf 117110136283269) (lf 963865988708352046) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953443865) (lf 7379508363183486566428) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 1130494775062216712) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 891809492369981448) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 1008922875703066708) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 116558836432926) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 1130531059751780372) (lf 7852564549) (lf 7852564549)) (node (lf 3244363) (lf 8560181044298291658772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1006706695) (lf 117658683621392) (lf 130857722298476) (lf 1006706695)) (node (lf 130304007577741) (lf 14362001424) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754491495030974873608) (lf 117659287601196) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16577880275) (lf 1130511269750145062) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603766799) (lf 963857187447529502) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593222676) (lf 109961363914776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098995421161226388) (lf 116560447045686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114718399) (lf 1130537662861443182) (lf 17114718399) (lf 17114718399))) (node (node (lf 84023517546408279781031942) (lf 1008905283517022260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516147) (lf 9371846795140289593372) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130538755527983112) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 9076842994153359736840) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049378) (lf 864774695634010128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 175926223028284) (lf 11677319208) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986815079) (lf 107762541953046) (lf 7986815079) (lf 7986815079)) (node (lf 3490145) (lf 1044925280483049494) (lf 3490145) (lf 3490145)))) (node (node (node (lf 891803995215036551) (lf 900803493190197272) (lf 8560172045895129923620) (lf 891803995215036551)) (node (lf 11142328850567594819598) (lf 711652306692849688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1486246156182241290) (lf 100067235512366) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 69826975260759) (lf 127555161251944) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250851340) (lf 548904) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 6641539521041959993372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 7896161332227578953792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3350935) (lf 738665108095549448) (lf 3350935) (lf 3350935))) (node (node (lf 12349284500) (lf 1144021519950659638) (lf 12349284500) (lf 12349284500)) (node (lf 2056371) (lf 6420241643651337650206) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 137998238924814) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 108861181181966) (lf 3359031) (lf 3359031))) (node (node (lf 819750800901554310) (lf 783713199668314128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 900825483422728232) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 11141341222) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 114360215797796) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p31876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e410152378bc601b40fb442d87f210b23adc75b0e631ff439842ff80f610c217dc2ff06d60bea91ac551246715ac2c1515b80fa456a918c57309f148be098855909b9488e2589222a45b05d40b88fa2a45748ac9169001042a40c2916c21904363fe2915cf171e1e085c7845229838e014c0ee5227867a0cbc19c8ac8a44b48947d1816d1f3148960b981671f91488e2a88582a44300940659104a43f20a43b7c8050edd48762f0860ca437175c0f2521989a6150290bc0ab01ad06e61b783690ade06e2103c3cd07a2081a90ac3cb063d484e2c985950c8143d687a827c8ff71e543fd52118b9e45020e9c1bf007a09040e9520f827a0be2858c0ab01dd42be85790b10c9242b2905c129241546d61e291b48f270d9c3d18792a41b0c4c41a878190361e02905c55907c5068e0c681a2a41315bc2c152078f66202640f8808a40b02ac07652038dae18fa900c1cb045e00ba8f4c06523d147fe18281f6a3fb0f141f651fb804216ba8fcc5ef083f0fc420f428d851a1b7c32051f787e201c4210474f8e9e20363fe880ca3eb0adc1c351f3839217fc2d751f18c8e1c2a8f7c6dd0c89470e03991c28e9b1d348f6c81f0e1947ae32387f2a3d30fc420f808d0f631ec440e870aa3cf007c01280eca3cb08b414b51e3895e28528f0c8270f8b206c3e251df809e10528eec5af0d7e197c2a051db837e45440eb51d987620f6a8ebc38f07b947561c886c6880b0fbc2024f63807a01147b1441b87e2106a8e9c81d0f6147467fb9021041a402a8e7c52d0a7e12728e6c30517ed472e0df81d2a3930e5c363444d87de16d42268404a38f0b442db804103a947162da84510c191d561a08755103a1e0a8e1c22d015e03aa8e0d0fd07aa0f4432241bb8ae606ea8dfc3cd21f946f62ab840b093946ee0c583b9029a06b28ccc3b1233146e61c885470abe46de2be83df0fbe1f843cf51b5845a0a8c14e414b831213340cc4145828a005c0a540a3838e01342ea82ed03c50286051801301411bc6012801f0ae603b2377c0110de21bba8d9c57d0daa46c686f87d8a25b0a8c8965189801600048c451af87a61b828d6c5cb0c2546ae8c3870e81e7018403280f31f9946a62db81d2836f072410140f380c2018c02f805d07f237347b98fc51f8e0a1c30280f3086a45942b983cd036d469e8d38f79051e405a8d3c289050e3e128d2c1c90c0a080a8d1c1c90bf2080a8c5c00b0002462a8d0c5570941467e33c86baa33b0adc190519b80b2051a8ccc39107bd1f2e8c987848def1bdc3e585168dc31af437047878ffa1e1a0ffc1c903fd465e1fb81c700b600ba8a4c4b90a81365e2319190901f465c3064009801200048a4472b903e1caa37dc6fb101d36566cb8d950a81465e8c987f4a32b1f5c3d65149823e452428b5193903e1d328c8c5f722f9463e2658ae08ea7041c1c346ff8dfe1d4a059c193016546361428281070d462e2da860d228e101a8c4c5172296101a8c3c7fd0f9510be1fc842ea2fb0fe4218517587f245f2384c74b0afa1c243f14743a2ea1d0a8c2c6310539460e3ec857ca303186431f517f8d7a081c2ff86030dc145f63028430a2f7072410351798962160a868c55521a145de1d481a0a2eb20c43ec5173827604a40175171824a04d401741a18ab206828b7c55709b545b6300916b87f210d28b4d1570af9459e1fc8605086945560c69154a2cb07243028206a2c7154c258849c8e33205438c5153831a454a8b0c7ab0e5b1ff4396515f8aa612728a4d1490e55457640f87a6a2b7181410251598e721f6a3b5c8250ed5455e87487daa2ab156c8a9c3a3034545463d687d70ea1453e1d09120a29b145c8a5c7a72293207c3e450d38ab6434a39dc77d10361cea8a3c7a7103e1fd28a2c18f032603b28a1c0831e41450630c862e905f20bc329513f8efa206c413513d8bf618fa89dc22d053144e62cf85a50c7d44de2c985950c7d44d639f882a904702d431191208e07208c314870310021952417c82f10621ffa899c0831e1944c609f841309c5200e88b86291052194c382c7051005445e1cc9116a25f437c410512d87420fb2895c35121b544a6194912786f60a82892c0d10345448e0e581cd070d44861168268a2070ebc88147638f321ce641287388e4b44341ed47078e0e1c92376c6ed0ec608aa88fc0e903711dee412877aa23b0fec1fe8540a1d743ac32a511b821a199c26e51198c52092288bc54f222b18a43655113856e444611683a5070d443e0c4854f033144368748798a2170e9c09783e2a2130e94883c2ad04d144160d1819f074e051a881c2b3062544062a786c8a1ff04dc0c250fd831e06da2e9c5d30829191e40e87548c8b19142ce8646a1f73e14078c0f1003a03ca87cc83b21ef0f6c3d0c7090f411f9637687e50b2143d636a90f3906e1dd640287748ee320c43b850f1831e06e2877c4b909b943b632986cb21d72004874c8251045439e0c583b307be06bc872c79721c720c43a150e190721d263f08748a1bf20c441750dd816a09a286dc39f07d943661d28264a1af0f7c86ac82f10621e5a869c18d01aa43461d481a28e7f1c1c39f50cf831202f40cd90cd81fe432e39c88250e4106860c6813103410f8e0c681a087c30f8c1ad83e0a19306242a4838f0331431e0c58563076606b2862c4810935430e19a83af07c1) (ReplayFast.packedGroup 6 0x3ffa881cfff258e01dc88152c79ffe10bc88152af890602ca722ce431c8a1502894c3cb22514a6e18183051fc14a662e28612a52b3ddc07c8f64a4c7438c0d652478996100a921c43f1ff948fe2f986130dc644da91dc56f21e146a62aa819e8eb303943ac81f4a2ff1d7c0fa5131a0ea084483451258512447e2ff81b6a23309d494d81f8a20b1cb4008510388ae10fc84144338c0a10ca867c5f708651cbe0b3872e829715240a5483182ce4a52412c0632475207e2249242903b0634882481b8732433a40bc5e3258d1d560318754902b01c49314805842248fa3fec1c922fd1fc61cd91188fdf012404c47ed80e602623f5c445255d1fa62f986128fc30c1494c458580da16123efc1bf23511f5e2ab9130833306240cc41ab831606aa0d7c18b035d1f562ad912483af06fc0eb41d5837e07520cdc1890335065e0c4819688030fbc200440387de100a204c3ef08111f4e19691028363062c0d841ad831606b20fcc1c103f110861f8842083eb07040fa47d187a2447a211c3f108451e8e22892468e971e8c3a547418f461d02393c7a30e4d1e3e3f0878e8f2b1f843ef46fd8f2a1bf238dc7950e351c4e3ca87128ecf1f5c3b346f98fae1be23dcc7d70f711ef640287bc8ec320143b04723900a1c8a2f8c81b0be11df640d877c8f1b20943c64701904a1c023c8c8310f211dfe418877e856b1ff415a47cf8ffa205a3bcc8150ef11bd640a86f48e2f207c38b46eb903a1baa2f8c7f10be116463f785908f871fb42c847c18fd616423dfc7e90b21148e3ea85228f231f3c291478f8fa6148a3c6c7d10a4511fe3e1847e8ef31efc23f47678f8211fa1b3c79106cd1d963c783668e031e341b342b58ef20ad2115c76704551bd63b2822a808f1c0402340118dea0042379c6f300211bae37580108df31be400846fd8dfa0042944c18d25114b6e2fe842ca4e701ac939526f8aaa482290dc44724dd0bfe1fc82fe840f072410345bd838e486a0e9c5bd03a547e603891f89ec701047b141bb831e06ea8e3c217238d44b61e2912ca5b317e48d650d1831a4342085c1910215199635f8664846f072c11b4201839208020cec18d0339067e0c6819e834b06340d241e5838e07920f1c1c703c5077e0e381de83c3071c0f046218d821882219c3f908650b0e0e682c2898b0ff426241dd838e07720dac18f036906ce0c781b2a2030e74880527b80f249ea8b2c07d22c94a4e1bd837506411f9e25c84f484db11443f341f78bc607048f581f6840701d40e482870405099e133836d04d948de03b916a8eb701b40e092930eb648da96bc60122f910d61fc8434a48f010c92352d580ee4b4e2fe917ca2270f2c88952d180ea0c723afc7950ebd4a061089280a59f120c25052cd86320e1a965c571235d451e1eb83428fcf010c8e29147248d1cce3f38732a59301d404f52c78422024c8f5d1eb0c194b1604c801501dd4b0e37787b2840b0724102820306324632910c55b24410c760e4831ca48f0fbc2da9246a583018c30687fb25694afe3b183d8a5670fc495952bd84be0aba95dc07d22cd4866084854089ab135490c440787de101a95cc1c103ed4a060e085e325014ade2f0841ea49b178492652b5806a05c404752b389d61082958c07b22d54abe2d9921c863b180c18e52038c32480a3fdc7fb0e254a4e082816702b913ce0bc929289e313cc27852ad8aae1372955c5f708630fe403b8430a533083c03185ed253146ce2b091b2a55316fc267866e8eab083c182875501251c7640e871c8f1720c43c58366a54f04140b384cb0086047a952c171099a145a951c0d502854a2e9459272a5434a3c045526389d6498a94fc7950e654a3e38987950f7610761f8841ca4c70fc410785ef251e0c0c931529d87f217dc2358430a2b707248ad529b8eb2039294cc0930cae1a343f3875ea52f1a7c19244e38096026226fc4df0a4e138a93ec07124f94a5608284cb02ba145c39987950f994a4e025809ea5231a7c27d441587ee1052947c75d08414a3613a841f2517039438f87b4a51315640cf52878a6e14c427a528586f60a5a941c3c3063e0dac1f6472f8086132c082840702ba1e9440e872e8b0b16242c29281860607da93fc2e905c60e1a93ed25f0eba024e0e080928f4f1e9c265881f0f92146a93dc287234549e62d085a3005d49de13780ee8ebb1d743dc5275892e122c2a044f189e21502939c5e7083d49c634785aea4df019492f51ff88c6184a3f3c79510311eb640f87e70b211bee37d87ac886b1a7c21a51eda3da022a049c5ed23fd0246048800101250c7618e8204a4db1864321526b8be6190a934c7390e89499e11a8386a3db47b43d352658072477a931c1c10bde07da930c1c90409497e1f885eb09d2108292ec2892345496e1ea92598aea43f292bc6570d1949563fc860ca47f178c181923f23d6493a127c25b049e0e1a929d15d0f651d763eb875ca4a314c424d524f8b621832926c7130f2a1eec20f524b8c1a474c3f951df87de16fc264840689fb0fe423291de89f713ec29784fca2eb01f48ba5249897213e2923c4cb080d174e1fb85d2a48b0c3491f5243a43a0194920c7f90e23023c193c7d70e210c961928373064d471e0df91c6a47f070491b523d84de19123acc7590e3f205438f523b8382083c0fa91f1011d48e62d6859f050e)) (q (ReplayFast.packedGroup 6 0xf8a9ced12f0d914e6e3c78838a7331a1436947358bf208020bbc73502ed4e5e30084308e6b1ce439a50db87860d1486d539580ae07729c9c67d06454e462e581dea71f15540d1442180c6111c2f7808f0f6210828a6c4cb0a36461c02187ab2659101e0b984cb00864534203538d8b964e2e02681e0a48711ac921538982de4cfc3a68090a70f01149ae915123bd4e16084802ea70717bc0fa511f80f2447a3b2c5b7006e1c3438591930c8e1f7c0ea9247072608943b2538181e6023a3b2c5e300c6491c95c82b3076e09f43ba8764a6ff01ec9695305899e4c12881c07922054df62f1860ca6f71e2c3b48248a6f300d4229932ca6ef014c0f053758baa077a9b9c3e7070d47fe2e491fea6cf175c9b3536180ae4d8232ec65d05854dc62eb805b264d4dbe02b85d505e6078a30fc61f046d4db601c808ea6d70a1c154536985da078a9b3c05b08294d9614390b0a4ab0c9c92a536380b64ca226bc05909ad4d862e582eb03c54d7e03e8d96a6bb0b4c9ae534f8bee4d3a9aec5c103a94d6e2e18404a6af179c9ab535988da184a9abc03301fa47a2310c4810c414d562fb8612a6a70adc19147cb8f960d029a8c32506062fda8f8c5e900c603ec13a808d23e207d29a7c46705fd4d369a582050b26078c0f082e1049a46341c3831b03fd4d2e12a82e703b94d26126838687cb0a2c1f282aca68f00cc07b934580be49cc9a1c7b101154d06375871501854cfe02182d103a94cf6036830325714cee2ea81e2a53b4a743fa5339856e0f2c19153378a4a13e2890c3a522414cd6026807526514cce2e581e0a66314bc2c1532f808a170c99682d10f5e1bfc0ea532d8996101a995c67909bd4ca62fc85cb264f49840db81e322260782992c5d703c54c8e1ba8268a64311cc309531f809e11bc04e531d8bae078298dc25703c14c660b393179fc213ac37bc6f70f6d4b0e08280a500760fc49618fe0a60701340ee52ffa38e16dc40752f980860fbc0829105254d4ad637e87bb084544662f49118a56701d404c529da326075294dc07708d6027294ac07725394a060278471013949de0979257874e494e2ad83e2a48f178c10981f4894b018c10992b4893f127c29484a4a2f717bc038864724ee07d288fc2930bfe45ea881c293223d41f61e683229fc301bc9594fdb8cae477c34687cf0f5502a60548f769f870d2c1f6461b89d63f6a056c61b01591ed63c687da8e3f0adc17a4587846a16ba072d25324e502a60728fc3082e440c0548fff00ea10dc7fb9295224a1fbc802816124e61edc8c392df095e1462072d10301523f0c20b8fe107fe11d403a85f924c20c040db826f086e0394356900881cb01ac2f5925f09d21ecc3da87b722ba1c7c3e780e50d1a000c2c384049fc33f848818ffb08e240027f0c0a900ea3ffc3269005224a3fda056c0ad046d3f0e7fe80a900ea459a7dbc67909b102a60548ff69f3b13ac7ec47eb80ee0262054cff501523edc7ff9103086e47e43db91871fc241f423587eb252a01243f7801f1f864b7c25785190a2a05b40b384c709923fe47ce814705de401a3f5d1031fc241f42f7846b0fd63f0c96f8ff902da279a83ec43720f9420613782a8a0fb47e43db918720f941fe0219246a0fb05847e184eb0a2e132435990069fc311c47fd4fdd858a0d627dbd103015211ac7fe4fb387d60ab27b2c3eb055d2fee92f84e925f11c7689c86a481533fd405492ff0e3a1fae88184371ffa4b7c7e191f90f6e1f3c35786b52012495c803471da00202a488184371ffa3fe48fc821123a649f43f990090fd61a9c80340a99fea02a47bb444d80da4a02054cbfb00ee3ffc7d980a90fde4a5480080691eca0294226803f0f4a1ea438e871901ca030c1378f7184720a9e1f582a68af70bbc26c40a9a20605e48008069038205841f784371ffe3dc405a8fc31bf23e7402187a3099604143d287ab0dd61cb48c380a90af53dc621b8fc31eca3dc47ce4fb3a20611947fd4bfb97f640027b8c043014a3eca5fdcf7117f515ee953811d0a36145c1ca8549033615ec2738f9b8f221cda7b8c2111ff11e9e3d387a297f7440c2328fff17f63e6c03b87ef1ff63dc48004fb387de041426586eb0f4a100a7b8c06900ee178c8e287f50fe64574323844d03ea09d47b88fb18bfa45aa7cdd10308ca01dc0bc8069086e45b47cd907f210a3f7c9818fb3061a20c27cdc5e31f6216d413681f71f360c347db4fb19fba42047d8875b861a13b43ad4bfba20601dc8b6806908ca10dc5fd907d210a420494d930c97f7119421b8fe1064a0c342768bfaa62b1e948e991f8a497178420f85b524954c4e1ea92c6a62316d4306514ba2961002987c55309354c362da81f6a61745743fa91c4a61304ac08553078b661832226c03f0899495e1869256a60b16fc203530389da4212975d2eb01c94c0654692f715954bfe2f185ef21054bf61d183e2a5f70f1c0d952f98f6e461c28c52f7879a06ca97ac2b902154bce64b815918fd4bc603a809ca5df0af40855131a26241ca976c55b033d4bae38f86f2a5d3155c973c4db0a6e1272972c5310b054b8e03a91249fc33f7c7ed8fdd1fc23f642da8069102d4b862b781b4a2074b748818d0925bf3ff42758fc289af135c2e952dd80ee10ba921c077219d440e881807724854b1e2ba90f0a207440c8679243a486) (ReplayFast.packedGroup 6 0x82c7234e438426086471a4dd59d2a084c72c4dcd9a7a083469c4da38436083c7324d8f842e086c69c4d7d9aa608547234aef8326063c14380ea9063097c06b42618ba209840f0457b9afa3814577857b1b1e20c46ff4d8f9b4e012c0c8836f031a0ddc296837d0a76072403a85f928ca498419186a905ee13640a44aef8af635f46e688311bfe072403a85f928ca4a64235817f15dd20c62bd8e09041220c26bec57b1c12387c10b88319bf6369c702457b8a6a14ec2bd816102f235f46c781c9063a519427c8dd5106210cca228dcd1c2a368c7078e3100de5162418c1c928ca05e40c88193086e025c93c802f24c20fe41808dcd1c2a368c0378e0f09d620c26eac5f9069e49826d7c6ab09f1363e35c8d8e9afb01cc03a80771afa363e7028d871b4e37ea6bec5350a7613dc1c0837706fa517435882a1065235f46ff8daf1b1e3b1c7608275061a13b46414daf9c52063c6d48d9b09d60c346704da984ea4bcc5c84d7d8a6a0e041bb82a10a7613dc6be8dd51bc637b46fa84e904ea325a2bdc57b1b99369e0268e5c9acf14d429d846b09e9358e2e293548af715ec05080490096013c6b18da31c1e14b429d84db15de11a426581671c3227942578af09ac714fc8b14aef8a6a14ec27b852d09b62bbc70a457b8a7e14b42bd8d670fda358c04f87ef093a14d429d847128ca119427b81c91b4d358e05084371c0a1fb42bd80751ace0e041bb8da928ba0a84154825f1c3201dc03a928d1ac603e46c04da99b0e37ea6d3c0a91b0f37fc1068e1e9acf39747024aef9b462bbc707457b891e14d4296853b0142026421b847308d20174039807509ee15ec26d8da91b4e174472e81e104c2359c7538dbd15de3aea6b3c1c10bc6361c6b38e79258636ba6d3c53b0a5a136c29a84f71b4e39845778ebb041a390a730ce3f041a3a9a6d3cdbd041a369a72ec25927ed36a629d852d09b614d427b8e611cba36a4577c4eb0996059c57753698baa4da220fc43d083d522615082a8a90f012404e5485841a30228ffc5fd23fd520e0c88193039201f40175481843605a404840f5850e03d2a3fc20b011951f62fc85350a7601f418e947b89f245aa3acc2eb09b917a613a85e90eb151e62b481ae81eb064c0c7807901e951de2a7839d0d9551d687283dca51b36046b18e151c5237fc05285e700d64a328d2c07d234951ce3cc83d8a8e31dbc3ce4ecf9c9608647674e7f9caa084c73f535788864d5aa2ec021004617cca2e546f8b8a1fa2882d105023d518630c85ff06ee0df42e2946123e61a4c191546d8d2e13d240ac447102910860b584eb08415116a228e0ea8d717e494c54698d3e0c8aa33c04b02fd49ae30c926aa8cb06440c983f7009e00baa31cead0dde3a6c982943b1db91bbe7258e9b26c2370a201d15d0dde0444201546183925172a2fc1751c7551762e2837d0a7618642d786b70d621992a2dc5f723fd516626586f6a8af0dbc1be9391287e015c17c545586920be2a29c03700663592a28c5c50c5d50ae02b942a90c7218c280885ca6230c9c3fc9310a40717ec901544f87ee0fe423c457b83220634296853b028615ec0a0544d8bbe1832a24c065042a5122a25c20f289305d404752798322064c93c54478bf2184aa21c30517cd074ea2181d2a88b385421d8e1ea8871d441939380a88317243094e4f8d66393a6a4cd4900b6013c69c4d499a92013471f543f8322064c0f081c70b3200baa1ec3b307b91bde27486f724bd4dc6302807d26e150ee17681dea8730ff41fc84f6a86f173c2e684d8a86b15cc34f84f8a8670ebc18783dd0f371e043cd54318d8218742a0542f8ab202c4055854106e2068a995c549274d04fe09f932aa85b15840c485490f1950ae179829ea8530fdc1fd849aa84f020c0815425879a507aa11c549283150862b981b4a83f15cc87e541d8a925064a0dd1590af91c9e39387e286bb03440d2424b8a6e14c427c424784960d741235419873202f40cd5417825e0bea89fd13f05bd16962e6862f0b4a19ea14fc5d503c90a6e14f8375053550560989288a7f30e9c9fc54138d460c8aa08c13109b5503e2aa910aa81b4354369540b8ee209daa04c6030401501e09094058982042aa01c2b1070d5006025809ca7ff01e40ff53fd8c724fee1e085690da94fe6097819ca7ef17440f053b9821a4ee232fc22526f51316084865f0989461606c91848edb1e2c3b4824485b30e4c159832f03a20b643b6824aa7eb17440ef47778e921dda9f9c22504911db63be876ca7e31abc27d53ef8ada1b829f6c1fb24294fae37c87c2a7d30ed436953e7867247627e1c3c31f854f961cb866d0d914f8e31c86d4a7c30adc17c53df8a6212829eec5cf08294f6e39286c8a7b319f419253d7a21a1b2a9eac4dd0a6e12829e9c13709b943462aa90d107c601440648121005d4e961cb93a50d914f463c08746a79f17fc10053cd8ada160a9e5c4bd02154f26105908aa78f0d5c1f653c5a782098a9e1d0eb0d894f062e881e2a77f0e742a786230d954ef609782f8a77712e427b53b98cce0be29dbd2e509414ed608682faa76704dc17c482f8c7220ba9d8c2eb00ae078a417c82f0da91c762fd871ca75f0f0c1a683eca75b15bc8df53ab87821b4c87081aea753180421653a7822606629d2d13f05b94e8e1bd8264a74312e426c539f827a))) (q (q (ReplayFast.packedGroup 6 0x15a487190df035a0c1c3694d85827a19e426e4d7d875243426bdc3cd056e0d1c290c69906450c2e86f86d50da21484185878a9af30ccc1f04d75814a00ec8824d738ace053c0d64d6f8ac615f48d987d90c62438c8da80d9035d35b68d886d29ad70ed44174d658a4a14bc6b0c67927a535761e6831e9a9b0e949d182f69a93153c0cd4d458ab6068a18bc69524e10c5618b835f0629081e302916b0ae6081c87e4d3d806e16dc40f411f899a0b5c08f4d3980c6491a697c471255534ae108930c8ebb3f843ae933c9a533bc47c982131f1934962fe863e95df15e43744acf881611f2566c30303ed26de70784391c2920c62e18045106124ae2fc84372531237e01191fa906310148a891ca8e231bbc0b787110ea11ca60b8918e8df7170c9c446ef8b864cfa21ac43513b604544f844358236045c4e9436f8b6a1012130d1690d9500c60188e04835339541078e7282a7014c13040319c46054c46f836f006237ec1058dfe806306a4018863106de10d224ac59d0c5d10d612c8e5d00260e041bb9145291106a61b7857b0d6234e43548e5d00ae06a2018c36f0af600c439486190b8a38ea018c36f11be17147358e431dc2082c1078e5d04b20c7474d86ef0062077c756943b058a114c76e86fb28c50dbe46f853f0a5a51ac1b789b7092a10d41fc846308ce520ca3e8e9b042a392c029849c892b26dc1b788df0cfa1ac4354892b1cba09640099456886b0dbc4db8ec10af651ac24a853f01ea14b429a853b1b2a10dc46f843528a620c40b58dec936f17e4892828900465184100483180be35cc77080f72686497a21ac5c50bf251ac21b80f50a7e14d4296853b1cba096402b831d0026077c92e9261069236547608ee11b863ab474d805f02ea51621b7c5c50bf20ddc1be836f1cba096400981df24c20d24a2b86a906450dbe2fc946b01ea237c1b786b1106201f421a915a906310dc2bd853f0a6a14b429d8495136e08546c2945f15990dbe318836f28d610dc07a88df0af614fc29a83770a5a14ec37088311b0a394c02f8acf09ea12547228d6509d203dc0528d190c724a2a567ce530bca10dc2fc83f900fa118c8b594831c7e13940188fdb1c9d20c629a85f90a7620c403e947a906315eca35849511be085421b80f50d7226da24ac83100aa125423b436fa8d610dc2fc80f511be0c048ad92610402004c1448e5d06de24ac3568d9b1bea3b1c0b59347106235e2566ce45268e35924dbcddb1b163a446b5816b268d24ae7258ee1042a1ac474d436f8a6a0c042fc8201051249840098e5d28d610dc46f857b06ee19f437085f90602498402e801322b624ac342836f1ba2085435c8dda86df14d429d84f703220dbc0c6837d060e2b3435c816b0dee1acc57484c705ee05240c0492b8a6a14ec27b89b712552b3635c8e90936f13b468c492b8a6a14ec27b8de309d2346246fc6b90af634bc2bd8d4511be17e41b7853506fa14ec4958301065e0c1c8ad92611aba353427b80130d5213ac72e82f7198124ae46f857b0a6a14ec495915b1a9a13dc2758ce092570ddc1be86ad0645237e2bd83770a5a0df429d8d3d1a5e237c69581671256351469c831f030208241818e5d063a352426d84cb159924ae6978d2b02ce34f429a837706fa14ec35884f90652357418684ed02fa2b3a46fc57b1a5e34f429a837706fa14ec45a8d390d6213e41948d5d061a13b467048b580ae3972394c6b91a710c7602d8e5c835315ec1b7837d1a720be40c3c2592721054e711857b15de073c2e88e5d04b2015c01881df058a054c0c38d491aa634ac2da8451265a1eac39692a71a5d061e70f82131bfd054e7118aef0ba209640ef82c51afa50ec72e805b00ae137c018801300a6073c2bd85350a7603d418e84f90e5206a40a98d911af636646c6845d030e49920d4cde71bbe36746fa8d251be1054e0a984ed1daa3ad46e585b526f2061e8b092a682a7061c0c6818f02a6070c0e2892b116a237c1cc81a90ed9054e0a98dcb136e35e20a9c05f09be063c6948dbd1b8e36dc6b0845d0bbe49942648fdb07de02943d78bc702a61bf2694c9b71ade35d46b68d2588ba499437dc6570df526de0b5805f01ee029497c8ea71d62117495291ab01151ca629a853b09f200c46a48d2b1a4a34bc6948d5d07de4a9c2658105014a019c2768729136e1baa577c57b1a6a15ec6e68d8f15de004c03c8e791b6603dc4188d6e9b6715ec6e68e591b1e2bbc03e8ebb088e01e473c8e47006e05ac9a28e651d9d2bbe6be857b1b9a39646c78e47006e05ac03085350a760c7476a84f915de36cc385808b086e111c2198eba9b67474c90d91671d752bbe2bd8dcd1b1e2bbc73c80f701f635bc24a8eca9b1f08646fd4d7d8af636cc6c78d7d1cc1363e6a28d8f1aa536ce2bd8da31cba096402b80530062016c9b58d351c6a017c6d98e951ade3a9c6de845302ea03dc04587130f5e41fa6d9c05f08ba086c6d98d6b1d1a05c43d180f723d9368e6d18d531a7a08446a24e359b22086c6c54d399c6a34e469e82091a8920c60c681931061390e735820b1c9537367218dcd1aa51bee37d92a89cf3364410c8d849ccb17fc144926c9cb3379c10c8dd09c7709643174dd59c12086c70f4da39b46375271ace3b042a083c71a4e3b9cb2082c71d4e619d2a086471d4d7d843635f2721ce431cca) (ReplayFast.packedGroup 6 0x4672a23d24b07220f3c370919d8aba4a9ca234af583ce467236fcd1b19864d6424986df0dae4d4c57a48b984d202d46a4918f169e2cec45c8b1695eb0ab457a52a380a24a8a57acaf52035515e8c7826928264ee605a8d48a3db18b476a4af599c60ccc60b48b983d20ccc8434493a3da346c661935909262bd445c53558d960c5c2a1911c95eb124c9dc86a7055e0e4434c936507be1e6434a92cb07a62bd49aa837b06da391c6cc8b64a8ab0dec1b683810b0d514e07682a0a88f439c5e14af58d32406c7e3816d15a22bd40ac8a90a7731a6434a86ad0d4e1b64965849327720abca23544b86f60db417b544981ce00baa23c3d30fa2511c9aa859b0b320dec1b6823305f20bdc02b8123005d511e1e9935506f60db417c82f700ae370c8b5809908f14ee624986a7055e1a6434a83d326aa0dec1b693e291730f4c1c886bd235e492c2978535135e4d4c9b283df0f3243a445c93b928761aec30882af0d76183c2d7823526a933ae5688ceb029e2ea29dcc6670cf24ee2a1dc2bb0cc94ee636386c90c52152c63351ed9a36330c9ac863b09261b5c8f693b90c5d504e58b8a7b067e406a8f6cd1b19864d6424991eca7c70bdc17c805703c14ef61d783dea4e30ccc80d48b99262448c76583a71171124ea0983a527c6124c316862b0c460e4435e93bd0d2a46bc29a911326ca49c41ef44938c5a18ac96583d30d7a063c2ba924b22461ab434a831707ee44742499236a7c74f8c1c8943b045a459c35e83d327a64ef43078695235e14d4889936507be1e6487486bb288b199c33c86c92202152c5b453bd935e0f4c35e93bd235e1a9c1d283d30d7a4e9c18b837d038e0bda9dec535277950ee1169167074a0f4c35e818f2496448ca1d52cb8d2e4b2aa1dc9af062d50be15c802ea8270f4c35e863d0c761b5ca0986230c5a4ef40188c16a8274f8c35e83d30c7618f4a098289277a0df47048dff1c620c841828ce2a8271af41e9863b0c7a381480d9113274e4fde4bc833312194f9631693e383b6184433b8ed4a7a708b41d2818d0ab60354888826b05ca06929dec9af274d4ee62e685c50d754eae33b86baa74f0e948889123057616ba9d1c9af0b5d4e7e2ab840b20fa1362184c277061206aa9ccc39b0a9e3b7489a86caa6d70e449b283dd0f2e1e6487190e90d9614742a7936b169d4e2633382fca70704dc7674ddb8ab60e9c6ed87d507c61f447329381824e00ba383c7070f3d4d5614c935505394de68298fff041a40422c3d1230b0e0e1a9b5ca7b23762c2a9b2c3b3075e2ea29adc05326654c761d8931ca6b3346c2968cc2a6ab01e493053438ec60f8299fcf7b180a323c66a93ff265b07a48054f779eee3e0c10c820d1dd64a2c7bc531d875e321298dc0fd1ecd4c3615d8386a60b037c0d752f99d8e0bf2979c387224608c42d752a981e23dec953cc9901be2f0a952d47523754a361d282e1269114b62968cfaa46f11f491b8474a51701d40ff52798e461d840818221016a073c135452d8a5a188c1c8832b07c249c63cc90e90d8e1b2c333854f0a96344c7708b64a4cb0b841c3452d8a5a47b2925c57507aa1b828f6c2af18c218a481151158a964452361c13d034914b61a4835507220cac1f087990e7243a429682ad23da408c92386b5204e1b0c5b2819902ce3f1a923c2ad153a2aec56881e90d72402c81093cf0c9240928f6c3a50ab603540d282eb04cd14b61d286bd07a608b48b391ed11221ad43578b650a9e36540cd8199016a043413581c705c2076c888853b0a5a14d426e8665235e27049104891845a0f4c1d283550d7a225453d88910a9e066c88080b50cce09ac17081db22220c5c29d85350cca46bc910c63d0b5d47ee33c8ecea3db08b41d2818d01aa4444170826a8c4308c431051cb875e1c928e4c567035d46ae1d981aea31f0ea406a8268a2cf18ec31051619d962dc28a8c3cd070d4516029931aa20b0e9c6ed50d182b2159c0d6507d8a6e126a7edc3a5027a03540d24f8d826e137a770c13d1d9d3b762a794189dab10342ec4ecf8816137a765d1170a9e44d4a0c41fd8b5e3ad40fe83209d8f0dec1354ec185ca09aa75dc26704d608b41564eb58d261a742d74eb1856e41f2756c3a707c53a9e1df882e823f010408f475d88e6511a394c5ef0eb917a6229872880d301a42f44e95831a50ba748c0632895074e2239448807b00f40e94e8d80d64a2a3d3c4510f4d34ae2288d2a9cf310ec9254e65802a48826d9c6791b6539861df93e29b0b15646c2420780fa081a72cc5b32899107e032841e9cab0f3ca094e5389725042727c5692755391e1d393bc9c870e549d34e3f80664e02252c45d094938ee2e493589c6b00f49ad4e1f80864cb215ac1c5056908ae0e1822a8ddb070c37646f583861bd23bcc3f30ef111fe1f9847e8ecf0fcc3b34d9b8ad2366a6c8c3bb1b2135261ce8d489beb01e49b24df1808a4d6a6f6c0712705379e2a593e49bc7114c9324ddf80864c126edc559273d374639291c88fab06343ea47d1831e1f426e5c3a30341371e1fc94829b87016c98e443380fa10ca2dec05b0b7936de86f8db69b7b0f1ca0f4db78ad2366c33e84f89b670adc09e94549b3b1e848cc4d9b87821b4a6ccc39d0a9e1ce48748199277244026cac54b022a0e740cc4d918aca4e626c7c38d07b136362a694189b17)) (q (ReplayFast.packedGroup 6 0x1cc9625447842e3fd2a09c73f1a914f4e0f483371e5d03d607a8d80a48f0adc34c8320a30b087c67d43158f020c52870c04904c518f6116829722760364318863d28f1409e1e383ec95c701d493049cfa7fe06ca44ac4370c191d3e31c93050c7b43849fd421f87ae087a171c3d30c79087e8c28895043e1d3c374818d074a1af41e9911105c6524244ac2bb043e1d3c0c68ae313362254889931d0d7a273a571c2bb0e9e0b141c080a1043e0f843ce870515c6491ca094ae3953a2be457186bd07a64f4c30584ad0c461952607c5651cc1087e8c282bb058a0e0405082ad043e0cac4cd82b72936511c19f9027181d511e15b80a1153a2be457183cf0d32021c305944706423d0c2ff8612843f0ab410f83492035087e1f0879d0ec20aec162838101420ab43a7821f2266504e607855b1fb6144460d421f95762a745688ae303d2021c305821e912b225419f890ca7ab028478646c38ab21b0a9d1c56923754e26a04916509f54dae0418085181d4c7615b949b22261afca58474fa30a1d3a93cc10d2711440e2ab93d4a04f0214786499b93360cfc19a8bfc93372b441998a9c9123020c0438ae28e9f346c881899b0e9e0d24448474f87a61af411c82c51c0a444435c86af0d6a0b8c17090212052409c7d08ff70b66133432b804103ae1d3c3374891a2060aec4cd832b07c21e6439c879d21d208b41d282c5220e0e441c0936b0142188c4488a7b16ba2c5c25680850c1649e2448c3d30d7a08b41d28d49221e02d41359167251a22440b88d349337346c88186bd07a6266c15b911316d214d434c91af05120c824cdd10305760b148839365296a1e641c0899b14f62d7498e808501423c3a4cdc39121d21ce44cd93a2a48f020c787499b871e0b141c094991335441e1e99258a207440c15682bb058a0e0488380a114f644cc58b5107871e0ab419583e10f3243a439c834905760b141c0854f221e02843658f0d02e2491a881c2bb2206124c1569413071e441aa5ac3e107be0e3c98eca7b066a2d3a881c2bb055a346ca09857507aa43c498e82b70d32492c8818320a63b0e3c98e910787be441c3cc54b387221b22a58c2b722260f2c36081fca95f19e409b82faa95b17ec3524ec7874a3b1c17a463d8c7a18ec9d3430981be0c22a55c0bd1ecd52a60e782f6832f043409b8199032e153405e8c669eef02d413547fd87aa15d43fe47359eee1cd47bc54a786ea09aaa52c1e701b209da15dc3550575528e5f280df16f53166039817c857749dc15d839129460aec1578c58a94352945c54c59858a0e04a5082bb09663164a3e94a51af64582a52cecb161551f61c883b328f9316662c84ad203d528e1da947ca9430aec1c894a1291e0ebca3e54a185763182a47cecb169d50be8ad84faa7ef109c27d5393a1c206b2963d3931b354aa62938537094549c60e6942e85770aec8c2c6cf0dd1336e9fd918528f12da670394a085771ba41d282bb025e52424bbd1351a910aee35e82c50702523c5b483b3057635ec8898bbb095a12cc70c42bb875e0f4c35e822d074a0e449b28977169e25e466d818f0a9e4aa425691110c6218f431d82bb21da16bc31181db04ca0a3c9634b69a91e0f4c5b482b70a412da61c883df0f32523c5b49271274743a439c854f1a921b2c05a862322412da61c883df0f3243a439c879d058a0e04a47822d074a266c0868137221e2da45ae8b4f162e152c30584ad010e0ccc365862324f1266e1c89445074a520c17c82fb039a0aec12b8259133618f431d93a293370e941c8944505f20734a41822d22ce528c34a83170c26266c9fb890d0c1640c2a51d1af09664f7e29293dea9433814889548fa91e1ba2883d0e90e720e942a78d991a921b2c1bd9106a93f01e40db549d8a86442a118c6c104620e1aa4dc3a503b619dc17b43098316438c3b883090f154c162b4930486170c2c13c47078e0e0402a4cc10d221d525e039809ca92b30c47658b3aa92718a41128244a8fb51f41ef549181aa0672883c0b50c46441aa47d25b01e24a9ca46c2ad1ef5522e36f910ea8fb1e6439c947ca907076c33b82faa8fb318476e8b64a8f743940d65465897248baa31c0b5234151862a786caa8bf0ef40d7545d83220ae488854578a9e0e748c78198a89318449d552a9831e0f5435e9111057215d492586a7255243c49aac0e928914aa60ec813305f50d7609c835c9f233e449ff9086a41f037c1de91c89efb3df49ff900ca33b07a4806518fa26a4402723c0f1254e3df26a6c575237d22e60938139005d1b7e3b183de8db743941ef46d9874e483a347d38316d1124e1d883b3172d0e0624993591986346c36f83810556467436d86d921fa4aa21c0d19d0db61b6435386ad055a467434c838111721a3a1c0c37d0702463a45cc6990d2a08041d28391263a0f7c3cc90e90e721af489193551a9a22e40ed837b0462366472388bb062d1a3e8ce83a50d7a4aa40c79123074a0e4434c931d07be1e6487487390d1e1a549aa8d4d28ae07640ed8231062e237c04c944ea6ab1af4311862d0c564d523fec7fd00f24b1a8cec3912496511c8ce86e106e60dd48c7945985564aa28c7c391263a0f7c3cc90e9074a3664a2c82ad0722463c7239271969e49c458b518f8cce51143638623231d51661d28391263a0f7c3cc8d99055a434ca09519da496) (q (ReplayFast.packedGroup 6 0x7f615b86770ce607f28c7c6c124cd2dc61cd82b70cce51148c78821258e2dc29bdc4b926b3155c20584d88d1f152c347530da1be4fea8a4c55721dd389e35f930c854b0a7414b85ff24c102b671380f5054a389c9bd82bb0d9e02b416293589e17155c8a44f099e2e3c2c1068f08a6d7004c077535991223c349ac80a091234d64448936b1539187e00a8098815f02bc30f537b9c4e1ba29bbc7ef0092007406b4f2f9556020c5ec4e2786a602b21aec55b074e0d7255dc4c10a811dde1c683de84f3079c18f40ad815a496c13c46d987aa43f213cc0f504f25162366d105074e06342ad92770faa399436642798dca02b69e483a701ea09e437483c7193250243228d1b044a0e6c0c683bf0c5218e48aa8e271c56417c05a937b015a500a366d3811d591b0e1e69468861706342ad911c861319e436c413d8cf2156409e427da8164ddc17a4279a7920e9c07a86e927263264797839b04fa0adc1e18db304f22f4469086290a961b2c410882921c61dbc36694930cce52a213cc27d073608947978777179218a431c854b04f22084365427da7922aec1128f2f074e0e6c13e8bd1061218a43b4882127e61b2c05a854b0d86348213ec39b044a18a431c830b291e208413e86cb0eea147441b8e608eef037c3bb52c7a1be4b1aa05c2f50baa0be28a8c3a702720bec029819c95eb0adc8a842799e5e437c3b8830b0da209e455d867d15e904f609e90ee8d9b0e6c06f8225035e14743148d8b0d9a079ca058820a7274e4c61854b985ee17449f154958096050aa09d4130d95523e31487690ffe523a185c3bf0ee20c2a9e4d3c916c907c61da83de83df07c40f793eaa7935254a048225017a4f22a4ac0f5292952d688683dea9474434880549f877e18e413e54998aae126aa47c7f101f2194aa09c51d0da90c268718309260a33baa04c0f518c14f2676e873d0ede1fc29c9cc6f296e2e2a3bbcd8b260a079c3bb518fa31e3b7299fd48f18913f6e10b908a9e6b1d047ed4f2f877a0efc5e847778eee09da78fcf2f1e3e085c79a532d8a7214ac26d528b8e7a1dbc123494392863c3c80682132061432e3918102a0eb432c08150698a9a4a2a7cbcf9720ea4f247a14f979f2e084c10c906885770aec67d52a78a9a0e3c945c11503314966106900c9677073c59d51e180e601d414b4f979e42083479648938bfe190210fd3cf206903d610f80f511260f1467d4893843e03d444983c919f5224e10f889319f537561ce910e91270d4c07a83c311263e5c1e3928b1ba9470e25f86910ce650ea899c6f50de5224e07a83c70786224c55d8f972036402c182821120521ab48104f9787ce03d24e7c53321e11a4e1e0856927264fea07ac21f19f60d4c07a463d878218f207ad12d043e03d4349835322661a4c7cb8349139d44ce6478c051766037c1d28e07267e38147bd82b7068e0e1c56d91c322653e5e10f8f97191e1a4c07a91e106924cb466a51e1843e3e5c6025185816a504a7edc82d0d993e5e1a986929f2702643f7804b03393e0e41090df1b213de629790fc9eeb402c7bd827520493bc68f086c49c8f350c73a821b1d0137560f3820128124ffc2fc8dd517fa528c7ba8f91060e3e5a6ead2a71de23e4410d8f928e6b39d472b820f1a851a4e10f80f5074a0fb467d45198092026a07ac5190d26087c1a98349180a323c0f393ff03662ecc06f8d8301ea4a3439a46938a320d243498519043e0d4c6478cd503d20d5456d80831e1652645d98dd501be3de26eac07301d600543f647738ab23f6a349c519043e0d4c60245198a32391c3b982b7074a526c19186030d261ab40db807511be08c46ea8d349ee7180ca4f4773856e2f947b994a316f652dc61186bd16f60ef40f383a501ea0e1c11182770ee636648698b169ee70adca128c1f1ee649646114f73874a159473090d31066366458b4e478a32079ca0493ff230a3dcc10085f92516391c9538eeb04363e0a7b9d4a317fa3df47b983071f0d46164e785198a32362e15b831e9677043417a474f80e642c228cd1850dca461428c8b3b1b161d3c55dd4b919091d3e3a78abb172e3f1619b814d1f911d3ea5e83b7201a0cdc548874f15f1362e3728892967714648c286e5112605fc086812f1f8a32146518b9716760f042b4839d221e1cdc87190df1b1606b46cd830d20193f161d294b9297a40347008dff1f8a0c1c80c86ad296a404aa5ec1e9297152ee2b383c11b2205649c954b5842e52d47fa54b9975233bca5bc3bd0e9d4f4e9e98215041e3fd29e9cf0b04123c224a1c9430422083c78b4943a026086c785489397ca2ff45bd8c23076e1d3a28cc18f0a320e9415b82310642491ca4d869d0d4e190417b81c7049a3ad41c389d1128618e47154519a30a14646718c9903d21b9432290170c72346a28cc519230a2ff46de8c1f0dca308c6c888330e7249dc58b888f873a443c086817e8a33146455d8be5190a020c19b94991e1d05de1ce8177221d14660c79185074a5264a5b851915a2020c7858d371e1e0824784824d070e05cc1728ef48a3307a49e98f0b201a223c4498087043608548098ff50dca1ab412c8af92032405434186810d0a14643128627230e1f02a5bd18529322a743728c230c7252dc3229034a96f308c0ba86390c8a3c6aa5ac24d29630b941c353d381064f4aa4cc1b3258b) (ReplayFast.packedGroup 6 0x424c1058f4a9e4f41e4837820f1e4d4be61d2805500b24be298dd01f26363c32845d509210e422c10d8f2caa1354247a182111e755426109820f2141541e03c8d8aaa0b08247fb510da21a0f82a81c073030152d61c894b5296551862be8743035d29562878a548e0f1c1c1f04fc5803e004c0a441b18ace05640d846718ce23f128b8d1710309099e1ce873921d23524a3080b504cd540689786caa9ff07ec19254fda4524e540ce54bd82620692675d4bd19d5394e1c890e68e231564729427980721c42075c27901d616ba0f2c5bd03ca174424d4efb8cda046c77d461f80e6187c0764f679ece3c3407b8f7aa6d700549b554fb802a004c07654f9809a0262a7bc2091ffd03ae46f802901d553d60e68328a84f11e425946618cc20b0a189c2b307720c4a39ed4270e7953ce19c8b7aa9bf156c09694dea9e343e46c854ef87220cb46f3910d23b143ce879827aa76719e49d954ed80e6060aa75c04902f552461d49490835705340d5516183a218a48b0427f87420f14151827ea9d3379c68954e7841a3d72982c3bf26094676197919ca9cb15cc92446c7a6ea4fd491485bd272a03d211dc39304760b4c16386c6a9c707447fb54e19aba0a1c97b42dd87160b72a6fc0d1033d53761c583dea9b70e4436554d98d2212fc27a51dd8c024772a6bc53121f9535611283930e01534e19882dca9a31dac38082cd04894d0e19d93431c8552f6a5e8aea8f370acc1d783d90f360c42a67c32d28e95336956853729814a2e05894c0a21f4a2c88754c18aae128ca6084a086cb408c8128649204109e6013802101d509de1b282b104f209da012c025003e03baa65c69724911b8634c86e0a983102c25942678c46099a39dc73b1c85500e33184c1058533561e08cd4857f0afc19042db85660b6a332c3b52805130e2618664a8670acc1969432a97f168c2d4863ea74b19b42a5811727494cfe8879101021a4cfaa5cd259226a379aa55c33b257e390a87bc29121ed4f1e1e393c6a943346c31c8c98a41b0544906547d857a0c8aa3cd0e321be0aec9fd80d90c620a82a1fc5f70b5d502e1b5832285970f340dd42438596090a99fc66721dd06ae1dc877f21c60c3c0d581e701b20a5a148c39d267d02be14880aea41b0eec342920d1b21502608781190df91b1e3c9882d0d8d014e02992938b96078a140c28125254f5602681e299b7438c86f92c706f6336a13fc22d104620cc3a28cda84f709fc1b0827aa7a31a7c94b91a509f54e6632586caa67f1ce4874910f05aa440233ac6750ce218ea945c2d7220149661ca854d02360662411c39d0a9e1ce4874882299b70f0466d522180960502868c3b921a1208e6a488230d95458605e928b1db9454602d9324862705642b3831327a206b286dc07301dd40c600b801f01313f1633a85ae9e6b153c1ce8f351a913cbe92c903098a30ff41fb84d896bb03ec7864b17871a091231dc63b2441273e2ff863e84930e34124499b8026050a499c29d053201e490248918052006c06b452d8ad20f040d6438180924bc215dc3c128f102b60568933070214b415d8890926702b4270c3530dd10e061a980ac832f0f4449940f58aae128c29b84e0815b02b40cb82c501ea266c4e786cf26262c5c1c084b316ba407c5b8c4ad1a152d761e88287248d266e07a899a962f03d467d49cf81ea1ba2347c3a704f903d61cf80ad032e0f441f680f5056e273a07ac6e50d1e0e7c056819707a22bac07a8ce3182e020c19b8f0f12673e4c07481b281eb502407a862327322d9207ac68f281203d499f8b1729820cdc31490328d1f02b40cb83d1283e502493b80f5267e45845ae8d9121be1a3a0cbcfc5032e24cc1a386e90a5a2242499c933032e02b47e28f2f01ea0f2c15b82af248e07ec6288b712941314670280ad01ea0e9c7c9918f28163c349ea902296e351f46288adb16e23012797c1970dd12dc6041901b1e1a0cfc9bb94ab16a924ce15d81978dca065c1cf8fc5068a02b41e590db056e03d45b8818d231e502c4998d8b031a46343148e24926702b415b83cb031a463c07a893312623cbc0fe8d8b22a246349598d3696e30e7c7e28345015a0f2c86d8197056e03d4a508b711b1652e417c82f703f60a0402b943f25660e1c69b8e2527ab18a47974197873e3f141a282b701ea09f4372819684fb04bc13e93f8832f0e7c7e28345015a0f2c15b80f5294245849638b710e6e065c17c4fc5a97e3f14374852d2996224637486cf01ea0b14157889127a9532e1aa8fc4a9931d8c6c754bf86a63f1266ac3dd21ca4e8a4cdd4bf01ea266c157901a9337266c66a8adb066e30127e2cbc319c652fc60b8fc515d552fe93b80f5297d2d765b68ecb18d5065e0cb8b2b0d1f1a3c5ae419781ea0e740cb54c780ee02724e7c18f0796357414389cf2319502ea0594b896e3199c05683cb056e03d48b08b71258e2cac4109100a98b109423d54c38466032c95743d9875e0f6211ec23d0d8d4ed633393b4a84f1c8ca134b179d962c5aa60cecb14f552fe6308ecb16c945868b08c6e96bb1cdc3ff8edd162e2d7431494458c1612b432a468f87361cdc4108edd288a18a434786caa97b05440a68bcca95318c406c829aa91f12e4a2cc40b22dd502e2e6862ea80743e436a53c9873618a43f89393a43e1b1a9c0c2f528160782933c5d10c5d))))) (q (q (q (ReplayFast.packedGroup 6 0x343c4de860f0b5d101e6a5800d26de34b435b86a91a8e357c2748406801b1d640068e17088e34da6c4c53d0a56499c99e84a2900f14f4295849d02a6126a3acc00d009a1d649499151100e558c75e4807801a1d648a8804d2526201c21d8e20900f558c7544759801a1d646c4880b100d36263ac8d89087e39f26c4c00d1cf513fe6ec853306f20e0c14b86bd0c8a43c41bf85391d02362472b8e870bea0ca427f8da88eb3003476b87591d7a3d2c73d47599d4a00346f280751cc60de41bf875906560844181831f17f13b5e2228ed68eb3003421b852b0a72558cab4936701461d6276bced71c423d2e752807500e610dc1c183790b961fa415084b30dce0ab276bcea506f201cc29990f100ea00341c1837f0a720a5c76b8e210bea17cc19484ff1d0e362472b8da91bb13b5e75280230d821afc0e385af0b963a02752c4371e9535466b09366900f201c22584391d71201e751843f1d49003621b800d1ec23542006d57b287e0fe4360853d070a14cc29581c708ba3aa42eb91512a4647747338ed72afe0c744058ecd001a16e44038ed2aaff50fc740480b8a7a14ac18e935b0941003622e943f2af63aa4aae85fd1da214cc1fc81c70a561b0429e83850bae477476b95231cce176c6e18239086e4d9c8a8848f09223b346b88615100e00347694807858a4dbc1768dbf1d2e05c43aa400d8066070426382c50a72199c32b92ad0cde0bac0068e97010a1d52006c80710161f9438c800d018555f675592671ced3546abd8d4b2aba17f46ac943f1aaa19346a8955d0bfa35646e1943f1aaa0e0c1b8848f092255bc134557b88a255e20fcc75f03f155e6710943f838e172ca1f557784ea31faa91c6c10d7e0fe4a91441b89d2106aabac64d1d0d55ce22b8d50a87f1b0435f83f9287d207e2d8881ea47b192483041f58bb61af49338e990c923a7492787f30c8e48f40fa52678d82499aab8c6c10d7a3492ab7c6c10c92355c933c25924cd4db622a936caadb0c346ee556baad6352c2238ea2aad710e42298d4eaad3111474955678d3613d2ab2c4451c2d558e22284511d45558674980711cb5557e743864d1cf9557636086bf038e0fdc2eb85aeaab716e4aacc4c90801555e2f085e31cc555562da85b31d65554e2589366aaa301ac95b554f80ea3d2aaa6c5b5087648720cec3a30339552e26485bf0cdd17ae27485eb0d193fd6784821904263fd2aa4c6392365550e25780df2a85551e1d98563236d55161cd862904c10b8e35e82e2aa87158c2a39460aa83158c13048098742208a3c2c73921d2052c88047838ade0f1c87e44098b861022020c0410b82075a394c2090e511d361d291110462190a2c5d19326b916163a6935c86830c0c1a087830b16191c2c2458b8f0a1e0c40486470b1554fe24084a0aa7b01cc04d547f806e51fa9adc2571b85145e0b584eb0a2d4cf612b935aa3ef17bc8fb458b8cde162c99e4ded84de37b29e9c6970c7d40369e98ff9201a082c787553b808a075aa45c833281b43a4a3b54018722522a8d8c3b50aca5034a88509584123cca83dc5630afa46c46cd50718a6e14a426c4f4d8ad64eea79bcfc528013ca68388f291e9a082479b5071a0f608541079070a0f741ec1059094a297452c28b4d6d8ac235b28edc55709b110268ed8408aa731a7c8ad499b803e266a6e8c38b0c523742a9bc55121dd49a600a8013012e45c26b9ce4324d235caa9ac2b32419542e1c8862927ae1ddaa08c5f708594f2e2a489f4a70b0e540cc532b8f420f82941c34b2505491e1a49246a5871564a084d3d843234f2770c6791dc1074e01b81d29ccb063473241b1877206c28b3c12527953ede11a91669b670e9c6d94d6f872a4caa261c2c109851d96109876499e70f046b7440387de100a603c06b25851cbe1f7872e84c3151c1304ad795ae33cc2878ad295af144c2868ad697eb0e3ca85413f8cf2314409f8fb7270a137a5bacc0717ea52ec5ba5533876a0ec41d78c86aa630e640cd552f8ac2158c5be54af86aa52baa85d2bf03354276091950aa1133cf4844820f213954b62b085630abe2f3aa95c5610ac62832a94c3b31ae5549e39c8d49016a0e94134837b1b3143766cc8d4906f643728ebc3b323ad517e06f945eaa4b007400980d68e871d0c2be55238c0a16baa87d2c7104154365568c5b8a26316a52bd50d13c2142452b4a55aa1e2952a90ca170a1e275a84cc21904164262a8fc5370a5213726b6cd6d0af954761b9836905ed546e2b083b5236d54660848142aa27071ca8955179f2e3c8c7408d430426395aa86c5132a1947f61cf91fca0d712f48354f0d9e1a4084109900a95eb063c57a551581a64be424f4a5594aa278245cc8b907c5544e0e58264aa230e440f8550f8a2614344f2550d8a0e279aa85c4c125e954262e4841499ff542456b850919fd5426287850115b14c261da94b4a5f3016c97c52f393aa49962878a08a127156c24d5079872250f2835c2b926113dee1d983de9e5f3cbc7fc4f6d874a4bca775c32b07b91a861e786a1057d3b9e7758ee71eda03dc78a4ee781f203ec7734f6180ee3d2e026809c8e871d0c0d64eeb9f023d8407e8eea96bb3dec5ae901e9e4f0134a4b4f2385ce499278fcf271e963c8c10682191e3d3d2e793821b04223c7a791cf23042641aa793cf271e96082410a8f1e9e97) (ReplayFast.packedGroup 6 0x1c432b925f240e19ba27fc08d000a13fc2388e2089ff0234abc84a7000a55748a8805b26ce202c2ea8735026e027c039807509fd1cd61b8837f0cf20be22eac00526ce023428ac5d70a72107e0518758811b1e9c002808d083e1754a1f957f063a3b3220fc005011a1e9c20f8ebf063a39ea20fc4a7000a202c002955d0bfa55d2046c4a7000a202c20b84a7000a55748a885d707ee1b0435f852b0a7202342fc91f3083e11ec9b387351c8e0bb428a4735aaea1e9c7668ed102a64d5c6b8441f8d8200141fb86bf0bae02348f9955d0bf255d46aa408d9a86205c03287a7000a55748a8800d0d7a3a0c72b81531ad200cc39a8e812aea107c046870b0c8e37b432247358be63a1c39a9356902f1e9c07e8e8302a635a2403d19f22a11f1e108927c8f4f0014aae864f0f4e192c74085f31d0d1e9e253880b00091d562f985f50bf23b8c74e8e6d02ea1d523acd3b1255914569d884dc883f02041c1838506f2545c7234005800a129c4034005883e001428a8ebd000a362473d45b19d260de41bf85f50bf23b2476b8e628a2b50fc710841f800a1d6420f8ea32ae23aba20fc7591c36107c0028e170d821af428a8d251ab1145623492d51c55107e3ac80050f4e3b0c01c85150b62001400686c10d7a39ec4498e632aae084c031841f1d26205c76485fb0c8209bc0ba8824883f0014006841f08363b123d3c7592ae238aa3acc6490a2917a61378d38883f1afc20f45d59d7e499c73d451591be381a20dd30b23bd101e2348f6084db1b042f986bd0c7d00160028806827f1d64649403f9db6054c6bb4009807e1012002c00d000a36a42f0800926de38448e2826d0fe6474c7f08d9e801336a42f08005001a5554004860d0fe6474c7f08de0801336a400285e1001a002426491c51be61fcc8e98fe0801336a4002800d0bc2462c73c4005827e105c35f800508f200247548d55080e17549b7932d1b7e19ec2f482ed0301101e09f80091d5200146aa800d1da613246f187ab230e145c6f44009800a00246a582131cbe39dc44992671d5e19247554009801204fc00286bf0836101c20fc5d526de0bb4996867a880f04fc002841708f2002420d852b0a72136420386230ba2499c9d886a90d7a36c42f4817106ae2bbc3d344078a7214ac26c813f000a105c23c85e10012106c1f8800d080e3a2474184c9132e350c2da8de30c4a1e9435787e50cae3a2a203c5e1000a101c76d8d571bc6107c3d244078a7214ac26c813f000a105c23c8009083614543e384071ab51f1e006853d0a5613243148ea518ad145644985150bd755bc6ac45158c92224c3578d0e8837391c6a392670426379472d864911263a72004c5e1027e0014006853d0a560cac10d8e4724ce00242ea9145094500266a58d5b099247746984005827e00149b780a31c42106c0048db5042236ac6d8926725c637043248dc4883704fc00280a31c423a3cabe82111cbe39dc97186491d5d0026006813f000a028c71085e10f461e948e980090d4e106c7504009801a013400285d526760b1426581e10a7a14ac00486a71d16499c752400982e613a400486f6800b04fc71085390a56136400685e12aaa001475985151fc237ca28ac00d0f66457470f8dc91e963a7c1088e6f1d12499c9718edb0c923b7a002c0050a2a17ac357800d0bc214e420b853309ee1afc1bc86bd06fe0c7c35285fb0f8e084474e8e750c92499c74c47c79cb6397c3dbc4c923b917ae2f585148e6338041088e0a8bd71b0435e8deb0c9244f46f74515800a17ac28a84c91bc1145600285eb027e1aec6fb8de1001a14543e487c722ba474c8ef800124bd145600686bd1bee13a46ec85150af20fac37445ebaaaa17840068fe10f661edc8ae87cf2ab23adc72f8657061a17aa002c5e10a7214ac26c800d00ea00146bf8fe10f6e1f3c39884c9099a3adc6dc86570bd60c041838ae31d1e164c9d84731809a003439893169aff14e429584d92aaa001403a804d001a37dc6f084c902be1cc60b0809882bf13a48c486f6800b17840068603000a3f846ec92e3040637bc9398d7e800b180c57183010a72105c29984f725a219f4253800d0d7a1ecc3db915d0e62461ca91806f2ad255f426491df000a057aab4c5e10c9255a42648eaf25c639daab4d1dd1c15548e6f58dd90c924b8c6f7415f89d6347c28a815f0a8e41ea6f5cdd924ce37aa8eec16d262d4736301820f1ccd302e032803502de023a5f5cc0b0cda2faa7a5c04d05d605e476cd031028d107e8e9841e9daf0c8410791cc939f1b0435e89ce9d4b095c25148938d821af414488928d531aa46ab4de59d32086c6ab4da9827e388246fd2671c49101e1098e6e827f101c6c48da90a66105c29c867d09ea172c36086bf0a56071c30785af11be00a400d9293027e39dc27489bd099613246d8936f1d1136a66c486ad1d15343e0068eaf1db23b8c01c85bb24361ecc8ae91df1c3e3b7c9b78dc4880f101c6878d890b961fa4040800d07060de435e92d905322f7439ac6b90e692f76608863917b9343e2e587e91c551d6631c8d0c880f101c9338e068d53499c6a144078d52101c6ab46a9809a11cc050809d00ba058400686ad096636242bc8bfb1d15101e6a585bb080e1aa43568d5e8d53356c6a585cb082e003436086bf0a6614ac29c81c70cfa136427a84c909d2)) (q (ReplayFast.packedGroup 6 0x201c1fb83fd12f2229c4ba92c30a0225c23aac75507ae201c3744d0f8546453a66cd0d30c5d315e2b584f497ff00141fc83f71b263afc7558e491d9a3a6403582171cf12f762b584f6936f0f1c0dd49b586a247f24d5c3c523c926464d58445132210dc2d0859907ee184c81f49ab87ee26441fc903a932310e44c8499787a2507a4cac52507c5102602284088eab15c43aa47438ac60ee43a14869893a22ba403c49d100e1554457480790d2201c1fc83f70b0611d42b586ad07f20d0c4d549778d663142434c4b1100f26541fc83f7100e25dc4db886892ef0fe470b843b12ee3882434c86907f225dc0fa486987f60ff42bf85810a81201e40383f907ee21a224ec49d07f20fdc4bb89972076111481f4997893a10e424e899187f225dc228904892ef10dc46fc5a10b32184a434c43f207521963c38dd4904b070c0e2870090170ef4aa145fba332264224ec5fb135e12744ca475587f20ff4a3645fb8bf6153c412880b07ee1f6c39c90e90eaa37546a4910128ee043405a86670c4603d44d248258afa20262ae88089017209440585fb100e26542a783fd10ca4404415873f0f2a37540869459138220242be4865904a199c4d288638aae3142412c80b0bf6201c2a794b90fee20242be87db0e7243a46ea84cd2201202e2fd854f07f60fdc292855d101615f43ed873921d23524a3b80b50c46128a405c5fb100e26ba404c3f907fa157c2b089ab28da26d2403c80707ee15fc2c08e111c1e4472403c3f720791276258849c8f130ed41ee449d8aa612722fdc4a70f1212742a987f7297217ec4e047f790ca02b44b04789894e1e242fd87a7895e218a3c4c4a707f20ff43c4849d0a4a13d434b84af10d11e2625387890bf626923c4c789073a1e123c4c8330f1219f46cd88d70ae650e23c4c4a707f20ff427a852509391e1e89a94768eab1ce48748dd5099e440237bc667021a515a24ec3fb07ee50a424e86c58c461aa605a869d92ee51da2fdc3fb07ee0ff42ab84d9293212743338623016a3cd22f5c31b259917562fc944089e701d427945b180c200dc0b48215011d14561cd86290a8e1b2a27fc2a3101100262dd800886870d0c7e684ed20a10d0e27584e91fad0c261848fa509923eb2184c4cd0996410a0fac1f520a6111482341f588ae10fc824408da62a37c201fc4710b921fa2006c05b000a371c9b84005811a386c00284ff007e1184006403f891e0012006c5b10a2a07d4184800522a200fc176936f0cce0234aae85db1b86175c1fb800d0d820e0c35f83710a661af429c8679092209a4ab383430436084469f91f30bd50d0e1628c130baa17ec60f85470a1e0d0a2fdc5050a02061454e45d59842140461143438ac215f498487db068643a43c386c50fee493a27fc03f000a13fc8a845b1800a4544295853908de35440504515800a14549b3846d1c41145600291510cf200fa0fac00522a200fc176936f2aba00346da85151a8e07d40b88e97287e17d42fc846d0b623a84ab09367098e1bda28ac00522a200fc176955d0bb6003423780a11ec24d9c0b08e93098e4c5c6ee41f5800a454401f82ed03ea3a4c23084ff8cf24d9a0fac03f26de00148a882ed1b6a351c01a81710bae0fdc00686c10d7e01940fa8ea124361eec38984a5011e123c72d8de523e614520fac065007e00148a882ed2aba00343018e5b042607d473a4309800a454401f86792aa500fe0029151007e175c9d8852b0a721374aa983530d7a1ba201fc0052aba176c8a882c51b8600341c1837106124d9c237846d0922123c134803f1d2e35546b8817500661754733820f1d222094387826f0f0e451c156403f800a0c249b3846d08de557401f84ff0d51175630186ba89ff1aec2fd87a6807f0034002955d0612554c9b3846d091e13fc10d85db22a20b1435e81750dd20f5c1a187890f0e0c9c3fb8e3f260e493c01f44ff9d32175435d4309800a102c002915106e20dfc17c81372aba003424780a109fe0c2434e919f014200343aa80052aba17ec6e1848f07060dc424885eb04d11e9e3248d588eab086c0ba8a988d3b0dc41bf82f9026e02841848e99233e17562fd85158c923a7227fc00522a20dc41bf82f9026e370c2478383092209a405084c72aba176c162800d287e17cc2fa85f909fe351c7498e991d3a3a8472d83f10c2a486c0e087b31d3e16e432b87ac89ff0dfc1bc85f50bf20c8435e85150eaa13fc5fb8a9917ba0cd41518bfe8a2b14cc29c84f51a7e357c6a7830509d2336227fc5f90bea16c410780651ce205d437b430986e20dfc17c81371d2e35540ba8a99239a467a046c4ff0f4e0014aae808d100e180c1848515063a202a184c005011a17543d391510d7a0dfc46f8c150d3a0c2460c8bf9162a522c6c8469d800a557434e880691bf0014aae869b100f02342ea84ff0c12201c0024817873a1c94a3b480b9cae084473a45159cd2084474c408d8baa023428a80048f8f119496e45d589fe129c00285d707ee1b0435f880b0baa47ccaba47358b061ba22eac4a7000a202c27f9575000a175caae85fb094e202c27f86090baa1f1c6d8936f27621aea2eac0050bae023427e955d0bf6129c40584ff22a20b1400687350ba91f1e00285d7011a13f4253880b09fe00342668e890e6b028c73d8e751cae1f1c74545d59d1216cc73d8e571d16) (ReplayFast.packedGroup 6 0x355a3d6c20d0bc618343f986471c6649146e741bf87d61af439a86e90af21abc35a8869037e228443a8e011c6638b444986571c561eb410c8d3700ea13cc0508da502c24c7c8a68e108f5b177ca2688fb18221eb43fa48758a6614e4222845108ba240444388751a9d221e03a931f110e558a480ce631cbe34fc03b804f0139228635a88bc8e6b237439a88a111df001470094851bf9237635c8e208f5b18cc3d647358d72237439a8e8091bb1cd422b8e7c917b00142db85b31ca1229622e95729143273c35c87352abe3a0239ac5330a561af41f58734910f14cc29c92d110eb13e42194869800a37f242ec0051cae38e41058d429023346431c8c968b83195c2e0954b10221bfc314953a8f4f04243c4d0fd06d20f8a350c33b10b1196e8cc90e5260917ee25791b68b570dec1b682f48b4f016c6e19121264916860528e8c848f0744123457799fe15da15fc65b057d166600d86a10c7515de6808d050a0a2b6a2bac347267112761e588a487fb0e2c19d83dc87f70d24963401b8f4e15d42bc801b0dd10fe61c7878884f3085413c401b90d2434c00d40238786008a1fbc5611cc10c2e1df95488503406483282751f0d00b60a687428037127400d86e7135e00b42ba88bc805b1b9c4d7801b11420fec25385aa80530e648344023868a4d4a00dc3fb0dce17ec1fb89af0aea0ff4185855b0746129c2cc802d0046006c1f1814706a6078404c802911ba48ac35685768053008c2fd801b00520fdc01683a30ab60f8c0a3835323fa02642cc81e10b4e18bc1fe830b0dce26bc2d08573050249844a28f291252143c43a428195ea0a04353944a80531b9c2fd83f7004600a4077888725f626bc287885c87ef15644bb80230bf6006c04c83fb0dce0fe41fb94268aef0fe427d857691bf44c44ae82091fb52376477952f2a8922463148ea68937158475343fb87fa0fec185889087f7169c2cc83fb07ee1494317849a900f0e8c7e143fd87fa14ac2d385990c5e50a21fec9910d7a1b9c4d784a707fa247c4cf85ab8ac255121fec5a70b3218bc29588dd07fa513c2d58023055214ac1b883e306f20fb40bc8f928b57237c2d385990c5e0ff41c183790a561b9c4d788070b420fe4011801b0b560fdc15092b324c2442c6e5834b0cf62ffc49492911211237e2998379004600a487e80ec87fb237c23980050b4e166431783fd1c92355c35c89011d310ff635983fc9203085448043fd8dce00141b885330a560dfc4d783f907ee0ff462889290d721ab417b84f5121326942808908934b001472084c91ca124a63148928930f192476148758c5221d24bfd0e90a292576843820d214124be1a5912c921324244ae81d1125d25e61dd91b292e30e849e34961aa024fea49ec3b30eed237600d83fb07ee00a406b84a290bb217446e491987620f7a489c00507060dc4151826490bb24f4405885c900f169c2d088070c7d243615189aa91af411c2758fce9123169c2cc83f7112218bc24f48c387460fb2403c8070aea26ba423c3b3071e0f7a2bac869108e15d435e830a90b354a4872943c908f216442388d690b312bc42c48bb8a920e3caa34847908e226e2a383912a8d211e42384af113622ecaa290d31185226e24e889a920b0ebc8dc48d78dca261a45dc56311ad22de8ac8d6e91670ef46b948af8cf23e32453c1d120e522961578cda8fef0e7c3fb489d87aa507a290c2b7079e1482431c43d1e2d210e1c893da8e4b0e5c3928de690131d8c0cc47f7856e0d1417c4755895e15f22fdc5fb130e1d543d3c807135d1d5637285470eaa0e5c3d387f70ac21274404857d0fb643a46f386c91166199c4314809895e210a3fbc49d11791e9e2cc8755058a0d5c1fc85ab07ee0ff4961867b0f4e244c4e3866d0a0240dc4e6832f252225fa3d3c75506ae166400d82c503c60ff41fb92c30ac21fdc3d3866d101224147fc81d121a624a23d3c75507fa0fdc9618547072e1b2441587950f4e36f446b48098b32006c16281e302c226441fc83f705a619ac3368ffb25be452a3fbc3c10ac2151c3fb87a70fb21f6c87190df21d206b46cd8de709da26f23fbc3f90fee437c6cd867d09f51fde4108de713491d563fb849d0b4e16641fd83f710121d5425388af19b2424a3aac49d115e49dc8699545123117ee2fd8391100e0fec1fb83fd113a25842a3849d0eaa22944ae92c30abe1e9c3ed90e90d96188c31489190ab60354251489d91760e4424e88b7113a0ce41ec83dd287a229c1da889b1a9a22f245dc3910bf622dc45d85470eaa0fdc1fe92c311ce2424482855f1bce455c3d348e786720f8245dc80712c2243419c83d907ba50f44bc83b511ce35344e848b78bf6201c1fb83fd0f3243a443488b712c24b0c6f389c0916f21a43cf87950f3243a42fd875507fa151ca598667245e1e9c2af89bd1bce25723d3c7a70af917ee3aa849d100e0fdc4b888bb116e151c2fd879921d252cc33385011f1a22ca2fdc971093a22741c885fb06660f624b8c35507fa36146a889710cce006ca0b859903c204bca484d51858a1fde40387f692e31d541c88547296620b43d085fb07b20ccc4a2c9090a0224122fdc35512e254441c883d7093a17ec45e8d4d1ef6226a2fdc2b70b421664011801b031a0e9c097938105ea0014993911312ea17ec4a24975879e491a4b8c755093a))) (q (q (ReplayFast.packedGroup 6 0x473c12e8251051a1ae435986ad28de11ac21b8da725c61af437286dd070e448c156841f0b320a3c17182c10cc6536413681d70a52155c059815e83af1af421b84d90a82120c0afc99f04724c4c8698145244a3d8c3d685c31be220c43d786ff03ae489c81690390612057a3d6cfa51f9640ac16887ac933f025c04a802e84db17cc2e293210152267ca37846b0be6171430c8d6704da49ac31f83d30ae21b94a6c82af0c760974891499f8c3217cc9e9499185f6370c07a498780f610ba4bbc6190bfa107a4aed0591f0e03ec78e494587223dea48fc83310721ce43a4891e9253208441590e30e7e247e0d789099baa35d46a447e78ad61f9a3fdc08f0ff63962480c5ff051217ac100401b803649a245cc01b117123be00d8f6c91bb006c93848bd803645c2338c01b0ce107f600d81fc8c77006c31d4675803619d2366c01b0d99229600d8dda9127006c9aa42e380360b8a443c01b274d161e00d8586900b006ca2a47e180364c7218bc01b062d1d9600d8d7c8eb3006c75a4735803645ca398c01b240116be00d91f2883f006c2d7402f803600ba176c5e300c616dc10a803705da4ae420f808f06624a749be441f8b6e4952176c5e30b6e08548f541f580c61d9439a40698a6e4d9c8a8806903ea43fc09b82ed255907d62eb81f5114a01a4789841f09163dac242904701fa11644f0441f82e205d47d393b1205907d60348483090a122c9b391510bae07d49d8812b232e1f84242848b0a7e00149b8807b12863b9c50a41f5a6ce14dc8a88679255901a600d8483090a122429b936722a2016c2eb81c700d21d6403a841f00ee403c7e6904b03ea20148244069890a122c29f853726ce155c02d9151000a34bc99a90471ed6403c398888700e601a407c8f7e80d3001429f8d2f266a403c2458f6b00e63dfc0528069007e41323f0d0471ed63c4c82480fd08b6294a398c1e7090a122c29b805b26ce45442eb87e111261cc44528f13041e40b49b093692559229600d848122a2175c0e385f70b5e470c21648938aae221c02e841f00ee01cc8238f6b1f9a41247bf80f9060602943f491192099221e6b0809e8fc3006c0f384830a6e071c30482110e62107c3acd06b005d1cc64a193690eb1107e03b841f20590dfe07d91e88643015c99441bf806e018404740d586fe03540df832110d21cc47054751a2ba37c2398ce17042e16dc2f0921d0fe6474c7f08dce864345d4190437f864203541bf80d50642111422b91751d72123c75f8987112639ea1bfd1752ac50c8606a81bf000a0e0c1b8837f0e620c843a888a5110e22f43f0845d1a76356c2288d4b09ae123c24882f51a5a355c693826b05a209045e948bd88ba351a443c45d1a7d1f86002837f06e2199c17b873106f2117469d82d3063e34c41818be68eaf1584410882b21be1e5436a864d0af91d4647780d48b830cb41ec4381a72e13da190c0d5037e0c8470088690702382c6e785b70a6614e4181806d089a34ac5668757088a464c8e386a709f2384426b92dd1b750c8606a81bf000a14f4299852b0a7222f41908e3d1c6e08446e9830300da34ac5668e4108ae11147ff8e452ae2123c72686491c910c860df80d5064201dc30492d70d750c860df832101a90e0610b820d1cb50c86ab28e171c1638043948dce81ab06fc71086b301aa21a446e8e0a81ab06fc71088870b821acc3568381000a0dfc1b882f70a6614e406a804f28b613d43f0875106422286a4b80a88ea3013c01f800507060dc41bc8491292e09aca4443218a660de429c84f506fe0c8429585830ea11f8629983790a561acc29c804f0d5a516c27a837f07020c84002837105ee123c2c1949701521d463f0875106862fc23f0ccad194a141c65547518ea2396cab68ea08ea3082473883071bad03561bf8e21110e17043568379037e1acc1c08321000a0dc417b86c10a6614ac35e853909b21f8465c8bef199632a41dd80d50c4617146b1862f09ea1d446638cb10d0a0ccc75047518dce33242548561105e0a8c63a40d58a7214ac26c800506fe0dc417b853d01aa1d423f0c37f06f20c84002837105ee269445084c91d3e39bc3f08ee491430dfc1bc83211d1e397c3f08eb681ab18a461d84a30142035479b817e8ea314e429584d9000a0dfc1b882f71d323aac76d8e491cd213241048bee870314f429585f9070251ac30985c90945170671081bf000a0dc41bf87511a8e34ec35686b31abe0bdc6ad82d3114217e4a3586131aae17242e08d4a9143357c0028d3b1a8e0de41bf8d3f06421f8610494428ea338840df80051bfa1d442e4945b0c2617e43f08c09042a082c72d47e1888e385a3a8c751042a382a3a8c5390d6614ac26c800506fe0dc417b86ad114238b401b837906fe0b4c9ae8beb17de1d44ab591951bc6140c75b8bf10fc251a48ad8e5e914314e429584d91d3e2fac74784531a8d221e71081bf000a0dc41bf88870d660bda443ce21037e228435685390a6613e41bf8379064639d46ec88871d1523ee19a8cd491431acc45048dd85a638b2450c0051cea38e41698e88910f0c1c2768caa90eb17e457147ad82ca2afc5428159158906fe0df88dc8eb701942238bfa8e6b018ca3f41bf9c0e1cd443488a10d5e06fc10687ad08ba21d405081791c66373c3ad8da490eb11142288d4f1a9655c46ac8649091e) (ReplayFast.packedGroup 6 0x2fc427683cf1b36258a0f6c23f03da12e4877869f266d06f641e81c9037a208487182f502c20d3c1749297118e25641d98563035e431c033815512510bd641090e3105a21dc28489591822231c4258165218d08fe4a388f3047d07b60f68958847f0ebc2a4838f18ea0f6440b8bf50cce1e6431180b50e724324086855701ea102c30c894d0a0e25620f6c5071d9e2532013c8ab004e25440158019029252e40f6823e85d307240e6834f1ab908fe2a4888917de0ecc1d788d912da142460889b883db52e40f6823f1205099e6528798847f0ce47d18339038e3fe419c82d7221a32aa0f6d4b9107e15241c78189039206f40e3832b0d720d3c481896d075e0f64159881718ea2fd43cb87990f3a1e2c2dc86690e7243a43b0823f014e185c864910f0076043c06b879b2866087483780610bbe4faa06bc1e903da44ca013c59b0b5a19ec01580190292008445581c9038e257c4df866d02363ed47dc890b067208347de86b91f810086455802700420f5c13381c70dc60bd406b83af18a230444bd4027804e008445586b50dc60f5c133834905d10bf6333896885d3153c19581cb038e0bf4174897b10e20ebc49a86ff17ea0e943118f7685d30cac1da885f07f22f4c1d282e90f3254dc874911712490bf62a78879112e0ebc42f83a505f921c68869116804f008445583d704ce0d54438941f06d2009a438c1c900420f5c1338355252e22ac1eb82670dc6233406bc1c705ea035a436c3b32a15219e925828f2625212e1c787a10e8250f46ea886d0226231a010c6e300410bf6a858870804300844d840d78a9e542c06b8026804322ac010832b07ae099c0e382f585ea199c17d810d1baa1ce43cc951085eb153c9844027839a071c17b86f705e900864558021004d035e1d289348043035c62882fd07ae099c1aa802085fb071c1eb826706aa0e3c0e48d8b2a3a199c63a40d787ae099c1aa93ad0043168c2d686a520720f5c1338021038e212c4e484e922d640b2013c3d704ce22ac2d180190b5a009c17e86a506922f9c1d2890f126a035c05e8866921f0f5c13388ab038e212e1da838f0a9e340217ec3d704ce33fc455884b074a0f5c133885f112e0bf44e4485f876a24b217ec97b121e054417e81770106219a17ec1cd038e043408a82fd0cf2270a425c3d704ce33fc455885f1a0a0ed41c7854f07ba1e5c86f8d9112361b7c4254d0592f624d44338973875e532476e492d871e07340e3854f18ea49e4331485f87ae099c67f88ab12e624b42a783af0dbe217a680cc75276a198a67fc1c906920c9266dc5532411335615993a49997158c8dd4cab8a8e52ca63ad4a307b9075e0c781d697a70e3c95f92a693430aeca5493fa919b0ecc1d788cc92d30434a9b49558a8e52d20ebc6bd07aa448a0afc95503ae057c7f541d7861a075c8434955a146075c7f7493f8ac6517a49cc019005605e40a049318daa192c2be48e1a0e63cec1059086916310dca4b48838c5224c2133c26711a623f2133c26710d7154c2b79178909312c491942679306099c37188830b460064010802b18a221242a99233096245f47a6814710d60f8c1c48bd307bd2126470884890d700ac13380190282166c2d6867b10d622c418484b1082922c64c488b112a921ae133886b1111099e13388fd0962234e2d1859b0392006401081c7013a184c65442678dc61b9c13388fd10aa154c9048c7518a2254419c872511a626c4010802701da52fc0e4865b115624e44d0893f0535099e47e8855038e1b9c3718983071e332c4b1833922c252e41f0893513861e5c3cc82670aa218648718cab055a48244e4896921a223a2665c6e713060e3c1da83df0f321ce48748d4928ee32ac05a8623198f154c9db4cab91fa1ce40e481c71baa043465581850d7232a2655c019004212c404e4ca99fea3c24809820b2001329639c90e90522443c7fc49698392072c0108027297e03b415083cb12d1230631488c0913f18a444f4c758dce260a479c33311e52f4e3cc90e91342379c4a8493f8392072c0108027034245dc1b482ab01da2f4a49bc551097236bc87748b191620b044e148e183920e2c19d8c5107ba1e5c87190df126e23844e493fb057633546cd863101b225cc33e912910be196c49f493798a20e2c19d83dd0f2e437c0e486a111d254d42b28c0f119a4fa4462867d079653d2424c1c9039a21244a488c712b2258c1c888590cb652ec49b894706564852628c3b3076a23a2608c1c9039a0f3434f832897ff152c336930890d721dca5c886a97e307240e690d1063e251a5f7c39529552fae2b894ca97cf006401581cd038e0bdc17a867902852f4ea5f82a081af035c7b447cb85a2471c0b987ca95eb1e5c28e9262957f2afc80d4ac582da3bf255fc1c9038e54148054313865a0c4a52cc5f7256127462548a52939f12cc23684a2939b12bc4f144ff89fe1f6a393c1010e4e15f24e3c0ad14b12706a3a81ac937b152c3c649af87661b6ca2f49ab87a248ea4d2c3b3071e435a3d6c3d104d91bfe1c893d707bd1b7e1c780bd0dbe54c236ec35502fd198e1c7880907f1186639c90e9267d16662b787d085c7438c86342c1876a0a361c5854f295509b62b790fc84a31ce48748dd522361b220ebc307060642320afcfef060a3f8a059c5f30c3218fc2f985c52642186401f945104be)) (q (ReplayFast.packedGroup 6 0x7d4193900883eb40e40fb9019094a3c743e581f50bce3f5a3e5c1611a7a0d3c8ad905083ef129478e803703ea00d426b90670b66018c0fb816108ba49049be41f7a052129478e8063006e07d401a84d720ce16cc22e937d03ee1fd4180919307d63f740ea45e788ba05ac54c44a5806a05e405041f5806a07d481c8327201208641068f1d09e64062193c5d7276107d601a80590436085c1088f1d201240644b185d726ce04dc0f141c18c92419201ad029006a41747d78e3103823c7422e81f520a20c9c81c8497094a402402d9369128e419c80c85b304264b02252c03520ba40a40fa9051092e070478e845d1f5e16dc10c84a525824062252c03520ba070478e8219205207d48288faf02e2117403e817d224a2a6483284610c9a416224bc5e30bba4064832807d22490c9e0fa9051006a41740e08f1d08ba40a47d7821b064e402417692ff0f9640642ee830120ca0a248b24327806a41740e08f1d043607d4828845d20523ebc71889472032178c25283270ff2493c8308259091e4164326921120c907d67d781c11e3a00d482e845d00ca07d481c821b249a302a0fac03520ba17847d781c11e3a11740fa900900b64da483384cd26323f5a0fac1711a7907060e09009159a414401a905d0bc207d42db90290bce1ee43fc860d041a406497190650c9a192424b90588bcf00d482e85d58bc226c2221d175203107d6027803520ba10dc22294c720a1070601a905d0382111422b9051080e41620e0c1c120a2101c23281f4838340a46d39061006a41740e0837f8c9e41620fad0291b4e013c2eb81e3228a4d9c2ab84a10cf2547a0e0c03520ba17842eb9029228a3dbc0278faf08de525caa78f87203207046038fd681fb118417f407fa2ea414201ac035205101ae221837e806b03f47c385c91f5e00d478e8d2f08e21fa4828906507e201ac2f3807f09221d747b79019007602940e08fd70686041495a407f9f0e34bc82885c908e21fa48329059087e01fc7b780f90b421754140407fa0ca12643259060806b03f47d7803502e201fc7c385c903ea124423687e928b63dbc8329051088e4d1a0facf87010241644ae845903ea233602f808b0e16474c8fc934520324974832407f9f5e05c401a80fd010205f4040806920120f9480c807f041617dc2318a991c76116482c43e59f0e017c04085f900fa38ec828834312ba111c950406980263e1c99e8f6f01ee01a427d834313cd01a699e8e5d082e17dc2318e3b26ce01a48d040fd9f5e03f4009807300f601e478e9051203200d4210900920524ccc9498983088e0f943d891f681fb38c407e90091b2e4144494901900b63ebc22d8f1d006a111c814933325260f9438591d3068647da1f2ce311d2240e41f288cc81fb3ebc07e90190de349ec81440fd81fa4144231937f269e419482c864b1ac6418207ec45b1e3a03f482c84911ede05c4223820b007a125e24790608843116c78e820b006e01ec21041f59b2e414207ec1f520ba116c78e820b006e03f42318421a0a210847eb40fd83ea417422d8f1d0416116401b80630b9238c47198a1311f203f47b780550156125c20a802f091612f42a086f1219e41448bd870b137325ec047445b80e64a020fac1f51ede126455f41f581b238bc4dc8f1d08b603f432681f4937340a44dc864d20ca0a3c828844120522bd47d9903895eb1ca47eb49b9809e01cc4dc4acd809e01dc4dcc46501391e9621b9045159a414457a901925c641943d29039042e40246d3923c8f4b17845f3804b1f5e1e8e3d189b90f492f9e959816102f23f5c98b84cb1f5d2bd62f0820d0422402481c8da7014641848338fd709923f8498b87b302ce45747d7800905d63dbc12b9302959b11a482c89c9203208348048da7157f193c83049c9a5c6270e3269064937f1784aa687f31373474c4d8cfe11fad260e03d834292f705ac7eb496d831a15c425c92750e2125a625c943492c70134964495f87364434365495987661ddc57a950a92a3379c583494d8cce2084a59494987221b6a46cc38f0f2e1e648718739218e059c0cc406d80da23620fec34903f91a861c586a0928f00149b84321800a0c8249ac44b2ab524b61989534925300149b14925869e4a5a2a8c551274114861a4852087071104aa8404185ae01021bac3750705246e0029334921f172c9ea46218c561882481c0051c990d7e1c994d08477090411d41ef838207ba13bc35f04ed229693b88a48807010c20148f3872a443a46cc211159907f61e581fc91730e9c45c48cd800a4a32463c39b29251f861a487e08df7085437d48bb800a4d3244bc0051e4520161aa93b287070e0c40248898f2e0ff243cd4af1b8622ba1e4c1cb039a1af41e4838690ef0f4c1c34871838e072455f86b923a1217e1d994cf21a10b7619682b305b9212e2b1893f095e1c2236fc5490dbd20fe6ff8d8104ea38a241ec38b0bf51e6e2a2857c8f0f12bcaa445df895e22ea1fcc02113050cce1a793d085eb07240e382e999521ae480640198032252211fc1c9039607346ff8e0126e507b6476839d0a8e072c0e383a111e20a8c1319513016a188c3c3819a837b19ac334859080570e7419983dc8033009c01088ab12be08fc263801903da199ca2b81bd195500660e48019005604340a090c9069e0ba439b9297118e438c86f8959218e) (q (ReplayFast.packedGroup 6 0x101c0509051013a00fc8ae80091ede095ca92927703b900fe03887b3256d00de01a905d041a00fc3fa8036807b45741b74037806641142da937c806b00dc78e80631f5e01a40bc80a1006a40640219009006e3c7401e8033208a11ac046905080d3010c804803d006e3c7401a9019207201a42358af520a101a60219009006a406481c8209007a4d447eb4063806a40640219009007a00cc82286b920720824997406181ca4192021c0611f5e4d84021406180c600dc78e929520a200f401a901900664114051806080c700dc78e803520324a54828803d006641140218faf0d66018683393151bbd010e81c8035203200dc78e929520a217bc01e8033208a4dbc83384c923ba3f5a01ec0371e3a00cc822843708724aac828403780d600f401b90090066411421b843d20a217dc8d6403d806a40640199045007200f402187ae807b00dc8048033208a00e46f1906700c216ec830803d05e641fc7d740618066101482240438e263a4201ec187205100de01b803d0e1a00fe8ae80331be2411201ec035203200cc822803700723a4201bc03308a6411201ac033208a00d47d7803f1e3a00dc804902924f63e1c02f803d2072114c13c403d806e4024031803f1e3a00d47d7803d0d6e3f5c3d59067020a1cb408f4037a05200dc01f8f1d24f64cf47c380f71edd00de01b8063007e3c740199045006a3ebc02185f9205249ec7c3805f00c21c34387915d2326461c01e903900d240248d6843708ce414426585171fad01a610a86ee80c300cc8228453011500de81480351f5e00cc822803f1e3a41642278061006e40e437d900900c6010c93d933d1f0e3dbc02f80a501161c348ae8717080a03042c4840280c31bc44ae4037807e3c747eb8061006641142278063006a3ebc021808b0e1a45746ef803680c700fc78e80351f5e058c7eb403f8066411401a8faf008617e4718891b00ea2b8c80491a304de00fc7b786f11f0e0294031905901f240a4971906500d2030c120906128d610dc23585a120a101a638c87a90c9638d4495906080c711cc94c9061048211cc019904501424c841a785c72072419c16884cf081100fe01990451c62246c80485c30bf22b8c18080351f5e012494d92f120a210dc7eb806f06861cba01ac03509ca00fc0318f1c807f01a482c8033208a38c40408039089e3f5c030803f20124d84190936f207201e4833816912ba16fc045870d22ba101201fcfd700d2416401f806b8d7240e201fc033208a113c01c806b007d01a601a806908ce0d0a035c5b1042a1612034c03509ca10cc1a14063a4860d0a01ec033208a1adc6f19066806f1adc83340358d721bc47c38037006a3c7481c85f9007a469410090511fae05a40318215235a4022031c033208a10f46068333153100f681c803d00fe17e40199045007210f48148289235a4194309900924e6171c3d9858b20cd00de01a8f1d207238c421b803720a201f48d28321007a40240199045270e00fe3599066807b38c47198215201240a402b933325260a141729110806f00d478e8065086e40e40199045083a1ecc3dd915d0e26378c0e9906726de402201ace31123640247eb8035086e11ac828806f0066411420e87510f6500d602592f0806738c401a805900663c7401b9051007a41742e4847109ae419c01f90190bf2246c3ae84f300ea06dc571900920b240e404f857525220b4c21f8343197500fe01a803d20ba00cc78e8471006e41440f380710bde3f5c1a1845b007e0a040508179084640e43dd830303f100f60198f1d03ea11bc82c9029007a272480c403d83ea018c3dc87f9007a40242db8437041a4df2031c1f5086e00dc2ea9050807b07d40198f1d08de41643279061063a40a201bc0331e3a34bc23281f520b900ce7eb80350066417401b900926c240e40ba80811c62060c01e9051102a4064190807900d240a201ec0350066417401b900926c202040c1903902ea172402c84631b2e4d7c26b8415003e406483384c7041e0d0416285bd21a6050201bc03320ba00f4828846326be406401b8421232100de7c3803320ba00f482885f7006e38ec82c40378066417401e905126be4064105803708b247c48ff9064807b00dc019905d0102111c01e820b2052406493d85f91f0e38ec7eb895d02d60f94466403d888e019420b80371fae0d0c0b5928f011d00ce0199019094a41440fa8437010200d4206803d20b2018c80481bf276201e481c8f8712ba3f5c1c187b12901018e0199019094a41442f08219006e01ac7c38079037d00f60fa84370922123c7b7906100c6402410c897b0079018e246849103ea103420580332032020401a8059037e4ec400f8183103a050a019c1f5081a00cc01a806327624022031c0630e16191c69c826f0e1a464c0198213006e1f7c7b8902880c7018c10981f5086e0bb4804803713710bb60198327006900ce0fa8437006a40e41769029201211340198f6f04ae50ac83385b300da3f5a226c70b0c8e11347eb4033806610dc74844a580fa12920dfd029006a016471881bf0436086481c88bb201106fe25290510bc207d421b803500b238c42f39039117640247eb816b1fc21ec40df45e7806a05d469e90090bae451445a8f6f20c200cc40f44a583ea118482c89c303ef449481441f583ea0cac304803509ae1aea0fac0352072) (ReplayFast.packedGroup 6 0xd0639c93b886430adc361408b8116235218cc2b7068e3952120c40b0482199c9cf90710c461aa48de43178cce1b2c17ac623273d0a9e0c583f507e6148c3a581ac81171b8c15386e701161b8c17a88ad0316261419083f307ea26f44d1898507220c5c0a7831913510c5e1d989c1067e0cec18b432187661d143cc81ad063705b483c43198962039218bcee111e90bd60c583f507e6153c1ce87910f1a1cdc3cb88210e8a37548348e430d9246ec086866705ea0c5c0a78165287a262ca9b898c862f14b40d683b3131d0bd608681670a5a25943fb897c85db13b48d8408b8dce022c4c2411d8aa645e2045c18b0dc6022c15389b30146150c424408b8dc60bb44d48391086e15e400780070ace0bd42a5851b0f921f343958713023a022c44289a3026222b2045c43707de002c00383f11f4e3e9423284611dea3ea404580fb21cd0bd62b383b303160fd41f9878d10661d140d684ed27d226ca176c3b30722062c1fa83f30a9e26a42b387910f1a1cdc3cb88330e8a3754a1e81ad021a0cac276817f27d22262173c6e313650b863738984854f15a44d940a387ea0fcc0518522850b15b48bc42818ae64eea13cc1c121e1099e4a88afe84bb121490c919a84b70fcc1fa878c849f0e7413042418aae515c880810d10564614973423f8722472ca5942378412024a102c5610ac62f2a100c18d0f4e15020ffc9c7197907f611682a083f30dcc89340618f3e1e543cb90df076a15842a3893100c107de3ff880121be43a4a0941f5895e507208bc1f5022e29d408d8ae0822f044c08b8b5a83eb2cfc56081151971006600c899e83db00644bb401b8032006a0efc0191171077600c88bc83af006433841d3803207f20e6c0190c75072e00c86748393006436641c7803222920e0c019112506fe00c87e0830f006418b416980321d620b1c0190e69050e00c8764823f006420f402f805e006647e801910e1040e29290fc81ef1a5c92540eb877e43d2072c555246503068dd90e52185028e3d09510813f25fc3cc408f844a527a046c38b10bd01fe1d7950a80e31584013406b8722151c257862921d901a61df878680cb0efc2a3878680c7158c4d74027895e5512010c2b30e010066031806b00320fe4374401980d6019403186bd00e20f4c01088f711a623dc45485a30b3616b40e680692246093c477825d003252e44c485570816128c954916f0dee41c2010c07107a6019435e806b00c62154010802703ae448c034890b117e12bc44d4069838e37ec0e480690d72361a013c02111560e440e3825d04b60e9400c802711fa530417a88d3067214dca2c83e11272099a038c063055901ae8698065855e018e1f483e700e2448c299806b0792019487e88c511d222fc1f5806280e301ac03283e707d6063c45f88c500c61b94474406b80ca16a42cd82a30c5e01ac0c788c11c4501ae2cd85a9054618bc1f3807080cb0f9c2d4859b00d609bc151862f0dce0194038d12307d608fc4348e251c1618a410488ec80cb071c0c68e23113e18a4441823f1bf607b41f5806480d7069c1f388550b52168c2cd85ad01d601ac06f8d811b06448a035c1c90396071c1f586e71282151c25785630afa55143ed87dd122e43a439188f1201a020408180b504d6188ca3b90d3114501a60e481c71bf637fc032c2091c11018e2d485a30392071c36786410c72018c8918e9b1cd60824725406392063a741048e6c80c3151c37f405fa1be4f646cd404389724924a9c84f6807b1ae47864037872223ea01ac1d911b900ce03380a525d5002601a905d0066411422880371e3a00f482880650012018a01ed029006a417424b8033208a002401a905d0b6a47ac00480371e3a00f47c3807b0086017c7b7897b1c7d017e81480371e3a00d482e8df5216217a480c40438066411400480352622417201ec03520ba002401990450b6a495401b8f1d001200d482e8033208a017c4bd936c8073265487e4037a05200d482e803d20c20dfc0048037006a41740198039208900f66d39009007a41949719019006a41742f18033208a011400480430836419a021c033208a00242e69141047220c201ec03520ba00cc8228009006e193482c803988d226fc8284009806e00d482e80330012418401c8f1d0f4a40a201cc039203200d482e8e311c66086c10c9029207200f48044039806a4174109820d1e3a010c8044009a05200dc019803520ba002480c82130f4a3c72004c03520ba002480482191e3a4b8c0e04009806a417400491250381002601a905d006641147188e33003a004c03c807500fa3e1c78e9051043640e49a5803904ae09347b7890100c2002201cd34b03ba078417085930b2a463410082370bd500de01b8f1d007238cc718803520ba40a410d90390426406410c9009007a4184324906503ee0a249e78013054e0c6418d934b269100f62e882591cba077c00a801305ce0b84102918d0b3a08dc2f581fe807301a401a905d0066411401b8f1d007200f43fa40698066411401a905d0b6a48743069051006a41742f1844280c700d482e80331cf2411201bcc09006e406401a905d00d2402410b903909e63ebc03190510bc200cc3d1904480d300dcaa7901880c700dc221403f857a501201bc037201200fc83080439b4e40a201fc0372012013401a905d00664114327902920b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ac880814b1345096e2028563000e15240c483f507e61e3c415830704b6199c8804307880a158c183425b800e0e7412d800703120fcc1fa84050a92158c3c7882b277d096e00384050a92158c1f983f50312148c3a0819b016a547c12d87db0afa129c8d0435b854e26ca183c10d01a10a9e003818907e60fd420285490ac21e3c4159477060e188c2028561000e15241fa83f3285a1f6c2be84a703121e3c41582a70e8220cc32586d527f60d6c1dd819b220202d40a593df11b646fc4b74307880a1584003854907ea0fcca1687db0afa129c0c4878f10560a9c3a083070332066c08680b522021b2c18dc6670c46440a183c39d000d0b8633c937a85af19e43fb42a7800e10142a4818907ea0fcc2b0852282531a6c348811e81a3001c0c483f507e60b82045c38f02b2159c4e04007811626b400388ac81471ddc24e8796801f032c068802e801706841b4941e800f001c00780a3001604a428786e51389002e05185470b1e1634153889910fa222c1c88501111a1a5c44e886f0ac60024344873300150b461968724854f151c2878509131626ec15388db284a25bc1d7950b21a6249a153c54707ea0fcc0c5856307661e4415387970635028e05186e5136504a637288988147028c094925b113104a6289850924b604a20aec62912bd04a64ce81291395028e882854707ea0fcc05188eb1132263c4b2818b0ac60ecc3c88888814744145f5854707ea0fcc0ae818b0ac61e4412d87970e8a028c43e888d218e4344276887b0d3200220aec86f0a12238a051c509131a256c19d9078801f001c05182d1001e271493b89651bce20b43d088e71221003e05182d10a8e0fd41f9800f21a6249c0ae89bb0abe1454410879106c6542a0aec547113a21b446d400f81460b44280800f24ee256c6f3882d0f42239c483400f81460b44280850d0a8e163c2c6889d0d2e00243448819253e003c2b188d4801f0e441eb816107de0fd41f883f30016234493b88c91bce20843c88e131c1a119421e400b801e002c1fa83f303160ecc3c882a70f2e057418383dc85a30b4416b889d06fe158c37288ce86ff22742a383f507e61b944c588cf21a649dc0c5891d12961e441cd866d10421b2216bc98f138a156c8aa850d25fa032c252899c85a3113437289cb0a022712051d1771b960684a0a83710146263c48e896d131a21342af8026814706841c481310a8e0fd41f980a30316158c1d987910f2e3bac0bf40a383420da4051941f07ca23aa051c0a30503157c4d440a38262151c0518281081621842838850850306841c483f507e612bc2fd857d06c61ed2051c3ef07ea0fcc70684df0f222532003c2811352141c28085090ac2434c1bf80070992117c420802710e5001e4d485090a02141c1fc90d30a8e0fbc1da80a31c1a001c20582d110fd001e1f78e0d0b7a37e41f88e13076a002c0038999124e255c231846503a246c44aa8e1d0ff634ca168d0d307de38342de8df90262102c6d0894f05a20b5c42140a38ac2151c051437f8a8e15844d4837f0a12113c4378dcb108a110c467437f87ea0fcc0c5939b06fd13268aa92ed131604c443e445f8196156c22f8999089a4bf4252c3570242125e00c818288bf372c0d0813113020da47bc945886ff0f041bf444f91c6140446d444d931a14044c5444387220ed42b083ad8a8e17ea140c2810ac2151c1fa83f3075a0684a3283690712199ca0f84430d910eb6140856113461134a0f942106d20eb41e8927708be01ec07780ab0346149c918867d0da620cc874844e847f0cb411f445f8ac20fd41f883f309f619f436988331c2626f2226d2770899110e2218820889b15842a3844d1042113e6f38952889b0fd41f984438f22062c46a443d87de0fd41b1818b1192233c6f3866d104e1f14268810d030a0cac3924281910a144c28789a30ac2151c1fa83f30502062c3c887d9087a15f2140c5610a8e0fd41f9828106b60d8c1dd879110421b24333844326f62342221d4250252259a140c2811b7a2352140c56105021e5c86f86d30cfa539446a4281a20a110c094894f07fa2602094c5730ab204a43c4413b86d243f2094c573097204a409d94211d2a00bc2138280888723241fe88ce81d70894075443d895e215a211c3d50d464d4a210c4c1024e4bd220fc1310342537ca0a836b0196459c017836918b206ca20ec3d1038206ca20dc34f093910260b19288880f0f1c08192fc880b022c4d644038902047a170cdd50a9e3e6a045c08b05c10f9635e83e487f349dc882888a87cb25b4a0a42fda1d21ce46ea82fd22010f262b5924886ff0a9c186c4ed1b350b9e06a85408117215c04583e5061a0b9c3678993110a02141bf83c912d60cd438380d9135624ec322863901423c6a1e4c08b1326509428589a886ff022c4c9808507ca23541bf83f9127a22b4869892086ff0fbc1f8879d0f7a117c30588fe861b0f2437189b30ade46fc04583b512d60e441ef879721be1dc46c889a9283e50841bf83d1238203644d1893b29de18e44a986d104f60d54182830d1fe50fe642388d487cb12b44c943c98dc626cc1e488d50316028ca88854f0a961e6445689a30ed6434c88294151242254c05a8629048e23fa1e4c56911a90dfea10924909720dfa17fc60105fd0e0e918837f89ee1a6c17f408b90d6022a1b7c6850011) (ReplayFast.packedGroup 6 0x8861d182a9278d03fe07f822119f1145e15189b48443030452f8221015a33343728d230a2e31ac765862916da372c1d18d1d0cda307ca7e81d1200e1694801451786ae0f141d082a3278e230c5e6827f16d908860608a5f0a2e16cc2de82208b8f1d9c2c445c38a5a4fec32b85e501ba04142dfc5230b1116f628b8dcb0dca49dca9684af0a8e15f43ed90e90a2a31946f38c3c8b67297c06085170442156ca6f92fd0242107228bc54706ae0f141d082a3278e230c372952d0a2e16a641187db0ea9145e58483f916dd132605a810d0cce5332252c73921b910262b18bc081ff03fc67c43fba2a2128a1b3c6f50b1503fe07f8d1684e7188ca6040ff8a8e030452f83570dca12bc1b387db0e7209cc44780fe84e7151c869827281ff03fc5b74255849a09541c341c7825e05fa07fcb6d00d22ce2060cae907f6132c01180ff0dc6317c52f85b10eee1e5c21e87990e723b745b18d1921d2437c5e0862909e618cc31a85170ad203046cd89a723aa36cc32b8cc10d1a19ac2d640ff80460fec2d484cb14be1b8c62f80ff094a1e6439c8edd16c503fe2b7818f038e1f444d580d901ce13243ce87230f3243a407f80b5081213ce3148d110a96536a07fc0ff094e49ba264c3e12a2213221fdc023099616a437185b309e60fea21ed0df1a324fec5e043fb872216c41ef87970b62346486983cb16c6153c5f7843d17820df41fd8cc089e7434c5b1818f087912961f09511094910f62a79343087a0ed40df8cce887b153c9a1839107be1e6439c92a71a2213cc06a843c8b67132c01186e30b760e442d983df0a2e1e5a2d9c02309961b8c2d985bb876a0ebc67645b3804616a426590d3072216cc1ef45758b7219bc40685748b671e64874873907a215bc5b18d49254e37548809477021a199c05a8d110c4603d420992ad097a09e228bd0e30a2e2f022d8c3b507662f3a2d6c7cf0ae916a626580230dc6204432283d700670ab48124007800e00ca0dec0070379035e00380d68b47001c48f45a1800e24222cdc007281107be00381ee8b23001c3794011800e00422c7c0070df9163600386ea8b17001c3df4589800e1f0a2c2c0070b2115d600387c08a87001c3f24523800e1be228dc3b307622e5228bcd1927463382142c553050913ce258824089af43346a444cb899633e2267c39b2229132e373802286c311d4300923686bf153c7214249a1d2536c8ea851f06bd02eea8d8d1880d7151ca85815d00d614543148361067e0cec414876f0e0a092458b8655017616dc0ea85dd0a26203a264c33b199d129619f8c20817b1f6c3f182912655008e05e8023089f496c374443da226330205ecd170dca02f2110c44f16c502f65748a5f017a088486980bd14be08842a38d190ac210f404184af0afa455424ec7dd016a432a21ec02717ad0886257822105460e845b188230fb610f2110c221165231b42578561087a143c12787db18ca188c39c90e91ade35246ea9101187a02d4086866706a6264205ec6e50179117e05a94c0889f3b2c62f444d894e090205ecae914be02f422690d3095e151c2278b6f199e22dc21e444f8ac215f43ed873906162ce46b78c76889b297c2a3827384e601c468c4273895e09ca110c0270ac23b2c5b740bd895e151c05e91050442434c1394221804e15842878d1e817b0d4c1cf854716c602f421e87d90fb61f7486f873921d236643b08d491baa51dc15b80b5021a188c76381cf089a32845f18c83010625e419b8649044111361fb8c2119da0cdc0f48083043910f62a383678afa158468c40bd86a60e7c05e427398da0c2c61740bd873a06242a380bd0ac250742be8c2f17ae1f6c3ee8795077e020c6cc872323660404158827306cd02f66368c211dba02f439e40239a2e297c2a38bc10ac6008c1d98405872217ea1fac3352549008e0118cf8862f0c5c36440638722018a1f8c24119e9008e68b86e507e2158c52f802307ea2bdc2a384af004e33cc55443f580460fc452f83f5225a0d342a3840519da12bc01644058a8e0fe62578cf287eb158c52f802718bd0fc652f80230dca151ca9683f1095e0e8486982a30afa2c2441187da8047297c372802287e70adc6cc402380460fd421e90d307e50fd65ca8065179d008ea9683f9087a10142a394b7167212bc83d857d0cfa1f643ed90e30e720fd4721802287f32c245e7854f07f10a9e1a282a6887b202c6504405a96e2ae21fcc06917290fd698293a31905008e0118c7687e715841f88027296e30ba1f8c02717110fbe15b94e087cb4ffc97d43dda98600ba1c4c35529050dfe1da90d71cc107de0fb87570ca10d8e1d891b686b70e74a8d43078e720c1a17ac66705e90c1e003839d0a9e37540cd810500764d02153c39f056e36640a54281a2a2137a030c0612a21096e151835323f9052e4198d9b0cfa008a003c2a71366096c44e800681a30c043fe815e800f0d8c068835b060e001c202854903120fd41f9839d05021e442268737104244040a593bd12dd0d8e6a6825a85030a0420240d197d610141408007073a10142a4818907ea0fcc3c880d10e6e1f64410810d1a9215f488086cb016a0c6e253831a86b71e5c12d83d5000e10142a4818907ea0fcc3c8855f283e26a212dc25b11a90c1e372835a84b710142b180070a9206241fa83f304b60e74291878f0e82)) (q (ReplayFast.packedGroup 6 0x190e3518bae8a4f15e4227426b806a2b5a0e5c475009e11ea01acaef0d7a072c08b83d328ba15c401a91c325961a5c0e686770af209ac1aa94490d7613e425985c90b8a149c83e426b8cee076c11683a50c5a09ac92492a329061ae476a8a548b57278c0448a5283972bbc08b8697039642741aa889d01e2194422ac355074a1b0c0ec80d3026616ac37741cb97d61a5c2b886bd022e470c0e5925b089303c4383824b09f613e43998427084a1b0c37a80d3081e4aa2147c3af076228a20e5c03514a9059630085f508f5057e224850d08a900d63ae81650af2434c01a815f022e072c14786e889af0ed41d78baa851f470c11685df071e4b2c0e681db0c5a436414483df12ea0ebc5d341cb8f321ce487490c903961d94030875083971e6439c90c9021a152487491c30bbe4b2c5df81cd254e0e240e54165806a057c2ef838f022e059448c83df17260ed41d78b99171e0c64131c50f150505960af87990e7243242a485df006a2e445df83b1099a52d2077c3af156100d6077815f022e00d41908263071e15240b284af07be546c1d78ce482cb143c2a487990f3a1ce487487232192072c257816484c7110c68a4035822e0e940c7822d26264b2c38b80e901ce0a3c01a90d90d8a098a077c0ef15dd126e257849a81df045c989936b004a1a5c925870d09f64fdc2fe80ef0e6249b4055910883972b9c26694b282cb0f4484e83550376070406c813303020204080415f82be1f8c3d0811721a6072c59a816505230adc34f83cb06920c8a0e5cd9d0fc505965a58d791629057e2a3815f095e434c2be85631609057e257811721a615f42b08b610a1e2d9c19086972626492c88f8b4b14ee0d540af88670559045e869816513ea045c23090d302ca28e44fa94b914b905960e58165022e434c2308b508397434c0b281cb19ee52e45a841cb995e0596257811721a605940e582910bbe52e45df8461a6f61bdca474291960a158c1c5823f87660eb20e5c165022e072c2a4823f0ac20ed4202423f8a920a4425c943517d633949bd8667047d0a4614894b91a290a462a486972626492c06c86310716135c87680b50c4648c427d824b0e0e4aa423084a08397059408b90d30a8e0e2c0e5876716cd072e2b9818f0d2e492c1488b6109724dec2ab84f50da2072c2128642852319b411f8d4d1695059608b90d3168215241c785df173a0a440b287210fb615f42b08cc50d2e4c4c92580d92332040463983df07c205d414983af1586249465341658a9205923b3c561076a17ea3b2c4cd19550a462a4879902cb1ce487490c92966199c266937b197d045e08b8a4b022e274486981170eca4f2c2b1857d0fb2438c86387e30f421f6c39c8165052227d20b2c9f1071e4324a1e810d065605940bf89da8ecb434c08b8a3913ea4f2c50394b914ba12e4a1a8a410b821e7c3ca8beb0afa15845314117822e1d762bc8beb0dd11d465b585df1795045e869811709562d6465b94b91a0d1a8e06f8c8a822f15e486986e90d2e15c408b872b235e13ec9698fc50d45045e2bc84b3028a3ea43a881168e5715e4259872a8eb35394366c69b0d991d5e08d86628ea3144c2868ae6870715cc1c1474b8c92415239ec7db0fc61e84148473594ce27e4a5c8a3e88ab299c1858a2e889328ac1858a5a8877112422a843b10c5115682484551e25112681d903f08923c42399c19115751cbe34b86e88e5b013c02c817c8e570ab480f470d8d2e1c32361c6c3019a00ba21ac43513ee27940898a3a8e33158c50347178d7a08b443b470f8ac6518204dc09b1e291c3627d924b26fe4c4a385d29122ea2492190c34906411c264f5850f14cd1c1e29393368dfb278c37dc50f14b91be61bd8ec08deb18b4315811e8d871b0c01743fba7820fea379d29322a211e2378c00529611bbe15682628bb3176409446eb8c1e184408f427987a209e236fc4bf09f11b46a1886208d9b12e40eb81290822476a361c731255d1aa68ba937f22750c7e15e831e8b830e2c2e046818d021622351c07702f91a368748de719ed19d60f4830e8ce312e42ab8d608cdf19143104651830601dc27d4641824205fa31dc33119a917be02594968bd718e487983f6828f007c00981468bd3012c76c45e783f644a2121c76b07160ec4112824329a916fe1da86de8b63158c384893e89e744e4161443d934a366a148c391052250f201cc12100710c5618a883485cf0e540cd42818aa615fc25882e681ff0a8c11683a11a1e098c2e893b10501030631192a8806702ec37380c1017600cc3718cf90722297c07f854f09e616c437f94b507be16e43cb87990e7235246ea843d016e02e430a85b107be1e5c21e90e31a32437c5e08635057614b46cd89a701ba04142ddc6570b7d13ce2a983910ade0f449d690f1241204742dd80d9094e0f7c3ce8723020234240438c1481ff1eb45b1940f21a6537c2d883911a322f041ef8cc118be1e5c3cc862921d209248ea84f30446199c09881a11d9e05f41b492f128f100ce07f8645102200ca07fc6e3017702ec1eb80fe8bc704d40bf40bb9a2e02ec67c8a5f0a8e0e4425795471781175620e851b8a5e048497740bb8a3633e452f8547072212bc05d451ba20e345c67c8a5f089e0e4428d83df0f2e438c5e0893f192d17360f783108b7b0d5c89645b3a43e1fc22d2c00f22a9) (ReplayFast.packedGroup 6 0x50f234dc733005d1a262b08bc48bb3158c28985d88cdf2bb42898d0c8cbb45d427d426b84d6298a035c4af00d5022e1dc808a8c5b152446c46198ad624da303c4af13a1045e1ca81168bd30bc437841c786a2071a26bc3a50df1130e1d984d6894b00d4019446d80e61fba22ac39d1949035e0e180d6884b0e7430c43e7871e31d2199c3b3138100ae1d7802a849b0ec41da83b3173104a619a8128841f158c5d741d78a8e542a0afc3b10eed04a61c783d8820f0e348ec40ff945a18e453140438a8e15f201ec6af09f100d601a803d0b7a00d401e825b008600d425c803d078a08b41d0912d21a61ad407f92ad26f6034c0a080d50da1010e02186fc812f43a40eb403d812e010c01a803d1b7a2854078857906ae093433884c313a212cc344846d121e04a204bc043006a00f46de862d142a191438c80f106ae19bc126854721a6181c516883f02be083c4a181e3012a025c22a86c3020e05fa0afc9d102bd04a609483eb203d083e37591c3041d09361999388841f1cd47308a5d008227d20ebd3bf094900f61268043006a1b9401e820f0c8a075c212860f0bd1083e32285790142274425990551e2a04fc223845d08a6411c829945b207900f601a86e500860e84a90820f275e4e241f392c501e200f481343e78086181a107c20f049b46949489388841f00d437286450086151ca90865d07d6188486983e7041e4b144db8a2d107e09340f1866188d608da126c043006a0e84a7c824d084e489427d89d5139a27ac33e907a841f250c37591c3086a05147d18f9f041e3bd232ec04314a918b637280348c0f19147ba8a2c8bd31a6c303424d849a1bc49b7937b0bd117b606e80db0a4517668dd8cdc89eb07ec48644c3a91e04d40928497003a1b0a24ec52524a111b680894f7205d0c16027804b09b50b0e03b93ba84d72f1406f8c9a84cb3ffc1328f4904164242132c2152129078e79781db83b60844a2341dba002082480941d7a6f618840eb4043806a1b941d08043045a096c15183c503b61b14a7d82591266481489b807b03c613ec901826484b30a8c11683a1278a343a0edc035008615cc1e290fc808717b402141ab80821b52094d053205e08448084053a45a3bd40b98f0e8087010c01a86e504b219140298621025236f41ab8333012a025c9c486c3098242740d586b30d5a130c37541ab8356020446f93c10a8e12bc0ed846909ee1494298855d07f612742be41db8c8a42ba094c0350dca1914310805304b2010c1d093af271209ac16194f900ee13ec35386af02521b349f2840d0a8e051c18484af244a076c55b4053806a1b94322862104b2010c1d093af271226dc0d58f671e1a00f4806805323861baa135c9b700690966021803507d60964199938904d6025404b86c3032205fc161810708a909ae12c803507d6060a12cc25904d600d41f5929704b10a4e30786f484b300d4372938905261914161825904ae53e403b8305255213dc292853109450c1627d85d70c4204a2161c0350dca26dc0d5864500860b0c27d86a70d5a1a6c34884af26f211bc31086f50bb10b0e2358469095e4de2149d389006a26dc1f580430dca15e40d58943201a1ab412c82571dce11b423392a9250e13d429289ce835712bc182404383561c2c02142758a7618b2021c03521a6035413a81ab07420a8c1e2829300860d5c6de825b045a479c70283870cc2197416186bb0b2e167c3094293845a478404e804d21c1010e385890d06ae0f14151825b045a1b9415281811f8a13cc29a8042835700d413a83c50546096c11686e5074215e405086c507da4ebc19586af0d721aa4259931b035600f414989328357035425785472a5e460c70c8f1520a60e1c22e82b117ee2a640d58b768d5308b40c785730c5a1aa427a46c5921a44b41a686af285d1a7e3c287448d1340bc78a820f202109d613a85ed8dde00d2182c5470d3e16c45ef42758bda0ccc9c4803506ae1b942bc82750d5a1bdc00484b3095e3e04817901120aa0c14abb42758af212cc01a86e521a617b46de835706664e2432284af20aa3e04817901120a609d41088b0f0c9254bc12745ed8af2028436280350dca15e41f586890dee12cc01a89b701423b9c12b84af1f0240bc78a8fff20aa05d410a85ed152d1bde90987e88d1300d44db83eb014215e42598ee704ae48ac25785470d1240bc0ba8f148ddf36f407846d183221d4a362c4b316b91a8e55a80df151916be5f08de717b513ce1e283a1236a24342799139226e463c2d744f3878a08b415291b5003e13ca34fcb7d06162dca344ca970b6229fa328c1fb252d18b629c9403070d17b606f85278c722f1222ac005074209349b9426ba34a4a4211bc6ad09f5076e102857d0fb2438c49f830b1795045e159811329a5017622e84511ea501061ce8454806b00d45258aef04d6045c8e192cb039a076c33b80410c2247b2020c11704d64b2c8e181cd0cee076c34b86bd07a65174367822d006a0e9411c84e50af2149c2598fff0c5a545475d8265019a0a24017805d0012386482b90110cae17b434488131032464c3af8041046e3ea493f902e8a4f12ac67844558f0a20ca224c0f10c863e02135c26b006a292a135c579022e1ba4397875d04d61124257872a8893227484e93f701e21152135c579022e09ac37485710d7a1cbc8e185270891))) (q (q (ReplayFast.packedGroup 6 0x32246148b330f5e4322118c23102da143c59b46d9a20a1b621a2c1590e8509f65198027186508c6559850f191903263ec87db21be43a46c89117184d025e04b80c9068a31cc6458a2d0fbe09f41b982310a921b946de80330abe12bc2be87d921be140464f8d9119011f7e93b8b348f5f1d044168514868b03241a28a27095e2abc3fb8c790ac255143d58c24868b1f9406487f7156a15e43ef8345143a00d43d743458a8e28cc28a839b104220ac86f873f068a27bc0cc85090fd204343d38a5e868b36f41a280331b2228a23efc7df0f5615e428485130a1e008c3fc87fb05c2324a3fdcecb18591fe659e807116351f7e1a990d30fbd1fde37287e48fe310943ed4345868a07223f4c50f145d1f960648097191509ee31c80ea8193032451c925b0fc907ce0f9827a8fcb03240328cc48fc31d3c0c147c98a921f223efc2a90f991f760138b1c8fa31b94657474f8e9e4bea3e7c8df2606422a3e6c3c711851f2e5258c4b0f9312bc40d47c3895233c21a0c547095e093c2be86230fb60d0495440c19a9251dc05a80c08f733b2c55347b189525512064d25b01911bde5258027189517ae2808cf68193025c3d880c90f7217ac53185eb078e36f4019855f0a9212bc37b85011a291bde1aa8d6521fe43c404086f68bd71f0c118828f1b7a00cc2808373142e290c0f485eb01b24bea3e2c50114b91f0e14783f7106643a488b8a1e8f731ec404b8cfd0192292c147c54900d105960b286a48193032493b8dbd051e0dce1e38d6521f909f61e382a9225503265a8812f1d5a14941d38355019243f41b9827c8f631ec404b87b915aa1ee45a887bb027a143c67b47b98f7a1ee453b87c107ee20cc87490d30a2a27623e0d0d3154a126e314849a8f7315e453e91050bfe1ee23dfd0d315591ef66de87bb8a1200ca3dccdbd00450d161e383452a0e4bda3d8c5490f621ed42bc850f0a12144c01187b900d229723dcc54900d20b8452947b5939a0c2a3d8caed14c63b2c3d58c628bff14242808af288471424283824115c90dee2b08b668643542c62e428f96c614045b0422f845e4aba095c4bd02564ab2068c5470a02141c53c831714e9027e2b08c62812f027c04b80d1094a157c1478a270a8e0e441b185070a02129c8698a37147609044f8428f895e1ec403091b918f20ebc6a68c7081a3027c04b8c730762151ca858c38812f0d54068823101920c84147837b13de0e441ef80970f310dee06491990f3227d404bc3a507ae0ab404b43218722151c252855f07ae12bc2fd82610afa0d8c1d786230fb62cbc156952686330ebc2a4838f0bf503461bd83210a8e35ec0688a1d051e542a068c37b1af60f5c1559277064212bc06880330abe46e401383af184d03461aa83190d2e03dc0688631184e200c597432187ae0aac1bd83910762151ca8583210066157c2fd8a1e86430d5418c869701a23112118c3a506aa063c1e6823081df090452d40c9825e4fe475680c90a4a06d486d817a813f0c844f18321095e027c5578061157a108c54f84a50bfe03bc8dc442380c22af42a3950b004e05741d7855f06562ac42118032813f027c25287b1876212bc8dc409f954a027c0af46d98a1e3252190c6d90f62289c19087ab14390c862a385792a160a3c19087ae8f63151c1d8950b0a12129450f46d98db21eae28484a48db31b64257806b07ae15e461287ab0f5e04f42878c2c8f570aac2bc8b1b203e143c61687ab0f5f142401147ab88c212ca36cc547072212bca8d806b07620d8c8dc855d094a1b6463147a78cf245223d2cc8105c231f23bdc55708490b6e1c983bd047508f615983930f3208f43bd82da847b1e5c3cc878b21d208f23b6cde70cda046c89f465f84263e221e7c3cf0d320d3ca3e42c7876609162a7950a847708943148245058e08ec32f42c98c46518a122c76d05924e4c1224403893e468420884028e570dac085405d8f4a017439547a58896115c22c8f548f473e640b58ef48f3f3d742228f588ea72e2c3a98ba08283004c0a04787993207a460b4235846a44f2083c38d020d0e0e1c194208f0b07445fe475383a22dea124c391065a0924a3946e1876a53c2347c38f0ea508a61e786e083df0adc3474133824604cc01741c5873a0acc087866905aa19ac380830f045207ba0e1c1c3038a1e2a3bbd12f1cc11dae2b28ae883b307640174107820e4fca3b3c63912c1041ea3881068ecb0024576875f95961a14574475d94da0ce45384251873a09423a9d25906724afa189c685062509668da893329f609623a8d0f927d11d363228f848e5f0cb4045472ba17a114c7ae45c38c722ad2010c3970041168608285a0887b0e442a795110f321ce40cd80b7017206643cb90df21c60ed437f86250c4e4c242b4843d0b86439a393c54729b51c8690f82468bff1a6492589750bfe0adc0c783cf0d7a1d3238cc5610e6e1ce43a090df0fb620b49fd93990af90fce1a483f28ceb0acc33a4717874a063c1e6834904630adc118949b02d23ac2386d0d1188519d61db867482e708cc0b9437b87ae2bba17cc37b06da0be233ac3370ce91bf63ed87391a911be61d193ae8def036439346f1a1be1bbe1fb8b348d9b157c68c46c58f2e1dda354c3b3071a0fd2316c563004d05ce1e591f482db0e3c0b9862d287a1cdc0b682e282e743241c7862d02e6) (ReplayFast.packedGroup 6 0xe661d989492a5105b6026840902da0e642848c4e87335514253850907e10d26026802908121c3a014c14b0052158c1a4839909362c84596839107660fd42908b1e8937145441687a1127a2d421ccc16d0a1e0e646298beb18990e66287851510561cfc6ea810d071b1e9c67b43498052052c1a4838d00c22c821c6c5470782542c5a84349858a03440b681ab0a1e04343d38677189a0f2c15b83492a1e1452014c04d071a1c245f58b05170a14544158bbf0e7e00a21c6c04d0a8e0e320a5c6e502960666552804d151a158c01389e282971eec381814b0332143c634867926f654320ccc2c501a20a440cc867926f61e9c08681ab0a262c8a0d5c547073a126a0ccc5470332143c59341998a1e311c0a68ccb0e861a4c3a2864b2819052e38182c501a2052c1488563033219e49bd87a7035604341cc873721c617620ccc5151042438c665850f19d1052e0cc897f029506662b187b50cf24dec3d3810d0a8e1ec41cd871903322d623dac5151042438c2878ccb19bd1c0e02687032a5a1c3e387850917111c3eaa287b1094e143c2848bc7161209045dc4703809a151c384838d8ac20e3457d850f170e19e42ab937b097209445c187db095215f21c6c561009a1c0c33c937b071a5512384c04d0fbd1c0e2878bbe8df71d7c36946cd927a3112354cb6b29762d3233bc5630a1e33dc0b68b4d0d522c9a339c50f0a122f1a1dcc3b307722b22204c55f081119c6862863e83bf156c73281de87bb0a1c0fd83dc82571584366404d809a19e416280d102561f5c20e44e18a2a2cb2210c3d10365013692d804c837719dc33986a70df5013616280d10af213840dd82af06a601320ddc2a30dd1013602686ad058a03441e881bb006606cc52c834283770b144cb80d0809b0b1406883d109c20abc1cf81bb032e40c40d9841d01b20a1c026804b03c6489421041bb858a03441e884e1037600cc0d980d901d20a1c0e489430a1210820ddc2c501a20abc0dd89b701b20a1c4a18671084113862bc84e1058a03442bc91fd0dd119c658a86710f922f521ccc3990a920662210c42114d91bee0e6924a8ce3143c50b442193ae1f2454a435d895e298a0ddc3d108420d740e081ba85af165c2c986a481a3025c064804101a219c437283530e1e1bec1e182b70e061cdc280870905ae36cc08685471baa212c4e946fb8e1e157c37d90e30a8e1f644e6857c8e1f27540328a928e132794a5b8af28e07438c963920f13d51a8e35189e28df7434449f89dc8ce3142402043f38a2a2e1a176c3b102be0bb4a3d40d18082032404b850915aa19c41f9818b0762157c2808547072246644a4889b0f3247240d684a70e7243a4412806701a10fce2af8a6b0a8e0fcc1c7919906c61e6428384a721d20c5c5454671a20a140457343f38a022a3a0ebc1d7154d0106020803285c30e6411283bd0316445c410882910561e2c3b7873f0562231c59d819883572cb43d88b5e808303241f981ab05c249dc3728671008116c62a3884b13ee299c5108639073a18a44b040418a8e16c437d884b0082298a37dc84b14b916c642589f485c30b840d5449b8e320662170c3f30192025c372857901e2191437d849b05c2181c25990550b623e0406f93ca8b6316c407f46fb827a126e2a3884b0e121bec3da41ab87e6032404b81ab093517b63818514835749dc33880350dca149c3448bbf170a1c3c50689ed077e06aa24dc3f30192025c37280350bda1f7c2b0849b05c22e1430395448fbf28345868ecb171917b601a813d0ece126e2f6849b25e51d9e549850f17951c3e34484af283a2c122d9c2250b66145234fc39d0d3d1b662868a528bdb2a042878b8687e70fcc01943f18af22b642bb851307e10fce064809707e617b41d88547109612942a3950b143d17b62a384a50bd91a0628a8afa8bdb0ec4a858b84808301049fe43f3812e0fcc5d745a18c520e6c3b343f3806a158c37b438d89522eda13ec4af140d06561c689ae822312bc52e40c998e6008e01180970db21fdc5c8811101920e7c25281950a0209f41f9814a84fb52ec64086792706141c63e4195894a52ec1cf8501032a168459b8255856e20120cacdcb04aa3202088c0c9173249dc2b18547094a28cc257857d0fb21f9487190d1190d03263fc81110fbe158c2a3827d032a287461684af026e15f416b8671019200ca0cac563032a129c01387b1145e0904515411182221f7a0cac5632a8904463fe8563008209f49fd8d9b0bca0f041ce81950a8e245450e84af0e3218cc2be870f2a8235246ea87e50c4e00ec08887e90bda1a023feca2d0ff7158c0fa47f996fe2e642b0802713fd1fde37286d8868b12bc1a247e9984e3b2c51446d995de025c36c8b91191612941d983910ac6151c29087e90bf628a23f4c3b30f4b252486846d9812e2e4464583b30a8e542c61540078222001a2d0cb3d29762cba12ad10b0a5604bc0c68351073e0f0c15b880704aa1c7a033c0670b420662118c1330309008e639809704622ad43728b910a1e144c28486d90ac60e7c2bc84a5004609f43f487a502960fcc3fc89ee8fd3143c2898ccb0e8a325433c8557084a4dec59947e58fb61f641a9839f07860adc1f992c716791b662b185790a12143c01184a5027a28bc0138c2c84632ad43d580970db22e4411885090a2600cc3d382e1021a)) (q (ReplayFast.packedGroup 6 0x506a047c1ef04ea2cd40978b671b2220dc3ba92fb01b2023a097c301025e2d4213ac07f0af22bbc1ab81dd024b1074092817e83bb005400981350826006c0ee84b300924ba2110c1350826137a0b6c4b9070501fe92d829100fe09d40b6822119ee151c1da8320852305b468a4275807201fa095d1bf069e04ac292812d29d6067a0d7c21717d905b603f855b007205b4a10941f004a0da40d581a28073537c1e8841d21fa048401c852f0e5506ae00794ed00f64fc2095c5d5237d03de1c58c9f03563202057c2dd18fd01fe09580f7035e04ac003807f015e4c4a03fc0330abe03dc0958d4d00fe06740fa8319188d06760138b2680ff4f2c510807f148503de0b6812b2626001c057cdbd07aa1a5c07b83ab246202bc6a68274825704ac6de8291033a0a9c68a82cb19ed04ae148819d054e04ac0fa8c5c859716fc62e42a7833a2972148cb61033b1514148819d054e158416592590e721f6c280857d006636f4170c4af14950b2e16580071b7a32ba165c0070a023302153c16d1b7a33f20cec2910a8a0a9c2b0819d24b2046c39c86630fb60ce48f1857c833b001c0ce85bf18710a9e00382a705961ce43cc88e718310b2e0038cc4854f496451f8d8d18810a461488b511b7a05b2148c29105c2025c1c582a707be14043cb8b63166a2c94492877105960894a5242e187620ed459e42a793ea0dec1c585452a6617ea148c99702d9096e68a8cdf03ef364486a85c083df001c5a041af8dca33da0d5c32d0dc106760038a3882db1404019408f811e2c92097c38b2a662d9c377883b0f420f6c19c832d1621013618a8d90800f151c02682c5000e010404b8023025e05b428081ab058a001c020850702da008c097804d012e00a409b8679033a3b3c5d641ab976206761d8950a82db04bc02682c5000e010404b802300521b9443c850117960fcc3148639077e0e6c0fb412f809a0b140038041012e00a443c8501170d0136014816d293a06ac0ce82c5005205b409780070082139402682c50082008c1de950b0a02212c52641ab833a0b1400380410a0200a40b6812f09ca008c0d5804d8cf236cc02641ab8356018c510419d858a00a40b6812f000e008c1aa86e5033a02d40f785b3052105b62a382c5000e008c1de80290082096c0d7850102da21e4a858b5282db0b1400380410a02008c014855f073a0ef40b0816d222d06be372825b058a001c01183bd0082157c15385070a0206bc1cd8b512a8e0bb437f94b5094e2dac17a8b5e835f0b1400380410a02008c0148161073a06bc014887919ed06be0af8763035d0a9e162800700820a9c280839f058a00a415b8805000e16c401142a7858a001c020850104b600a41aa802310f20e7c17086a884b70d24290834915de0adc1628029000e0104272839f100a140412d82a7164d0d2614882c5000e008c1de804100521b9443c850109ca06ac3d28c4685230b140038041005221e4272829104b50b8e01389ec82db208441590e30e7e05b20d7c5470766158c362806705c505b60d68067a1c6062c0d781c300cd01362b18349008600cc3ec87e321c61e8486886cd006643442b1816d00990d267678606800f00a443c8006868b151c43642fba4ee00a2003c02924ee001a17cc7d921c6434466941a5801e0692148c5012976311a12dcc690a0231b20d5cc4d0a02313a003c291000e287a026c70d189d00ae01589fa800f01341488a07000e0a444fa40bf9b36268433e865c800f0a4412d826f14ba1a7c314885314c61a740d582bb0a5a02fc003425b8dca0b1c014835519ee14042868cf104b633e2148c2910a8e0be459285df05f61b9462542fb858a00a40b08563073a12bc2be87d90fb6438c39c90e91baa4404266892318d214b403382ba85f318b414842f78b8e1e42148c04d170a00a41aa804d1d960a4403887de8573130c1ef4291960e140428680331606096e8e18697259651240e6423185ee0014099422982b20cca0dfd15b24c217e423d41bb84a21f6a099c2b727da05cc09941998ac61a220b9c19302e5013602683d1005206641aa8d4d03764c4c07380e902660bec17c81bf271a1aec34a86d715c60abc14c41bf83324c4c014835501ce03a4118419995de01361e8802906a244ac1f786e5005249dc1e8839f031e00a46de804d1c4e0d442a381bf033200a41b98dbd0066140466f41bf8a8e36f4019855f06ba15f43ed90e909c243a439c8029009a0e7c1a8857928ee36646ea8d492202188c15c810d016a199c17d8dc3093e12cc0c2801901ce4aba0ccc0330d0a0eec6b68009094e181c8f186ad0d4a180c1b08dc303c501361e8912b050606ca014c029058a03442bc825b009a06fc5b485350dd225d41448228809b0b14068802904b612942af814b009a434c2a3819907720a44564834513bd0a462a3855f080a1e944ee419995122754543831914d5052e3d58028827b2c3450694191719044624086ea805306643dd802902960b14068813d0522151c0888c450ac605b60138a40822305343a1850f0221052e0268a8d009a00a40a591050ce6013416280d105222e1428a882d0f422ebc8618ba68297013454680290f760134372813d170a052c28782048297009c93240298052151c0a5804d151a05b4539886d14dd05b655282c715a900a60a58029069205b424d8b211652) (q (ReplayFast.packedGroup 6 0x2f60f78319017a273498980d90a8e0c841d5881b099a157c2528aa487570c644f141ef863207ba190c3f3063302f418c83210a92023c252855f0a02133452e83ab06c711343034321a20e023c25285470716157c0ae89f5095e17ec1b183af1a9a2cba18cc6e504420e5c2a38315011e12942af85790aae0c84130845f0af90c5604785eb09490886372815d16a107be0ae8a76817b07bc05e84a5011e156424d40bd83de05742af80bd139a13cc2a3855f0afa1f8c3d0838b058a1cf43ae943c817b157c2a3838b02ba02f418c827d0afa1f6c3f190e90f421b2436585c10cce188c18a84cd011e14040ae8579160e08845804315811e14042bc8a091406088611084ab06290c662af854707160ecc2fd855f0a8e14b40ae89f4817b157c2a3838b0ae609f418c857d017a11222b9c55f0a8e0e2c1d985fb0abe151c4fa852d8e7a15f4303844d0f8913ce53589d5099b151c25783aa889314b457e43198a02157c50489ff13da0c6425384a9048228120f7c6e503de12940478aa313be18b454441ef8dca2ebc0f783970a8e157c37284f3149612bc2be82610fb21f6c31190e321a22b541cb854721d21b2433387390aae05743728579011e0884255831508922d22255c22f01564a2a22fc7db0c461ce4224c25105ce14dc22f41ef8dca05742af84ab175e151c2bc8397149612bc224880b0afa098425987db0c4610dc39c81ee82bb496c0ae84cd0716434c2a3857309360cec1f0879921d21b2428985090cce2edc9bd80328ae7023c26681d70ab3273444d41d78d422fac019415d83ae00d426685470a8a126c287833b02ba2e1a2a2c5470716158c1d985fb0a8e542c29ac08f13b2143c51041d78066133428090d303ae126c504806b170d075e04786a10766075a296c3b10bf514761b692ae8a1b1b9452544cda4b61332279c6e50bd513868bb808e89b7190c52544cd8dca434c10744ab8dca12ac1db44bda1a6023a255c5470a022ec44258c8c876f140452641ef966232242a4938505ce102c08680b503dd096611682a304b107161db81c48937023c546448d8052276a209c4ed1dfe3f7c1098fd888131564a5e43efa4524e540cf439382260fba16fc39303a20cf416f4405a80e00ba1fac50914ed0fce3728ad487e3001c56143ef82362b9a1dcc38b06fd0eae05e857c81a3034404b8a84873f1f6c39c90c90fb2438c86390e907660e3c2b1854905da4404266806686f718e467e4319871e15241b142ed872a1f6c87b87e285c718e4645429187164f9a026c685009904ce1a3813284bb0e543b641dfa20a077a0a5c1610295034616280d080830b14020422f819a08ba011c2c5004504f61db85cc818f0a8c27940c5891a0972001c0c70006031204fc4a7052215f2047c08f013e0bb4171813d18aa102c2b18549063211342be43198aae0a463ed873921d20a4211fc57d068206ea04fc2e3047e0bb42a48557027a141c01986e5013e1fc42be84ab143d023e047813d17090bb609e823f05c6372c59242918182094209ec319027a0b8c148856305d90c6609e862d05c608fc6e589f4852304f414887fb027a158c4e89544852308fc1718dcb16b22c542548318827b0b8c09e829105da157c230803285db1134aa24291847e0b8c6e58290827b0e7c11f82e31b96023c17687af0f6214742b0813c85db0eac50242e385da0b8c62e42ed85c60bb42b18545000e287c257837a85db0bb4171c3b9011e0b8c11f86e5040b081401343d583ea2d821dcca5d05c70ee4171823f06ae0eee32091550196125a171c2e30c5a001c51c94b913e90b8e171839f8dca08fa171c007011e08fc1ea83bb29720e7c17143d593da52e450043bb95fe07d42b086e517450ee6047850d047e1b9436c862d00e301c45de43ab96062ef42b081f4873f15842b187de87371f744f841bf80f206fa1c1c4ed1c9d0dee2be835d0fb50a7e2d6868a847f08fc047820f841e1bda11fc39106f60a7c2b1823e853f0a7c176437b853e287a1aed0e906b90dce257879b18b90d7661c8de718b90d1668a866d19890a7e1a2808f140e0a7c1ae837317d62efa1b9c689004d0d760478a070812009a14fc007011e2e746f3882d0f420a7a1adc49109b50d2668194b919690c8625382410f850c6630585ec862b1a6413a430d9736141c5cf42ed811e2e1216ec63126190b2e87190df061a14b2153c339114d08a61968228853f239c5bc4291811e2c1213cc1490322486213ac34f29fe0f2ca3e802e84e72cfc51b9423186d07be954916e83bb155c26e84df097a104c13c408fa4b601fe03f808f0066155c0c78573097213dc92487590d82120427840ef8afa141c25380ee811f01fc20f808e836f12bc2a4835a811f2bbc04791bf0a6214bc1a581b725ed023e0f78549011e01fc2ab855f0af229043aa87db0dfa43a412880b528ee14dc13941b780fe155c2bc81dd0306049490b8073298250dc317859d036d07be577835700fe023c2bc81dd03de2d2c8df92f7024a14c490b94c10c462d9c2a38274836f0aa40db928284eb2c941c986cb0de220820f7c125012d04be2578a38811f023c2a483010abe01fc003857915de0d5c0ee8275025e199c14f82a907ca1acc46f91e322d24402097c08f04ea025c57783c700fe0d5c2a490fd02fe14bc08691db0816181c9c285490abe) (ReplayFast.packedGroup 6 0x181a033c561004e019a03fc33d1ff100fe86f90e30ab60aec9fd8d9b01b218c433e94c30bce058c01f81a480cf143c62e406380ca142401984a50086143c52e8a1f0ac2551428a8607104e523c9bd877d021a199c16f8a148087018c1cb80650a1e151c01581610086019c26584a51b7a01fc25781990afa1f6c87486c90cce009c015937b18b501fe015820518d1019e015855f21a60322032c065097a019c2b090d3004e2a92033c4bd00cd019625e89e28007019409787bd00050196032807f156a03be252808e812f3b3c259407f82be000c09783c70abe025c2bc807f01de12bca6b815d0a9215f43ed873921d20b9c05a93bf298101fe032807e82bf019425e8ab482bb019459a40ef80ca28b203fc501192901ae2b083b510790196035806500fd03861ea837280ff000c097807f1b7a142452f407f80d601940018097072e151c035807f01c203bc2b083f714ee20cc41c873921d21e5417393850d921b2c2be80b5021a0c6a077c0e100d6000c04b83f7106643a46f38ae681c301fc03583bf00564f2c07089f506c603fc8d940e180fe03840018097058a03bc1a592f7026700949b5814902fd03be04784a5000603841f2809706ae1404521919d142d038603f80e100d61584001809707720a3c5a840e18006025c0358a4b0ac20ee2060c08f076e129203fc06b00fe12f43e0407f800601fc2808a5d09c2278a03fc4a5005601fc4f1406b800603043de806a8193009c631406b8086030401580c9094a33f40358c6281a300ac68a40c98a1203060338003012e151c06482c5011e12942af80e101a2155c023835706c615f43ed873921d21154128915101810346068800301c20f1ca6b808f0742025c25285010abe0e5c2a380c9058a00ac5b58c1d06ae4f1c257857d04c21f6c311845504ae45442518525237e03bc67440d18006023c0708097094a14042af854701920b14015873513f2155c1ab8133237e14bc0dd80d08267286c52380ef87ca4672070c003012e032403183b101c20ec41cb808f094a157c1d640e1811e12942af8547058a00ac39a89f905da03ba064c0c909c2019a064c003012e00ac25e8af30a02379c57b882d1b7a1e8456e815f0f7d01a60158cc480cf00ac5764063805633f2020c4a50a022822011d0e90e720e746a4910128ee209405b85b90b8d000e011800300821294031856100ca009c5bf4041800601042848a8c8083018c2af8041004612bc001857909c2151c034857d01922bf43ed824f0e7243a4311938505ce132488040638006018a020c02300060104252808f00ce01941318b9280cf0104252808f000600ac3b3406380562f12020c023000601042a380690a022e4a020c02b0a022f2a011c0030046280401480410a02282428388af08162812011c02b2a56000c4ff8a0d1cc220cc8748023094a14544fe4023805654ac00189ff141a398441990e90a0228242a383970616129c25483171409000e00180231016008c1de82c50082001c1d2814b0052158c03184c7026e019ca5d8e610c7220e4349874902ae055415d906b01b21dcc11793cb061612a4070812f06a2060400c884f0b4504be0158aee81c309544f940678052018c09b80410056141c8fd8a5a80c7001c11c8041004600a42b180631cc218e441988390d261d240ab82bb0a02038442d8061060e29340e389f680c70104015850114cd000e031800300ce12943168c2a80cf000c25780670ac6151c2be82cb0fb1024639c8395270a20942cd406780c600ac64d40639016000a023c02b16cd000e5168a390086000c252802b0c72191403140038086151c2848501072e0ef42b1818b1cc218e42d0830b106620d441c90df0d26258425484ed09d6139c874882502ae05541c186270c4a193c3c786c901c211fc3bc8669060e1c4c38d858f0f52162c00184010be209c40f5870101220b3c166804680c70aa4812404394c600ae031910700ce001c252855f025e00ac28080d1095e010a068d3cb0afa129c30389f504822972015c12f00c6019c01480d10d7a001c1e9945d017a12943ed802b095e2414874873900520d5435e800707a6517405e83a50d9e226c4658b010e4e32ac6cc90c90c46189c312837d021a3edc1c48187110e00242ed8657053d00ae3f187a10fb2438c09990d1005627b2099c945140504be17d806681a3018c88386bd00c6019c00383d328ba00a405e86e5094a157c2a3812f01a22eba097c2e10af9034617c84a4817b0e941a3817302660adc38f93ed03b1019e05e806701a2019c05e84a5025e05748dc83af1a9a329a0aec15d017a2e720aec4a50abe02f40ae854700ce0ecc28483910bf627c41cf812f0af9057603380bd21a6034604783f1147201ac61c4067817a1f42031c0bd012e018c0a58b9d00c6052c0eb4063817a025c0ae80630192034404784a50abe0ec42a3839104fa46da031c0bd0192057403180bd019205740ca81d721a64f2c252856307620e448cc89490f2e1e6486881ad0a021ce4033852113e5075e0ae80bd0192018c51c41958ac6001c0478aa1032a276a0aec6e5017a025c2a38baf017a0324425850c817b496c0f780bd02ba15249a1415d817a07bc19d815d0a1212941f0879921d21a040eb854483df1b9405e81ef262603642a382210a1212943e541ef8dca02f428484a5041d))))) (q (q (q (ReplayFast.packedGroup 6 0x9c014800724b64eb46f394ef1042437c6078ce4804f434c014800724b61e0c93784a701c203440988d030aca009a070c00700521e0c2b78503023a33c2068c5550ade1e22003c003000e3262064c0031a2501ae0018c60800f00a400383d7089d001e0018029013e1ba46e5800700d600d46c88833018343a4a74406b800633bc0358ce6800f0d5c003409f80061b9467d408f8006338a031c003178500a6031802907ae027c06086e322ee0aac0648b9903ee023c5c740c9826246a405a86e322ee46647018fa10f2e1e6486f8243181e2e32060c00302620f5c1cb8493172e45dca0a8b8b055602d411286292792041c16a8dad0475027e0318b910052018c04f86e3049a0f5c1cb80c123b2434c15585270c8a3a1411d8b8481831e5c3cc90df21d2379c6078bca813f000c2498bc90cda152ca79884280c700a41cb80630dc60ecc1ef879721c60b2c13591c880c7000c64c80630052027c8bb83d7055604c48d480b5072e01a437180c0811f04c404740c18766062c7d083df0f2e1e6416582431449027e2b38397135e010a047c34f02fd018e1cb802900c601a41d983df0f3243a46f38c9480c728b4031808f14ba379c41090df00520ecc2b3809f0e4a062c73082db1449027e1d98567072e050c00e801f0a06027c392832b092d027e1bf8a5a80c7000c0148a651462379c031882c811f000c3718a6080c31c945e5404780060182020c00301be3262014c0470dce322c02386e70052011c3718041176900a602386e70052011c37194b719f900a602386e7008e010401440478006011c5d98b971b961b945e48bd100d7379c2b28776808f000c0238c8f1b961b9464e8ca31bce208486f8d91190a201c86982a8808f000c0238dcb19f5011e001806b01be159c1cb90d3005a1b941ab80471bce208487190df0362023c7308cee811f0f0c04740478006011c690408f80060ef40c58821105a437c3b882770f2608947308c6e80d7000c1cb8a4f1462282c6e585670dca2994534866d0a964e7473040698ace26ba032c0031931018e3d08291143101863c28c48808f000c13d8c668087000c5304041a1a60aac36780f10c8a0b8c26d8f94807f298c2568d0c806b000c68d402d800633ea014c6e314a1009e62688911919001e8df85250fc2454a001c027000e00a40018517025d00ae4898062804f011c0208035008615840158547004e00fc01684af1d9615f41278aa10fb6188c39c90e91baa3524880810d016a199c07a840b0a2609ca023c041006a010c0158069094900d60208561005600fc016839b0f5629c2015c12f004e00fc001808f006a0e84151802b278e011c13f806b0619011e01f812f011e0e8400182a300564f1c2a3802d13e20fe457f402b81de157c0978003011e0a8c1d08547007e00b40158a3f0b522d1a021c03f1471009e01f8003008215842a38061008e28ec0218027095e019461d40618082158401f802d16860e6c28084a4808f00fc287850101de129424681f51541010e51d81b7196101060158cc5007f00fc020804700c2010c01984a50a92158404f8557084a1f6c1b1857c813f52e42b0802d0f7235bc39c87db01c1010ea5c85610a12141c573804315bd01a628385090a9215840018069008606dc257806515a5010e2ab8549008501a627285490ac2000c2bc81b7095e15dc032c4ff0af90186023803f008252e42b08061094a00cca5c854900ca35bc39c87410fb620b42be947706c618a429a406593ca276423087b113c101862a484e50a12295c4f282410aae102c04f40478082158401f83970192011c2528033005a0184287806500d2144c0138b2280d3151c9bd8667095e45a43644065805a0672030c02d004e29ba023c02d07e9010601f802b008e52e4020806100660344230866e80c31524015855f0a12141c2ff842315ca155c253840b047d010601f8047005a00ac39a89eb0a12144c019846114b500fe047803f06ae01a201fc03f00ca01040db83950a9203bc283855f00060c542ab806b095e15f43ec87db059643a41288bad0d9214bc1a084d30cce0772020c0ef0a0e023c001806105460e849e3827f140a01ac020406180c203040358a4880cb00fc077850700560194686806b8aae1524077855f00850196077850101a1010e205809f048100fe0478003007e16f4064854700d6010a01fc003011e16f4015802d16ae151c077855f007e15f43f187a100ca0f82064c02d13e9019e1a7806680e31dec0194069a25a000a033c5e30249019619c8b18808f00b40234063831e0f2c11683a11a1e0e1c06980cd057a070427a802e808700b45a8403f805612bc4fc402d807e00b42218062805b010c01680650296018c2b080670a1212940198dbd004e30d2033c043005a01940a587bd1469018e0168065029601a2021c02d00ca052c01f80430a1212943168c38808701940a5802d007e010c2b0802721a62e02021c02b174618b48698c40807f00b4032814b147100b601683d7025d00b609780430ac200ac03280630a8e143c1cb85090a2600cc2528dbd005a00fc257857d0fb643a4364866726f601c45c1403f804e2e1a016c0650a12129403180430ac200fc2a384af004e00b4622403f825e019428484a500660e5c2a380630746010c2b0800300ce00fc3ec88210afa1b2436584a705ea) (ReplayFast.packedGroup 6 0x9ee27590488007000c24942778006528213ac0030f0d07fe00181fe84e7000c3ad4271800633aa135c00326c9098e0018bfa84c3000c548425b80062aaa12bc003148909560018c30849f000c642424d80062d3a124c0031959090e0018cee8483000c5e4423f80062bc211ec00318d508ee0018b0a8467000c5d4422f80062e82114c0031415089e0018ada844b000c61f4221800628f2107c003158d08160018cc883f7000c65941f5800633420f9c00315a107be0018af883d7000c53d41e58006288a0eec003171507660018c6683af000c54e41c780062fca0ddc00317c906de0018bd88363000c5bd41ab80062ff20d2c003180906860018b2a833b000c5aa419980062d120cac0031845061e00189e882e7000c575416380062f420afc00314d105760018c6e82b30bf44198d9b0cfa0f220a5c14b02b208347f884eb2171056684784eb1fc9052e30d9076828715548858060826315ac08e412f86ea0a72096c6bf0d82047a071c3692645030e0018b70814f153c1c891d717ea0f9c40b87970f3219a433586250ee2070c39c8dd5021e0464167878b014e030c38a858d0dda150c071863703e504ae0018bcd17a2303c5cb412580062d9207bc003182d03d648786ba81c301ec7d840cb8a9a1d5a05fc007006602342b586e300c228e402a8025023a1c2c2618a5d05a22902046c00314c201868698061011a312a012c007004a00ca046c007006602340308caf00aa15ac08e855b2466129c67b8cf10a9619b431493c30c163002046c00319f60186003803300160184012d421283e265c012836903564e3a030c0070066002c2aa9233011a15ac08e870b07221b8c0308b9d05721e648748de7177d023625c808c80c3002c3718007006615ac08e870b0986434c1c880cb0316002c3718007006615ac08e870b0986537c8698555127a1e5c3cc90e321be43a407093051b6e0aec6cd84c101b219f427d80f722ea007403086b9055e0fbc8e880bf0b5d03866728cc5068a0cb411e40cb87be0d743cc400ba1a6001c019800b17d603d40018007006622745e1403981ea018a005c0070066032c4cb800b284a00e2065d0d3000e00cc0928055826251940d094150e220dac02a80cb02fa101403b80e10d5613ea092c00301ea2f445d08bff179103d607a8107800653a466140f78ab6003c017851d03450386098817e81a3000c3a940ad8006342a030c02f092e13ec0c1842b086100e60018c991986344ca778ce2800f49dc05686e700c202b4869800700721b8c6578b9d198a5444a5d87970836329a057c67d2361018605686e700c102362aa813106b65052030c0ad0aaa01840989415011a1ad40bf408da55a137c29784910b05018605690d3000e00e405786e300c202340fb83b519be3114060c54b2a15023605686e3015e001c01c806119a63644346883280c333f42618ce5065a023403040af869e001c86994df015e0abc07b80c0815f02b40688565069e001c1e593ad015e08cc06592af271e03641b58107076a0c8c33e80e0820f0c8c33e8e4f175d03061a780c102fe060c096809c81c34fa441d87a129b903461a780ad0dc6155400390d301a246a49c7812d02420dac1b693ed005e120c95780d901c203dea4b818281c30d3c9d6811d096215740f282af19fa394c5be82a71719034605690d3069e001c06580af055e0344a7680c081a3537c007809d02420612060c3cb03f64a149f640af823a146c24b40ad8006330c06080ad1b96034437280e10ab6455497e80b5021a02bc077862905b103be0018ce71bce18a439040af80060e5c5fe8c1b015e308a070c003072e31246338c6f015f19b42a580ae81a3001c2de80ac8183001c05683a309ca24bc403834b29fa1b9409580c101a207442ad915529be032c97e827502421ab41ee84971e3e12cc45040d180060d2c1e28dcb16f6306c61185671bce0f0441090df0da619f4a7f947d0b490306001892f18c102b6060802d01a2000c003826f0dd200e49b290d3015a23945d48b8b05660cb42e086290e4a03bc3cb879d04922f24333866b0cd21dfc38282270262137c9178ecf082214bc25d8bbb039a12b48d786530caa19f42ee860b0fa60c442c2815b22fd0346060802d000629141d7832d0566001c01c855b141603840ac8a6907a6434c51186291ba2363c39282490cce1e5c532822321c61dfc09881b1061e137c26e80d903ce104425d81cd054103061a78007079600b437483cf0d3253fc00790d301820f3c1a7869929fe003c09592ed272a0342060c06b127a0304a05840881eb000c41687a1127a3182060c00301821e62077c39707b6210c28f823c81c3000c5058313148903460018b8b055e0a9c5bd40a3876a028a056c0030716159c1148ce2800f001c056940f18e602b437380ad281e001c070856501a2434c93784a701de107c2b28e611ad620cc314835c81df0efc61a8629105d034606880e1015a503c00380ef0cb62e72077d40f195d038605686e3281e001c66240d1815a503c0038a38815f3e0c36440ad8006001c01380ad008500a600180ac804f000c66140078052001c9d68783004e02bc37180d1026203dc64640af804e001c0148783275a19b43718de71042209c86f877d01a204340578c7b1b223242013c00700524eb492d802701c20344098825a81c3)) (q (ReplayFast.packedGroup 6 0x36c68640dd876a0ff43cb90df0d4206946cd40db8722294c06d80ad0aa630241eb80dd16b2050c869811b0b32077c1f782af18aa538c65b40dd98120ed41ef879721be1e6406d80ad01ba00cc6c893ad19ad037639c8dd5021a02b417e8d071b2a1a3c56f86dd196d036e5298bb701b62d641eb80ad028630242b494b719262b7c1c881e91ca60cfc0ab866519ae03640e786310cfa197489440db976e0ed41c783df0f3243a439c81890f2e070c86f90e30ad246ac0d68d9b27f6037406d86350c6635246ea9477220202e408286270b7507a6a88879721be0e441eb80ad0286364401981e9176e23ec56f41e9932e046e86986cf07ae0aac08d41c7866a0ed41c8828d04b5069633e83c90065055e0b081e882ab3ce42768f00814b029419f833d03f502960d2833b038d01a6275904e80770b1c008c54f0ace0ecc0c5839101a20f7ca0086ff296a1e5c3cc862521c6070c39c81ad1a92055c0aa80a50076004418385230b2201a411587790e021e3432c82cf056907a6019839915bd06661e993ee82c70264050807708e9031e021819701ee098413186e5018e01341f582a302c608cca5b824282c706641178163065e467431c821e833307a406f94b703ea3df2063c6e5006a434c13186e5049e09840cb83c500c603dc1268357033218f41978e73018e447c12c424d849a09fc121424f84c61b94130804304ba08cc12194b7049d097603280f70086065c13082630dca0d5c0f4827502c6097431c93cf204909d60f480df296e3e440fac32f03e9098e3728262833309fc0cc42638086098449780f1008209dc3a6426192e20fac15182611a9a46fc97b91ef04ee060c036817e84c325c4151804d01ee0f9492d82770c8a405c0f4808e84bb08bc1978357210d096e1f38bd30cca073c40b86570c2a1a0c2ba41b98aaa46a41f1851900e606e20cec19d03f60e3c0cc419d87160e540ce40418082018a08bc73b022d095e18f802e82bf0cf4041815e848f427c2758fea846b0a5c11a829a847f04b42c34231a166192c85a42218052009a0f5d4b903d618ec126420f871e202448c41d7841e0ce40eb421984323bcc7c7820b1f15086610c8eef041a3bb210cc2190cbd086e7ff909929ce3cca102c20508b2115c21f8f5a840b1e7c22e8447217d07fe78d816b1fa507ce2a9933083df0da4a5341e58c9e1d2a0b8c3b32801059e3d1817102ce3bf20f1c2e306f632420ecc52925c907463839232839f0ed43a841a38d6a137a0d0c6e3015904fe2a992328237191409f902481df18a403540d187661b6c8e4407f856e08c49f0404d80ca0a8c02180f700d601fc1f58029009a083c3148ecb0332372c08d88290e0a51141dd81fe809b01fc1f58029009a07447fc832f01a23b2c09240d181a206840f940d19b96034407780b522a9068602383e9041e098431491550faa02d412386e50ed21dbc0f790df10520f042b486d31bce19f411f832524160f72090d46703050346003855b00664bf409086510b4901fe151804d07d60fa40d08029034608bc068807e834705841f5808302f640c420e804b24490686041817b02c2020c0d081a3014219840b081e300ea138c91241a38052020c019814f034507063268fd28347058477e8103244906860b0817b1f2601d403b81e30d5a13ec0c3c343006505ee5628f0e8237133c102404d87d60a8c0cb83e929fa01349ba817b26064e549c881cf0c52068411286c703b209743368efb0236086c7e0417b8c5206da026c1870546065c9fa83e9272a4c0c02681a326064e540bd825a834753f498193951d9605ec0f541878546061c31481e4830f065c1519303272a4fd4026817b030d065e014804282df43aca3b415f9f463c3c081d031244103ae2c98494819f4604338407997d2300ca5c8b1280a339fc6a0404d82de0fac81140479b7a00cc0038783009a011c0b9404d80a21e0c04740478066054402692fb078e011c87e852522a642c403c874f0f0603dc13a80831e01011e1e383a3008e08b408180cf04c61072023c0510066001c3c183a3008e065c1f5925b009a05cc047803501ee24b434283370106009c7a7920d05ae1a9c15893e2809b1e0c02140478066001c1e383a30206065c3e683530f9a0cac0288033000e1e0c37286b9245203ac0b9804702ba07d40ca808303a23c82023c0470492071c0a8804d03ce3e5a023c92d0356011c8a140eb830e095c110892d02bd01463c190d300d61e0c92d803525f60f1c87e805124b61e0c13b855d01b203ac0324051a5f60f1c87e852522a6101c02883a30382098c14193ae82df40cc78c816f1f55040e08181a284c70f1c87e83c70746149429986d125f908a61148029297208ba101c08f02e60cc4013406f88e2013c20a406d851e40d4025806d20b6116c93d9041202e525c94d8fd3086e11cc826872909d6415480291f71cba4dbc3d9905f20c6457449a406d809622c4147903500de413410190170bde119482085b500da3f4a101c605040501be147903500e6012c06c827d04220264a4b9017234e3f4c0b084371ee601bc131800884fb17841489055053e40142db844504f90a7e147903500e6012ca4b936f263e3f4c21b90630f6e4102148c291200a22d4327905e852311042f085b704fb09f4306428f809605e43f6427d8bc21fcc8e98fe11fa5) (q (ReplayFast.packedGroup 6 0x20e840804c80e7503c05f4067a376023a015c02b0dca00ac012800280571ba41a68073008e04944b48067018e05cc38b804300660884061835f0e6e437c015804d181e057c0ca402b8dd2011c03380c702e6010c38b822101860d340158083032900ae374806700e625a40198043008e049406381730e2e08841af873721be030c432862300560d342b28e610086030c0dd808381060cf479d81031f75019e03386e9014a039c0218073008e04940cb8969006609bc026834d0562030ca2b8667044a010c0db826101060cf476781031e75039e02380e7024902963748047024a0294073cecb0085029612a815d00e625a411e85650dd2011c092854f1cc2065c41982250e72390c158806780e60d3c03392f7237e060c0bf91ef04ee01b48124073804a029403981070dd102961e681b3284a010c039819700c20d3c09980a5006503262b283b521ae4fa2052c0e901ce02941038287203a13ac7e340a5869e048411d4073808e0494064804329720882012c025032e01ca046c21f040901ce023802500e6434c04680a5055e406c1ac86af284a002401984ed1f8d023601281d080e7011c0464025804a156c09d938f041e01cc2b7926f090e12c42488201001e4b8403d81aa827715bc09d42138b3e10b2107c37904d901ce2b792e121fa01cc1b48f9283a3011c02181d102e5030e061812483bb154c96741b1827e4b720d5c213015a097481d41a5834a3d4c12e90ba834b02b41288f588343484406d41858d5a49220bbc6ad0685044e35c818281eb4ea496d912881c33f7c783820b1fd102c6981938d03424e2a055c25b1e25006e1338f16800700b40218125007200cc0cb801b0d32041c1808ecb0022000c989924b01c20d0a001c1250a9e0e3c1a7800300ca08bc1ef94b5041e1e64333810d030a03d422a401b820e0d3c34c94ff1a9a0f3c01c8301024a010c0cb80331d960044117822903ba155c0d88339056e0f8400d84970f321b0c05880ab07f61152083c197034a0494016804307c21e6439c8dd5052e030e0898220813707ac11081ab010a044c0bb855702a200cc87784d9020e01649bd84b30186021404d41eb83d6088402141eb83d6032215bc0430966030c81742b584ea278a158c6e702e50aae24284d4854f2bb414bc6e302e50a4612e82511e790a3e274901c83570cc419e81aa85070984019427b84823ba2133c27d1e2109261818bf884273c4c1288f1080d7031c03541e5845e434412441e3800e00ca0e8c02900c1068e2f48148832713a4789419183223d0412e90a68323095c1318f3e82f31b5c692416b8ad63c2a0b1cf0f02d63f220a0c16300b904161e58104806b00e401a40d784263bf205dc0bb10b2018a03cc4fb08d20742005c3570016035c03c92e104f6525a03cc0d700160d3c03c804f028210542cb85930dc610c49f886a5030d050600581790c320a4203cc179034601e40bc86b506122efa06bc00b051e00cc357834308d2336c0bc800b050601e435c809506aa0a3c01980d706560f843cc90e90962050435780090686099c14f8fb103ca51da06bc34f01ae2e9414286af06de2ed206bc56f24b61eb48e082ad03c500660c98191003101a60348fd480f3035c03c8291a5ba00cc146c6af0685032e148904904a240fa03cc00b27e201dc01c81790c320d542b580d705060cac14693970862129ca4384f90b2613f4954862300f2032c5a8827f02dd032e1f0879d0e0a09fc32a407980f2304c58a8c1901962fb2148c25b04fa40ea06bc283052200cc14b80d716ce52ec1a78b4a81af0a9c1c782910066159c1958333006613b406b42a98c9a0a7a153c29100660a9ca5d834f19a50a9e14b8291006605e4357834308ca0d5435a84df06910a7e2768fd0852f0a14005429180160a3e2b593f1007a11a40f94269874a09a2146c56b03e60e040e841e383c64092141c00b02f246a40248007006604c4a6393f084f7002c2b790fd07a24dac970421d84f63f42005c34f001503de01c86e881af1abc004400b86ae00b400580d7011d002e02180290015035e02183d7005206740928189004e03dc195804301020acc1f0879d0ec21e6487487390f2e0ebc40b89731baa3524479878b0c2e046408780b701ae0872056c453015909fe30580ac84fb11440564087810e02b213ac4ad0159098e22c80ac84c3142c056425d888e02b212dc4450159096622080ac84af10fc0564251887202b2127c4190159093622e80ac8483115c056423b879a095a03fc34700fd02fe1eb80be835b17dc0d6406f8b9201ba119c5552352012c40e414183e65162083c01f028100e63718038813f112c05640398ae21a5c924889d013e08cc372810721a600e2083c19d04520ecc08383de845308ec1148240820f1e64874810684671b8c0cb42318a2202b2113c6910dbd087e27584e91fdd08167f684ed215507ee2a58ef109a1021604280ac83eb42bc11890af0c9a193c85b407d8c0a01f42b5916a83d310bc0c1899a83bf14ec29b84f10651036e06d902080bb017423e80ac83af408c810864f203d073e0029367090a3c2a0d6c4672359022604480ac834b02940eb822683430b5c9d5419b88f608140564157887602b208dc5570a9e0e7439c90e904a2066ca3b853705910416a2e80bc81b7407c3269024815b02b43738cf10342) (ReplayFast.packedGroup 6 0x12c07dc1072a7a06d207cd34f0275033e06780e581b61ae40d59175035a403206dc0030141033e065801b082e024e04e80a0809b024c02640c3838a093407040b184c6061412084ed1e0d01b610d806d0431029e06180ce8147127407b407f84ae098c7a38f3104123c92036c0f901f609ea034c0e503c5006627284a700d2018c0368019068501b6272806302ee11d2031c095032a11ac232916b00c6046c0ce85930b3a18bc12f80da80d3129c08e800b09ca01a4235846500fa0d841924069823a002c04a84e5094e0d0c03386ad06c21a9c10e840d081601a405383430d5a05fc091807e803311c4232846f006a00cc10e86a700d21abc0bf8067023a14cc073812100320254032804f0e3a01b496f915101620b9417881230e621b0c1c380f10516036a036c09505a6085c5f6812308e211bc05180db0c9a01b2053d15125be0b4c0d7407f8a6600d4027807f01ce0484032803501e248141e5815d014e041431581690d7619ec15f91392472036a053c2af0341028e027807f8d860abc06d921103ad00fe073814d006606c403f80e7029a078c019803506861ab435781d3007e13ac823407f856a235a01fc0e7024205cc13a803f140e292c4fa856503160f041c794bb06fe290451680a3047201fc51c8a150672029a051ca4b0146287a035c06b1429074e7e68fd104b23f3a0e8cef904b63bda0e2cf0504fa3c1a017c4810906047c215802e83730abc0fe82ac836f16ac50a410980b2042440e9518834b097412690c0830b09041318f5e815b0f2c11a4027815a097401340ad9e7e096c7a140ab84b6385204fcf1704ba4122041c1c516cd006e00d824d015a40fa037c24d0155007604f81a4802b00d415782ad0bea007403780830066056c00180150355020e2fa834280df00d40c282ac803b17d40cb8083030d005611684910bf217cc247950926ce005400981ef28a5000e04e8417023204740dc809d082e06dc005803501ce04640a6848501aa1ccc02785d3082a4f74037817f003a00bca768075007244dc0e88fc521a6050c15787cf000628420e8d3672a3a512c15082ad06c906f60de814300062934336862903f5071631c8b34837b050c93b8003146906ee80a90130c92405a095c1950339027604e812b00ee02540dbc23701950276005946702620272095c119036e04ac161931e836f06dc0a8813e836f2b347fe81b7159a002c81641b780de2b348248217159a06dc0cb846f263e1c2c03a8fcd0492403a0bccdc3019a06ea039c1190a6e092c30e817909ed007600a801d0139000e03980028377077400141b18362000a0dccf4d000501e603c8002836f2f74001416b82d6000a03ec07d000504c60988002836708cc00140dd81ba000a0d3d15f00050676987800281cb039400141998372000a09fc13f0005065e0f98002832b0764001415982b2000a0c2c7ad0005050e0a1800282eb0a140014173a79a000a0afc3c90005047608e800282bb331c001415b8fce000a0abc55100050546aa98002829b48cc001413da75a000a09dd2e1000504ce9378002825748d40014125a446000a090d2090005046e8b18002823315ac001410f8ada000a083c56f0005040e258800281ef160c00140ef8b02000a074c57f0005039e2a9800281bf05fc005817c819f411c12090488187095c12d905281771dac37d409b8332000a04bd23f00050246001856b0309023e00185530be6033a041cc5700050206001853d070a14e4140406b867e292a033cfc909d640b2032c6e30005018e03b8fb0809b13b47f3404788f2055a008c01102f5010e0a5821704123fa2020c6b509b100d637380038006010a015c02b05224292014cff700522382016c6b9211200ae14880ad1e7d00a610482151e59009e12690a88043456c6544003804205cc01381251d9601ac00140278006020402386e506ae230c1e280f10082191413b8f94800700b4014802707ae1ba4001802b011e0f5c07b80210dd21b3c15381e3024a00cc1c7832d07b21e6487487390f2e1dfc1d782b303124404a3b8ecb0a9e37546a481c30e0219a433586250232043c05b803502b6024429181bd04561a1c09e4035823219ac33482b3071e0ebc0c487010fa6071434383668043008401a80030dd100d6012802102c2041c37480218042019401a803300c600ac7e38151011d00d6372804d04de019401a8221024a0084019835f0e6e437c3bf812b181e00ac12181510cea0652032c035044204940108033029e3f1c026854f116500d60108161008e020401a82711f8d008607b802100560584014804703d612e40618125011e515c3339359013500860318021007203dc1e1834d006a04940618065009a0fb41d080ef10c901960d3826f01be191413b90fa806b020437c4021806a00a40c58161078215a4a5b808f00ce01941018027029a0acc3a2874721c61a4c3c087970c620c3c1fe81e7005a01341e2829904460082040c6e721a6020a008c08102ea058a001c003008600a40308173007200cc0168399045e0e4419d80390175000e0218029033a000c0928039006600b413583df0f2e1e64871873921d2079492c8011177e3754880810d0cce025c08d40118e5e3b2c008407f874a041403f86c103a5031e83a8d48817f09341208f40814b3d0c13190ac813f098c12b809f1ea1)))) (q (q (ReplayFast.packedGroup 6 0x14009802b08ea0014050401380560054009402b8206028200ac4710141004e00a801300560a6c43a85f9079604ba015c46d034e14c400fc11d014100562e2849f08da1fbc03a829b0c22025a009c1cd011d00160068013002a040c002847500621baa002c0150206003402180130bae370c00a80050206183c02b4005802a05d400280150206003400985d70006066c02d8645003d00160098dc304a6175c8a2802b22a200540818005001a041401e82a523c20a740cd81cd007100f600985d7228a0054081800d007a010e001819a807b0f4c009800522a2370c0828015020600342388039846e00cc0b2808c8057005420580131b86454402d85d701ce040c0908005001a479c07880bd045a000c0cd81bf005605e40768039267a00f414a801f8c1e007a01ec06906aa06040d181a91a8100e611680e7094209a429f828b0bd2225ca81402b802a040c0098dc300060034149819a802b004c006802b1e4e00e402385cb25b2184c0168015008d00ae009802b0073454409b93668057004c006802b0072000c02385cb25b2184c00a829a8073003404b8003008d00ae01a82ad000600aa009c003002500a67fb8247042a3cfc2758f028027004c01480390dd60ba401e800d0d5a04fc0468032807b00d415682af0512188201cc013001a00a400e85c90c2617e435c807f04c900a6009800d020606ac35c81030b92184c2fc8015005100860a58021042e08447ce906c80430084021820909d6425a010d08309d63f7a009c00d0006066c081827f02c248ac78b90490d5e09cc0d2400d802600340108039007a2b3402886051951014601a8013007a1034566802100720034081805700a204fc95d403d802600840818195023500e62318111023500860098039001a008401a803c80a30abc7cb403d855e047403e91d0807300d40098021001a0abc01c807d023900e694a802e8043004c01080390bee1bd40284039804200340098103082e00e403b87ef0016027495d88df04be127408e40398042004c081805c80432b34006801308c6039c08180d3019a10342458021257632a2010c119298a109c096869a801b008401e935b002600e4566800d1e19015e073811f0dea54fa01ec021002600e4566800d0206057418e8f0c8043004c01c8021020600f4214805d001653e2028c103025500f600981030062039c08f85d1014500c607380308073040c07385f708c6172c08f8031890243140a981a68043004c081802100ee119401e94f88043004c081805d001a1034207908b228a39740ae401f823e18840f040138042007c0098f610035008600f801322ea00c496e93a90066030c01084ed04fa09347ab4031803e004c06d80cf00b9007e009941101ca007a017c6b90051007e0098d630255004ea2d801f005e17f402b8013006200e407384a100e64b6a01ccacd01aa122c8ba8dcd25b6046407381970a8100c62eb9367228a100a009d2d300264b6c08c8acd22ea00c40a881cf1b464da41939148806355c424292d300264b6c56691751b9a05ac20a8039226d00be00f8acd22ea00bc0188051275200cc010824d02aa08342098f2a80a345d45668dcd1e3e1244247848501ce04647b281ef07d606e475d836b01fa164c1b8816b0a8210540ef8f1f00b201440be835880a33c7c1d283531d7500c6017801f000a05442eb805b03c2188408f860102be00d44c38acd22ea0ab40dc80f501360ddc074848509aa05f40b38764805f007c01780310bae00fe8a2815c80632b348ba821b027e0142017cacd22ea0c7410d8623006212640178987275201b40588a5e805f098c56682411aaa122407384f1016204fc019401f959a007c247803e803f007c01781f480a34ea40588032805f00bc566917521161244028815100b607849b483270b4e038c95691490a5e261c0198d2921e209840be86a280a32b348ba8f96805f45d456685d71f2d007e00f859525b617f401c863e803f4b4c009801f25b604648ba8acd10ba105401780511e15015e2e781ec807f02fc052401d88ee007201ec00300b9008607084ed1ebe426c105908480330064001818302fa00f401f827f064e008401980570d62516c1a14057995210cc10e40218006060c1a7811300424fc201ec03d00ae04c40018183069e00cc35c8ca922b60a3202bc065000605f409a8183069e0d549b0936f22a24ec49e086f302ae44dc16b92bb006606ec004829f09da035a01ec00303060d3c1aa817d00c2046408993f122b632a49ca805721a60524260803c80c3000c0c1835502fa00cc0f18fc50d5e0d0c8b592bb0b264ec4174403f8006060c35c801a8033019400c803302620064019803f000605f408681830102046401a8113007a0d5400d84b5098212e41ff872d02e605241d48061037a283a01fc003030604640cb803c8033000c0c18007800e00d4195834f16ea2c545bc808b17f1000e01f809500c6000c8b680330206006446b4063807e01e4019834308d2018a01fc03f082e027496e403f800600cc0bb800300660d0c005817f007e000c01980ef01d20354065821d015612142a082ab098900fe0b0803e830b039c07b417381ce016424884851a8a09e2040c52b0102053204fc06f013d04de09b86dc80cf3f2403384ed252a1f1c1b0800882c70584050816282d302140db41238332) (ReplayFast.packedGroup 6 0x40406c90f108420f34322808316960cd481a40178002129c0c24015806a2d42009c019001600d4009801514ee2a3456a888108790056000800b023a09d40038013006a021400a8017175e153c1ce8ecb05820ed437f8b85173a07c40638623074a1e6405a8d990142135c0294017806a0a0c00b8159003708c467b40178002211c1c787970f3236dc39c84b920d2005a00ac001023a001c0098035160a2d44141803707223dec5a5879700be45d4948401380020a9c01a811d00ca2f145b38cfd0506211c0b88799022a1dec68a401180020042005c065001500464c381b48017298c01080d5003e004c0088133002a002c091801b01f206aa008c01107ae008406a83b5003e063c009885313ea091450f802313c60b0451c80271482444c05082ad02d203fc3228f44804f04a40e387990aca01c2011c011027a05b409b8a4114be07dc51c402180020494009401f8026004400f8a63140e27d40ac8a5f297600ea00fca630026004400f9105140e037451c401f93c6005602a81e28027004c000811d04622972009c001023a001c00189e2802300d4525400f8312008a002c0350285000601a8001020e0062001c003030500060108001000a003c00880e9159e001a008c1190a4a14bc3e38040801f0014000802102321494297800f25ba1f1c23483050281003e008801e800b0004010801f0232149429792952822118c26c86b700210006010801f00021fac02580268003004c00080050042007c08c800f00a607a44cd916b22da183c35d400f80260004002802100fa007c08c8033000e009c4cd82eb22d6183c65485051825001607483a71a8a008492b8127003e04e43f580110a5e1abca1d800521a6003c50a82af00f62d72000c0130042007c000925705de004403b81c88003004c010801f023200cc000816705de0042000c2c500fa046408392dd252a1f1c2348361246e00242ed86b5053e489403382f3292a076c8f380a90b6e22543fa87f32326191c0ea8001008a0132009c01f002600540a286b524490056009801f0052005435a8052802b008403b8015013100a600980210232051c8b5859f0b2619ea009c021003e046401980290056051c8b58fb122da10bc2c9859d0c1e1aec66c80e9093a13f400481ff0552004a015c021003e14942979253033e0dac0b3810b00ee003a014c021003e0514013c1190a62059c96e87c708d201dc3f781a6804303a4010801f023200cc01383430d5e1ab491284750396066c29280992062266c40e90d309320abc0eb4027823200cc1a186ad014d008608c803301d214bc1a186a70d5a4d64053401f823200cc0878aed020e2b541c88021003e0364958859f000a03445bc401f803e043c576811900662b541da8391004201f406483df0cfa1a143cb875f26020b748944021815e0d0a00fc10f15da041c07886450b861a8c7c2401d8cfa13b40af8032802f2efc1c88f7b0f2e438ca948033023236dc25f80051825004e357800909da3f3a005c1070025001e00580070d72027a003c017000e00741098004803b00cc1308a9a800f005c4c3803300ca10b42cf80050276001a00bc6b90d5e04fc00e835501de035401a84170126046400b9249003e006c242873302fa1cb40a4401f8286285200ec13f0d5e105c04986b9002e006c07784170126124454d811909f2057c0848166802f046411380048017002c0504015802e01240d94013831a12446a292ed074e0aac062400d82c20282002c013001a0014081819b003a172401a80e70c1e005400f80570d5a1ae40a6900d001200cc99e828e803f066c00e82af1b8600ba00ac005002a04c40194015801a00d400280130206066c00e86b90dd6005400f86210c8a0a240cd801d005200e45b49150803f0abc6e18028802b05d4002c035000a005400f80650042278c525806b14c627d41da8bd314ba02441414021801a004c00f86ad000a00d400a8609010e008415384fb04ea00cc3b58f13049e2b5453b8881071e06240b780c70c4e18942a780c903e202dc33f84ef05ee1e5a010c283001a08dc00fc013001a01bc0138087001a00140098035002a066c023848f0922008400f84851aaa354c7ad816b006609842748ad523620a9a013c00513c600d406a800d000a004c00a819b008e123c2488021003e12140448d3502d60a0a010c2af004d007e023819b02a23aec1d2801f010e09fc78b401f828a10d413f81d104ba3efa00ac013001a005401a801f004d005601a800d0d5a00540488033003e023200ac035003e004c00a800d0042184c2e481aa804317e401685f902a200ba00ac035002a007e86982ae802b004c006819080270054002801f0026003401092c5014200ac23a840b01ce03dc8f7803300620ac4351948c806314145df814f043a07047e74021803e00343568186803f0464002801e8027001401580e7029a004c00ac0050056039c0904013800a187c0028013014200ac0108015006200f424f8293055d00f607392bd014500c600280150026028401582a3078a065408d819d00924ddc2e2857b01664acc1d181f901d608fa010c00d002600c4002802b014211d40e592b3081a00cc0108da7007d00c60028031005604fa018c033001a0a32009c013009e0034002802b01424acc3f6840d0536073409f8033011a02b4a564013801a)) (q (ReplayFast.packedGroup 3 0xe34657401f80020474356801f05fe06d200fc001023a027c065804f01f50066000811d000e000a00bc00b010a000c56a400f871e07c43cc87390f2e437c00b8dd5021a003c06f8018801f0004005838f03e21e648749477220216e439c8d49016e02e42a7879d0e460ed40c487970386437ca1283cd006643c42b291b10cfe036436a85e5020218cc007858901e61e3425b85228033002c00090e928ee188c88086670e7237540868edd076a006405d8aa5023a1dec003839315ce2b0c184948325f2105200cc001023a375408680070142014a00ac00b00021b3c0098017002a544408e879d000e1c8c0018a77010a) (q (ReplayFast.packedGroup 2 0x1e5c4ac80c121be2b9c00e8d9a80070004004811d000e003400182a6801b002c0038085001a05ea004c001002a004c01a800f023a001c00b801915aa007c0048011003600cc05081928037056c00d4011800200d408e800701ce03dc008942519a6008433386bb269e06d2010c54f006a515c08b810d022a) (ReplayFast.packedGroup 1 0x1800b0002009400290d3023a00240058085000e00140b180a11589002601a82a7151a2b541e09511154a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31876 : (runProg 6 (evenMask 217) (s31876,get4 s31876 0) p31876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h56 h62 h72 h75 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R (R Z7405 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z984 u84 84),(R Z4771 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1733 u38 38),(R (R (R Z5365 u39 39) u84 84) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2615 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,(R (R Z4089 u39 39) u103 103),Z7529,Z141⟩,⟨Z1175,Z4922,Z1175,Z1175⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5525,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z3012,(R Z6472 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z5061,Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z5733,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3329,(R Z6766 u75 75),Z3329,Z3329⟩⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z4515,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,⟨(R u93 Z1496 93),Z5209,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 Z2475 128),(R (R Z6110 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3575,(R (R Z7074 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z26 65)⟩,⟨(R Z1015 u24 24),(R Z4806 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1789,(R Z5407 u84 84),Z1789,Z1789⟩,⟨Z2731,(R (R Z6328 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4132,(R Z7637 u24 24),(R (R Z192 u72 72) u84 84)⟩,⟨Z1200,Z4953,Z1200,Z1200⟩,⟨(R u102 Z1974 102),Z5576,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z3038,Z6528,Z3038,Z3038⟩⟩,⟨⟨Z486,(R (R Z4339 u39 39) u103 103),Z486,Z486⟩,⟨Z1408,Z5091,Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z5846,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3393,(R Z6794 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4622 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),Z5242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3975 u72 72),(R (R Z7449 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1114,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1114,Z1114⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨(R Z2835 u120 120),Z6364,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),Z4194,Z7785,(R Z269 u38 38)⟩,⟨(R u93 Z1299 93),Z4981,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6586,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,Z4402,Z506,Z506⟩,⟨(R Z1437 u60 60),(R (R Z5119 u39 39) u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2328 109),(R Z5982 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R Z6821 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),Z6216,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3668,Z7280,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4027 u72 72),(R (R Z7481 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1140,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1845,(R (R Z5483 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2934 113),Z6414,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,Z4230,Z314,Z314⟩,⟨Z1335,Z5014,Z1335,Z1335⟩,⟨Z2187,(R (R Z5681 u39 39) u103 103),Z2187,Z2187⟩,⟨Z3263,Z6694,Z3263,Z3263⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨(R u29 Z1474 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z6034,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3512,(R (R Z6886 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z932 u84 84),(R Z4741 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5333 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6256 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3763,(R Z7318 u75 75),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3843,(R (R Z7409 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z991,(R Z4777 u72 72),Z991,Z991⟩,⟨(R Z1737 u38 38),(R (R (R Z5374 u39 39) u84 84) u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2628,(R (R Z6306 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z161,Z4094,(R Z7568 u24 24),Z161⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨(R u102 Z1956 102),Z5532,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z3020 u60 60),(R Z6484 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4292 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,Z5067,Z1374,Z1374⟩,⟨(R u44 Z2249 44),(R (R Z5762 u39 39) u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3339,(R (R Z6779 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u49 Z2494 49),(R Z6124 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3586,Z7082,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z4814 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1801,Z5421,Z1801,Z1801⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6334 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4146,(R Z7654 u24 24),(R u1 Z207 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4960,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2047 56),Z5591,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3080 124),Z6548,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z492,Z4344,Z492,Z492⟩,⟨(R Z1412 u75 75),Z5096,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2315 109),Z5958,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,Z6801,Z3412,Z3412⟩⟩,⟨⟨Z741,(R (R Z4627 u39 39) u103 103),Z741,Z741⟩,⟨(R u93 Z1534 93),Z5253,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R (R Z7194 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3998 u72 72),(R (R Z7455 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R Z4849 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨(R u56 Z2841 56),Z6384,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z281,Z4203,Z281,Z281⟩,⟨Z1311,Z4991,Z1311,Z1311⟩,⟨(R u44 Z2150 44),Z5633,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6596,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,Z4426,Z510,Z510⟩,⟨(R u124 Z1443 124),Z5127,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),Z5990,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z6831,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4690,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),Z6224,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3726,(R (R (R Z7296 u16 16) u75 75) u80 80),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4048 u72 72),(R Z7489 u24 24),(R u1 Z100 1)⟩,⟨Z1145,(R Z4897 u72 72),Z1145,Z1145⟩,⟨Z1851,Z5493,Z1851,Z1851⟩,⟨(R u62 Z2953 62),Z6432,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z343,Z4250,Z343,Z343⟩,⟨Z1345,(R (R Z5030 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u44 Z2197 44),Z5692,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),Z6725,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z573,(R (R Z4482 u39 39) u103 103),Z573,Z573⟩,⟨(R u93 Z1484 93),Z5173,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R Z6056 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,(R (R Z6935 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z941,(R Z4746 u72 72),Z941,Z941⟩,⟨(R u128 Z1647 128),(R Z5341 u84 84),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2588 49),(R Z6272 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3769,(R Z7326 u75 75),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R (R Z7415 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z998,(R (R Z4788 u72 72) u84 84),Z998,Z998⟩,⟨(R u102 Z1755 102),(R Z5381 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2668 124),(R (R Z6312 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z166,Z4102,Z7580,Z166⟩,⟨Z1190,Z4932,Z1190,Z1190⟩,⟨(R u102 Z1963 102),Z5541,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z3028 124),Z6498,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z466,(R Z4311 u84 84),Z466,Z466⟩,⟨Z1382,(R Z5076 u84 84),Z1382,Z1382⟩,⟨(R u44 Z2257 44),(R (R Z5817 u39 39) u103 103),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,(R (R Z6783 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4552,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5227 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),Z6146,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,(R Z7107 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7438 u16 16) u80 80),Z35⟩,⟨(R u93 Z1077 93),(R Z4821 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2787,(R (R Z6342 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4162,(R Z7663 u24 24),(R u65 Z233 65)⟩,⟨Z1254,Z4967,Z1254,Z1254⟩,⟨(R u102 Z2067 102),Z5601,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3087 124),Z6558,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z498,Z4350,Z498,Z498⟩,⟨Z1416,Z5104,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z5968 u75 75),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,Z6809,Z3427,Z3427⟩⟩,⟨⟨Z750,(R (R Z4646 u39 39) u103 103),Z750,Z750⟩,⟨(R u29 Z1555 29),Z5261,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R Z6188 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,Z7205,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4011 u72 72),(R (R Z7459 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1125,(R Z4858 u72 72),Z1125,Z1125⟩,⟨(R u44 Z1832 44),Z5459,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6392,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),Z4215,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2161,Z5646,Z2161,Z2161⟩,⟨(R (R Z3233 u61 61) u64 64),Z6660,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4438 u39 39) u103 103),Z522,Z522⟩,⟨Z1451,(R (R Z5140 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z6000,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,Z6839,Z3495,Z3495⟩⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨(R u93 Z1593 93),Z5306,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R Z6238 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3735,(R (R (R Z7301 u16 16) u75 75) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,Z7496,(R u1 Z104 1)⟩,⟨Z1160,Z4908,Z1160,Z1160⟩,⟨Z1860,Z5509,Z1860,Z1860⟩,⟨(R u124 Z2975 124),Z6444,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4258 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,Z5037,Z1350,Z1350⟩,⟨Z2229,(R (R Z5709 u39 39) u103 103),Z2229,Z2229⟩,⟨Z3320,(R Z6736 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R u44 Z580 44),Z4488,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),Z5186,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3536,Z6955,Z3536,Z3536⟩⟩,⟨⟨Z954,(R Z4755 u72 72),Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5346 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2600,(R Z6282 u75 75),Z2600,Z2600⟩,⟨Z3787,(R Z7347 u75 75),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R (R Z7421 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4794 u72 72) u84 84),Z1005,Z1005⟩,⟨Z1773,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1773,Z1773⟩,⟨(R u113 Z2708 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4119,Z7606,(R (R Z188 u72 72) u84 84)⟩,⟨Z1196,(R Z4942 u84 84),Z1196,Z1196⟩,⟨(R u102 Z1969 102),(R (R Z5561 u39 39) u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3032 124),Z6516,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z476,Z4320,Z476,Z476⟩,⟨Z1388,(R Z5087 u84 84),Z1388,Z1388⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z5827 u39 39) u103 103),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3375,(R (R Z6788 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z694 u16 16),Z4563,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z5234,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z6158,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R (R (R Z7173 u16 16) u75 75) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R (R Z7442 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1095,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1095,Z1095⟩,⟨(R u44 Z1820 44),(R (R Z5435 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2796 56),(R Z6356 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z258,Z4170,Z7699,Z258⟩,⟨(R u93 Z1286 93),Z4973,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z5610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6572,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z502,(R (R Z4390 u39 39) u103 103),Z502,Z502⟩,⟨Z1424,Z5109,Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z5974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z6816,Z3452,Z3452⟩⟩,⟨⟨(R Z774 u80 80),Z4650,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z5271,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z6196,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7466 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1134,(R Z4863 u72 72),Z1134,Z1134⟩,⟨(R u44 Z1836 44),Z5468,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2913 49),Z6406,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z300,Z4226,Z300,Z300⟩,⟨Z1328,Z5006,Z1328,Z1328⟩,⟨(R Z2183 u108 108),Z5666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3243 128),Z6676,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z531,Z4446,Z531,Z531⟩,⟨(R Z1460 u84 84),(R (R Z5149 u39 39) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2362 109),Z6016,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,Z6848,Z3501,Z3501⟩⟩,⟨⟨Z926,(R Z4736 u72 72),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5322 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2574,(R (R Z6248 u24 24) u75 75),Z2574,Z2574⟩,⟨Z3758,(R Z7307 u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,Z7516,(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),Z4914,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),Z5520,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6458 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z357,(R Z4274 u84 84),Z357,Z357⟩,⟨Z1356,Z5050,Z1356,Z1356⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z5726 u39 39) u103 103),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3325,Z6758,Z3325,Z3325⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨(R u93 Z1492 93),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3559,(R (R Z7069 u16 16) u80 80),Z3559,Z3559⟩⟩,⟨⟨Z962,(R Z4767 u72 72),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3799,(R (R Z7400 u16 16) u80 80),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R (R Z7406 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z985 u84 84),(R Z4772 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1734 u38 38),(R Z5366 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2616 113),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z158,(R (R Z4090 u39 39) u103 103),Z7533,Z158⟩,⟨Z1177,Z4923,Z1177,Z1177⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5526,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z3017,(R Z6476 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4286 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1368,Z5063,Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z5737,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3331,(R (R Z6767 u24 24) u75 75),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R Z4522 u39 39) u103 103),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6112 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3581,(R (R Z7076 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z27 65)⟩,⟨Z1042,(R Z4808 u72 72),Z1042,Z1042⟩,⟨(R Z1791 u39 39),(R Z5411 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2734,(R (R Z6330 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4134,(R Z7641 u24 24),(R (R Z193 u72 72) u84 84)⟩,⟨Z1229,Z4955,Z1229,Z1229⟩,⟨(R u102 Z1975 102),Z5580,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3044,Z6536,Z3044,Z3044⟩⟩,⟨⟨Z488,Z4341,Z488,Z488⟩,⟨(R Z1409 u75 75),Z5092,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5856,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3395,Z6795,Z3395,Z3395⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4623 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5246,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,(R (R Z7191 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u72 72),(R (R Z7450 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R Z4842 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z5443,Z1825,Z1825⟩,⟨(R (R Z2836 u103 103) u120 120),Z6366,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4196,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1304,(R (R Z4983 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z3175 62),Z6588,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z507,Z4404,Z507,Z507⟩,⟨(R Z1439 u60 60),Z5120,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2329,(R Z5984 u24 24),Z2329,Z2329⟩,⟨Z3460,(R Z6823 u24 24),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4670,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6218,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3670,(R (R (R Z7293 u16 16) u75 75) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u72 72),(R (R Z7483 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1142,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1142,Z1142⟩,⟨Z1847,(R (R Z5487 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2939 113),Z6416,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,Z4231,Z317,Z317⟩,⟨Z1336,Z5016,Z1336,Z1336⟩,⟨(R Z2188 u108 108),(R (R Z5682 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6696,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z567,Z4466,Z567,Z567⟩,⟨(R u29 Z1475 29),(R (R Z5166 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3517,Z6907,Z3517,Z3517⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4743 u39 39) u72 72) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5334 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6258 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3764,(R (R Z7320 u24 24) u75 75),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3845,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u1 Z11 1)⟩,⟨Z992,(R Z4779 u72 72),Z992,Z992⟩,⟨(R u102 Z1749 102),(R Z5375 u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u56 Z2647 56),(R (R Z6308 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z163,Z4095,(R Z7572 u24 24),Z163⟩,⟨Z1182,Z4927,Z1182,Z1182⟩,⟨(R u102 Z1957 102),(R (R Z5534 u39 39) u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3021 u60 60),(R Z6488 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z455 u75 75),(R Z4294 u84 84),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1375,Z5068,Z1375,Z1375⟩,⟨(R u44 Z2251 44),(R (R Z5763 u39 39) u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R (R Z6780 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4527,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5217,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z6126,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3589,Z7089,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R Z7434 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1065,(R Z4816 u72 72),Z1065,Z1065⟩,⟨Z1811,(R (R Z5423 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u102 Z2770 102),(R (R Z6336 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4158 u39 39) u103 103),(R Z7658 u24 24),(R u65 Z221 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4961,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,⟨(R u124 Z3082 124),Z6552,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z495,Z4345,Z495,Z495⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z5962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,Z6804,Z3413,Z3413⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4628 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1552 u126 126),Z5257,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2518 113),Z6184,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,(R (R Z7197 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u72 72),(R (R Z7456 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4851 u39 39) u72 72) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1829 44),(R (R Z5456 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2843 56),Z6386,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u102 Z282 102),Z4205,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1315,(R (R Z4994 u39 39) u103 103),Z1315,Z1315⟩,⟨(R u44 Z2151 44),Z5637,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6606,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z511,Z4427,Z511,Z511⟩,⟨Z1445,(R (R Z5130 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5992,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3467,Z6833,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4691,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5297,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6226,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3729,(R (R (R Z7297 u16 16) u75 75) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4050,Z7490,(R u1 Z101 1)⟩,⟨Z1146,Z4904,Z1146,Z1146⟩,⟨Z1854,Z5494,Z1854,Z1854⟩,⟨(R u62 Z2964 62),Z6434,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z347 u72 72),Z4251,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R (R Z5031 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z5693,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3317,(R (R Z6733 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4483 u39 39) u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1485 93),Z5177,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,(R (R Z6937 u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z943,(R Z4750 u72 72),Z943,Z943⟩,⟨(R u128 Z1650 128),(R Z5342 u84 84),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2589 49),(R Z6276 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3771,(R (R Z7332 u24 24) u75 75),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3852,(R (R Z7417 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z999,(R (R Z4789 u72 72) u84 84),Z999,Z999⟩,⟨(R u102 Z1756 102),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6313 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z167,Z4103,Z7582,Z167⟩,⟨Z1193,Z4936,Z1193,Z1193⟩,⟨(R u102 Z1964 102),(R (R Z5543 u39 39) u103 103),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u124 Z3029 124),Z6500,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z471,(R Z4312 u84 84),Z471,Z471⟩,⟨Z1383,(R Z5077 u84 84),Z1383,Z1383⟩,⟨(R u44 Z2260 44),(R (R Z5818 u39 39) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3359,(R (R Z6784 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4559 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5228,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6152,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,(R Z7112 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z7439 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R Z4825 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5430,Z1815,Z1815⟩,⟨(R u56 Z2789 56),(R (R Z6344 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z244,Z4164,(R Z7673 u24 24),Z244⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5603,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6560,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨Z1418,Z5105,Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R (R Z5969 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,Z6810,Z3430,Z3430⟩⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R (R Z4647 u39 39) u103 103),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R u29 Z1556 29),Z5263,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6190,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,Z7209,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4017 u39 39) u72 72) u103 103),(R (R Z7462 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1127,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z5463,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6394,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4222 u39 39) u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1322,Z5002,Z1322,Z1322⟩,⟨Z2171,(R (R Z5655 u39 39) u103 103),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),Z6664,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4439 u39 39) u103 103),Z524,Z524⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6006,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3496,Z6840,Z3496,Z3496⟩⟩,⟨⟨Z906,(R Z4733 u72 72),Z906,Z906⟩,⟨(R u93 Z1594 93),(R Z5314 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R Z6240 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3739,(R (R (R Z7303 u16 16) u75 75) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R Z7501 u24 24),(R u65 Z115 65)⟩,⟨Z1164,Z4910,Z1164,Z1164⟩,⟨Z1863,(R (R Z5513 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u124 Z2976 124),(R Z6450 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4262 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,Z5041,Z1353,Z1353⟩,⟨Z2232,Z5710,Z2232,Z2232⟩,⟨Z3321,Z6742,Z3321,Z3321⟩⟩,⟨⟨(R u44 Z581 44),Z4490,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),(R Z5194 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6086,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3538,(R (R (R Z7053 u16 16) u75 75) u80 80),Z3538,Z3538⟩⟩,⟨⟨Z955,(R Z4756 u72 72),Z955,Z955⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6284 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3793,(R Z7349 u75 75),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u65 Z23 65)⟩,⟨Z1009,(R (R Z4798 u72 72) u84 84),Z1009,Z1009⟩,⟨(R Z1786 u39 39),(R Z5398 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2714 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4124,Z7621,(R Z189 u72 72)⟩,⟨Z1197,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1197,Z1197⟩,⟨(R u102 Z1971 102),(R (R Z5565 u39 39) u103 103),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z3033 124),Z6518,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z478,Z4322,Z478,Z478⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5831 u39 39) u103 103),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3380,(R (R Z6789 u16 16) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R Z695 u16 16),Z4572,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5237,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),Z6162,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,(R Z7174 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R (R Z7444 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1101,(R Z4831 u72 72),Z1101,Z1101⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨Z2828,Z6358,Z2828,Z2828⟩⟩,⟨⟨Z259,Z4172,Z7733,Z259⟩,⟨(R u93 Z1287 93),Z4974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z5611,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6578,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z503,(R (R Z4391 u39 39) u103 103),Z503,Z503⟩,⟨Z1425,Z5110,Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z5976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R Z6818 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R Z776 u75 75),Z4651,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1566 29),Z5272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),Z6200,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,(R Z7227 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4021 u72 72),(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1135,(R Z4867 u72 72),Z1135,Z1135⟩,⟨Z1837,Z5472,Z1837,Z1837⟩,⟨(R u113 Z2921 113),Z6408,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z302,Z4227,Z302,Z302⟩,⟨Z1329,Z5007,Z1329,Z1329⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 Z3244 128),Z6680,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z532,Z4447,Z532,Z532⟩,⟨(R u29 Z1468 29),Z5150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6020,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3503,Z6850,Z3503,Z3503⟩⟩,⟨⟨Z927,(R Z4738 u72 72),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5327 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2575,(R Z6250 u75 75),Z2575,Z2575⟩,⟨Z3759,(R Z7309 u75 75),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,Z7517,(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),Z4916,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1869 u108 108),Z5521,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2997 u126 126),(R Z6460 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z360,(R Z4275 u84 84),Z360,Z360⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z5727 u39 39) u103 103),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),Z4510,(R (R Z612 u75 75) u80 80),(R (R Z612 u75 75) u80 80)⟩,⟨(R u93 Z1493 93),(R Z5203 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2440 44),Z6102,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3564,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z979,(R (R Z4768 u72 72) u84 84),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3800,(R (R Z7401 u16 16) u80 80),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R Z7407 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z986 u84 84),(R Z4774 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1735 u38 38),(R Z5368 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2617 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z159,(R (R Z4091 u39 39) u103 103),Z7555,Z159⟩,⟨Z1179,Z4924,Z1179,Z1179⟩,⟨(R u102 Z1951 102),Z5527,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3018,(R Z6477 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5065 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z5738,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3335,(R Z6769 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4523 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3582,(R (R Z7078 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4812 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5418,Z1799,Z1799⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4140,(R Z7643 u24 24),(R u1 Z195 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4958 u39 39) u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u102 Z1976 102),Z5588,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z3051,Z6540,Z3051,Z3051⟩⟩,⟨⟨Z489,Z4342,Z489,Z489⟩,⟨(R Z1410 u75 75),(R (R Z5094 u39 39) u103 103),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u109 Z2313 109),Z5954,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3397,Z6797,Z3397,Z3397⟩⟩,⟨⟨Z722,(R (R Z4624 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1531 93),Z5247,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,(R (R Z7192 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3983 u72 72),(R (R Z7451 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R Z4844 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1826 44),(R (R Z5446 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6368,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z4198,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨Z2133,(R (R Z5631 u39 39) u103 103),Z2133,Z2133⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6592,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,Z4420,Z508,Z508⟩,⟨Z1440,Z5122,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z5986,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R Z6825 u24 24),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4671,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3710,(R (R (R Z7294 u16 16) u75 75) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u72 72),(R (R Z7484 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1143,(R Z4884 u72 72),Z1143,Z1143⟩,⟨Z1848,Z5488,Z1848,Z1848⟩,⟨Z2942,Z6426,Z2942,Z2942⟩⟩,⟨⟨(R Z323 u39 39),Z4233,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z5020,Z1341,Z1341⟩,⟨Z2189,(R (R Z5686 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6704,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z568,Z4467,Z568,Z568⟩,⟨(R u29 Z1477 29),(R (R Z5167 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6046,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3521,(R (R Z6932 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z934,(R Z4744 u72 72),Z934,Z934⟩,⟨Z1637,(R Z5335 u84 84),Z1637,Z1637⟩,⟨(R u49 Z2586 49),(R Z6260 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3765,(R Z7321 u75 75),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3847,(R (R Z7412 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z993,(R Z4783 u72 72),Z993,Z993⟩,⟨(R u102 Z1750 102),(R Z5376 u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2652 u60 60),(R (R Z6309 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z164,Z4099,(R Z7576 u24 24),Z164⟩,⟨Z1183,(R (R Z4929 u39 39) u103 103),Z1183,Z1183⟩,⟨(R u102 Z1961 102),Z5535,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z3023 u60 60),Z6494,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z459,(R Z4296 u84 84),Z459,Z459⟩,⟨Z1380,Z5072,Z1380,Z1380⟩,⟨(R u44 Z2253 44),(R (R Z5767 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3352,(R (R (R Z6781 u16 16) u24 24) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4531,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5221,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3591,(R Z7095 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R (R Z7435 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5424,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u102 Z2779 102),(R (R Z6340 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4159 u39 39) u103 103),(R Z7661 u24 24),(R u65 Z226 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4965,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2049 56),Z5593,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6554,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z496,Z4346,Z496,Z496⟩,⟨Z1414,Z5101,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z5964,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z6806 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4631 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z6185 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R (R Z7199 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4007 u72 72),(R (R Z7457 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1122,(R Z4852 u72 72),Z1122,Z1122⟩,⟨Z1830,Z5457,Z1830,Z1830⟩,⟨(R u56 Z2846 56),Z6388,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u102 Z283 102),Z4206,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1316,Z4995,Z1316,Z1316⟩,⟨(R u44 Z2152 44),Z5638,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6656,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z518,Z4430,Z518,Z518⟩,⟨(R u124 Z1446 124),Z5131,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),Z5994,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,Z6834,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6234 u16 16) u75 75) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3732,(R (R (R Z7298 u16 16) u75 75) u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,Z7492,(R u1 Z102 1)⟩,⟨Z1147,(R Z4905 u84 84),Z1147,Z1147⟩,⟨Z1856,Z5498,Z1856,Z1856⟩,⟨(R u62 Z2965 62),Z6436,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4254 u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R (R Z5035 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u44 Z2199 44),Z5697,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3318,Z6734,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z575 44),Z4486,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z6062,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3530,(R (R Z6938 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z944,(R Z4751 u72 72),Z944,Z944⟩,⟨(R Z1653 u80 80),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),(R Z6278 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3773,(R (R Z7334 u24 24) u75 75),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R Z7418 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z1003,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z1003,Z1003⟩,⟨Z1762,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2682 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,Z4104,Z7583,Z176⟩,⟨Z1194,(R Z4937 u84 84),Z1194,Z1194⟩,⟨(R u102 Z1966 102),(R (R Z5559 u39 39) u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z3030 124),Z6510,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z472,Z4313,Z472,Z472⟩,⟨Z1384,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1384,Z1384⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5822 u39 39) u103 103),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3372,(R (R Z6785 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z671,(R (R Z4560 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),Z6154,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,(R Z7114 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R (R Z7440 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4827 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5432,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2792 56),Z6350,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z247,Z4165,(R Z7674 u24 24),Z247⟩,⟨Z1278,(R (R Z4971 u39 39) u103 103),Z1278,Z1278⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6562,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z500,Z4366,Z500,Z500⟩,⟨Z1419,(R (R Z5107 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u109 Z2321 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z6812,Z3433,Z3433⟩⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R (R Z4648 u39 39) u103 103),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨(R u29 Z1557 29),Z5267,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z6192,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,Z7212,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7464 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1132,(R Z4861 u72 72),Z1132,Z1132⟩,⟨Z1834,(R (R Z5465 u39 39) u103 103),Z1834,Z1834⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6402 u24 24),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4223 u39 39) u103 103),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1323,(R (R Z5004 u39 39) u103 103),Z1323,Z1323⟩,⟨Z2180,Z5658,Z2180,Z2180⟩,⟨(R (R Z3235 u61 61) u64 64),Z6666,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z525,Z4442,Z525,Z525⟩,⟨(R u124 Z1455 124),Z5143,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6008,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,Z6842,Z3498,Z3498⟩⟩,⟨⟨Z907,(R Z4734 u72 72),Z907,Z907⟩,⟨(R u93 Z1595 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R Z6242 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3741,(R (R (R Z7304 u16 16) u75 75) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R Z7506 u24 24),(R u65 Z117 65)⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z5514,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2986 124),(R Z6452 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4263 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,Z5042,Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z5711,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3323,(R (R Z6749 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z585 44),Z4492,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),(R Z5197 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z6090,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3540,(R (R Z7056 u24 24) u75 75),Z3540,Z3540⟩⟩,⟨⟨Z959,(R (R (R Z4760 u39 39) u72 72) u103 103),Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6286 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3794,(R (R Z7398 u16 16) u80 80),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u65 Z24 65)⟩,⟨(R Z1010 u24 24),(R Z4799 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1787 u39 39),(R Z5402 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z6325 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4128 u84 84),(R Z7633 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1198,(R Z4947 u84 84),Z1198,Z1198⟩,⟨(R u102 Z1972 102),Z5567,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z3034 124),Z6520,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z481,Z4327,Z481,Z481⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5838,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R (R Z6791 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z718 u80 80),Z4587,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5239 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R Z6170 u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R (R Z7188 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R (R Z7445 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1102,(R Z4833 u72 72),Z1102,Z1102⟩,⟨Z1822,Z5437,Z1822,Z1822⟩,⟨Z2831,Z6360,Z2831,Z2831⟩⟩,⟨⟨Z261,Z4188,Z7742,Z261⟩,⟨(R u93 Z1292 93),Z4978,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z5612,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6580,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z504,Z4396,Z504,Z504⟩,⟨Z1427,Z5114,Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R Z6819 u24 24),Z3455,Z3455⟩⟩,⟨⟨Z830,Z4652,Z830,Z830⟩,⟨(R u29 Z1567 29),Z5276,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z6210,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3656,Z7245,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,(R Z4024 u72 72),(R (R Z7477 u16 16) u80 80),Z88⟩,⟨Z1136,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1136,Z1136⟩,⟨(R u44 Z1838 44),(R (R Z5481 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2928 113),Z6410,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z305,Z4228,Z305,Z305⟩,⟨Z1330,Z5011,Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z5671,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 Z3245 128),Z6690,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z536,Z4448,Z536,Z536⟩,⟨(R u29 Z1470 29),Z5152,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨Z3505,Z6857,Z3505,Z3505⟩⟩,⟨⟨(R Z930 u84 84),(R Z4739 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5330 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6252 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3761,(R Z7310 u75 75),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,Z7520,(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),Z4920,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1870 u108 108),Z5522,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2999,(R Z6464 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z366,(R (R (R Z4282 u39 39) u84 84) u103 103),Z366,Z366⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z5731 u39 39) u103 103),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3327,(R (R (R Z6764 u16 16) u75 75) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z4511,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R Z5207 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6106 u75 75),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3566,(R (R Z7071 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z980,(R Z4769 u72 72),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3823,(R (R Z7402 u16 16) u80 80),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R (R Z7408 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z988,(R (R (R Z4776 u39 39) u72 72) u103 103),Z988,Z988⟩,⟨Z1736,(R Z5372 u84 84),Z1736,Z1736⟩,⟨Z2626,(R (R (R Z6304 u16 16) u24 24) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z160,(R (R Z4092 u39 39) u103 103),(R Z7567 u24 24),Z160⟩,⟨Z1180,Z4925,Z1180,Z1180⟩,⟨(R u102 Z1954 102),Z5531,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3019,(R Z6480 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z440 65),(R Z4291 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5066,Z1370,Z1370⟩,⟨(R u44 Z2247 44),(R (R Z5761 u39 39) u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3337,(R Z6773 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z618,(R (R Z4524 u39 39) u103 103),Z618,Z618⟩,⟨(R u93 Z1499 93),Z5215,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R Z6122 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3585,(R (R Z7080 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),(R Z4813 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1800,Z5419,Z1800,Z1800⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z6333 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4144,(R Z7652 u24 24),(R u1 Z200 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4959,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2030,(R (R Z5590 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6546,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z491,Z4343,Z491,Z491⟩,⟨(R Z1411 u75 75),Z5095,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u109 Z2314 109),Z5956,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3399,Z6800,Z3399,Z3399⟩⟩,⟨⟨Z724,(R (R Z4625 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1532 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),Z6178,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R (R Z7193 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z61,(R Z3984 u72 72),(R (R Z7453 u16 16) u80 80),Z61⟩,⟨(R Z1118 u24 24),(R Z4848 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1827 44),Z5447,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6378,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z273 u38 38),Z4202,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1309,Z4986,Z1309,Z1309⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6594,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,Z4422,Z509,Z509⟩,⟨Z1442,Z5126,Z1442,Z1442⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5988,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3463,Z6830,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),Z6222,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3725,(R (R (R (R Z7295 u16 16) u24 24) u75 75) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4046 u72 72),(R (R Z7486 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1144,(R Z4888 u72 72),Z1144,Z1144⟩,⟨Z1850,Z5489,Z1850,Z1850⟩,⟨Z2946,Z6428,Z2946,Z2946⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨Z1344,(R (R Z5029 u39 39) u103 103),Z1344,Z1344⟩,⟨(R u44 Z2193 44),Z5688,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6716 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u44 Z569 44),Z4475,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5171 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),(R Z6054 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3524,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z936,(R Z4745 u72 72),Z936,Z936⟩,⟨(R u128 Z1641 128),(R Z5340 u84 84),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2587 49),(R Z6270 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3767,(R Z7322 u75 75),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3848,(R (R Z7414 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z997,(R (R Z4784 u72 72) u84 84),Z997,Z997⟩,⟨(R u102 Z1751 102),(R Z5377 u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u124 Z2662 124),(R (R Z6310 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z165,Z4101,Z7579,Z165⟩,⟨Z1184,Z4930,Z1184,Z1184⟩,⟨(R u102 Z1962 102),Z5537,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z3026 124),Z6496,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z465,(R Z4310 u84 84),Z465,Z465⟩,⟨Z1381,(R Z5074 u84 84),Z1381,Z1381⟩,⟨(R u44 Z2255 44),Z5768,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3355,(R (R Z6782 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4551,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5223,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),Z6134,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3594,Z7101,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7436 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z4819 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5425,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6341 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4160 u39 39) u103 103),(R Z7662 u24 24),(R u65 Z232 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4966,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2050 56),(R (R Z5600 u39 39) u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6556,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z497,Z4348,Z497,Z497⟩,⟨Z1415,Z5103,Z1415,Z1415⟩,⟨(R u109 Z2318 109),(R Z5966 u75 75),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4632 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R Z6186 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R (R Z7200 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4009 u72 72),(R (R Z7458 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1124,(R Z4854 u72 72),Z1124,Z1124⟩,⟨Z1831,Z5458,Z1831,Z1831⟩,⟨(R u56 Z2852 56),Z6390,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨Z1317,Z4996,Z1317,Z1317⟩,⟨Z2156,Z5642,Z2156,Z2156⟩,⟨Z3211,Z6658,Z3211,Z3211⟩⟩,⟨⟨Z519,Z4431,Z519,Z519⟩,⟨(R u124 Z1449 124),Z5133,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5996,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,Z6837,Z3493,Z3493⟩⟩,⟨⟨Z883,Z4706,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z6236 u16 16) u75 75) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3733,(R (R (R Z7299 u16 16) u75 75) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,Z7495,(R u1 Z103 1)⟩,⟨Z1148,Z4906,Z1148,Z1148⟩,⟨Z1857,Z5502,Z1857,Z1857⟩,⟨(R Z2970 u60 60),Z6440,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4256 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,Z5036,Z1349,Z1349⟩,⟨Z2203,Z5701,Z2203,Z2203⟩,⟨Z3319,Z6735,Z3319,Z3319⟩⟩,⟨⟨Z579,Z4487,Z579,Z579⟩,⟨(R u93 Z1487 93),Z5182,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z6078,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,(R (R Z6944 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z953,(R Z4754 u72 72),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5345 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6280 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3774,(R (R Z7341 u24 24) u75 75),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3855,(R (R Z7419 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1004,(R (R Z4792 u72 72) u84 84),Z1004,Z1004⟩,⟨Z1765,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2688 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,Z4118,Z7599,Z182⟩,⟨Z1195,(R Z4938 u84 84),Z1195,Z1195⟩,⟨(R u102 Z1968 102),(R (R Z5560 u39 39) u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z3031 124),Z6512,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z475,Z4314,Z475,Z475⟩,⟨Z1385,(R Z5083 u84 84),Z1385,Z1385⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z5823 u39 39) u103 103),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3373,(R (R Z6787 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z692 u16 16),Z4561,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5230,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),Z6156,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R Z7116 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R (R Z7441 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1091,(R Z4828 u72 72),Z1091,Z1091⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u56 Z2794 56),Z6352,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z249,Z4168,(R Z7678 u24 24),Z249⟩,⟨(R u93 Z1281 93),Z4972,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2096 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3093 124),Z6564,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z501,Z4370,Z501,Z501⟩,⟨Z1421,Z5108,Z1421,Z1421⟩,⟨(R u109 Z2322 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z6813,Z3451,Z3451⟩⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4649,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6194,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3647,Z7213,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7465 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1133,(R Z4862 u72 72),Z1133,Z1133⟩,⟨(R u44 Z1835 44),Z5466,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2895 49),(R Z6404 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4224 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,Z5005,Z1327,Z1327⟩,⟨Z2182,(R (R Z5664 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u128 Z3242 128),Z6668,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z530,Z4443,Z530,Z530⟩,⟨(R u124 Z1458 124),Z5147,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6012,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3500,Z6846,Z3500,Z3500⟩⟩,⟨⟨Z908,(R (R Z4735 u72 72) u84 84),Z908,Z908⟩,⟨Z1606,(R Z5321 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z6244 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3756,(R (R (R Z7305 u16 16) u75 75) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,Z7513,(R u65 Z118 65)⟩,⟨(R Z1169 u24 24),(R (R Z4913 u39 39) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u108 108),Z5515,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6456 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z354,(R Z4270 u84 84),Z354,Z354⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z5725 u39 39) u103 103),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3324,Z6755,Z3324,Z3324⟩⟩,⟨⟨(R Z586 u16 16),Z4494,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5198 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2433 u103 103),Z6092,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3542,(R (R Z7068 u16 16) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z960,(R Z4761 u72 72),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6288 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3797,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z25 65)⟩,⟨(R Z1014 u24 24),(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1788 u39 39),(R Z5403 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4130,(R Z7634 u24 24),(R Z191 u84 84)⟩,⟨Z1199,Z4952,Z1199,Z1199⟩,⟨(R u102 Z1973 102),Z5571,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z3035 124),Z6524,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z483,Z4332,Z483,Z483⟩,⟨(R Z1407 u75 75),Z5090,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u45 Z2301 45),Z5842,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,Z6793,Z3385,Z3385⟩⟩,⟨⟨(R Z719 u80 80),Z4588,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z5241,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R Z6172 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R (R Z7189 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R (R Z7447 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1105,(R Z4837 u72 72),Z1105,Z1105⟩,⟨(R u44 Z1823 44),Z5438,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6362,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z264,(R Z4190 u84 84),Z7770,Z264⟩,⟨(R u93 Z1293 93),Z4979,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6584,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z505,Z4398,Z505,Z505⟩,⟨Z1430,Z5117,Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z5980,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R Z6820 u24 24),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4654,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6212,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3665,Z7259,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4026 u72 72),(R (R Z7479 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1137,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1137,Z1137⟩,⟨Z1841,(R (R Z5482 u39 39) u103 103),Z1841,Z1841⟩,⟨(R u113 Z2933 113),Z6412,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z308,Z4229,Z308,Z308⟩,⟨Z1333,(R (R Z5013 u39 39) u103 103),Z1333,Z1333⟩,⟨(R Z2186 u108 108),(R (R Z5680 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 Z3246 128),Z6692,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z538,Z4450,Z538,Z538⟩,⟨(R u29 Z1473 29),Z5156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6024,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z6872,Z3506,Z3506⟩⟩,⟨⟨(R Z931 u84 84),(R Z4740 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5332 u39 39) u84 84) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6254 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3762,(R Z7314 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4083,Z7525,(R Z139 u75 75)⟩,⟨(R Z1173 u24 24),(R Z4921 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5524 u39 39) u103 103),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z3011,(R Z6470 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4283 u39 39) u84 84) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1359,Z5060,Z1359,Z1359⟩,⟨(R Z2241 u75 75),Z5732,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3328,(R Z6765 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z4512,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5208,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u128 Z2469 128),(R Z6108 u75 75),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3572,(R (R Z7073 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z983 u84 84),(R Z4770 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,(R Z5363 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3826,(R (R Z7403 u16 16) u80 80),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31876 ok31876)
