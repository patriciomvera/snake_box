import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577650871) (lf 57349) (lf 57349)) (node (lf 156136825651212) (lf 864783498371137576) (lf 156136825651212) (lf 156136825651212)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054855) (lf 891809492369981448) (lf 6376054855) (lf 6376054855))) (node (node (lf 40133852274697) (lf 3457297) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 1080973869248479267) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 12349243412) (lf 876647) (lf 876647))) (node (node (lf 17043571204107) (lf 3547567) (lf 17043571204107) (lf 17043571204107)) (node (lf 130303739125901) (lf 810727103401459728) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 1080969471202066496) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 2097336) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704687637) (lf 3383707) (lf 5704687637) (lf 5704687637)) (node (lf 8855301943827497287824) (lf 8264961083723387158552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8707854109071898132620) (lf 1507483) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 936845490657034278) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597587) (lf 140753864851644) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 963864889196724268) (lf 352291) (lf 352291)) (node (lf 864792845495992472) (lf 8855337967672552390696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839167513) (lf 90169349013516) (lf 5839167513) (lf 5839167513))) (node (node (lf 110512261111941) (lf 3490079) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222823) (lf 123156241842260) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197695665) (lf 8265105211006091182126) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 12349259798) (lf 1990819) (lf 1990819))) (node (node (lf 11745222795) (lf 3539277) (lf 11745222795) (lf 11745222795)) (node (lf 61027123585063) (lf 900799095949033488) (lf 61027123585063) (lf 61027123585063)) (node (lf 7047028745) (lf 8265105227498765598796) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 130855843250256) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650327059) (lf 89619862028304) (lf 30238650327059) (lf 30238650327059)) (node (lf 64324987412517) (lf 1008889885857841176) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 747687708499165220) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192107185) (lf 1071964475265761348) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221568645) (lf 17248952545) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 1080959579020197934) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564843) (lf 810742496564248620) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 8707601870102859120652) (lf 1007711) (lf 1007711))) (node (node (lf 9597722763) (lf 3375405) (lf 9597722763) (lf 9597722763)) (node (lf 6789194545579406164104) (lf 6420178585559972954128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 130852890460196) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 3539297) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971407) (lf 6641539518842936737816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 140747891343368) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 17181884534) (lf 15906726061) (lf 15906726061))) (node (node (lf 118208171532435) (lf 864780748853870616) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 8264916051025648255006) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 135251742384246) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107210014896) (lf 1098986073566904388) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 30239724199943) (lf 900825483422752832) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058221) (lf 918828887621337132) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 127552879132686) (lf 6241820749) (lf 6241820749))) (node (node (lf 5167751181) (lf 3408183) (lf 5167751181) (lf 5167751181)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 8265060179407863906358) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 13288996934) (lf 15638257863) (lf 15638257863))) (node (node (lf 10109185075051545919507) (lf 3375473) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 132504104607919) (lf 7527046284777389129752) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947084) (lf 10403086356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718709350) (lf 1098979475154960420) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 84122774184073) (lf 864780749256523806) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503480342) (lf 8264961087021922041886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085524113) (lf 90169080578056) (lf 123709085524113) (lf 123709085524113)) (lf 7852679221)))) (node (node (node (node (lf 1138821) (lf 974953) (lf 1138821) (lf 1138821)) (node (lf 1288081172555022350) (lf 963862690173468712) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288719541) (lf 8264916056523206393896) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1098975075229401096) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 79791760605864921497911300) (lf 3162391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 112163272949836) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 130851816718356) (lf 1925349) (lf 1925349))) (node (node (lf 9961376916589078724614) (lf 3260741) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915728511117) (lf 7084369458605781860368) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028807) (lf 918844280784126024) (lf 7047028807) (lf 7047028807)) (node (lf 132506789159081) (lf 129755526299716) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 810731505810817156) (lf 734170311808974864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 8265006119719660945432) (lf 3557187603) (lf 3557187603)) (node (lf 16040730827) (lf 13288824902) (lf 16040730827) (lf 16040730827)) (node (lf 1974385) (lf 140749837746214) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 1080958479508570156) (lf 1400995) (lf 1400995)) (node (lf 516157) (lf 963862685006069800) (lf 516157) (lf 516157)) (node (lf 6510256201) (lf 107761535320076) (lf 6510256201) (lf 6510256201))) (node (node (lf 110512261243017) (lf 3227941) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 1008923970718318659) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151792) (lf 8264961099116549947444) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 135249997512726) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745353871) (lf 3424597) (lf 11745353871) (lf 11745353871)) (node (lf 11142328842320922066958) (lf 918813494458548240) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 1080981565829988436) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 130857453863016) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 963877532305375248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363716799950764785684) (lf 8855446045267516456984) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 44535388905489) (lf 891802896575283236) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363505) (lf 936857585956028486) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11074183301) (lf 17248952513) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 98966985932852) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 819749695819005996) (lf 1400987) (lf 1400987)) (node (lf 12765696389844770111562) (lf 891809492638416908) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 13624270987) (lf 3506477) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009301034123400) (lf 7895918111459421437968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 1080962874132299828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 11812519974) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 3342691) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 711652309645639704) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 96767426265100) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 9076545771971115532324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145159) (lf 83568521404440) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759956) (lf 7527055295275178770462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948553) (lf 130854233006190) (lf 16174948553) (lf 16174948553)) (node (lf 7986913395) (lf 1108013064030961768) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 105558753960000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 1008900880974118956) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 17181032462) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835723) (lf 3359035) (lf 112711552835723) (lf 112711552835723)) (node (lf 59927477723173) (lf 8264916043329066860560) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736550504384708614) (lf 8855446061760190873654) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 15973351534) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 8855211858086892765208) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886871749) (lf 96767426330644) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 8560172045895129923620) (lf 16175194347) (lf 16175194347))) (node (node (lf 828746454143238280) (lf 89620801552414) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091751) (lf 8265006123018195828766) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 107761266884616) (lf 1728595) (lf 1728595)) (lf 16443662517)))) (node (node (node (node (lf 1138823) (lf 1007723) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 1080956280485314600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719513) (lf 7379517376979811090472) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 1153049057083326472) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 84122371432583) (lf 3440925) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 1008918473160097859) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028284) (lf 7896107279136445759534) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 8560027921910960783380) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3211591) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 8264961079325340647440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 1008916274136907848) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 17181474884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 98966046916740) (lf 783715955024183312) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282405043) (lf 7896107267041817853976) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 15838961772) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 127555698294888) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2483134469) (lf 17181884654) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 864786796906020910) (lf 55528894308389) (lf 55528894308389)) (node (lf 516139) (lf 8855446054063609479208) (lf 516139) (lf 516139)) (node (lf 696345) (lf 129751768203276) (lf 696345) (lf 696345))) (node (node (lf 7379454317793297612932) (lf 3162407) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 6346364587667236257808) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 3539291) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 963849490866536464) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 10402988040) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 130857722298476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118207768879251) (lf 1008913528579162128) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 6420241643651337650206) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 96768164323366) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 1107994371796418630) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575917) (lf 7527136367765052981292) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 82472901722126) (lf 1728715) (lf 1728715))) (node (node (lf 3020005387) (lf 3440943) (lf 3020005387) (lf 3020005387)) (node (lf 3020251147) (lf 6715371526736136437776) (lf 3020251147) (lf 3020251147)) (node (lf 125907571875973) (lf 864791189650931766) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 114360350015526) (lf 7047274535) (lf 7047274535))) (node (node (lf 792713258540826760) (lf 3342697) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526761) (lf 6346436649659320827928) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535388921925) (lf 1044920335097200652) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 891809494249029668) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026202252887867526) (lf 1008889885857701912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 1044949473161969744) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 7674737355146901635140) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208351879) (lf 3391755) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 1008913531800387648) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 8855446056262632734764) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 882802293517877262) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3506491) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 7084333429808762830864) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 8265042170506912530496) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 13154844740) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 106114751733905) (lf 7895990173451506008088) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724033677) (lf 738675561106538518) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 9076680879959936892964) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165338640520) (lf 1008895937332641822) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802102669463) (lf 8265042151815214858270) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704933397) (lf 130851011411976) (lf 5704933397) (lf 5704933397)) (lf 7986896951)))) (node (node (node (node (lf 1204363) (lf 17248919773) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 864785697394393132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 8265006128515753967656) (lf 101716973658265) (lf 101716973658265)) (node (lf 135254360244374) (lf 6051198665889813790732) (lf 135254360244374) (lf 135254360244374))) (node (node (lf 110512261111943) (lf 3359007) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 117653516222499) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744825) (lf 8265060175009817395246) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1062950677062189076) (lf 1990891) (lf 1990891))) (node (node (lf 10671497359) (lf 3342663) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 7896071233846752313360) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 8855446071655795523656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 135253218738246) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830433718291) (lf 900827137522073616) (lf 47830433718291) (lf 47830433718291)) (node (lf 16308953267) (lf 7896125281440327368728) (lf 16308953267) (lf 16308953267)) (node (lf 130855844004038) (lf 16510050422) (lf 130855844004038) (lf 130855844004038)) (node (lf 1657386792662138960) (lf 17181376688) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 4630814725) (lf 16510730430) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 1008901980485435427) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548467) (lf 7895990184446622285868) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 17181016076) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 3326247) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222793) (lf 684626313834856464) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 900818887158333492) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 108862657576996) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250851340) (lf 3440993) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403519221927) (lf 8855401004873196158992) (lf 131403519221927) (lf 131403519221927)) (node (lf 936859236700815496) (lf 101165472743432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177963) (lf 135255903092846) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447589) (lf 7379472335485979164702) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632368042000) (lf 1044926383417786406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314353) (lf 140751448440912) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 499757) (lf 8855301941074556616748) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 11812323342) (lf 1810525) (lf 1810525))) (node (node (lf 5167521805) (lf 3424565) (lf 5167521805) (lf 5167521805)) (node (lf 15772000427) (lf 8264898028930557345808) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 900819986669961270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 135251071254566) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 3162479) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783081) (lf 8264898033328603856920) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535388872717) (lf 738675560569667598) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 140749300858916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13745439023113) (lf 783715955963707422) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 7896017198347805163550) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132506252353741) (lf 76974940848136) (lf 132506252353741) (lf 132506252353741)) (node (lf 16309182643) (lf 9003056050843736145988) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13356032135) (lf 3211535) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 963880277192015939) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 8264952088618760306734) (lf 12953575583) (lf 12953575583)) (node (lf 140752589652176) (lf 792716007721582612) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 918828891648401546) (lf 3440961) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292621) (lf 8264925050528321617936) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 7584161865) (lf 15839199340) (lf 7584161865) (lf 7584161865))) (node (node (lf 5704458261) (lf 3449251) (lf 5704458261) (lf 5704458261)) (node (lf 7084346957107568115856) (lf 7527082313574408159256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 1153049058962374692) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269899) (lf 774711505823563816) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 8265060166213724373022) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 792724803009429512) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279))))) (node (node (node (node (node (lf 155659) (lf 1112522164304265398) (lf 155659) (lf 155659)) (node (lf 1279072875734794252) (lf 900812295390167080) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 9076626847213796245654) (lf 8855401012569777553438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 936845488643768328) (lf 7986667591) (lf 7986667591))) (node (node (lf 40134926016521) (lf 3490065) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 1080973874818842696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 7379562416274619760686) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 107762072190996) (lf 843843) (lf 843843))) (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511141) (lf 7896017190651223769104) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 8265105220901695832128) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 108864805060676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83418980840614172431630340) (lf 94568939282476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8855301943827363070096) (lf 7527136356769936703512) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8707854107422429315212) (lf 1507451) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 140749300875302) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7158066364012550996100) (lf 140753864720572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 833265998702641304) (lf 918826688598081576) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794711) (lf 91268860657676) (lf 794711) (lf 794711))) (node (node (lf 92919001391241) (lf 3522847) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 123151745450051) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 8855401021365870575662) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 108861718052886) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 3178833) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026049777679) (lf 7896107262643771342864) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 8855401037858544992332) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 135253889826896) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327047) (lf 79170474893328) (lf 30238650327047) (lf 30238650327047)) (node (lf 64324987297813) (lf 1080947480969510936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 747687706351681572) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 1098986073030033476) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 10000375941) (lf 17248952513) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 864790095440904244) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564827) (lf 8264952087519248678956) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 8781388846397831544844) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3391789) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 6641539514444890226704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 134151425392676) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3162467) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384938639) (lf 7084261376612771282968) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 10403020812) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 792724804888477732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 900803493190197272) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 17181311099) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 140750643200068) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 56628540203047) (lf 918839888039215168) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548469) (lf 7896125292435443646508) (lf 1548469) (lf 1548469)) (node (lf 761941) (lf 129751902421006) (lf 761941) (lf 761941))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 7527046280379342618640) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 1008906378532257846) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 13960085584) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 774702704428941336) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939107644646129676) (lf 9933119508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 1107986674409717796) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 101715094462613) (lf 900806791724818462) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 7527136360068471586846) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 91268592222216) (lf 132505178546321) (lf 132505178546321)) (lf 7852564533)))) (node (node (node (node (lf 1204357) (lf 958569) (lf 1204357) (lf 1204357)) (node (lf 1288081174635470870) (lf 1008898686447255592) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 101717107974313) (lf 7084333443002902364200) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 1107982274484158472) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 79791760605869319544422404) (lf 3277079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 963882476215304227) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028284) (lf 8265006131814288850990) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 135249863294996) (lf 1990885) (lf 1990885))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577741) (lf 7379517363785671557136) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528713) (lf 8265060189303468556360) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461640) (lf 130855037943876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83572884127876) (lf 734173610343907344) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691405331) (lf 8855301930079440338968) (lf 3691405331) (lf 3691405331)) (node (lf 14027415695) (lf 13959913552) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946281) (lf 8560172046994641551398) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2483101701) (lf 17249001663) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 810743601377476654) (lf 1466531) (lf 1466531)) (node (lf 499763) (lf 1008898681950863400) (lf 499763) (lf 499763)) (node (lf 794709) (lf 108861046964236) (lf 794709) (lf 794709))) (node (node (lf 6198790635083801870468) (lf 3260709) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 1080987063388209219) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 7379562419573154644020) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 6125057705276382412822) (lf 7047258149) (lf 7047258149))) (node (node (lf 6420178585566483398790) (lf 3490133) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328850567594852366) (lf 7896125277042280857616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 1080987063388209236) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722712141) (lf 134155988795496) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 84023517546408279781031942) (lf 1008885487810928656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363716799950764670996) (lf 7379454321087469649950) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62128917192781) (lf 1044925283906158628) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 1062958375522631750) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 13221666949) (lf 17248821441) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 963869282075574307) (lf 125906229502117) (lf 125906229502117)) (node (lf 855787295240175770) (lf 7896026213243641315372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 936845488912203788) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3522861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118009301034107016) (lf 8264852992934283558928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 12349390886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 3178857) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651726) (lf 7895918115857467949080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 101165472776204) (lf 1925323) (lf 1925323)) (node (lf 16175177933) (lf 1153012775078117412) (lf 16175177933) (lf 16175177933))) (node (node (lf 6715326495144419672198) (lf 107212584943640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 783713202218582046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027399313) (lf 936856485035114564) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 140753327554668) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 107215269298240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 1080958476085788716) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 792723703900438542) (lf 1810637) (lf 1810637))) (node (node (lf 95117487743109) (lf 3391803) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 8855211853688846254096) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 7527172407557188288576) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 16376004724) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 6641611576436974796824) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 101165472841748) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 8707745998485074772004) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122707067016) (lf 86867056287774) (lf 84122707067016) (lf 84122707067016)) (node (lf 135802505339063) (lf 8855301933377975222302) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309215443) (lf 108860778528776) (lf 16309215443) (lf 16309215443)) (lf 16443547829)))) (node (node (node (node (lf 1204359) (lf 17248985325) (lf 1204359) (lf 1204359)) (node (lf 87421510402190) (lf 783720904101576748) (lf 87421510402190) (lf 87421510402190)) (node (lf 101717107875993) (lf 8264961092519480180776) (lf 101717107875993) (lf 101717107875993)) (node (lf 135254360342726) (lf 78074720927756) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 110510650499207) (lf 3473693) (lf 110510650499207) (lf 110510650499207)) (node (lf 1333122667058085924) (lf 1008918479804039244) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 21475369022) (lf 8265042160611307880494) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 828753600833699860) (lf 1990887) (lf 1990887))) (node (node (lf 9731956875) (lf 3227975) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 8855256889685120040976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 1080973869248577608) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110232232) (lf 114362497499206) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 98966248267908) (lf 810737552788455440) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170899) (lf 8265042148516679974936) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 15973179502) (lf 16040681671) (lf 16040681671)) (node (lf 13577312605488510992464) (lf 129754721550444) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 4630618117) (lf 140753999085758) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 918829992434565166) (lf 29140078338053) (lf 29140078338053)) (node (lf 417835) (lf 6641611587432091074604) (lf 417835) (lf 417835)) (node (lf 794697) (lf 130851279847436) (lf 794697) (lf 794697))) (node (node (lf 7379454317793767399558) (lf 3211559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 6641512492847125954576) (lf 101716168319113) (lf 101716168319113)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 11812503588) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3318163) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221931) (lf 1008885487811330064) (lf 131403519221931) (lf 131403519221931)) (node (lf 128106595131529) (lf 9127813128) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144652) (lf 135255768875116) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 87421443301511) (lf 1080953530431176720) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 6641602572536254922782) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 101166211096614) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347121) (lf 140750777352262) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532541) (lf 864785692092792876) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 6051207674188580175886) (lf 1728667) (lf 1728667))) (node (node (lf 5167489035) (lf 3457327) (lf 5167489035) (lf 5167489035)) (node (lf 7181033515) (lf 7379454313390888255504) (lf 7181033515) (lf 7181033515)) (node (lf 125907840311429) (lf 7896071254737473241142) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 127554489745446) (lf 7449927751) (lf 7449927751))) (node (node (lf 936828446616682632) (lf 3359083) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106114751783085) (lf 7379454317788934766616) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162635) (lf 140746884603916) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 1071953479344177188) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551489900678) (lf 1008913529116033048) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 7379508364282998194206) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1108013062084804712) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 8560181070686570725444) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 13355835527) (lf 13355835527)) (node (lf 100616656707719) (lf 1080969474624847936) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 936845489046421518) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3350935) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532865973856059404) (lf 7527055287578597376016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15503909063) (lf 8855337980866691924032) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 13289062470) (lf 1908841) (lf 1908841))) (node (node (lf 3556941843) (lf 3277175) (lf 3556941843) (lf 3556941843)) (node (lf 132504104607913) (lf 8264925054926368129048) (lf 132504104607913) (lf 132504104607913)) (node (lf 130306155323533) (lf 738672810515529750) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058031) (lf 8560181053094384680996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101165338624136) (lf 1008893184392585246) (lf 101165338624136) (lf 101165338624136)) (node (lf 100617327796375) (lf 8855337962174994251806) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433477) (lf 135249057988616) (lf 7852433477) (lf 7852433477)) (lf 7986798647)))) (node (node (node (node (lf 1335435) (lf 17248919741) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 900814488306475052) (lf 1335331) (lf 1335331)) (node (lf 106115288604825) (lf 900812290088566824) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108003719927611542) (lf 828743704692031500) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 84122371432581) (lf 3408159) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168335525) (lf 117653516222531) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744817) (lf 963865983540953134) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 9002893894868871446548) (lf 1925315) (lf 1925315))) (node (node (lf 11745239183) (lf 3391821) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 963882476215369804) (lf 7047094345) (lf 7047094345)) (node (lf 7315742763) (lf 17181491270) (lf 7315742763) (lf 7315742763))) (node (node (lf 30238650343447) (lf 918823943845543952) (lf 30238650343447) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 8265060162915189489688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114362766901390) (lf 16509788278) (lf 114362766901390) (lf 114362766901390)) (node (lf 1657386792527921232) (lf 891820490170613828) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 9463472261) (lf 2105585) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1008901984982138926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548459) (lf 8264925065921484406828) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 6125057699778824273932) (lf 761931) (lf 761931))) (node (node (lf 2885787659) (lf 3375401) (lf 2885787659) (lf 2885787659)) (node (lf 128105521225897) (lf 7895891089861657165840) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023080250851336) (lf 3473761) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015240155279) (lf 8855446040869469945872) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 1044920334828765192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 17181818990) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879239) (lf 783715955561054232) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226405969936) (lf 1071947981182058534) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789224625) (lf 140753059053672) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1543626759) (lf 3326211) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 1008906378532118582) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 900814489111822380) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 12349194254) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217707533) (lf 3506485) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 6420241635954756255760) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 8265042165009354391606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 17181229094) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 3211631) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524493969) (lf 6641602569237720039448) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928820162573) (lf 96767426281486) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 882806693040783396) (lf 1957999) (lf 1957999))) (node (node (lf 1677910037) (lf 878297595452440606) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578662) (lf 8264952079822667284510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 792710509358055432) (lf 123709085556881) (lf 123709085556881)) (lf 1108019665060905138))) (node (node (node (lf 7305658333200028598407) (lf 3244303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 963880284506996808) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 15101296848) (lf 90169885884436) (lf 15101296848) (lf 15101296848))) (node (node (lf 918828891447050372) (lf 3473729) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 8855220860888101011472) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453701) (lf 8855355995265201438784) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161833) (lf 15973417070) (lf 7584161833) (lf 7584161833))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320616) (lf 810731501447970840) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8707854109071898132676) (lf 11141341222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958123) (lf 101166882275366) (lf 1958123) (lf 1958123))) (node (node (lf 156134677839884) (lf 783718705078321192) (lf 156134677839884) (lf 156134677839884)) (node (lf 135801968320663) (lf 963857187447930910) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726246480931749908) (lf 1153012773199069192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880247))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986913385) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 918826693899681832) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651826838) (lf 8855446048566051340318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1062946278210371592) (lf 5839052823) (lf 5839052823))) (node (node (lf 79790579942186610048679940) (lf 3358995) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322021408760414342) (lf 112155823800355) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564847) (lf 7527136368864564609070) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 114359142055956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750411) (lf 3195205) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390243469) (lf 8264952072126085890064) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 8855401031261475225664) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 114362363281476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516071190675) (lf 98966985793588) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 864774696976515096) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 13154607172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 1044936279760633894) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1089541) (lf 140753327849660) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 864792845495894168) (lf 8265060171711282511912) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 712777) (lf 11812306956) (lf 712777) (lf 712777))) (node (node (lf 110511187435657) (lf 3178789) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 123158389325908) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 8855446057362144362542) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 114359276273686) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3244369) (lf 10671480967) (lf 10671480967)) (node (lf 11142112669538808283150) (lf 8265042144118633463824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 8855446073854818779212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 17181573200) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447049751) (lf 963849490866135056) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464594523139899412) (lf 8265105198911463276568) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53331750395977) (lf 101166076878884) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 1107993272284790852) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11074117765) (lf 17248821441) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 900818886352863267) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466539) (lf 8855247897879028072492) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 101166882062348) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3440941) (lf 13624254603) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 7084261372214724771856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115943860034904130) (lf 963869282075836468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 135250937036836) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 3195235) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010555477762724118670) (lf 7379409281792660979736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679563) (lf 9396248588) (lf 1679563) (lf 1679563)) (node (lf 16175177957) (lf 8560036937906308562980) (lf 16175177957) (lf 16175177957))) (node (node (lf 118208171532423) (lf 918823944382414872) (lf 118208171532423) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 6715398556030482104350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 107764488822852) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 140750777417798) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 105558753935395) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548461) (lf 8265060173910305767468) (lf 1548461) (lf 1548461)) (node (lf 761933) (lf 130851414065166) (lf 761933) (lf 761933))) (node (node (lf 95117487743115) (lf 3473719) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 774698306382430224) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 8265105215404137693238) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 15570698344) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 7895981166252251250712) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114897932) (lf 738675560972320788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718676526) (lf 140749837729828) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 101715094462601) (lf 900806791725080606) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 864777995511398430) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353681) (lf 11812274184) (lf 132506252353681) (lf 132506252353681)) (lf 7852433461)))) (node (node (node (node (lf 1335429) (lf 206716105818216) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470862) (lf 1008898681950724136) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101717107974297) (lf 8264925063722461151272) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 140749300629512) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 79791760605869320014209030) (lf 3375389) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1008918473160097827) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 8855301942174068244526) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 17181081620) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879765196806) (lf 3342661) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130303739076749) (lf 819734302656217104) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8855355999663247949896) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 134153572876356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 98966248267922) (lf 756694357259911184) (lf 98966248267922) (lf 98966248267922)) (node (lf 7717969971) (lf 7527172385566955733016) (lf 7717969971) (lf 7717969971)) (node (lf 16040730823) (lf 15570526312) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 1153049059096592422) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4630585349) (lf 17248936127) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 819750800632234030) (lf 1351717) (lf 1351717)) (node (lf 499755) (lf 1080956277062533160) (lf 499755) (lf 499755)) (node (lf 6510256153) (lf 114358605185036) (lf 6510256153) (lf 6510256153))) (node (node (lf 7379382255801213173892) (lf 3309861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 1080987068958376032) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620096901296) (lf 7527136372163099492404) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 792723704437309462) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594819598) (lf 8265060158517142978576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147913) (lf 8855446079352376918102) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 135255500439656) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87421443301523) (lf 1008895936393117712) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 756691604454309918) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1062939680268189732) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 1071965574777389126) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 1008905283517022260) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 140749300662284) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8855148803294062952464) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 8855446060660679245876) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 107763280150566) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 3211625) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715618958) (lf 8264852997332330070040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 882790748511567884) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 101166882258980) (lf 16175177901) (lf 16175177901))) (node (node (lf 7895918115861830975622) (lf 963877532842246168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 7895990176750040891422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16175079633) (lf 1044942876092203076) (lf 16175079633) (lf 16175079633)) (node (lf 111830139851395719213236274) (lf 140753461772398) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 1008911880586788928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 9002749776382260445198) (lf 6510338135) (lf 6510338135))) (node (node (lf 112709673787525) (lf 3440955) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068316684945203691532) (lf 6641611572038928285712) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 900825484228100160) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 16510222454) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161436819) (lf 3277173) (lf 14161436819) (lf 14161436819)) (node (lf 132504104607917) (lf 7084333434206809341976) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871693) (lf 1044920335634071572) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 8781532974780047196196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101165338640532) (lf 107212987596830) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107859607) (lf 900806792530427934) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 114358336749576) (lf 14430134419) (lf 14430134419)) (lf 134706416615604)))) (node (node (node (node (lf 1335431) (lf 17248985309) (lf 1335431) (lf 1335431)) (node (lf 104464276209814) (lf 810742501865848876) (lf 104464276209814) (lf 104464276209814)) (node (lf 106115288703145) (lf 7527136365566029725736) (lf 106115288703145) (lf 106115288703145)) (node (lf 118211594469526) (lf 792711609138135052) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 92919001325703) (lf 3490077) (lf 92919001325703) (lf 92919001325703)) (node (lf 1333122667058085896) (lf 1080976071694614604) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 21475369020) (lf 918829987132964910) (lf 21475369020) (lf 21475369020)) (node (lf 1892547) (lf 1098975076034707476) (lf 1892547) (lf 1892547))) (node (node (lf 9731956871) (lf 3260743) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 7527136352371890192400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028805) (lf 8265105225299742343240) (lf 7047028805) (lf 7047028805)) (node (lf 1080992018976014504) (lf 127556637229126) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 819744752043212816) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 8855337958876459368472) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 15972917358) (lf 13624729743) (lf 13624729743)) (node (lf 1657386792662171752) (lf 130854233178222) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 2483200005) (lf 17181884606) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 963865983540641827) (lf 55528894341157) (lf 55528894341157)) (node (lf 11585104751533025017898) (lf 7084333445201925619756) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 794649) (lf 134149814779916) (lf 794649) (lf 794649))) (node (node (lf 7379454317793767399556) (lf 3227943) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 7084234350616960499728) (lf 128105521160357) (lf 128105521160357)) (node (lf 680003) (lf 8855301945472603127860) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 12349374500) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 3375457) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155303) (lf 1080943082922999824) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 738675560167014408) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 17181802604) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 100615985504407) (lf 1080971122617221136) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 6715389548831227346974) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843385361) (lf 882796796832153638) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057660081) (lf 1062963873080770640) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 1543577607) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 900827140072210486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 90169483231246) (lf 1663131) (lf 1663131))) (node (node (lf 1140957189) (lf 3375413) (lf 1140957189) (lf 1140957189)) (node (lf 11745468587) (lf 756683907872915472) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878649893058) (lf 8265006136212335362102) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 129753513033766) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638247921714299016) (lf 3244397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318524526737) (lf 756688305919426584) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132727140421) (lf 10403037198) (lf 51132727140421) (lf 51132727140421)) (node (lf 130307497500845) (lf 1098975077108449316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 756694358199435294) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 7527082316872943042590) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178579145) (lf 1099009161364930670) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880275) (lf 9002902928456405270596) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208417415) (lf 3293453) (lf 11208417415) (lf 11208417415)) (node (lf 127005875314855) (lf 918844280247222339) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 810743596075876398) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 140749300678670) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918813498284261508) (lf 3375425) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532865973856010252) (lf 783705505637187600) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430036103) (lf 918839882737614912) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 13960151120) (lf 7584161895) (lf 7584161895))) (node (node (lf 5704425491) (lf 3375481) (lf 5704425491) (lf 5704425491)) (node (lf 132503030800529) (lf 7084360455804573614104) (lf 132503030800529) (lf 132503030800529)) (node (lf 130306960629957) (lf 101165137092630) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974511) (lf 9076689887159191650340) (lf 1974511) (lf 1974511))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 1302683) (lf 1302683)) (node (lf 135801968418983) (lf 918821191039942686) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704818709) (lf 17180983304) (lf 5704818709) (lf 5704818709)) (lf 7986667575)))) (node (node (node (node (lf 1597579) (lf 16443613373) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 918828892922937388) (lf 303139) (lf 303139)) (node (lf 7084382990303170461848) (lf 7896107275837910876200) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6510272597) (lf 8707529812508821061644) (lf 6510272597) (lf 6510272597))) (node (node (lf 92919001325701) (lf 3440927) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 117660831105108) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 1008901980485746734) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 90170020102166) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 3457357) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416009) (lf 1008918473160163404) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261412394) (lf 127557308317776) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830836387863) (lf 918841536031588368) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 8855355973274968883224) (lf 1482805) (lf 1482805)) (node (lf 130855844003982) (lf 2097307) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507192107241) (lf 936856486444400708) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 2105569) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 1008901980485607470) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548443) (lf 7084360466799689891884) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 828752500785184780) (lf 1007709) (lf 1007709))) (node (node (lf 5033287691) (lf 3424553) (lf 5033287691) (lf 5033287691)) (node (lf 128104984289417) (lf 8264825971336519286800) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 127554355527716) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250834952) (lf 3490145) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131403519221903) (lf 6346391613663047041048) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044945627757707400) (lf 1098963530357309448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057873069) (lf 135256305746036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782161559) (lf 878297595049787416) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 774706002963824670) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078722576) (lf 107763951951940) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419117745) (lf 1071986465498316908) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 30239724216359) (lf 1008913531129298998) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 108861181181966) (lf 6510321741) (lf 6510321741))) (node (node (lf 3020005381) (lf 3522869) (lf 3020005381) (lf 3020005381)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 1026932878448541828) (lf 918834385179476022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 1507504) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 6715389545532692463640) (lf 132503030849705) (lf 132503030849705)) (node (lf 59928551661581) (lf 101165472792590) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856929839) (lf 1044936279626416164) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677910025) (lf 810737553727979550) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503578646) (lf 8855247890182446678046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132505178579089) (lf 78074452492296) (lf 132505178579089) (lf 132505178579089)) (lf 2007157))) (node (node (node (lf 1122313) (lf 3375377) (lf 1122313) (lf 1122313)) (node (lf 127005338427527) (lf 1008916274136809539) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819292335) (lf 819750795330633774) (lf 12819292335) (lf 12819292335)) (node (lf 17181712604) (lf 91269397528596) (lf 17181712604) (lf 17181712604))) (node (node (lf 918828891648401540) (lf 3506497) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 7084360451406527102992) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 963875879145603136) (lf 4899528773) (lf 4899528773)) (node (lf 7047028777) (lf 16376070260) (lf 7047028777) (lf 7047028777))) (node (node (lf 3556941829) (lf 3219847) (lf 3556941829) (lf 3556941829)) (node (lf 8855234388183685070992) (lf 8264952076524132401176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8117504253868195217548) (lf 1441947) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 882802295128490022) (lf 16040943791) (lf 16040943791))) (node (node (lf 156136825323532) (lf 878297596123529256) (lf 156136825323532) (lf 156136825323532)) (node (lf 7010591510958326464662) (lf 1008893184392724510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 101166882029576) (lf 1761367) (lf 1761367)) (lf 16577781975))))) (node (node (node (node (node (lf 1106053) (lf 974965) (lf 1106053) (lf 1106053)) (node (lf 1288063580368977934) (lf 92369916166184) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 9076653868811560468630) (lf 774711500521963560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 1071953477465128968) (lf 7986667543) (lf 7986667543))) (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 112155823800387) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564831) (lf 864786791604420654) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581))) (node (node (lf 25840603750407) (lf 3227973) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577765) (lf 8855247882485865283600) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453641) (lf 8855446067257749012544) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 127556503011396) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190661) (lf 131952334995523) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 7896071238244798824472) (lf 3691421747) (lf 3691421747)) (node (lf 14027415751) (lf 13154345028) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 1107986674543935526) (lf 1958063) (lf 1958063)))) (node (node (node (lf 872488965) (lf 134156258083004) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 864792845361676440) (lf 8855355982071061905448) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 712729) (lf 12349177868) (lf 712729) (lf 712729))) (node (node (lf 110512261177481) (lf 3195173) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 1008923970718318627) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 7379517383576880857140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 130851950936086) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222791) (lf 3391829) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594852390) (lf 8855337954478412857360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 1008923970718318676) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458493610) (lf 129757942218856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517438318590189256710) (lf 963859940119330832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716799950764785700) (lf 8855401009271242670104) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 62127843418185) (lf 882795697320525860) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 140750643134532) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13221601413) (lf 17248952545) (lf 13221601413) (lf 13221601413)) (node (lf 125906229469349) (lf 918833290969448500) (lf 125906229469349) (lf 125906229469349)) (node (lf 1466523) (lf 7379517379178834346028) (lf 1466523) (lf 1466523)) (node (lf 1007691) (lf 882802293383659532) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3457325) (lf 11476787339) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 711647911599128592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926090784102505085681668) (lf 1008905279020630068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 17181212708) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3309923) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651750) (lf 7526983234382605828120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 9002758795676143108132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782210711) (lf 89620398899224) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 7084333437505344225310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 127555698122856) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1099005864776204392) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952419553314) (lf 105564055699520) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 963864884029325356) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 135249460641806) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3506487) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538124849165) (lf 7895981161854204739600) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 8855401025763917086774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 15839133804) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3506545) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 8264916047727113371672) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724082829) (lf 747682760227078164) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627318318) (lf 7305793448880598712356) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 101715094446217) (lf 918823944785068062) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669491) (lf 7896071241543333707806) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609772716176) (lf 12349145096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13724904574675183108148)))) (node (node (node (node (lf 1597573) (lf 1007731) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 1008913530189774888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288719529) (lf 8264952085320225423400) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164759) (lf 140749837500424) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 79791760605869320014209028) (lf 3391773) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 1008918477656555596) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 900815588623450158) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 792723704303091732) (lf 1876131) (lf 1876131))) (node (node (lf 9961448981879698046982) (lf 3162439) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936768500368374268044) (lf 7896026197850478526480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 963880277192114248) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 135253084520516) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 774708755769425936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7717937171) (lf 900803493995544600) (lf 7717937171) (lf 7717937171)) (node (lf 14027382927) (lf 15570264168) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913489) (lf 107764488994884) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409392645) (lf 16577847487) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 878301994572759086) (lf 29140078370853) (lf 29140078370853)) (node (lf 516147) (lf 8265105207707556298792) (lf 516147) (lf 516147)) (node (lf 696393) (lf 127552744914956) (lf 696393) (lf 696393))) (node (node (lf 7379454313395251101828) (lf 3326245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 5829855753602429288464) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 864790090139303988) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 7231862349700968775702) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524510375) (lf 8855355968876922372112) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035269) (lf 1269883) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662957) (lf 17181769832) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 100615582834835) (lf 1008885487811190800) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 8264898036627138740254) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418129) (lf 1071946881670430756) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 1098987172541661254) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 1008905279020490804) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575925) (lf 7379562415175108132908) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 1153049057351761932) (lf 1810587) (lf 1810587))) (node (node (lf 1140957195) (lf 3408175) (lf 1140957195) (lf 1140957195)) (node (lf 3154485291) (lf 6641584550441164013584) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 108862791794726) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559497) (lf 3309929) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 8855148807692109463576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 936833944040112140) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 882802294994272292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551489900690) (lf 1008895936929988632) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424645268) (lf 8264925058224903012382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206673) (lf 1044943975603830854) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 140753864425588) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 1008911876090257472) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 8855401020266358947884) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 9076536752677232869390) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552868493) (lf 3473723) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532865973856059428) (lf 6715398548333900709904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 7896107289032050409536) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 2097328) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3162487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 783709903683698712) (lf 132503030833297) (lf 132503030833297)) (node (lf 130306155323589) (lf 10403102742) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 9002893903664964468772) (lf 16175194343) (lf 16175194343))) (node (node (lf 828746454143238280) (lf 963859941058854942) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 7896107270340352737310) (lf 135802102669479) (lf 135802102669479)) (node (lf 1089988771729391762) (lf 127552476479496) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543)))) (node (node (node (node (lf 1597575) (lf 17248985277) (lf 1597575) (lf 1597575)) (node (lf 104464276209806) (lf 819749701120606252) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115288703129) (lf 864783493069537320) (lf 106115288703129) (lf 106115288703129)) (node (lf 135254360342678) (lf 81373255860236) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (node (lf 1333122667058069512) (lf 1080976073842098252) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 106115691389105) (lf 7896125293534955274286) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 882806691967041556) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 864770298930003984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899512329) (lf 8855401035659521736776) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 130855172161606) (lf 1925227) (lf 1925227))) (node (node (lf 17044108140563) (lf 864780748316999696) (lf 17044108140563) (lf 17044108140563)) (node (lf 12282388627) (lf 918817892505059352) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 16375832692) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662171728) (lf 134152768061556) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 4630683653) (lf 17181819070) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 963877534318641198) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564861) (lf 783720898799976492) (lf 1564861) (lf 1564861)) (node (lf 598041) (lf 135249326424076) (lf 598041) (lf 598041))) (node (node (lf 1138699) (lf 3309863) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 7526956208386795044880) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 7527172400960118521908) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 107763145932836) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 97318524477583) (lf 8265105194513416765456) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747652) (lf 747682759421771784) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 134156391448686) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171548823) (lf 734173610880778264) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 7084324430306089467934) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 891803996086911014) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 1071971072335528016) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 2617319431) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 1008906378532012067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499765) (lf 8265006130714777223212) (lf 499765) (lf 499765)) (node (lf 120960373571738) (lf 91268994875406) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 3020038157) (lf 3391797) (lf 3020038157) (lf 3020038157)) (node (lf 11611234443) (lf 7895963147455695224848) (lf 11611234443) (lf 11611234443)) (node (lf 918844288368394372) (lf 7527172402059630149686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 130853024677926) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256140) (lf 3309933) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132503030849709) (lf 7895963151853741735960) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162629) (lf 9530466318) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1107982276363206692) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 774708756708950046) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 810734799982854174) (lf 65424633159703) (lf 65424633159703)) (node (lf 114912724066449) (lf 1108016360619688046) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 8560226106682844512324) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355901063) (lf 3162383) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 918844288233209928) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 7896017207143898185774) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 140749837549582) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046280383705464964) (lf 3408193) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7895990169053459496976) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 15570763880) (lf 7047274537) (lf 7047274537))) (node (node (lf 3556974613) (lf 3424633) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607889) (lf 7379508360984463310872) (lf 132504104607889) (lf 132504104607889)) (node (lf 121509793800333) (lf 1044920335768289302) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 1153030367264423972) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 1080953531370700830) (lf 1269907) (lf 1269907)) (node (lf 135801968418967) (lf 7896125284738862252062) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433429) (lf 1153011673687425032) (lf 7852433429) (lf 7852433429)) (lf 13798700558169410289718)))) (node (node (node (node (lf 1335443) (lf 140753864851676) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 94563637682220) (lf 319523) (lf 319523)) (node (lf 864792845495992488) (lf 8265042157312772997160) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 712789) (lf 6051207673089068548108) (lf 712789) (lf 712789))) (node (node (lf 110511187370117) (lf 3473695) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 123151745450019) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728433) (lf 1080959575597416494) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 11812388886) (lf 1990851) (lf 1990851))) (node (node (lf 10671480971) (lf 3490125) (lf 10671480971) (lf 10671480971)) (node (lf 61026049810471) (lf 7527172381168909221904) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 1080976068271833164) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 129756331606096) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 79170474631184) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 963853888913047576) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855843971214) (lf 2097275) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363565) (lf 1062957276011003972) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074084997) (lf 2105537) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 1008913530592428078) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 7231862344203410636812) (lf 778315) (lf 778315))) (node (node (lf 9814001136676590682123) (lf 3457321) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 128105521160329) (lf 8855121781696298680336) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 918833285667848244) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 129753378816036) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 6420178589958019465240) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747592) (lf 1107970729612066824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 17181868148) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615985488019) (lf 810737553325326360) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 108863463579718) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107210014928) (lf 140753998577782) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 30239321546759) (lf 900825489529700416) (lf 30239321546759) (lf 30239321546759)) (node (lf 1581245) (lf 8855337969871575646252) (lf 1581245) (lf 1581245)) (node (lf 794717) (lf 114358739402766) (lf 794717) (lf 794717))) (node (node (lf 5167489029) (lf 3359031) (lf 5167489029) (lf 5167489029)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 13154779204) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783057) (lf 7084324427007554584600) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827885064449117683724) (lf 1044920335231418382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856897071) (lf 1062950678135930916) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1677893641) (lf 819744752982736926) (lf 1677893641) (lf 1677893641)) (node (lf 11437512780695877238806) (lf 819741999237611550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132506252353737) (lf 792711608869699592) (lf 132506252353737) (lf 132506252353737)) (lf 7852679253))) (node (node (node (lf 22541666230281) (lf 3408145) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 1008916280780783688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 7896026214343152943150) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 11812372500) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 7527082309176361648144) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 1008911876090396736) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 16510287990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5704425477) (lf 3416479) (lf 5704425477) (lf 5704425477)) (node (lf 8855301943827497320592) (lf 8855247886883911794712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707800064226900869260) (lf 1441915) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 891809494383247398) (lf 16040943791) (lf 16040943791))) (node (node (lf 156136825651220) (lf 810740302842593320) (lf 156136825651220) (lf 156136825651220)) (node (lf 9076653869361651925158) (lf 1080950779504394270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 882802293115224072) (lf 5839151175) (lf 5839151175)) (lf 16577781943))))))
set_option maxRecDepth 524288 in
private def p34040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf043f6408f9222433a046d129010d00060468001011d44f6292870aa2770fbc1425139895e00b4265507583c641d289bc6db121d44d63d38712a267220c44d513185ba112a85dd0bb120944be0169116a25b1b8c15287b90e19397610f86db04d521c63718e5c817f21c405f512b922e447c134512990de23cc48c90ce8daf12c436b860309cd449e19c9080a24b121c10a512387a21092184c30905f2112a890d04d1221447e49988b6a23b0c2c2bc80f6a237429c4a55119861243aa88bc4af0d6217cc26550af8972149c85751158f9e1b1435151138bea132a804c4b72011444625884e7034e0f3c48a510f8dae1824273510d929e022c436c93310d91016375806d09ed100e201843f0809222e10f888aa21711ec8195109916a21ee4b8887aa20f002c00381caa20b001c0e65103a182022a445c6d100c209aa1e7c95f11150f2e1e78439079544062758612a09701e482545cd8b9a19fa87fc775106141662429058a1fb14bc35d870aa1f7120441a41d3807602ac00880f6839f074c00981cea1f3379c77b82911d6943de112804504a143d62a2859aa1e7058c0c445df8cd2177c878c8470cfd43be21b883d106d231e4b288c68193167c2cc80c90255232e48088caa1db0b3c19542598d920962875c0c101e5085e21e8437042d43a608f8022a1cf11f41fe50e582c607324a8c8f312a1213e427894a8473087401882eb0471438e060812aa1c3030407b50dfa062112c3eb839aa1bb1f3c3f650db844e0a1e3768286a1b30d9425448e392f2238a86bc31106320b5c07a505b8906416a86ac0c101e9434e11482d7004542de4038d3c921f016485b484f909e243c27250d1802a1a8a867c6db09cb12c427244d5896e1352866c1e7084d432e258806509cd431e25b90c6a1931acc11e87e7115625b64af896ca18f010426e50c58722112a861c04b031543068028866a17f0a9c374806b050542f60339094914f229c85dc97d10d142e6802894a9247429c49150b78962139404490b5921e25ec433492992f224a2859c8051dd942c63c3812b0b3542be02084daa15b1a8c3ea8656a1571b7438650a988d612324bbc453091d217e42f8976899312bc26444e189621382853c97b121d42967598ee5051a3b22851c21d047142866cc88091b19427e25786a90a22132284ec8731151426e2a2857ca1330bec22550978fa2195a84ac2d5018e04aa849c163031508660db821881fb121c41b40f981f2002407e50918b5a04e2806c47f2019423e4008834a11b11c40cd820aa11719d4248863b927a24fc47e421583ea08522b2c47b108a20d4372845f0cd2209438f81928abf157c31d8564a1132114843c47b106d42163358824895b152c3bd883708821c9a0c9c823104a1f3c35f86a2831b063400581928957089401f86c7077e0acc12b40b5895a10dc25540b3816a001c059508380d202ca429c86910a3001442988509d9f121441c4e5d844e0fb415482849ca3015402b805900a601447288e5d1d463b847678337044e3bcc15083ed04fd41ce35582389ca304d402a805320e63a942c78e50a0e704d402b805120e63b8c76886ef21063bd2839c13500ae0164029805120ba41cc37790830b1e396a841c22705420fb41425081844e1b8c1528282a0ff1bac83ec7cf07e2200a83dc399089541e61c883fea0ef0b841bf507582c60742839c58f1cad418625b9060a0e312dc112804d0045418626e85bf09b525664bd89588b0f161c3068656921724cc485500b8f76402a457c97d114d228e3e7880290bb0594225433590ba22ba065c1f901950cbe19a832f08952196451867510ca250244cd061113141be14386e90dda20e2836c6ed050941ae1138286a0d305a40e5506782c6072a832c2d506a20d2a831c78702520d2a830c9811269417e16a834aa0bb3b8c72c858f1dc1416e0fa8129042d41663c38836a0af089c377828690e725c4439505588be12a2829c83d10763492443c95f110d25564b88954a0a31d2c3ab8c70a09f20fc3ab8c5691bb219446e504d92fa2412825c6ef050941264418936918725fc461504786b21292822c90b126622b2821c66b0b05410646c8979112140fe482897d129940f61ac9034a0770b541a350398dbe1c2a81bc2d50eaa090c188471590163bda389c7130d0e1c524b1c22f1d6921864308962a06b106c2515033882e3fca818c2290456112a817c2d5062940b612d80ff069d40ae2328757104d40a637d8798a04f07ac1d781f0a04b11a4807502390c2220409c488f91ee220e4bf888e90c723f409c8863110540862108edca03f08fc230830ea03b23dc46bc97f11ad406e25d84bd0cad40661c8901785aa1184225501588c20c5c18a823f0701404e195843307b9404612e8ec8a01f0e1c1ee500d83ea06d410a500b85760e02804c6c509b5401e452900592f622c2801c8f5091923fe43288fe9287213c4a1868491a7259446948cd93022332800c16300453ffe0fa82169ffb11b42488ffb841a3fe647a8ff793022262450c93f11413fd620a8ff388b6128a7f8c46106213fbe2358fed88a6124406b88fd0402225643188949fd7035c1008fe982721256447897f10fd124e24a842909253f9e32f845303fd3f96337846d04153f8e05481f29fc3151c2bd4fdf88d2124a7eec7270892195a7edc54b0b31) (ReplayFast.packedGroup 6 0x24040ae802f095e02e410f91e09ecf3d9c7b4c06d20963da28fccebb23b6479c8e6859f128e055c8fa4e1f8c0a387a8fbc05d043e39ec7108e9d02ba00bc05c8850a3eb47cc5915115a22a055a8f9ceb923e3181474e51efa3d601048d8915f09ae47b636091a6a3d701048e7c06d239d47a63dc8712a3cf01b482551e588fe08428efc9470b3d47762a480caa3af156426451cda3be479403491d72096473401d91dd1d75479603491d72096473402091e39ece3aea8f0c84d1205475e8eb91df80d24734839c00b20e5475e8eb8ebb239a010401d8f6923bb026c8ec91db9caa04c471051d9964640dc592861d1641475e8e6800b00d241cc8c081e51eb93d6e81f91d29c7b3d6c2ac8e3c9ed3146c2878f68a3ab474c3548037129a4134265507587a241d28e9c6a90dfd474637384f6a39f13dc343915ea39b3acc03491cb0162079475a51cb85723ad28e4cebd10123b127b1c51b1d793d767b188091eb915de2bb8e5ca387156484f51bb857a3aca8dbc559098d44ae89590cea2fb19442cd51598a063ae28a3c7a906f541be0b1906f21c94426085910904d144ae48c88b904d144668df867aa22b167c888c339221f1ba41414f678a1e140c7b350c9890e3ffa844c887000941ce0e6906f83a211fc7ff504f8dde13da825c6e109ed40de8d8867a9fd71afc8a3498183b645624bfd01b20950a16150828492f7018c8884979843a43224b9c83d209d25c622c8fea92d71b4c8954965844e41ba38ac7151df9257e25b91c892a700ec8e1494980ce46ea4a3c6dd22f90fe635b83f8927f050488c493d896e4452499c065221d24c610e90728acb15948444237843a08da11ec21d047908ee10e823a898b12bc26244c7895e131a136c21f04d9099610f826489cf12c42734269843e09a2133c21f04cd24be1a8903689d312c427449018a2a46da44bc901112d24ae49f893c923f24fc49548f3927e247a42dc8f310b521be479886e90b324cc42c49179266245a43ac93310e924764b2891c917f259445f488192ca220246cc97911b122f64bc88bc90af25fc42b40bf92fe02fa48dc97f12351c764c0871c91db260447641619302058246fc98111bd24964af897291e325c4492484d92f621323e6c96b0f991c764a9871c8d0b252434248ef928e1a12324c9310c9123b64978648886b23c421a48eb91da10d2442c8ef0869215e475843482c322140b0400590ae001242ac85500092136426800490b32164002485b90b600128a7c05f229d39760328e5c880b12e4202514b8a16452a12cc22504b142fe11390be84731abc11c50cf80ca433a10cc1f5043105be0fb816e85bf08a416f4283844e0a0a140c2270501095e112825684a708941294255844a095213fc22704fd135e25b84d689bb12dc26e44f7897213da1cdc22b073517be25e85ee84a30894128421383ea084a108c1f50421136625b84d8a0db01d483651818dd64602438c07510e14536114914ca10301c4840508f8902423a82bc07920ad40ae335902aa39315c426c51c7888a11041ff51c5835a008a8e1c2b92383052405541118222008a841c1e50572420a18cc06b044e0a8c19b828286270c4c21d8318a37f19342ce51bd8d8a42ba3e1c7790f8546ee15c8145015546e60a2812aa227145488951b7806e444a8dac1892367006407951b18c9a166a80cc47d203146be1ce818ea35b01ac153913a917323cc45c51ab8942109a8d4c3e30895469e2a28580a17342e437f484f8d9e213a8d2c6e50e3e1a8a836c22707f641b288dd11b0dfd468e4288910a343089c1f786ed0501467e2a28598850b089c142828307c60cba89dc2272275249e4bf8926a22712bc3549112a33b0a84458519b911e122a8c5c4b12315412e84b865702d617ba40bc22700f21bbc150904b05060f8c40b832ea333087c1918268899712bc265426b843e09aa8a6c7232299465e231844aa32b0a841f68424a257087c8a783232255464e0978088850f01d411383fb050d464636784e49163089c458518f8052077c045518d8242008a8c5c60509cd22c61f6904a911725ec458888aa2771bb489d495190de254437f518992a221ba8c3c7871d9d461685d808aa30705740ed81a8a2ef079c8bb5181897201dc30884f6a2fb0af48be5135857a44d28bfc003021545f63d3870ea2f71e9c2cf51798a8a195a43bc97b10ed25764b8895ca2ef00f405844db896e011c26d48e9930223a421a513d8dc244f28bac47b108612a28b9c15d03b617d401b8182a2e31a44386516f8612054a8add15b229d45b68b48086a2d71adc38f879d0eb145a643788f31232138e25884e2a2cf118c1e2516588f63fd28b1c2272095458635c87a32155457e25b84daa2bb13948adc10b10f6244a4bec6b9120b1b7c386408f920a25f4032808ea2b300dc2fa815d099606a4481888992f622228abc6510c250eee1dd83af089544a602c9129011545562a2859c87d70f9c1f58308a2a71f5c2255081866e420288fc6950d2e008a887c4b107ae443c72e8577a23e245a2b5c5770ad6195a89ec6bb227945463058656a29f1b4c272514d86620bec06382dea297016436b43f9854a1ec438643f587ea0fe422551498a4a1c3a4a2c97d128a1a128a3c759103a42628a2c227050925be4bd896ea2871b8429286bb0e21450685d8086a27f)) (q (ReplayFast.packedGroup 6 0x9fa83fc3030772094283ac6ef050541ce17b844aa07f0cec24b900aa06f009c0978f7780a6453c85a80869eeb22244524f73899240fc37f4f718d8e095a7b7c461205d3db635e852d0dc21c427b5c1b102dd3d9e03481e501613d8e15b803f00d63d0a7adc6bd04a93d5e35d90ae9eab243419a823a9ea717d42654f4f835622927a4c6dd23c13d1e35a90a3208a132a7a1c6e30d7a3b0e8a2828304ae406412a4eb98d92095a75bc44106293abe3dd870e9d5b1b2412a4eaba17e167a74ec15d017200bc7374e8f80d207940554e6f8962468c4994e6d807e0942735c037095e057484491729ca7216c721c91909d13906457823a9c7f01b429680ae9c7b221c4554e1f808214cc0574d738da20a3c1344d1790d2219c45790050476428c134826b08aa0e7c167846f10ae29e647083dc8b0b015c147918e8aff15fc3268584898f00dc26349c386861ba4835411182c60444872497b8686443a4b5cf5b032d24ce031918a917b104425145518e4615423cec39107891d9637682828c030b7435145ff8696111416d802302de1316328859c8007000c75a91ad1d8a13144038ec31d8e1ae48968eb28b7b19542cd45b9a242453a2aac7250aa3030c16f44c59d7a3ad440491ad1d8909b623c8ffe82031b7435b879d0e19000e7598e5500063ac204cc62b1661000e2aa800309f23aec53c90cf122241343b28533013204040a4826d0c563adc7108033236d09b609690cf123222e448988f110f61b6c02e85b90b7a153c3c48e3d098a15642ab8e410d6e42ac3868e430d220c8c3ac826d06d6448a262c05d1c7e02e42ad810b1ed60c8c35b90ab1ed904062aa800309f229e48678911209a1d94299852d013224cc4e185511d6e3a748f981011cf6180476286df22f63aec2ff86310e1a1a9435b84c50aae3afa300c8071d863b1c1e091aa8bff2e9c81b85b71749040636d84b100ba087c0ae81db0201154649980030a6614b437984f900fa154475b4555800602940eb84f914f2433c48886db0962017410f87650a6614b4379809900fa387c0f281e71d6e154473d8e9d23e60574080c03710a204044bd45518aa2188c4b588bc8aa33aec2dc8d170aaa154414b88bb1ca6181430085ff1ae623b2729d037166d387e00187650a5a02644e1d17b1c3e270c7634e1f900e3d842cf86b9215529e600187650a5a3ae24f1c557213d248e8fe85ba8ecb026453c89230eca3ac475e805d1d76000c25f853700da222c8ed84f91d6a278c71047659d623af475d86d110123ad47628ec703ce20a473d8ec112020c8c3c7890312b21d9268bcad70c3e2b5253cc4df1d7a3b1c40489c394f2167a491ceb70006149c7b9880913863dd22dcd0cf124616e268ac7a72155131e2fa84c683a70c2c0e94d0f8d6e1c32499c06912653076240844a982340642124bab89421ea41c048bd95ae2c6414b88bd11f2124a5c8c669103d29e64148ec493cb1b0426e43e587ca07424f1c0b9032e00cc2ac8903120e21dc43988f10216038c2dd831b05c21e241bd896b89423b1a499d0730155222e01d91c0813346ec75e91cb1cd63aec00191cb0132222c7a180030512016c27c8f51126625ac4f149c39eee20a42cf488b89f2149c7a182891012202c4f286d11e9e3d5c7aa91d30dd6228c4a583d1111502668e58e6b1d76000c8e582c301323d0c27c828910123d5c02e8f511eb225ac4148f528133026414484f90a4e29e44e18e531012202c737907f1cd929e6755880910163d2483f8f4693871b4402e88091016270c35489e50dfe25344a5904d200a24041358e8f20ea3ab24f2c78f13c73d4c7ab88291eb1270e7578f7120fe3dba202c4e50f1e446a0d5d0a7219d06663ea88028007000c0358405033202cc058803b209e44520cccd0f0005065e01991c28007000c759410d8d62132a001c00323ce3452001ce55239a3d8c0018ead080a44d4852819880073ac48e684051ec6065c89a80b3025a270c0cc81491d72278c02d90cf1226245443d83cf13ca042408680030172097470f81aa93cb3d8c75d90cf122623c475e819d1c42167c37d85bb1a2e156c3d08ebe93c718145c849c3a39a3a720cbcf63080a473475d806d23a244d405980b1025a0094020803b007a065a0cccc1123ca2eaa0cbc2131d3a016c4e1819717de27940cc89e3017238820cbc05b1d7a3ac40cb819d1c423adc10f8a7901723d9a4e1c05b13863ac47108ec123ee02e4191887902152eae5a98c1d033a2eaa608cb53183a067c60851359d6a0ae4759485590aa042a825c0410d7613627b4c6df0e213d8e75d915900da412c7b14d15a26a167a687c2a31d65324623c8210880b39548e68f69080a324468781491d65324675d859f206e084c8fa91c9020647cc6488d150ef216dc68b51c9a3e62fba202c06d209610148e451cf8ef21c4a7b4cebb239e3da48f151e18f461c2a8ecc2ab00d602ba8e7d1cf1a1e00ec87a84d6a39f343c01d91ce9ecf47848e149e38212278c42ac87b10a9343e6878e549ebb44842734d0f9d763d748f391ef1ece47348fc86b91d723adc76191f10be6343a85fc2a300d644427aecf5d03ce3ad27aed1cd23de3d740f68ebb23b63d9c8e6859f23b247ec0ab8339217d47f647889069ebb47bc8e6806d080a413c8fd81e71eb947ee74e805b1d7a39ec75b8e211d62) (ReplayFast.packedGroup 6 0x428a994c50109c94c9e02180f28297052c01d80aea64b19540fc81f502560cf42cc53238caa193c0fc80f901e6011c2bd5319866e01c48889318a6430a2c044531f8daa1e3c288828d12d517e61d185f9197d4c7603680411a9a149c34784d8a2130c8c36a9108a207440c6b951b983f207d403391b91af94c6e6bd828f1b191a9e353828f0dfd4c6632a90750b314c5e6be87b31b394c567fc848ea0eb01e483a51e38a3e1aac14891e2a627231c47d53118f5e1662987c6b70e1d4c360ee860524394c2e346868f00454bbe36080410a624bba974d2e91b094c2682284c8a0e31eb43864d4d83ee07e425b80410045351e0fb81f91a8e41c46a6530788320b02982c65502021662981c6e30e194c0640084009ed33da430b4d4d804e00b46a652ff8dc64bfa97ed2fd0b414bfe154870ca5fb07e40fa85cb0255427684e80e29a8f00ac0138d46a5e31b0497852fb90d2021297cc7f91069457602f915c89cf016427352f78b96056a97ac1f703154bce38f8836a5e315bc26a52ef8ade1362976c4f922bd447e0fb81f9223d00060008238a5d701540ec8084a5d3362427f8d8c800322b44368000a4071b7490152e7899242ec04452e58dc60a0a6e5c46d091d353e6a7855b0aae35326a7cd4f0aba372a971c19d04113b0e37780791d854b861df8252a5bf03841004747883207ba39dc73b0e8e1a8a96ec46907b24b6e24792d991c623e296bc229044e0d1296ac65f24854b4e0e081c500454b463a287390d454b3e3f487eb0d454b3623f81c704294b2e34986870fd94b2623f81b504214b1e0db8214a58b197c95e52c38cbe4af4824867485eb194430b42f185ea10b417852c181fe168295fc5c322a94af622c80d704014aee2a28582a573114493d52b789ea16821a6c78706930d342208348a56b09bc20152b390824abe3bb92aea533200494c52b191fe1922957c485106d19fe334883d0cfd173633485cca55b0d2c150834e908b11ec422929ea557237c46a528d8cd24a32954c6ed050105be2f6816ea54f0e14225503d88ee40f2952c03d015d19ee2e0867aa547117c41252a18c96185a94fc45b082e129a94ec07104fd4a6e167873101c20bca926c66924994a660de8400a52f11ec94ac83f094d3e5e7c988131f2d4a4e22a822f0755032e2a680caa52311dc1af84a2a51f1b0c12a503388ee40ca425c84b1046209434cc6bf0d321d62946c84b10494a2e3158b8ea5130fb403a9066a42b1f5c90a528788b6129a942c8e911820bba462c455070e08bc1d288c505e94a0e3618252a503097419250f18bb2199c87848c991922254101527f90920dcc05a527d86b212a2819c35f206549ee16782f2a4f315142bd48c591b223122e6c8470b9949de3948826a4eb1fd41ee52678a9a499a13cc27921cd49ce42c88ee8e7b1d2439e86a2917b11d445e527186da45d2937c48124db1dd441b524788ca491a934c0eb24d149ae16a835502361e1c242834aa4d3039401152678226032a932c6c122bd498e3fa902491bb0ea446e892ca4c320f433e420f88e219c40d287f5041e0f7444ec8e31139491e3349246a4bf1ba4140525d907a209292dc779068d491e4239246a4b31bec3cd5257847e494c92ac8130621494e11f83c6a4a311741a99234a49f09741ed524d8b9e19fa925c071004549263f286fb1f8d491e3a68824910b0e1c12e888511a60c9a91bc45f246d48ae241922aa48b425c3f6524382ee07fa920c3cd247f1114188523d88820c4291dc0cd062548e631f8560a46f0d7c91ac477095148ce0cf83dca4630e1c474522f88aa1984070922d8302080a915c1171ffd48a620d83710169489e3718280a44b1b1c1294ff388ea10247f9522380920942910c6bd04a5487e23a8411094d424606d8103041a4244440889ea43b015c28586db011642d4273521b83c2439290cd1e70a5a06f405851e78a5a479a8a4c6bb229140060379000a42f1b6c13451978fda0e448cb521582ca0e6a909d1f50895270e03889c2a41f1aac015886910ce22bc8028931047635cc22a82cf241d00060458e510001483e36880571ae6483c1355211919e0caa907c38708de0cac4698884a40b16bc90247a58f4a1c3a906c3bd031946168c29116a22700a48c790bb222504362fc810ca41704b4487497b80e225ea34cc6990fd9482601485171ea5481e0228254a40b023c26452038f4a43f28e4c049239148060038256a3ff010c0c84ec38d92013476151fd80ea0fb48a251fb80921b1c1e18256a3f31b2402684dca3ef23dc24751f58e4a0b7a8f9c02d011547c634c86890fd945ce19b9172a327009c0299192831f058c1de818ea3df0ab41df8256a3c7009c366813523c31e3c4a8c9510111476e364804d22bd474625091d0a3af0c8c6b951d185420e0a202c6cd0809257e35d852f12bd3d0e0268f42a39b012c804495f808e257a8e5c52522bd3d0e14f8f428b2b165432b51c9856a1af48e1c3bd04ad470635c870aa3771ad426450c18daa009c09790c0a36f1ad48eb51ad8f7614bc38751ab8f761c4a8d1c5470e4d462e370870ea2f70e442005173828e0df28acc4f90e2538f671e8182a26b1b5413451238356219a88dc0790509445636a8057026643061918089218209a2887c14d0f760e0a844d07f050a1a1c12b8255075a0bdc197844b07d2))) (q (q (ReplayFast.packedGroup 6 0x45c28a5c35722954c2e02c9328a533120494c52e38ce24b8a975c02925d5490e22b9242a4a7118492945858a4216128d6c6bb2359475e02b91d6a36f00c48db4f4780723d1a7a9c0371ea50f960b483e4a23b011c88e471d90221c723e6c80f0f994a3e1a8928ea60b116491f4dbf80da36fa6a5c14d1a9536de3638db6a37700e48dd4d69854a35a290bc065242d4b8636392e0a52f117c94b51498dc24522897c517225d043601b810ca513078c944521b80d2486a930c66924c141fe156907e927f010c49f52f58d8a36ea756c04d1d594a3622f928ca09714cc825504f80f2413a12cc04d04b1469623d9087234a20d2977c0fd216e40343728802a5bf11e4963528f890a1e0c138903aa49719742d58674a47f199496f50e784de439a2ecc6670bb219e28f6c4510915479633192bc9b9f19946e7518b890604a4108517f8dd6182c27b5171a3da15f28a5c2710ee640ea8a0c843210d44ee0e391e48b83199c2e08678a257110421b83670621447e338819d0415436e1b584a8a1a31514335902b0eae410c2c083130d8a013483050b982323ffa85bc4871069427e0da847f07f941c63ba80fca08b111421c8f69847e0c427aec347069603049254e9d88c248fc1e34e6b8b5e04e26ebc07121b537266e4859c9bab1d5c8424dd390ca08326e8c5c3234d373e06c82009b9b18ac6764dc9a1c601cc2cc4dc788d2122a2bac06b054602ba01fc03f055e36d22b4c5690aea195a1f0c02d0d521b3c1f0808b10d2219c82690a70996187c27343e18d9e00b435486310c4e3d7426543df87c210bc1ef4dc58bee0e8c0c14d7380ae35ca6dfc52b029536ee02584dc8e1f00e435a84ca85571b8c15591d90bba1c3a6dccd43025e35526dbc2ad25c136ce15683c89b5f42e41344dab8b7e43d26d4cd7d1b22010c34d4d658d6a35926d3d04d115e427c6d0854f05c203e26afc0651abd359601c8d649b4300e435a90a293fb07dc0fc89fb13fa008a6c4c74f01e935c600b90d09acb132482290a29abf1b6c8954d5d830205e45594d599b22350636080471a81354645389309a8315e426e4d3f8886111c32987db102620d269ec6a9099134ee400861a911322246be430d808a0c3269bc6b720e122266c88889088634ec69b875b107134ee3d886b70512241269bc289020234ec69b86b7051236246eb83071b924b844038dd49a770a2435b87b1260534e6294859c9a6f34dc00188131a8134de00187b10d6e0a2448290b71a7d22266c88003051234dc44486c3060e4b8469c931b1a76202c69e4d399b2222241448d371b6a001c221913b222220e2444c8891b4d22c60388d649113000c69a8d391112001c0388d59116204b4097869b1aa122c61448d37000634d44588d711a72222403c8dcf0c0a142c6d5802b03ba01548b64889851234dc0018d35116235c469c8dab0056077402a86532276374c30b8d5d1112219c04384f90a16413c6e748898c0e077402a8289214e21dc444914b1b9e41d48b1831b066e0f446ac917f035135760018d351a7204b46b28d59025e04cc6a88dd11a970c2c2b980f8916307dc32981f500ea41b41f688b10c26075269cc2911af134de0018d371b4234e269bc0031a6e0a246da830700920114012804d1abe1ed48b98d311aba371c02985211ad6352c6e281df120204bc8a04d5f9a6e0a2400391111abd34de69b8d389b4b369469c469b83f21a6a6c4cdbb051636ba6adc6b71ab535de1bd811b02a5356e3d891711ab5357e32a93190b3934d66c48d351a7535666af82911ab135c66bb82911ae1369e0018d309b4b36cc1458da49b43371c1488da49b1336246dc828b1b55362614782911b4134de6e3828f1b6534d669b828d1a6935b636084d49ad31ec4371930e9acb07e40fa8337025535360f080aa8d370c2c079430d8d860c3412a43f98dc60fe22fcc0cf1cd5000e6c08289000617e434d913b21420794329913b0c2e195435b91e70dc61c3408093108d37000c0f282890ca6353434d86b70a5a3da48f34d4d8d360a246b28d4d1af935961448535260917e6144806700d601b42fc869b851235f46b3869b1af117e632a85f88007000c6be45f982021682001c2890d36000c0fb81f51ade01a40e681cb07e20fb46bc8d670f6217e234dc03f1b6917e638986530a5a184a001c003007635f401e803f00820a2434d86550c9e15f421e84471a8635e46c28d611b1615646ce8813079a17e46cb469b829e1a6c0594d5b8f621adc3ac4d4d8f621c4a6a4c7b10d6e462a34dc52b0ca6065430a8d5b1b11000e0ca82890caa193c6a48d651afa25246b480b1111602ac88f869b262e000c2be8d4d0eb20d543868289223e0a0c6b38d789a9b07dc0fc930a8007194c2998d4d0a4e18541138d6700051a6e0fb81f90d361a740114d6980da35f44a48d490b79359e6bd828d1b1935961448db51af935266a4814f1af9356e6b093311b09352697781950512194c05980ab09f214d4295805100ce01ac30a92f51ace35943618db504aa0c346a48dcd1ada4cc46e74d49843e1b446ad8d491b7e3a746b44d658ca6065430a8d651b4e4cc46e7828d1b51369e6d3828d1b9935966b6828d1ac936d6183928e9acf194c0ca86151b6e36d46b393318c0a17d40ed8b9ea65f42ec8c751ef8d8e47ba996c90306364014134532ba00e) (ReplayFast.packedGroup 6 0x23a438d86af05ca08daa1cc883285909f6a078e3d04fa4162a1bc45319d23494a1ac4692863466c6e7541b8fde461a13ecedd08a6121409182d508c20d4424988f71106373c6c09017206250c4229849311ee220c6e788fb117e0b5413e8c2515264dac37d8663040207fc0668171283608b41248297025e049c72d541b88c2506aa19c813062d09f624282d508c240ac3ab83b5076e4cec18b80cd01d203c41008663154a4b3c011878304fa4fa41a7543188c20b84692905120560ed49f9cd2b27e60c5aa10c0cd040138f6a078e3d28524dcc4bb88f7110650949b9897711ee220c096837f284250b2a17c66b27f950869b9897711ee220c20c9357284250aaa16cc7123ca34aaa15cc4d23ca338aa14c12d284f0dfc76e54259876508e8f28c9ca82b327412e8ce2a6af30248f28c2a9c7b503c230812d282a10641c08e3d1baa4dcc229848b11ee220c6e793571a4938f6096941508320e0424988f7110623d420c937303ae114c6e78e3d184a4f249e5905328431bec80892271dc938f66bf846105c20e748158757077e0f0418883131dce3acc73f82cd019a1abc01a88e9040208f40af86631c795056a0a8f00a83f4cfc09c541d85c2153c3ab8ef90d5e08de11b93650e6d50562309373025a114c24888f511ee220c6e79415282208fc9ff93c927962fe40818ffd1b064e4431c82cd040207fc066817128370c5c40983caa7ff4dcc229849111ee220c47a84610eae4ffc18b80cd040218e43318c9d17fa505e0818ffca7ff0b3422283c502e207fc31e8663193a338c9ff8bfca82b4dcc229849111ee220c23081f5090e40c4a09823f282e505410094198cc64daaa0ac453092223dc4418dcf152608fc066941910265052a0cc48727ae494c9eec39327b950562309415062d505e230848703ea40c43358757203650542258317072603c49ee5415890e11141e28185030e4f72a09c12d28230e0476e540fa81e10349fa540fa80e4dcca07897711ee220c41d846327f64ff2a07d3f5107611849b9874d104a208432c83bf28191d863b088a4a6ef4ddc9138e56a81b114c24588f711060804066926d2817110418b54098cc63fbaa03c83b20b150162318369047e1d34a01d0d7208a50060c383c4a7ff040c9c853fd88a64dac6e791e518c94fee3a59084a7f347e477853f788a6373a9fac83b1e014fce066866304014fc682c8380a7df1dd46e453ed9926040c5f853eb981a040c5d753e980ce01bc0f553e785b6112a9f2c4eb0b3d13c60dd84f10c314f8e260855ea7c3192c32885828eef1ddc07e539b8f0e4e6a9efc2d908954e467fb88cd272223a28e2c1b323894f760928ffea76b4ed465253db890e4cfa811c46108960f1412490d2913f408c44f50e98426049609290e8a79b237c466825d27994f661668310a31b11cc1064127824e4632091c1f70726405a08ec12302394f5e124818707954f56081847326894ece84f81b527660a0a9e9d2b927a3231c44953cf81fe084a9e6d24f08660c929e5cdcf19c14f266e78c98a78f438c00390e0a78b01d414153c3919a22329e0c02103994efe9c68598a77b3fe410353bb836a462a9dcc46d262a447a9dbc46b08da2f3a9dac10318094ece0388212a76325940388ffea75f010c0c553ad859a112a9d5c25d1ef54ea65d281a516994e9e222843b078d047608e8022a74b1a3c346844508760b6c1e483c700924e8e0c28022833b2e04672819d17c14e861ca87daa73f0f1c1e4804904a94e765118a270d454e6e242935105aa04a48c5906520da0d3a9ccc54b0e4d4e5e1c98022a72b118480b9031072a1a8a9c9c7bf0f8a1c241bc5391864a0f4c103534b8ffe4d2a0ccc5450b3213b427593430cae3724243819910714e0632885988a930d1c9c0834a8a8f151c2a482dea71f1bac29f538d9d9e195c37587d50c16200a9c5c2db069d4e2624287ff0ff61802730cf1d1d760a347684e559cae39541468e608c0340c4300844aa70f0e1422283db04b60d3a9c2c46d08d22f829c1c0451eb54dce2359372a70301c48a2537f911e124a9bece5926f730646458cd5253a40429bcc2cd062d4dde72a8e6105220a346ee935d1cad4dd67128ee3026239629b9c46919014dc609a8e24a0bf121482f536f872a112a9b6c1a5040d4dae6e78d1ca6d31a2c3438802a6cf4c6c1e6536592aa22a29b1c44b20620b64351535588c24d524accdcf18491d864ac8760a0e711841d69072a6c300640e8535fa00e08ea9aec06b04fd4d0682c9340a6b70dfc7775359818e0b7a9abcc2519c2326437d825d1f76489c7c1535586224d4e1d6844aa6a3121c41c534f8f061a8a9a6c3ad062d4d2e3fd86a2a6930b648d153478476401c13553458ce208329a1c5bf234d4d061c08eeea67f03fc7ff533d8206066c103533b8efa468a99cc47f08954cde0d293358ce2082a999c8ff09254cc6328857aa6531d6c193531b888a0c5a98cc313062e0b541c05317919a23d2988c76b0ee21a8a987c23f05954bbe230835704961dce16a83108edb1db43b986a2a12311cc84852058b6a4812427c4fb109d422614d908889ff4b7c97743e189fe0f826e2c0351b890aae29a82aaa213017488446a78da21a9a000c0310001444e28a9112a2371bbc88d515b80be456a202c505080925ae288896aa183017486051718a8a)) (q (ReplayFast.packedGroup 6 0x5e40ff54ad851a3b2aa36cc1928da2e223c2c785228a0d12a20c499025a30645c48cd528822fa213cc1b904f1495e22283b50621128e85b80fd0dca097a24cc46109320d9420a9257094551ce7ca8f931f231e2c7c85257882a0d94230843f0882495c05a523d90921d3491e84a48933126441f9250a8bb11849aa83110c9e0efc4134499907e517460692970812304c237841716b211846ea8c2b184a198424c849702f203640fe888d1fee233446f933d20262ebaa2ed2970812517424b84a128a64a5ca2e8497081251caa2ec83f09331264a2e548f88c20eb4a474499a52e126477754ab801e00840c554a98026062aa53c837106a1dec9a554a58f024b3aa51c4610fd61d4c41054a19c5e3634184549f81b207f269ccd390b41510603f819b1d4251046f3549d8e7a526e9cc86a2a9331e1c1a75497832a3fdc10354958b2e1862a49c39107f952469368c30a91f0bfc2254d899b120c3aa46c21500de3ffaa45cec91cb20c8c7745489807602aa739c125042138566ef8e15026a39caa43c64d0b4152166ef8ddb0262380aa41c5450b41520603481caa8ff42ac386947d8dbe20e2a3dd09521c60c52a3cc4eb0b3151de0818e5a9bf7040c5f448b185423064645825b025a09fc94e807504222fa408188b120e64dda6fbcdf71bf551d6033812b00122522a39c4a11b3a12841b68edb20e63b1c146828b1e5e37d438985350a6614b47928f111e361ad401c9205194a51c612e8ce8a8df497c9548838a8db01fc6f348338e1a42ac36f8832a8d7019c0578009025551a637c8798a8cf441c03480aaa8cb17bc32b546391be2232a30c2d9273151062308069288202aa9fec21527fa3ffaa20c249288122c64588d54a8bf1d6c41b545d88c212a2a2dc8890895516623d84a6a04711842259023030e434aa2bc06f212951561258e9ca8a7497c9548832a8a301ac8a2544f86ca02d2040c0d90102359213ac27507fd4e562429394a89b326412e8ce0a5df1d24977544b838e1002a24c75b0655511e2408801287551168be86149c234aa482b827f00ea18626fbcdf7051a3842a21c19b1d3d510601e83c4a87f121c9d8501381fa42dc10a8fff0eb61fbc0ca80ff202550f64008838a8771dd441c5439832a082aa17c8f509254f7621f93dca857466c0fd542588a6504e6e7940f911e42a2a04c0ff040d4c6e230931b07894e563c1877d27294ff60d68124a5e70f2c1e486c3087e4bcc3ac53f38a8a160c9a191daa79716bc69053c3904e4b3c9d9c2dd27314e069c08614a74b1e3409c41998b7e06629abc44110714c5e2a5877b0e4d49de8f6931325714146275853892b33fdc08185f9a7221904106429d9112350c13ec0d9184908de11b840d053a503c2fc8391081a11f4828826f21ce0ffc0dc8d810ffe114c1c8840d08c6256423e903108960b7413e888311ee124423689f527124b3c9d2427d88a6118ca1d942f04fa0f22828c12d1c7b0e0c76e495988fa07d40da909f08960cfc10945f99b02406214ec237281e17e4096829c8bf3503c11b840d07224a6423185f912b2114c2408463081a0e440fa81b5213e03f485b90310896084c12d86ed0eb61c94166897b04be08fc9298659078a4b3c0b88a3f03fe11ac9e183268e4719c47fe45f9825a17e414ec37f0e4635f49db840d07224a64240846308a6124447b8883287650bc9fe941307920f142a2897f07fa0a740f44723890210341c8846303ea06d484f844b0426096c16680c701fe0b7c3918e3c9fc34c5c2484e3d825a114c71e9051092211ac64e8c3b0cc625c42d185af193219ac8d38fe1008e03ca828c8f511ee2334441942508d60c9271ecca518e2502469545f9881a0e4494c84630bf225669db8453092223d447b8ff71106504c11f83c502e207fc3318c9d17fa4f5469345f98902118c206839103ea06d484f90310896100437682d92766494c40a827da0364b3a12fd01b032508dea078e3d046e04b420c825f0706124c47b888308a6373ca16827d01f231942a4c0d71c4909f624988f7110650bc229943b11f2217c47d88611186121423184191afa40c42a4844b059a0b743c3854520364e342cc85a308c609f441383cd0e5208b492c82ef181115262428419088a1e1c8c385490dda0d1a13ec7dd259e1e0c76787ef101a1bec9ab425f890a048c16a8419092623e442f88f7110623d446f8ff708c6075c2298dcf04fa416c9c2905112b24f2c5478a8d15262fe43c391870df61fbc40687dd04be405c32792771111097e2298419073a0e141d7938707b60f7407f812704be06547fe81eb0c72027c020820103fe1c4c2fc8f06a0a30b541708463073a40ac3ab83bf07820ec418b9017019a36446bc8d6104021abc01a86390cc608f46718bfd1156082c44381a1030509f622982e108c650dc828902b077e4fca11bd40f1c7a09f411b9058a20709141e2471b848a0f2a1d9cef91d6a0bac71342379dba124c47b888308a650eca1c88f508c604b41c182370766204c1e443b3892623dc4418453287623d40eb823710260f2c144831b076600fc14c82b11d023b2c6f38ef700ae00a437c9102846f50bc2298dcf08c612146c0942b08d208dc22583330e360f14a1dc17103fe07ec33180d718d11c6e1588ef91df61e2c77b423788c6209c144839d070a0ed46c18ef91d6a) (q (ReplayFast.packedGroup 6 0x34e420583b726e6124c47a8ff711ee220c2298d610cd612649bb8c9d19c64cf45fe81f51b251266230827d047e0a7434089731a72102c1db93730f92124c47a8ff711ee220c2298d61093219ac0968b8116e62e843318201019a4054166844912b22d346c9c2150a8a0ebc4bf86570c1e4d426b0c441090e0c5c06682010cc632745d08ce3267a2ff23e4c4610f9225ca69cc27d053a34e411f8461072212041e28d61295609d400f800d031534e6230827d047e1a044b983b70cd60a241ce93ff1d6a360477c8487283a40c480d8d389ac30b649ef831703ee4eba13ac48107221fac967934b04e934e638b8719259e1e0477d4973876e22a614e937f22591c069b9848a876f1264608829d84fa08fc24c812d046e10645388a6d053a40ac92983cb280a33e41ca81711a0e16bc33280d9293e33fc449891d076e1ca43a987410abe1a8c2608cf101521c04165830b1c4d0ede24c8237053a40ac67c866504fa08fc20c83cb02e2527c449888101b204b4a028d070b5e494c21f93a727ae118474e831706a2435409c8c8b1ffe37ea14ec3b705391cde2f38f24876f126411b875719f20364409827d08323b741858e38853b09f411f8461053a1a0424c823714e209f420c873702e20edc0c38185115207d4243948d204522a624c8c8b19fe198c5368a7117d2040c33587eb0a8a0ebc45488b1a34e41842c148a9825a03346e481fd0b463fa239bca6d14e2106411f8461078a4c6c1c980e901e2008c04a81f2853b09f4096873706a2126411b8cf901b204b413e8419280a341c2d78cff0cc629b45388c8b053a05c40c3949f1126220409c810317d2121c9fe429d893208dc096827d083250146838c8b19f203642d78a6d14e208fc23083c5263610fc222839119aa11bc4548be927623ffc86a83af013a0a7416348a9820604e443e8ff7040e06540f64737883208fc23094028d030b541a88310875f1deca52429da6a21b7c9cc92ce84fb1264096897304fa0ebc394874d0eae0c1c1858381053a4064212812d046e30646838cf90df616bc06c8e211c5a38bc2f3853507f23764304c28b1c450ebe13e897309321184170839d0c120c6c1ab83af084a0f4480c864f1b22209c1e087eb077e35846bc86af006a08f445288a9200a2554458849311ee220c896854f0e6e1a0438c8d93067242ac6bd8d6704cd22c6a368b88875f09f4304835705aa25cc24c8461046e1034458902b104e1934327865919fe1214091901720e60ebc18b8d3929653cae30f8d029a7333e406c8d070b5e306437d8cd514da29c42389387293e3cac3c38d389e5717dc7954d398e2634e407f8127027200ec0f5949710f94e1e2388485111a224c46f888110c204e43cc80ff0eb6461c3f79386916330641ab8d070df60b5423087eb077e0ec418b80cd090a51fca504495892a04f2304c27d0932118409683810c1222c29bbc663295d182624c897304fa04b41c0860918220efc230883b104a196483893b7281944b62299419288130465c4896f8c6233fa304c12d093209f41c084610c1222c641d88208c131264096827d0702118430487c990763752304c499046e25cc1d883bf1832322c2068cd504ba09f42308cf901b218244588e231af60c22304c441062e121c60c8c8b19aa09740968be902064ddc180d0e3000e435213ec27d225a25cc24c8d7d182109f6a5487570e9a1d4c24c8d7d225a25cc23082e1073a04b4a5b8eeb084a0e44240844b291e0c0475983cd1c4a1acc018823d114a25bc30494b904f918261e8907523420fb49818ee11dda3a7c77286cf0c121f243fb54b99d663b24852828b120a3794203803d1d1d52dea5488131ddd52d6a5a8b88a95344b423094a9296e40ac4138659092623dc4419440a96f25cc7738d7d08c20b841ce812d07820efc73f83111d660c4c01a822905b21abc11e88a9115a255448594b721ae153c33587370e323ba480d94a4a96f00ec0238de524123b7aa54d12d12e612640968c19171201fc6f294b5205633e406c8cff1c4a05e4a44803b295239faa5ac3c11cfe51b60bc8cfea25b25cc24c8237081a30649bd912d0ea61d34683945d8df651b4772512d893208dc4b9840d225a4dea9bed1630b414dee66a8c1919164dec9be9011020609fc5f481b3042550de07f8138a7eb17dc406512d85aa1214a2e502789d618524b9c973204e2d643188c2aa04f4fd46c082e1073a409c2a7902b0eae3be42429017076a0edc75a8e810d5e00d411e88a912aa1cdc38c87871df5409e76e93f5204e360480c8357225a1d4ca1b86fb1dee51b638691618dbe461a896d3f51dba25cc6c09019204e0d5c242901705aa1184a1b86fb1dee3c0424988f711f6220c440912d104e1964a20512d9df211843f583b522c244b418b8eb51df63b2c066828b0f1a04f2a20c45326d607fc6e781791735409e9fa905b09324fd44b98d8120323354a368b8917d251040cd8ea100d241a24b9cedd27ea0d5c24c82e1073a08dc60c8d071b021bec77b8485202e4164813854f12e640ac77c83b5076e458467f8eb51d023bec357817f0e321cdc9b2823ca04f4fd476e8499046e30646c08357090a405c68386fb1dee1c4c67c85af01b23bd47138535060a461c6f390271d6a41b41458ecaa967416c5f453f5825a126476e93f5070152c63318453295f) (ReplayFast.packedGroup 6 0xe5481880f90cd651f4a5c88270ea2242aa5cc27d025a51f405e87eb12150316096827d017a118c23b8417207a52dc22280f321d603149a754b7a7ce1dc2a59c45105dd36ce6d983cca0c7120c83154af8b4213ac2f354ab88a20bca9e1ca6d14e2118c3f487eb102633fc48593c3230e1ff4795410f88c6043c41354a5a1263722993c3c900920f1a3b8d3270ee1525e008800701ed51f600e800f01e522c63358545116151b627280f303f2112aa00c245280115d601d8574a8bf04b407c948528f94d7e6b986ab00564d7aa22d4450c6e18c46885445974218bc5c9537da0b202f29bdc12d01f25214713534fa6fa0d3a984c129231615143c391870b3a520c2df9180a2071af435c83caa16713aca22419f833e066c60050178dda200a6f1c2db01950d1e1148227068d37261e2876b04a9242e3bf934e8187030c03a83448f0b010c02283ca89cb111416d80f30086440a061c785069502f6231827d017a04b4272840908160de46be840d0722120422580c31c4a5214335890b104e1cfc9ac82df1cb20024008812f01563792485c27d017a04b4272840908160de40618e25081a4c222a8cb670c6231a2061c27d017a04b4272840908160de423183911afa1204225840d01f251b42a880c30cd63794842882705be03cca2f901710760efc3f594b50d22001c7f7870d0506198c8528c2a89cb09f405e839d025a118c6f1937b1bde0dfc2728e25290a19ac21282891b9237940978135004e396477194971046209c775873f0ade3b7c358935921663acc11d88ad121644ba859cd7d075a0ad42258ee5105642caa4bc27d09ca02f40968de31bde0dfc712937b26130efc1e08eb31cfe3bbc4098ee705d62d9c0bc8c689b9309f405e812d1bc637bc1bf937b084a0afc77294a5025a378c13e8def06fe02f49bd84e51c4a521421282b31d660e7415f8ee50d560a24018823b115a242c2a787eb296a4dcc4bb88f7110650b437c8eef1a7a204c76f8ee70082457c3c885311dc5139605e8de326f604b413e8425051237bc1bf8463073a03e46e48de52956525c75984e5005619ac2a788271dd615e42b986b31dbe4c2477144e584fa02f40968de31bde0dfc6f28eb300564dec2128289073a204c1e08ee71cfe1abc11d88a5115a429c43694af0552415c7728ee10d9e016428684e4a95f37941448ec900ae463c0ef862f1741525e09680f90cd6118c1df8245104e43ac2b99496a95719ac2a78463073a421441185790ae60efc76f8ee31d6600b435a93098a264c2411d4dc9825a09f407c80bd1bc64dec2128def06fe0afc01d8ee521d603cc86480110036007406280ad0b7e37241d794a590163baa6f7c27d025a20eca5294aa9bc7118c05e827d025a105441f847b295e12a26f0cdef1bc60a346f054afa4da0df2a55c46304fa4feca54d4851c71529623193fb01f15286335874b1ba1525e72c81331dc5522607c94851c49405e80b8b72a90b035c06c8c64a3eb031c8fa547d9c4a128471c546da91200ec00880f2a8bf2d9c03f8c08a6f702f413e812d046e10641bc937a9c2b521470a812f0266392aa25c6311a4d509e3948820a76319ac842873f09454ebe5b9862719414e7e5c486271a054c0624381c7260148ce3fa9232a67317b432b53299076509a979cff7119a081c1928195240f096c1fe512d8b7e413a51cc25b265121de06d8e6a8ee31dac90383c48ed70f1436383c88e031dd42a285c31b91190e03b81d0898715142e1859d0ed61dc2123c3912671043e1e386c3273d02f605e810f107644b20b0c66b02c1043e08784630e02208441187290cd637ec9d8410f817a09f409694271076043a0b0c74b104d043e096827d08c61c04411866b01f24eba05ec83f04fa1f2405e84630e0204b441088230e5219643358dfb18e231942d780d908f6421c97984a50e3e45ac0b8837d0eb2527c1238893078e22041c88139027a040c03e8bc1287e0b1a05ec83f04fa30ec3e48ca501ae116451e8a3908c61c041ce812d1042208c64e87290cb219ac8f28c99111a224c2d78881118e24744b88561027a157c17982f10c8602f4029802b098610cc11683cb078e05c421f8391094a32041be82890476229443b884d021e06840b04dfb88b2035c1678dfb28834f44179471b830e1c6aa0ed37718d149ce131826124e5506603781ca8f9311ec3e4540d81ae0b3c1765405a34e15eca01c04721d54ffe41b877b0f024e72380d2970e0244b29c9c54512fd44b6096827d284d1c06231929704fa04b441d93fb01f24ebc9d8845901ae0b3c6fd88931106231c47b82f30e5244b49378700a25b20ec23188250cb24fec13e812d14e229b467c912d12e2168c2d48cf1075e4e4a9d8c12d04fa03e463280d91c4d4ebe13e8c3b01ae389a9c3c491111e4dda99ed0e3000e43aa896c10320e22fa286ac3912895408e2ab91baa02f01fc60650158df21e6a74ec473119a517c1954dfb88b247949b5485390a6022a6c9c47b108612926b0c959111934e635f86b90f7d25ce06b8bc08ee3170c2ce87710d461cec362857a9153210c1be47c9908649b224ccde71d960a3c77b43b78c62327214ec6dd28f909f61db827d205622a213ec27d0eae25ca13ec3b7092623dc441829d08a6126413e89cf26ee2a8224ccaa526ee274a13ec46104fa08fc14e868112e6))))) (q (q (q (ReplayFast.packedGroup 6 0x47fe22f837322e937ee3f18fdd178230ec23980bd1886115c6fd883f18ae400e9d284909bf71f8c61d8fdd1782040c6389003025a37ec9ad5003817a310c22b948518ca3a766e785af1fd137ee23d845f017a310c84287511bf64b6c44d4dfba7aa31b497c93fe8fc737ec9f38fdd1bf62f3c3f191f5191537ee7ee87e3266e0b3c05e8459107637ec23991ff1966400c2398103017a256474e8481195147fe239810308b20b3c8ff93c30eb6226c47b820d0c7220dc95e8481111a25642458cd49bf70b3c05e8bdb17d24edc9e18dfaa66f04b41bf9336a81b1d6ca02c48128794cde0968d7f059e02f406b8e25267a39640818bdb17d24edc99b8dfb91ee47b23f1c7c90fc5129623a840f09491f8e06b845908be3f7405e87e317b6333463c8103059e20fc23d8e9d26be230493d47e39bf6329422f883f08f628fc51d80d708b220dc41a87810ef6064c32c866b257a326464e889311221cc40c088c711b20bcc219938e8fc31f843f18684a71f1f941d44dfb9fba117c41f847b106e20d43ad87810ef637ec8ff847313e227d460281930cb219ac4b885af17f137ee08193b513e227d40c9866b17f21cc46fd4fdda71e3f7461d8c5708d602f4621940192ee4e9647b92db91064b6a93bc66b0e961514a024fdd9fba484641d9070a3ff0b3c9e192109fbb4e3c05e80d71fba32cc6668c7908d60b3c864927723da03fc47a88fb119a22049d2832a9fbb035c9c7812d06fe47fc6068c8b1dba4324a00937308263f745b9540188b2123c9f3c8f71106508a8ffc0d7271e04b41bf91ff219203fc9f3846b08de306466a841317123f7671281771fb94f9e16780d708b207d49e1887f119e23dc09c832b0916168c3ad8c191a0e4d4443b85b519f233c4335854528f2195c2cc939f0faa1bac2098802a787035c44193370c7a4af28ffd38f285146ce02191b323fd4f060bb93bf83022e829c7c45f107e07d423c90312762517c9c7523fa4f64f4491f538f88f2117c94a538991b223aa9bec17717014d7e3948731210a330a99bc4591106230c42b81fb26470e7c17652f391ea47b296dcd7118d147d623691eca36b11148735161808646d280ec33d06fd0d061a091f49fbb39fc02190ea9d7305cc0be885a9c7b35c4615432d8d7a095a194c32d08620ca26f7c47325e536a6117940c9b4f4b6c8124d7188ae198c0c081fe92e700f40c4489d88e24cda402c2cd06291e160268eb88ee3224446c83a48adb069433883dd113a082a198c36108ee1292163c48b203a0e9a13ed041075109d60058013015508de18a8311039b01147b841b98036003407a40c5a95a3bda05ec0bd018a11f41c8846304fa04b46f781b90812102c1c18d7d039a19ac77782371dd6209c3a88275058e3bb213ac80528fe3b9211bc39108c635f420684090fd6204c1df94b51dce3acc229849311ee220c6d382eb1c4a51f49c49186839b04b406281b9081609f46f78409070652220dcc0bd018a11f41c88463037208dc873826f07fe09d40e683c9078e091484941cd8722118c3f487eb1026205440087ff10520b1c0fa865303ee19540e68fdd1ae10b1e80d938884eb360423182c70cd6208c842873f1dba02f406282370722439c0dc847d2062112c19882752192423c00b93c0858f02f4062812d04fa118c1c8847d058e52a211bc12d04fa37bc94b8e3c837304b413e80bd08c603141c8847d058e1dc481e90e7280208dc0dc81af14e229b42b680231a864f9a3b8c12d04fa02f423180c5072211f4163929704fa37bc0968383046e15b471242c7858e03cca3681f9296d0b1e02280430789031605e905b04fa0b1c1ce80bd063603143b8878512e615b4236897711ee220c06b827d08a6369ea0e8b668f0b389c7128425055a0a8415d82b9051238847118e2f26be37622b6c0d718ad13965f48b8903363352163d37d08c602f413e812d01f219ac16388270e521d4439f85730ada13946d382ad0f0a111c6d483cc9b4f04b413e80f90cd6118c16388270ada15cc05e8d7d0f0b1e1c9df44e5890a51f42728d810f0a4dbc81890eb12161a8c138834e858f09f409680f9018a51f49be8463017a1fa43f582c70762369c409916105760ae42429187288a16fc991938f0c01458605e8771019a04b413e80f92972369c2428813018a45849be82c707621fac3f4947d08c635f4a5a8ee720621804249890b04e223ec774834911021e34a1b51619a0e50b422993852335369e096827d01f2118c84285790ae602f49be82c7077e0f04144831b1dde0a8415d82b91d8e3a347928f111db63cbc6fa80351b4e22cc6b942c78fd61fa4a3e80f908c613946c08f011026121499d903108964b3c48583b504e20d3c875803b22c20b1a9bec0c50ee209f4231812d01f21094a2e8e3c8ee302f438dc83f20b1031613e80c50d3608dc62b80d70e361064713471b84fa315c06b80bd025a3894a0383828d37105c94b40c588c602f413e812d01f219ac06282370ee210642a2937d2786209c38d857321d652ec34d8d7ca9771e1c32b938d22f952e6231945d90764fea3b8c237025a09f407c866b08c602f460c877102c2209c1c18d070ea251723b8c0bd27864162062c463017a09f40968417207a03140fc84470ee1031620b94b9018a061c01d81f2a97304b413e80bd08c611dc20b903d296e) (ReplayFast.packedGroup 6 0x121c0fa903109462092903c46b036a084c07f841308ae121c81587dd092223d447b88cd1106235c6b89207075205c419484131002349c31281ef01523442903c433070a481c1925275890e4b3493a846b275d49d69668457091623dc4418dcf24ea2e6c3138d20a4eb4b3410a81f5205619ac9c95233975243ce3138d2ca1b31d249c690d90e92322c66a8387010211bc243888d11be49d444988810e920b441b48d0721e648cc67c50f38e920b4486c8cd508ae0e1c44888d920561f741d4818119fd21de2d792b481031d246458cd508de0e1c22b848703ea0b4417080bd171208540bb84211d02360c87988770482012c01e8e271d6a3bc40408de6a1b31d246c7cc8b1b1e104c67f90d91ae148c64149349269543660da821301fe22344668cff0c3e340c4008329a6a20ca42014d8fa59a4e7a556c3cf035124be3ad94688e931c6c3a44271925e09c23a4c47b05a2117405e883f1baa1d244218c0f184a4fac22b866501b2080444988811cd65242421c45d21b11d2616880bd0e9230ac6078d710302115c44888d9155a210c6094aad907e423c8068c2f0c422d623a4c45d06ca363c05e874916fa18c46634749907e11741b284a5287e363c6ea80bd025a115c9b593c1112223643a48aad19023274421c387271d1d2622b883f08ba0d942528d8f216e37543a6874910420b5c3ee87cf10861fb41168705062637ec1624aad88ba0d946c793c1107e37549b584a5246211bc9be8aac89471d04251537d870e11bc22b90b70fde2234449889111be220446c83dd075206543f2821301fe3474919c0d91cd52ab61c38457107e117423d83651b1e07d481890b71baa2ea45568d2502ee373c446889111be236491983a91a5a1f743fc88210ea64692918cb810c62338a8a0c46f2461210e1d383ab070e4df23a4d1410ed2210c85b876f08ba11ec0fa903106ca112ca6094ad0e925312a63c45711aa236c47488950c7a490a9c4c17708ae530c1d2863d2711531685b87d72349530e22b81770ee2490aa60d03108960c44a5687d704861a8aa5fc6a326961e0441c432984b61d6c19454bd8fb217b41cd42378e9a08dc41044e5971213940bb8ea129773a0488390f2a96f0e641ff54b586a209bc23e903aa5bb0e1c96e434381b2330a138c2d504e20d0c3518743234552b634f8021073552a600c800b01e9522612192a2a90b179c2cd546d97b635c45fe536b88ae35c49b5545f8602389271ec49111ee220c71e543d9902371ca1bc8f7110635c464e538d9ae233fa09bc0bd1966115c6e788931102036409c8137271a16a403e8cf10e1213ac29f542d88a650c2a11d3f3062d0b1e1c382c6a83f415c2d053e7911e35c29e1c47f017a32cc6838cf908ae03646e785af11262204a0f53ada336490a9c6c5a30b8604e406c8cf8a55b089411382c2a3ff16441085035830209f2816c18d02f23a026fdc03b01e9363e23c903490ef033402181fb031222340b293ad11d11f8e22e84a885a302f43f182d11812310c43b8c57274a124a43bc45f107e37ea38bc74b103d0b469f394230fc602f4096845905a2303c60c91ff175e11b424888f511ee3fdc44193c3257a0b3431c820d01fe121441d878707060d2a168d3e728461f8c38b91ff107621dc9c2849311ea23dc47d8ff7110240b424291870f0e1fbc44191e5017a331c44192bd0c7a18e406b845903f6237c18d8387278605dc1ed8d8f059a096c602834f01fe04e409b85b505a140b606b8459110607ec0b892bd0c724e1424280bd19522f849e181770f0e3ff410582cd170203fc0ca834b069e4ab415181e890ef121406b8459017a2fa46598cd51a0e0e1c8c387870fde21dc6e792bd19f2196431c863d0a8a363c43e902d01fe520c9c68449255a3602816c0bd19660e1c10781391a06168c2da942c9b1f11c47fb88df11d208341ed82cd205921de23880bd19660e1c06b8459111a224c44a8ff711be2204463889d07b6340c12d8d8f01fe21dc09c8cf90b4616d42a2942da8f233c26c7c349069e0b3421a82f31b06365415d878b1b1d4dee4418dcf19f14ad605e8cb3070e223444988df110204e493ac0ff042608640ca92751a0546d60bc8cc68e2f47fc3f1847d04de116405e937b285a104c38b8bdb08da124447a88f70f0e3fdc44192bd0c72083410580ff032a46d41a747178fc64f9c13791ff26f650b4209847d08b21c5c236849111ea23dc7fb888327864af41668639041a082c07f8195069e20a495a47178fc627c44fa8716a85b11f422c80bd285a2f6c5be846d092223d47fb9187223e2004665542d81ae116424988f711064af40fd863902ee2d347fe846d01fe4f0c1669498a6f7508c3f191871002257668188b58c3e33fa3b3c19503e11c5e9bd8ecb07a20c6c8c387871df61b5413388b512ba1d9c38b871926961d4477c53cf9002461a431c86309251a0e0da93ce85a3035c22c846923da23dc44181fb005223d446f8387278640940b983db04420b4402a808b10d2219c42890050d0609a2896c5450672520c896859ca8530af40f95423907e4f9aa0ec1771cfd4ffe9e08e7ea7cf41643f152a38fa61fb293ec729254547fe82d87e29fbb41040fd4dfb88ee49f23f1c0bd1fba1f8c6048c43178230ec22b84731bf647fc62b93372862319299bc83b25f34fec96dc43724d9)) (q (ReplayFast.packedGroup 6 0x11ec41a92d908220204144883324620b441a9845d08f602f48d083e707e2421c10a8d351caa4ed437d8d8d07d638bc1a1818d27823a1a69ac12d28ea16441808d351cc2112c17d8608a6d70064009812a8c1304b418b90bd1bc204d43048e20a1bb437441a52d981020a2409692d927e14cfe2cb85910a6d000e0018316a5b348c4953c45d28b14a1e16182c101521c2a93fc1f520624ec2419c47b08be20cc35c86b7104149d60b4923a813b1064122809d058148ee3eb839a87bb0e1c167846f0656234447183dc8adb11c42b65231a0b20204144812d06fa3bba903c457240d48b61178c18a40f198c91650d18836513a856c27f26ba01d40f45069882a4a1a831c07520d140ee1178ec69f2f489494188209f2b08bc7594f918fba509a7bace2721ee3ad2735c387125d38f622783a89bab13d403d4d658dd642b24acc41b24fd21de167845510ad1d26a57859c84e3230c42b83a105dd02063a48271183202045d7846d08a602f471e8c0e85a311946ea408181024e6c1684329a6fe490a138c0810e920b44194887706a209c43c3848505aa40ec12d9187017a114c9c2848f11ea237c23287ef12b232a46be92a707b525663f78453270a123c47b8883100a35c4671427188ca2fa466a878708e202f46598457070e29b45388351090a417c81d80ff04b6083c6818ecf0fde1fe41ed827126f6238243bc787296920161c384691b8e4b641ed432985a2020416a835120c50b1e232844a81031d2405e8081181e303460c845708d638f2040c2d108ca02020ccc591234d04de36287ec812b03344024081812a0b4405e808108a604dc9db819917b631e408182c7092223d447b8ff71106083431c8201019a4342163c0bd18f22f6c0818e59025a0d0ca2f4199810204dc9db8453012a0b4424888f711063b749b58453092223dc4418d7111ea35fc05e875720561f740cc8ce3070e0b1c474822d27b10666209818d27fd04de0408453017a04dc0cc8c792826330a0ccc45303324dfc9e44199a6d6114ca074137890e07d40408453012a1d2416880bd025a04dc63c846b065237543ab902b0cd620ec3ee8ccd092223d447c88cd10be432407f819906560b342259489062106660fa875b26a21fbc0cc880d0df232ea194c0bd18f211ac52881f5090e40c42298dd50eae124447a88f7119a220c9c981b508260ca466392310cc6090c91d8200826f02042298137287a020409b9373040a114c04a874905a20b8405e849111ea23dc47c88cd11be220c46b885f1ae21d5c815938d0fba075c86480ff19c64b2c1c382c7075208b40b9817d06223dd4166944926a104de040809505a204dc9be81f5090e40c4229846b092223d447b88cd110635c43ab902b0cd620ec3ee901b24ea06d420983291a5620a491886b912b108663ba9350826f025477740818e9202f46458cb308ae086467c8dcf111a3fdc0408be91aca040c9ea81371a05020605e87491966115c10c8cf91b9e036464584871f2233542378e6b1076020443b8d069cd702f4659848708ae33e46e788931102036499f8e6b20e2341a7c8d211278508663a4809505a208649c78c8b17d2040c09680bd19661d5c76e8e59082651ec5c48013000e3a760bb81891cfd086605e874919660b4410c8cd5070e40ac3ee8cff125f115c4974d8f9dce3ba43c58ee492b33e5c7c88f94843302f46c78cb2812b086416883690e9202f404a895917b631e46598ccd0686330c08184531d39256604a874904320b441b48457240d025604a874904320b4405e87570cd64e3c9db8453091a23d447b8ff711064e7c5ed8c791952040c4ac820d059a18e410080cd28454e7e1688749043202549c78453276e123447b888311ea3fdc81587dd0eae35c46718bfd193a0b1c4ac8103045a0b3410683170c7250829bcc22d26f14e3e05e902b0fba32cc66a8457070e33fc497d0351ae1139621084e4812b086416883690e9202f404a8bdb18f232cc666846b0206114c49783431d3a330a497c453090202f43ab866b09223ff447b88fb0c7219c444188610402332c06688010a8a16049a188390b4624bc65d40958e920864168836908ae0254903cd65276e4e3c2474d659916341c5f48cf90206036474e40958cd60b4481587571baa153c24082e1273e104c6c090310a8a406c84b920704861b1435c8eb51de2410c77b8d65061203c40748519072e008c04a8de6a73f4e7c24988f7110635c464e8219273e124c47b88831ae2115c5fe93c102063ff4a18c63903fd4fae0818d54a75f006c00a812aa73f1d246085207a462436624094bf0ef620e237ac75f0dea1e6210cc2d10e9202f486c8c79196611ac22982192862330a10cccb308a631e4235848703ea40c43ab902b0cd6124447a88f7119a220c9038cc72596198c10080cd0c3e332c10c80ff273e0b3416c832b0eb64d4449e92baa73f112ca448316a40f32cc2298c7908d6124447b8883240d4e4e6598453240f2df49bb8cc6a1b30b443a490d9240e4e4c9b98457092223d447b88df110635c46718387273e44927bac3870fba1fbc451880d07b640942fe893104c23dd40d3539f832a06dc1ee87f51a4d4e4e05e938ca71f23dc441936aa71b10840c693c11d01481e93a920726fb50dc249520788ae481ca07936aa56b1d043a9934a8653084c07f83288947) (q (ReplayFast.packedGroup 6 0x432a15bc2b706193abe15e8eaea9bf1b4c4a154dda14e13a2a6dceb51d960a2c6f354d9807208f2a6bd19b1fcd53564418202a7cf4f9c2454d0d9a1a2c9c2d28b2e9a1b16cc2d68d0ca54b436c9524b1f8b6216dc58f54d388be2082a68c461047e4d9a9a6c3cd08c211149a654cf8e9620ec40f54cd88be21249fd54cb8f0216628d1c73f23455326227848ea98b20fc847549f88ae07fa900c28104fe1a1c90053b38cca527a1f0c05907c14db6238936c8aeb05242ba533b85ba4cea96ac6b925fd378e22b92d4824304846f1477f8efe4eca96bc02b1d75345e01a8d168bff4b5c2ff520f851e483a425c66910953d761a38f5c9cdf018c737411180de04424c0c4af1301530622994aea8ab1ae4a2a54b588b208029d8d3b11fc952be8cd82009ed706147b554ad88da447aa4dc19502e207a24bbc46d12ed4636081918c9133226433a4395845611141ca949aa0db41b430953c3a786135aa4ec24b0d95524635182d92939522682d8378a8eb118c4135471a2ae1682a34c63b0925517e2ae8e2ca89f0894a2746f189da1bc2a2dc6c1009d091e0fa8246a7af118412493d724ae0f12a2cc0cd28a7114c100544f84520c427b5c5ed1ed551363158d08a78701349e154498c4618ac5fd525788c2495a544c65d0cb62a22a1ec463259e209aa1bc66b0af550be0c58dc8a84f0e4c1ca9464a8430a1c309523f890e48fc10a541981ae28729f8c43f07994fb611293eca47f121c9a892c7201a4fc491f40ed81da008aa0ac39109020ff2605c47318153dae1c98f6a818b031475a54138012001c09553ff8b5a33aa9f8c6a10d2e200a9b1c46126c54e8e02193a2a7db089c16053d991064c129e6c46b2799353e6a78d90a48311849204e5b9cb63bd40988e26a7ab11ac7a24ddd9bba397c9ea8e2ca55718d495553d5825e37b272fc1310266376244cc8990415377672f8e13026a37729e4c46d1ff54aae31192aaa6a70ee49a94c1d872230729e1c461008e012c9b353719dc64dc46f253c18c464ed63158cfca7633fdca1753a9830a061c093539f836e1852846cff721194e5e818939708952c86315863316414e4e31a8b498c562d22983c23f260d31ee239847118f52d563158b54a71f19bc2368dd2a71b18ac563537d88d20f6a9bdc6351709082633782089b9b18cc6e6524f88de493a9b0c62b15c94d7e3158bf4970b18ac5c252d98ca21682955c62b173d49fe0089360a47f06dc9fe869f0d2a200a918c367014605442c8815aa1b7004c0038190a02b046496443d988e60f627c8c5a720293d169828da3911e47b2469c69f0d1a1fb2462c48724fd221623f90b89067046486442ef81c21cc491f427da46241647c8827d199a18241778c428c1311ec86d42efa4262f6c82c8c7908e6303c5268a51210e1e043bd875b08f620d422c82ef195209741d588cf1186117c9af819324f619ac0708cc285df423c66592d90c4e2df213ed059246211ec7c890db08be48c482c847b106a421c3bd87810c12234c13e945305de28fc51d8c81187608bc37d8f971066064c7a2866b193a51340c080e10e622312177c47b24624164843877b0f023e4446988350eb6484c13e94530fde49d47cb903104be19ac6d1847305de3134634838708ae06043f2924f25560ea2177c22f08aa0b3c442845519c2338c917818105dd368e5e08be108ae08bc167846f110b09746d1888484fb283c5058c131812115c1c3845f032619ac6158c2503021f9413e922ea6d7108c25348d3a46241647c8847b21b6117c4694e919d6a488477b48d3a4621824469908f243e3e5c419818d27821bec748822f246731b430f8c6891a7423c61792d90c4e2d62304d059194a48c48438f91242630142398c3108f620d43f7875b246633a43048387249e239446983ab18e2436e22e90daa467423c91992d988224a5a7c8c08115b22be4582847b106a1fbc7c88b11070e11bc92788e1110635c45994f918102423c59b861f16650eae167832685df224c44888c711b20bbc7c883aaa4fb35c469552758c9e49f44445231a4620dc423d9054925f1f944975231a10e1e043bd905901022cec57c8b0508f620d44d889ad1086115c57482cf08be064c3358b2d166603843989441245d484e23c90b887b33fdc46f88e9040e0c741ec419fa342497c418419d833e0672834c47b20d146e62a285bf0af541f620784150735369e1f5844a9a6b4daca0c419f833e4ea23f1c019072e484a304cca528e230c21fbc4211e010fae1fb927487cf11a46d3408181023bba1a1ce251bca04bc72c41699ee2095c3618820810711ec3f1408181020a2409693f124620d0c17b830525b20d4c22e847b01020a2405e83e7084620d4144847b017a0fac3048d9d08961f5c1cd800b04ae1a1c05e87d70736200c0b485ed204e004c0058289025a02bc6fa808327da39a2304c47b025a4dac91d9087089616446a191b91b1604d469843eb88f607d48a984fe87cf48c41a182f725b2117423d8d9d08960f9c41a4343a5b248c41a9845d08f6020414480bd025a0b44419834328a6108c843883507d6182472a93b50df63af4769828b289a37842d7941503ce398474385e70a6217d47834609825a4dac2c8830124763984304872905f6516a1f5c47b106a421c372845d03ea085496f84ff20fa1f5c84c88208687) (ReplayFast.packedGroup 6 0x5e6b88ba0801f4984010800f002e18ac4f64017a4c20084a849261004219bc46989cb002e12e425e89cd0c2a06547f28ff711ea24d433b84b70b46197c33a46778cee005c7ef8a54801f003c4e54a6b822e4b2200bc01724c229ac01049cb93962a5a54ec8f51b952a5e9308020952703fca454a7188ea29c2544cd7d08952a0e23d883894ff3b6479c83231ccd29ee0b881fe94ef11649bb4a71881245ea52ecdf705160a447c64a519fa23b1a51bc3e5089528be7198ec105d63cc200bc83f145d003e00b800f247d28be00b908693b720fc91449bd907e421a4dac477208d005e3ba8016935320fc82a499d8ab2155c71849998b4619fa464c66b0eb1226641f82d08d2b3c14a2f8f1e8d1b02940ac44bb82e203340fe42ef88b20bba25bc4b9096e26a200bc6950d1a226400b870b097619ac80d4017913216fc00b44bb9b3a20a485040179132232434a868d097212dc2d184bb0a7214dc38680a7002e19ac78a44bb8b46498401084b9097612dc4cc859b0cd615f480d81411af9226693080210cee226453b85a324c2008434a868d097212dc29c85370e1a029c00b899d1369226644c8591119349840108677097212dc3118f251052545c4648a7b1353294429c4899a4c2008444c86230c562a7244cc78724c2008454490c9137a12ec25c859b0cee19bc23988990cea24d47fb820d0206188c4d448998f0e43244de847324c2008433784b9097a18540ca8898937b498401084b9097a276c3118635146e26f44e68615145e0654a8a49a994f6172c4d44a518d2a1a3425c84b70a6e02a4386499d8b56267200bc5a3002d28fe32f801c936b2a5c2d6950f1369007622994e4802f12e400b84bb003a42c42cc4999933226d42d98a82933316dc2d88998944f34342d58b1e941f4f6449b49f581c238e24e9c83b24dd273625c84bd037a34ea469c83b0972005c25d801d255e1dd42d088d320e204aa4e5c6350c56272a469c5d111a526c632f897091a712e425d9504919318d431189cc8ee711943a688208d3f20ec16842fd907e0202010c02114e2124c0108a7108a629fc47b888303fe198c5524257907e09f2010c2fd0042003c0c8825705fa294453f869f11a63a5234fc7e51549095e3b9869f147e0bf45288a7f0d2a1a340108017001e127425089d306e60ddc1b68a0f04ae0a0c4d8947d144e08bc06b8e191c76062412e88c893a71dcc25089d28ee720fc3b989d385fa09f2464d21f14b91dce05a869f147e0bf4528845714fe0dcc1bb836d299a283c4d88a27152636a406b8665119102d641f80b48d3f20fc23b905506be0d8404089b085ff1d343b942fd85fa283c7eb837122c90bf61448021001e3f5c34d818b05fa102452e82ff147e097434a8017228a29fc73e42ff86be0bfc08b826c85ff005c52e89d314fe00844fa81cb033639e217ec28908b629fc34a801705fa29748a28e9304ba4a4451f42fd94fe35ac25b8e9708b61a34007869f072211d49749197078a372417e82ff1ea2386c74c855d15253f5e1ce950c94ff29fc7eb5513890e4b1a9cfc463079115b61c387f50ad945d61bb91749ea312ec25b875701de410a53fcaa514fe06045284a7f8cee29fc34a868d097212dc9cf951308323d429cfc67714fe05c49cf9513aa1a0604552539f814a07ca7a8cf51014a1c3429e5253a08a494a974c39108120f2253bca770b562a0a4cec5b713393f5e552817913a53f466fa828b1db529ae3158a6a9ea312e425b85e3273d19ee333867a9e2b12ec25e81f50cad3c4e7d58f5105d6392233bd5190a063c5433b8f131fa119de7eb84b9096e544c9748676aa2713e4a898fd68cef19dc319862f1549546625b8f1509723c0a78ac4fd0a2a143c25c8f131e293f5e25c84b71e3613f47884fd1897212dc7eb8fd30a363f427ebc5090a063f5aa89c6950d1a544a938c45d24e1545e25c84bd0c2554563378471113119de25d84bd0cee195a789c4f90d2a1a3425c95151e26544c78d5515aa2a1404a8b8f251bea1a3434a8eaf1ddd545e27c86950d1a1c2c3db87b91dc5545627c86950d1a12dc7888f052a271edc385551186ae3dbaa83c367047e0c4a9cfc0a50a712a7625c84bd13da2a749cf9506aa1f172c25c84bb0232166aa86c9b1017a2942a85c55b1e11542631586231539541e31a89caaa0b1dd42cc51ab8a6a46aa8d4c3e92351540e34386910eb154060359176810b04bc04254ff80a604cc28f8088a9fb1aac37f54fb817204bc8ad4ea380824022019c6ad0065180e3018ea30c0e3c62301c6050c063aa2786c5f70bea3c32047c4fb011e408aa7cd4f918621be460f54f98df61bf468c44cb8072132a6a6c0691a9936be14780571b5d132602f9190806700cc26454f78d9e4c2a8e1c04923851e960a780b28dbb1b743d25169805a278a89cd1690115063e024818e8a331aa428c9138a9eb448c8c745778aee432aa79c045060a53c60a090e09acb12e46b254ef804e04d404444c98aba13228f9c51923e553b60c5929f032153ae35e82b1060e094a39ac78d0e320bac39a51478942451a6d7c6d11b5d53a66f08291051e3ac21ecc46d089e0e1c24583d911e9539e22e836d09515396236866f2115538e01a86b3047907361df81cca7070ac49c1532180564c829c1c305270553862fe90ca9d5f14d475750cb8db6)))) (q (q (ReplayFast.packedGroup 6 0x28b24e3c1f5138d439e2298a489bc719aca674a498cde197c24794c111ea23f40668ff71256083433a80ff0b460552523c46d08d2277a1a2c2270452120c1a249c5938a378c52349c7890e40c24dfca49137e271a524c17902ee29227bdc0d723a92a2623d82290456117c5444f7385123d3634b868f0e190d1608b83448a2314447b94dfd9e9a37f41458f7a9d7b08a4115845d15113abe3ab8465289d396e23c9490937f06044df4d8988ba0034114822500360db46c4944e9bc353a46f08ed305163af22c3c58728e138ee05193ec9c6b11a42358a2c9c63003400d80f305a206e2716c37f044e522c4c84e2b9ae2299a33cc5c70cf12a7622b93ac9443197c52642ff86ae0bfa23ac4512151099623a8265153926e69d7915488eb04b4006801b07a2099423a840b082603cc1128e210d1e003400f86a10312385c01a89b907461fb471a49b9844e388c1128e210512389415d82b91c5e376435586d100ae4d1a3bcca1502ee26e223ac265025a089c0068015044a006c23a89f9144203cc7108e2328fa0a2ca448dd913ae1de4055447584ca11d454eca9d1c4d21064208a0a9443003400d80f31c4d11d6132812d0d2e1a3c113800d002a08941e88a9d1c42388c6a18a2128320a341458475070638bc6ec8e3f1c3e3abc3d88e2b1c5238b40478e309443099454e8d43144204b434b868f0d4208ac4fd847d0c02117c5008e25070638e494888470cbe282a54ec12d001a006c0794a2184ca04b4006801b063603cc6a18e2508ea0de2384c12f1be9099606b8264881f4f24249426788a23ff2132ce5b13f209942058413081e28544dc8a19089e099c82d89d7153a3fdca5693cf1441099e72d89f904ca103c50c840b142a113c20989b9142611ac24588f51fee099c96686271441099e509812d13ae4ebc08192e31cb22884a23837e84cb04b41328a1304ce11fc4eb93af28ed099e13282271d96089475a8d811cb627e4096822b07a20ffc1fe903104ce22944579005129a397477991810e123b741bf849f1e011c2627c87890e1238ec77b42678062099a132c2251d6a00c41138ecb1b02396c4fc86970d1e1a8411583d1063611f4873860107fe099445988af04cf08e48518ef90d66207477e42659cba099c1328ef30da239448c08ef70a5a379aa48c45f206150f677382eb1d65427e6bc82eb1b21396e06b8289025a003400a947d213e275c72d8779015626e403f8d3108ea2864a1e949088eb11d424e9030a9230a242134779825a089c114840d082228541bc8383143211f4236844f091623d47fb8779069e03fc106866f20b22104511509f851204b4113800d002a08ac112948929b6427c055548988fe07d4144812d20621274a44547d825a0f4476e9419844e3b241128eb3044e4294144800d002a0a2c6f28e8f015e02ac71f8e1f1d3e13e40f38ee11dbe01843028e7f0d6a260272dc289019a04b4113800d002a089400d80c529b638fc70f80af1dba3bc429a8e5b1dea04ac2ac833d233e5062a1ec489287a0a24096800d002a02aca3e8df4a87b089c112807d00fe536c206943ca8fb089c1128de51bc21ee41c1545f81ae27e2a1ec0d713711ce639c8837086e1104412864d0e4d4ff63fe8830a7bb02f4592434786960d1c08e53d98022001c07a4dab89d636aa9d4d31504154e8e1c8840d0791468e16e91a2a72f17148d353958906045c1085387928223fc8f64ff588ee0d647fa5377a4de20d29b1c7fd0ff21a8a9a5c66f23194cbe2c880fca0bf1e1c82f532b9fee3f9233ec6690cf94c8641e846310454c46334883524de20da974c453270d4b9e3c0877b0d454b4e1f6935ca5a300ac1458057265609aa04bc09f012e008a967c02d0a26015c97352b58182010c0075291a6fe4af2937c6e5104a1c7c0c95269884e3b728eac17726fe07ea0bdc0350dfe47544a6817b1c81132e35a85f5099548fe38f86e70d4548160298027010947167918e67026637ca8d2c54b0ef616728cbc7b70e254386374833923520a020a1c14321c1400660e88029a83011c6a084dd0d8a209a007c00f200145960079362a2b7003ca485105801e50f21cac00f072943a600793a8a1b3003c9cb50d3801e4e8a85dc00f256942c600791c4a143003ca5f5077801e436282ac00f21d1242e007890a875f003c1d744c3801e130a823c00f262139ce0078e72a037003c9fe4fe1801e4f727ebc00f294d049e0078126824b003c092411d801e04727e8c00f2729180600786009f1b003c9a54f5d801e3d7239ec00f0e791db6007876c9ea3003c8d24f1f801e4b4a78ac00f25a11cee007873a9e0b003c9674ec3801e49a22ffc00f0bfd044600781109d33003c8694565801e15920c9c00f03251a8e00786a28047003c0114e978a26408a74ac4b129bd3a4e18594f09cf3015c9078a969c771b44a7e4e1988d63f82487c133121d36a614c8ec29ad74cbc904484f8db60194902884f29f934ee3b2840104fd3436015805501152c7e1a88355015d2a968db90bb29dd2a5e02b932094ab0a3402b802b1ae64c84498831b025a41da4f6c87711ed27363f2823a9397537445248d3842618442cf467788da114c32f94ae897b212493a844a8877111421d83c4897302e48ad40ed845e0bc2073c00f01ce03b209bcd41026e209a25bc00b220900869828d7117e9) (ReplayFast.packedGroup 6 0x178438541cb890e072a18fc6b5259d072e77789b313d20c7c50089f1107a27841138ec908ce005400f8a6d0cde1214240882b1462294c77683d71d3e072c20c843493e327a4500889510390c7e777831f044e3b242428481105620f44ec8a2d1dda28ec1eb93b0863f089c7648eef1366119c40e8481105620f44168eed15263ba418f89f713e227524fbcd7f044e3b2400a801f112a124c47a89f113be0f541eb88e91d3e113c0e5841913b927c624988f51fee103c103866f07ae29624f7c665298126ce112822705123d3485248958d2e1a3c95693ed014e1c2a21aca67044e003400f8a430322115c71583870302223444a8d631cfa3fdc21a831d0419269e2368989a62a227240ec37913d2265c4d9881d138e1194231899313de20f44d6865f06522624a898623134d27be86480fd203a3bba40ec37908a608a41158225131611b424888f713de38c47638e391b3e3674225846508c6263c4c982e305d63cd4138881d1e7d27be1bc883d135a18ac4d049b386f227a44cb8453044e119c2428487090226449d78995092223d44f7883d136527be2338edb1b3e39a418e832311d23cec1ea882f1e8127a622f847b107e367481849b3905a26cc7164983870e38f2226c74d289d0de6226905b06f11756114822513e10de64c1844d0baa0de432f845313d219dc10089f7110616dc47b8937092219d4523866d279e27ba4f4c9830baa08a411280cd01b2035c4fe89e913cd27f6229846d0cde28fc24881311ff5260e4fe85d50c56299a226c5d513fa0de44c1844d146227845398a158cbe26e6337934b0b6e2192226c9830baa0de44dc846b0baa260c93089fd06f204b44dc844d0cbe08a4112942d1d123fb44f380cd13d3275c23289f0889b04b49d78229045619bc08194171aaa3964734844d089627a41bf49b9948226e44ec49838baa04b44fe8379044e003410d801b0cbe271c864844d08ca118c07f837f01e609947648e25142e035c0678a131452260c50c8a1508de098c13085b72116535c75c905d0cda390a2ead26113fa29b424988f7110602f45268d7115410de64fe812d001a08a4115822500360de417f80f31ace4f246a18e2506ba17542318eaf890a112a6b3c379044a0bfc096800d003603cca504a23844e08a492d45d5825a003400d80f304ca107c71342ff88ca0bfa1bcc12d06f220ec718437986f24f6c6c4826513fa4984a5085d5144652bc5474a238cca11649828971110616b447b8a6d1b8e29622ead3c91446287450c85ad1fd24fda1bcc12d06f206e46c485d529424f222eac12d06f206e46c48265275e27f470994a1275a359c0818a310baa284a6b3c9e113ae17565238f448373003400d80f303720da47574379825a003400d837901e61a7c0dc4379825a4ebc4fe9261001a00546b38d8906f24f249ba83430baa02ba6c4c229044a11943a683169acf04b49d78e131b12040c6b38a3a9b13089471093af1c26089c71189d913aa0c8c1468e251c661e9c7174d67820619dc51849fd825a0034114822b0036117c4fe94cd1b1203d454493c91a86112c24b8e26952b089c1128e211c46384c7178e3306460a344fd49fd93fa2a545448359025a003400d80f308be11dc81886970d1e089c1128d791a86517c3868d66952b11dc1a98ebc93fb11ec41f845f206204b454a93af001a005471892750952129c6dc8d31057227f49f589d4a9bb114ca6b45938ca2164c30954cf88a2505a50bc0d7142d52fe4418937249552be50e8a631466529e32f8feea8fb197c948547788ae373a8b3c22b044a459a98fc3c10841475623187ec9cb7114c8ea4e5794a611bc5184d5788423a0254ac1f51cb527c63ab831693d313dc416849b136526e62db8a3e9367119c21b8227002a006c242882b090204ac4f489b9136629b451d8a59135a29fc08180bd1aae395c52683d707b126ce33789f1136526e611482250eae26e418b49f18cde08a411289f1147e28c4539934b113e3fdc0668935062e492c3ab8a6293e3168c8aa8a9493d327c431589e8936726cc4cb4a958b5a16dc54a49b39366266ca34924a913f4d2c081889e93730334006801b01ea26e42d18015003604ac1138e891462265c4f08a6d14a629fc081865f2a2a0f5c72b4e8988a6124447a88f71fee220c10086390cbe27c451d918d135913de34b849b086e1a3c1138229044a0d9c27b831702920534077867f090e3a1c3868de09d0f280450889d5141652445024e7b9e623c843c88f288e2b089c1128ed71d820a3479444f7890e0d9c24d84f70b46173c0a794771402275451f8a0a89ef0c2ca3e8367105a126c40986970d1e167c0a984c51056120438684f7084a1c5227bc6970d1e1c3400a80a509ee3a0c38a4e17844e089473e8e891c2e39ea741c1e50c2d385e7438e171d0a4c7c741549588a619940ff54918b5628faa44c2130d2e005400f81530b3e52240e880a509ed52260068015036e13ac058547d86ce126c21b8145028208a4112831701fe0464a3e865f28ee280450889d50eae4e3c2d58a04a8ef1a5c113822528ed51f634b8227044a20f450594779a6e3782a38c4a11db5496e242925aa83352549a851f7925e220c21791f6a793035c06c8a1ca75b28cc4f3810313354d1e11382251bc11526006801b01e626542a48a16a5c711a42358a47068a)) (q (ReplayFast.packedGroup 6 0x3c8c0e881411c6e359c79986a71a9136be776833d1be600d40ef850b051644a249fc6db1dda0cf46f9828b03a2141c90548eb9dda0cf46f9828b005601bc0398ea9261a3c620e8ceed05d23cb40e886a785763bfa0e8ceed05d23cb419e8df3051600ac28e86a70a4a3c649868ea911d63a2c025816303a217f490e81d70315074677682e91e5a0cf46f9828b00561a9c2928f19261a3aa428e88eb1d16058c02b8d991b5e219ca77808b1c6e075c716893f21ca074423f90309b5f3bb41748f2d067a37cc35385251e3214740d548eb9dda0ba4796833d1be60a2c02b94f48d4f0ba47968eed067a37cc145851d0d762b4c09a84db1c6d0cf60338145057a387a174ceed067a38dc02380c102824474799879105d237cc03386a709f234da353c0671dda0504023828d0da21aac37f894b0356399478c42e9867a38dc7768141018244747998791051a1b443558d9b00ae00ac28f86a71b5e25344a5894f115e40144368931047609ac04582e905ca0e1c23788eb11c60774807433d81fe366c19e8df300ae147c09a8e79a3c639e219ec28d0d563bb40338145008239ec78c8065080a3ce419e8e7d1d3e252477f4e9f851a3c6403286ab080a3ce477680a91dfe2eac7a04e7d808234dc7764e7b80823bb40a280671ccb149c69bce3d015d240679c858d1e45205e2c68f388ddf0a246cc880b1e823bfc79e84ab1d8a0a3476c881706331bcc25083191cce42fc79c8f0f09f23c6429b914f029e1ef448891d1209a22bc17089011a6e3a2c1ce90cc8633051418c83370dde0e043de85369c873d1c6d08ed90c3e229485390ca9c7b0ae477f4e3180de01cc3014e2d83be077474592b51d5138ae1ab902e9be300b428b91849b2b002c00381d09acf156c357823926ca1cd20edc45311ea23dc7fb88831fca076c0ff4805889e20126b1c44f277125861b689609aab19bc84845d588ca175239cc83b0e71353601e8d4c854f0a9ca80418f83c6063a282c2bd2355132628284c89a6f1ad4a6c4c0b8746538a52fc7432691291e237901284e311541384a41843e49ca517c46f2721212e22f884a8fc707dc3f14a2d830e4f5a50bcd6d278527de823915a93e3111ca1343e7889e0f9a4c3c44f25b9261619b912c92db1204850496188ca48f2460c6b728a9128e23284a2915708ac7f0482f89023f5a3f3cecf23464d8a2f2c5450b8a16722ebd3631069143622f847b089b20fc9bb89bc886b461c3c391a31f1910b62368c0a87ab20f4988438f87aa35f41c743d588ca11321c7c2290456072c163431d845208ac23d844a8413065410442e78d2e1a3c2f284348437089c76d82251d8e0c8c7778e6906de0dd40a28141028e37d471c8f250516015c8f189f91e5e0bac3d88f3482bf20d4418875b010b072c042882d105e3d040af88091e5d057e7a682bb1e01021604282891e9a1c52042c81d03963cec27b80851be20524719814f1e420f540a28e65017208947608031136601741c7842d1b2a0de42338437043608ac18e896110263cdc28682e70bae124447488f711821f2c1d08883115622b44b687e70cc607fc0b8815f079a261442c450d806214324b0c225145e28a44fc82bd1cf50f5634e868f130d021679d82251d8220740e584f713660de421b8697001a006c4b083d5103a072c79d84f713d2021450c84590bad021640e81cb136608947608f3b09ee2584145831d085a3654233808492c30894760802b039626cc1458f3b071e207427b83790d3a1a3c732814702823c8471989610176261e2a7855b0eb23cc24b0c1cb1cca0cec21688cd1b2a27a4233832b14620216042845311d102ee17180bb0a1b42748514085844a3b0401581cb13660a2c79d838f085a233440e84f708ce10dc219842b092223dc47d888310c20214732832b067605045208a131c660bac4608795114a40146b94085844a3b0479d881d06f21a5c006801b010a0f5671980fb029a3c84015828b071e153c3358961259e209c7988f0b07aa3ca473d851f29fe462435343d5a38244f427c91371e2d021607f807d1e760894760838f103a03340a985a301090e3e35786b30a1a3cc218ec2e3063a27e41ad8a12810b02e41128ec100560a2c02e8f3b0d2e086c46088a5115622b41ea896d10da3ca43cc80852326261c27c884d296247041c4838f0fce3cda460c23904763cc41d0850d90263cda1eac6d100ba2294456900510da09ac8c983d507a613e42868f391d4e460478b45d7839610b4466881d1e7613dc6ca82251d8227a4233869d0d1e29cc50c88c110261d6479b86b31df627dc500835b05760ae45188f291be20b3c01588e9074227c479085d70df2297a4fbc697051234dc38a49f1844a3b04500823b06b60aec15c88ad14623ca46f8886d29fe0caa4b0c54f029215e46f88f0b05164b3a460c81d03963cec27b89e9143229cc1128ec1136628bc0a681491cf637c41458a0105763bea216c81d1e7613dc1128ec1136627a4233888d118223d44b0842d13e212445398a1913ee0baca5a866314cd27de6ca82251d820de43ca82f30f2e0a3406680310b46280477d82b91be2054c02b851f01fe483c04449f193d2124c22c8a18885b258447a842d092229cc50c82cf05ca28c43ca835b051a28024d9c2271db620b476b43b3844a1de421083b28bc351e43289100886b) (q (ReplayFast.packedGroup 6 0x41347768e971e661adc3d892fe80d300047878eff23923b1401c88711d5201a46f982a703ce13e42968f1900c6138c488904d222e3cf41e0818c80d33bfc8e48ec500d23c8c776813382660004787851306723ce405b83f91e6502de2ab90230f1a248a046cdaf1dd901a66a48e6680533ccc1fc8eec800300a40348f2d000237cc29982b11dda0cf404683370f4901de6f982bd1dd901a603b8f19000237cc01480b709f20aac76282b105d2244c43d8eed0786399c02f84e700d207846a6888b025a38dc05c8109040a486c83385fd07a2146c76c828d0aed146e03b8f190d9e02dc27c83c31cce00046f982b10052139c6a6812d00d23bb40f0888b1c6e02e48ae831b25a63bfa273c0011be602dc298807707863bb42738eab1db1139e03b80011be602dc30182b105563b1427c8f1900520a342bb880b1dfe0f4479e81e70782108a1e1c0011be63bb415880290096019c0a280ab066f079c77f42e9856200046f980b70a623c8c27c80771e321b3c014893309923aa47338d4d028a3bb2158c0011be638f477642ab816e00046f9802910163cf41e191fb0152063203bc0011be63d5c1554001805200047968077031f3b1403dd1c91dfd01de01480011e5a1aec025807723963c6203bc02b00023cb403e850b00ee0a241458eed1db23bfc84086e310e2399c8d68ea9238a0774158807a80ef142c02c84df005601dc754860303ba44e203bc0771db20004796811d90e23bfa03bc02900023cb435d804b00ee3c8c297915e80ef00ac0008f2d261a1b6c75480771cce01bc49f40018052139c0c78ed9016e00a426680011e460474762851b1dfd04760c78ed9066e3c643678291005601dc73380710239000605b84f9005215c42b78e371e660ba476282910d920002174c0b7099a063c76c807d0052012c08e851b002601d40f8818a831f02dc27c80290da20a3c77f86a710d2219c45790a70dba0ba429185710ade3c6471b8f33126608e4754818f1d890ba605b86dd099a3bfc01482e90c0a3b12174cf230dba1a9c43390051ae60c6c436894f10d222bc77f828f0da202dc27c807d005624c4a7e82e91dda0b843c487911e823ccc250857902a60dfa36ec4e700511a9e02b828f016e13e401486a71d8a00ac04586c983ae0774754804b21251a9e77f80290d9218168e18585855a3bb219bc079066d047608e8eec8a370a6c8e1411d8052012c6cc811d05223bfc8448ec4823b047479c85071dfd047619b8f190d9e01f405b84f90de600a40258d990a7e3bfc15090891d8a146c71b811d1d52077449990b51a19047611380290096058c94483ed04fe0c6c08e94fb1ccd146e014857109cf4bd40e84337816e13e46cc85231e46139c79c86cd0f1e3bb46d48ec5052200aca7e894f10da53fc733833720ea0a8477f44e79dfe141c77640b7805247340e840738d9e142478c403590263d02014ceed00e63cb477f84e700e63cb477680b71e323bfc28480351be63a2c0148d9b0d560a4428d8ed900ae161468b886910ce0654457900503d608ec135839d07a210842508f408a3701cc79680351be60a443558eed016e3c6477f85091d16077c2908029233a01e41508ea903d644445a9907500aa3ce429183371e4647148f045098da21b3476c8f3900f2141e1509110816f3bfc0398f2d1d1600d46f98eed016e139e762804d23de074205bc0590d9e137c0ef85210052366c3558291011621a44338f41115e429c250823b09ce24cc1ce86031a2e3b6415083ed083d00d677680731e5a3a2c02085071d8a1aac284851b1e321b3c77f8f4105721a9c2508911122a246445783cf11721b7401a8ea903ca46542128ed907a20a3472e4035806a08740ae80630c0a460c73783d1016e109420f80a5073a08f417080d101e638da36ec0731e5a202c7518f3c8d4f01cc79686cf00823bb44998ea91ece3a3c29881451e461324733451b80e60aae1558f2c8a13010477680731e5a13e4284851b1e323c8c036814f1a6d141e039832d9e5a3bfc25581d0855746f40e8c80b1e7901ce0398eec80ef141c487407380e6399c35d8e8b00ee37cc7ab80410a660af482589471e323ce4258805f0da602344af82ab029e38dc76c80af005e02e410f80691d52180c0ae8e52811b3d5c35d853323bd01de0398e8b0052077c03b86a71cce1aec04687bb12be14bc36e91491c6e3ce478c850b206d0236733807d1e46471428e807b1e3245243dc8f4080f7014c0438867214e433c7bb8ed9224e3ce203bce8b03be00a40398e6700a601f403d8ea900ee01d478c8ed90a161a9c0e891c50119074635d895f0a5e1b7471b90371e7101ee74581df005201cc03e819503d61a9c03e81d11d8a0ac476c807b05161b842928b53235a147479142b19cce014c03e86e300f246b478c8603238a142c8b641d180fa399c9c18e37025e38b403d86190c061b8c55d91ad02a501ce74581d1000e01bc033807300e23aa46f98f191db2076401488eb1d8a3bb41588f5b065a38c42858e65216a432a6d7d1e91e8107466cc81d11d8a38b478c8f431db201347458daf1be600a40ef850b1dda0ac47ad832d224639969c18e3700ae36640438eff025a04d4839903f1e4538b629291da9b5f14cc8ed41d19d16074476c8d49a1023bb20e8ceed067a37cc1458daf1e3214942cb858f1e72) (ReplayFast.packedGroup 6 0x3cf477f8f410a12128403d91f31ad6075c0ee8e8b1d520f048ce84211db20f44135407b80ae015476c919d1d5101de9858f1880e700a4796831b067235cc76c406b805201cc79640519dda014476c82a3217e3bfc41c8ecf07d24d72031c39702dd01460288ec500520cb201fc03f1dd901460148f2d0da20004787828d00a23c64031894d23a601a479987910f162402034c069006b00d479e40698052202c796406380a23c640368eed00023c3c01c80291e5a0a34354904d115e34f43878931047601a44a5900500c63c8c0cb8e370076052469b406384b616342c78e6700ba018a034c39d05c2153c0148f2d0da2000478791d30f121cc43f28f330d323cf2028ceed1c7a019477680011e1e00a479680511e46053c8c88039051a1b444888919122e22bc45c894f1262485c8e982e106361e241be40519dda0004787803900523cb414686a9109e2b4c0a481451c6e399c0cb9121099100a60008f0f00523b640288df300ee01ac03d8ec51dda01a47458eff03ce023c8bb80b30f4a01b40a48f231e3238dc8679121236d023e0148ed900f63b1477680511be601a47458eff03ce01ac03b80011e1e14d42968f231e32433c488808f209a3ccc8dd91b70a9e38dc0a481d280d300a476c807b1d8a01ac0288df300023c3c2658903214e02ac296806881573bb403b8dae811b16e479c407b811a01ec745408d80a237cc04680ab1e4502360288df300ee3db478c806b00523b640008f0f219e244482684c70aae156479982b71c6d01ae035807780a201da035c4f9011901460008f0f0a2e3bfc0148ed900023c3c028806b1d16047476286bd056a3454776411d80ae1ad41458d6a80d7014477f80291db247247628eed0576047403581011e65047615d86b91a2901ae14580011e1e1ad402b802d1e7a17cc8978df11e8e24340eb81dd05d60cd47548e370476058c02191ae80a33bfc0148ed900ae000478780511e663bb4035811d23921a3c35c8ec51e7a0a2c2f9912f1be23d1c48181dd05d640147548e37256a018a08ecf3900a23ccc38c80011e1e1ab40148ed90daa3bfc02b802d043e12bc6cd806b23923b14145811d1e7a17cc8978df11e8e240c48681dd200a250c19a826904d61f2c11d832110ee2384807411d80523b6477f806b23923b1415d8f3900a23ccc38c80011e1e1ab436a821f095e44fc34987c70e1a250c3dd89031d2e3c8a035c0291db2000478780511e661ab474592091206429c02b8d6b05163b149c18e37005a077c486886f010e04bc733813500d63c8a028ceff00523b6402b80011e1e00b4028828905163b1477691c9061a1ec4a7583071d1638dc1df85f503be3cf4086890d10de021c06b812d16c6105c1c140519dfe00a476c805700023c3c0288ec523923a2c6b586b11e7a0efca758eec80a300a476c8f390daa3bfc02b80011e1e00b46cc86b51dda35ac15d87b11d160144791811d1c6e4304733858f229a051c78c930d1d52078c09982e11e9e428a099c06f06fa0e0c18d833b093a09a422588b707ca245ca70411d8f620c2c021910f029a15cc1be814308ee4e2c07b405180523b6402b80011e1e1ad46b58e8b1dda1ec477f82bb0daa00b455291151c6e399c185814100a24cb41be4111920e255439940e390263cf2035c58f00d3433c78c40639db23ce453f913480a3000478791bb0a9e00a476c8eed00ae00b45528e971c6e3ccc021916b1d263ce488a8e66805300a41528eec80533bfc0148eed0f7601a4762806b00c637cc0288e8b10e20aac96a8ea912123cf40ae88871b8901a6776806900c637cc84093831cce04bc71b4069805201ac0318df300023c3c0288e8b006e3bb484087bb1cce014c0718869209a01a477f40e38f764564043402980c63c8c07180291dfd038e6a491c48053018c6f988711d5201540008f0f0a2601ac0288e8b006e021c434904d021a3cf496a80e31c6e07347628e970051038e0008f0f236e00cc7628f330e9a4b82035c0631be6014474581d91dfe21c4754406380023c3c0288e8b006e36647b1806b1d8a4b9418d80631c6e352473380b901563c8c2ac81311dda42fc79c811101c60bac7998d6909f214b425c8f188223156435a887510e6255c4838735236e3ccc27c8d6881571414776406380023c3c6cc8f631d8a1ad403592e50dc6514423e83d100a23a2c01d8133022242044bd833f027e3d7471f91d901563c6427c81af1d52018c08e41338a6a052a088ce67007601ac97286e328a211f40288f23022204cc78c852d0aea473c2ff41339d52016c0008f0f1b323d8c76286b50dc651441e880511d16137c27d811d8c062602088c03b00023c3c6cc8f631d8a1ad4371945100d6014474592191e3213ec7a98903214e3bb48a780b7a17e3ce2028c6e3044e01442fe80b71be601aca28803d23ce4b9423e860303c2353490d81111ffd02de0c780011e1e0474791851300fa1b8c6cc8eff1dda420473391c502660a041f483e307f23ccc05b8f391e82451c8b78baa823b01440468529023a180a028ceff23923b1402882b11be614d415342b180023c3c01c88711d520154155890d10de145c0ee8087025a3bb47a084a1230e402a155c0690f6e3d02034c0011e1e4b548978f3c80a300047878eff23923b14791806925ca41d4028806b1e3237cc28084e31222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde44c68227001a005411281f51b4a00fc2ef80ae80d301c44e3803f80d2014401f407188ce0de40348997103a211c92393fb131e01ae7a2899a80d320740288379001a089400d8961299a263c079899b01c2389a028c379131a08a4115881d00a2117c24b84bc80a320742e6805080a737843dc8a5080a30de44cb881d06f226b432f8453092623dc4418201019a36244c793052942266a01fc379135a262c4cb846d06f22684229803f1326459c0b894d6807f003400f839d03020644740403784861a0201ace690e1238e2019d16320d900b633588268053057402d884c8023016c05c8854800300a479680011e1e145477f8029006a000401980370a763c8c7768f0f1be600b40088f2d00d601ec01f894d129e41344368d3d22d2065c044854f1e6638dc2d78051238900fe0198df3005200d400080370a763bb403d806b1e463c3c01680111e5a474c3c4878f0f223ce47998f41094200fc4348867209a22bc8028519027e01cc071837b055a3b1201fc029006a000401980370a763c3c6f9802d002202242cb91c4806f3bb40198df3002200d40008f0f00523cb42e3803710d2219c8269005214e1464a7b8f190b1a163c2758f391cce475c76c862b0c3e3bfc1508c2e806f00cc6f98011006a00a479680011e1e00dc2c784eb09de399c029911323e63a2c0eb81dd20de3aa201bc0350b96172477680011e1e00cc6f9802d002200a47968f1900b21b3c8f9919103ae244448c8917209a22bc45c894f1a7a474c01b8e67232638dc0348073007e1cc44988ec5060a0df41568efe807f00fc776406980523cb478c86cf0022000478780331be601648c88917129e474c7768f390f1600fe6a58f32806f00cc6f9801100523cb40008f0f23a63d048268519005a164479c878b1e66038c4098ec51e7a043477f920d1d1500ce776801100023c3c0148f2d0d5201a479980331e461e442ab803f0a2225ac01b80391c6e3a2c7628305055e39b41de8efe807f00a479686d10d9a02dc76c4033802200d40148f2d00023c3c0a7852b1e3238f44058eff1e7a3d0425084ab0f7a0e0c76282e10632390a008c0111e6600cc01f8df2806700cc76c828900523cb46cc82911dda3bfc03b8ec4807f00d40148f2d00021bbc776403380523cb4147828d1be600fc76240119dda00d400080291e5a004476c828f0065004601a800100523cb40088ec5052200ce3778df280233bfc14480011e1e00a479686a91b3200448888f390f161c6484480451c6e00cc2ae811080230a240008f0f1b320044003807100f2399c78c8eff20fe023c18282f71c6e43840468032811f41fc1288255075a1a1c344832f05020b7c8d440778d860c1c6da82530012001c1dc83ad050a0cbc34882df235209fa028c0011e1e00a479686a900f653cc74991f31d8a010c0bd8e8a806b3bfc0558f19011e04740008f0f00523cb435480f700a237cc09a8f3d00ee413401a8f33006638dc0a186ff129e21b44a59005026630840168d3d0a9e22bc0a38ec51b4208ec77682e1073a053415085e71db2212c52a414780023c3c07b80511be604d479e8077209a00d479980331c6e050c09985851841050e0148f2d05120a4477f81cd1d8904ce04781331dd900d601a813580a237cc0008f0f00ee4134897411d80523cb43668816811f3d040288df300023c3c0148f2d005a01dc8268d3d1e46156471b89e31e66023c07b854f0a321aa408e8f390d9a1bfc4a7886d29fe399c0718ec529e63bb2071c8af00023c3c0148f2d0d5208ec3f280e2811f00a47968289011d04760008f0f00a237cc0168077209a00a47968f2313c63ccc07b80ab1e3214643548d990b2e1e7c4098e67238a3cf40298b27021a1f940ac8eff1d1632f4035881b077a254488d8de081ef00a479680011e1e01446f9802d00ee413469e854f0a3222bc35487890df603dc79185590f1e278c7768e371e723ccc7a0830b0e3e204c3ac8f3d0d861f9411d8ec481ef00a479680ab1e323d042c68f390f163ccc40981d0815700a479680011e1e01446f98eed01563b6414783e081573bfc0288df300b200a479680011e1e00b403b904d1a7a1aa415080f71e72047479184050ab2278c055411d81ee3ce415080291e5a1b3c0008f0f00a237cc0168077209a34f42a788af023a1ed409a8e37027e540c8b991fd1cce3aa4a7d903706360764141837b1d16004c00384a1092e53b209fc0291e5a000478782e1060e3b141488da0826b1ed4150814d0616179ca818383292e4514204884a823b00a479680011e1e01dc8268f330f161c640198e37023a04ce3de8f40823b00a479680511be600047878077209a146435484af18422a0414889451d8a1f7c0e68f3c81ef0a840288df300b200a479680011e1e00b403b904d1a7a153c28c88af1b321ba44bd850706720a047338011000e0f8c1f49191123221bc08e8f230f5604cc79980331c6e053418480f682670004787802d00523cb43548d990e3e36d47f58ec51e7a0a444e6411d80023c3c01680291e5a15644f194ff015738dc799808f85220c34762407780a237cc0148f2d00023c3c488895b1dda023c144828f05221bec37b8eff1db23b1403b8d9920ea446c18d833906060ee479c92830ec61c64799408f9dda22cc43480511be6000478780291e5a1aa41f0880b1e32) (ReplayFast.packedGroup 6 0x197ca6080cd0006028c0ad8a4913ae3d142e289e681c7104c00189df14b20de44ca80a321cd02ee05d8833103902ee34b86a12a2640344018218815f03fc10740ab811202ac00180bb015e11a49718548815f000c54480e314a611c405789e081c738d472b40bb80062a2413280bb132e038c5118a3108e620cc4f040e380062a241328997001a007c44a84130816270474e8a428177000c132800d003e11b405d80f71316288c44a8413081626dc0c4941d13b902ee2358003001a007c4e3900d015e26ec2318189283a28aa057c0032456288c40e40ab80060e3a044c08906f22632044c9e914020224001834513f611ac229838f13f20b3c8f68d7f11ea23dc47488830156198c50340ab844a000c1c78eb31dde27e4115820103fe50f40b8839f1036204c1e689fe8113000c04489d508da114c24888f51fee023441e883b14162844337865f29ca16ac10686230c66281407f8a091b56280a046c0031ddd02265448a00810b3fe47ef4069889e269a029c8c9104501462218836807f2674714401581c24f4c9824003802a01444f4800305a200fc82c837a807f005402880030cd6151401f85c5003e1a846ce805302be166c32b91510bdd014e00a803f000617147928d9f044a3b1c1138edb025a03fc0a281411bea38e402b8f0105763cbc28f8e78800700544f4800300a200fc029924d106600fc03483671d0d01a66ce9031010a0894763869d0d2e1a3c00686a100361d6407d8f35104a38e432c866901c60bac6b3939d08a653944eb4053802a01441128ec713d2000c01f869d0d1e003400d843708ca42e43ac80fb1e6a38e405582eb06b6287408e855b015e173c792401593d201a42a2803f0b8a00540a08053105a1672029c069007e00540a085450b8a014c001812d0d1e00340449031103650dc8af801f0d4236ac2f7856a8113153c3478227001a08942de8d7b1af2362c6988089063e457c6c2408989f2089c1128d7b1af2362c6988a9710d221ac82688f1237616ec6c28d590a4a1e446c64015802a299c41e862b14d9005600a882d088600fc034866b272e171484d85450d1e003400f86a122be51e42f78568802b00fc044835b00d219ac9cb88131036171484d854f00a6000c818845303ea34c407b80151a8e00fc096868f044e003411284911a86365c6bd8d791a5e23d435980bb11d20e8411d88ad10da4bb454b4089807e01a404485c500a601446bb408981de1752034c00300a200fc086808906e20dac24f80ab00d102260018051007e023441e8089026603fc08c80af023a279c5318a1d0cde47d407b8ffa826700fc044883d00a2000c0468053001a006c07d883302a6168c057811d13ce28fc531411d8cba047422980f7026616aca728f4513ad04ce7a28a28823b047453940898236022208eca1905de28c2046c03f045208ac046410d807e1a74347822904561d641b5808d89ee0d9c16381f5107a3a1a029c00300a200fc34e868f029e27a4029808d0eb213dc1b390b90cfe3a1a046c03f029205140a790f5011a19ac84d408d8d1e42ba029c03f029205140a7868f00a6469c2bf90af2361014e01f8149028a053c114822500a610f42de931d062e353c6a1909f1439014e01f8051045208ac02984f7058d014e01f8145029e1a3c006801f00a640c4416859f215e023415c80a3021a062c8b3408d93d200fc0a2814f0006014404691191d0d043601f8149029e003400f82bd01460432029c03f029227a40a7800300a21a3c113800d003e08ac21b846300a602ac05382b9057a028c26c8189023a20a41ff83b31d010476006801f021b06244df8e1681572844502873113f1014e4f48051007e0514044837b05723be2001c9e9007e02ac0a4805300060472029c05100a6043405541118d2a2674a85410d807e0514144810d0221047601f80ab028a0a24028811181120dea086c03f09ee08a411582c6800708a4112843d000502ae02880aa816f271454740ab844e08947b98de0811b00fc82d90b909ee0dea029c28900a2089c1128f4d1d8e3cbc1468eda80a3023403b801b007e0dbc00680fb00a6014471c4053807e0dbc1b1805314260384519405380a202ac01f8227044a3b6c763821b051a3cec3d38f2e80a3014c055808d007e17441bb836f06ea0d8c11382250f521ecc3dc91bf016e05249cb8a950e2a398472a80e301ee043402883230ab63ac41758a1c821b284c7a28a3281ef11ac23689d881c728640708a62816f1ee49a380aa815f1a7434b868f0d4229b49ce8a8f27aa28ea029c03f110a42e4055808d0ba20dd41128053029252243ad87a90f4e26cc763828d1e5d02ae41d803f06ea0d8c3ba80ae811b00fc1b7837506c608940a080ab011a27e40578ec71c721e841758f34815f27ec10d8f3a815702ac01f811901fe0ddc1b7837506c602344fc89d5085a47b447a8ff7041a19bc42040ab807e0ddc1ba808d1401023e52e8df71e960a3c7bc408d807e0514029c227044a014a044c22704521214a4c407b9fbe066c9de40778eea4afa039c66f282d01c62308c1c80d7171c2ce40699b220c72028c227044a3afc76a8e63051a0c8c79387a71e6100fe1bc803f103a0d741b983691322265c4c7846b03725284035403f80a20de44c68225007e1194231898f12c6264a01fc03f00d240c201fc81d00a2)) (q (ReplayFast.packedGroup 6 0xf84314833687c329840018a7487bf119416884d51ada1b1441043c3802a287c3148a1a86c70d8c00a43bd8ef608aa1d9c0150c56268a134d2c7068900561348aa3002a187c554432988a6262208ec4810ff620e200ac269023a0054a028a5b154609a41ef8a4f017a26bc134862f14fa172c2f0401584d200543ee83b30fd60ca21d9c01504321f7413487e906532a8c5278663076624b444b8d70802b09a419489f3002a20b441f8a6f023a0f8423583bc86530ca43bd8269002a20fc5378453023a11b46e588f711062a8c3318d71298207fc52780cd02e20f8c1e18a251e8a2a44016875104310f0e3c083c300450f8e2f593a087c3461c51e432984d2005441f8a6f08c611945278a25065227cc8fa88f7110635c4551432984d22a8c1348015107e29bc2318a4f087220b408e866307be0ca452d89d1037a44ec9808407082625ea1dec26915464ba496389d0802b04741348835106210fc21b847b090a29bc51e83bd04d2208c325866b0fb62a4441082690e520054512875304310ef61348aa3023a423c52d88310fba39ac0bd8a4e823b09a44008a5b023a293c1ef8aa2827f20dc0288437027e195c3908824823b09a408e83bd1545047613484630ff21ff4229845914de289411d847b107e26f432794a303c204748b287691042495c040836b135d0ef6331826908c60ef4308880114b61ff41f181e101760f84410802d107e2a4453784692982371c7a280cd11ee28944418a7b07a90f8e1de8611032a09a44008a5b0ef626f4537846907c627cc0db92e913a10f8e2348dc711ea3fdc2a594090b410f8625784b10d821adc7ea880b1fa50ef6134880114b61ff425784b31546198c1de88290ef607841ef8a4f08c6528c05d81dd144a208433584590e522a4407085631242225c10043df8cc6115c1c387e5030223741d943bd84d22a8c331880114b626f4537845308d20ef4326866b15223f7ca608f4511ee033451288831ae207fc527817107aa0b643a0872687ab11943fe81e101760f0e3a9824b26cd0ef613489bd14de2a8c4008a5b0ffa1fbc1de81e108d209a47ef88f7110635c452781d10ea21d4c1e143bd88d209a439c8aab1fbe23dc4418d71149e118c1de87dd104e1d0439f83c3944a3d1454843bd8cc609a425784b511ee23e4441892710be52c42fd880d13a205c431786fb14fa2834054874687731da439c43b3895e12d40c085fa875f13ac2a285bf0b310cf619e840e875b506410943a1907e48da0eec82903b90e7e27a8614868b18d41a2438f8c5627aa1bcc62b14d10d8e311862b153500ee06081eb27d200ec00f43458c56272219fc4871002435219ec0ff1b550cee41d90fe86730d5c3e1433794d2000c543433584ba0f7a197c83d20b10cb61b58ff286430a7438542af8f321e6c3ad872921de4212134c2af095e19fc41e82691e210c7e362881e815b010403680ac863b20f4926430d861a432218cc8f312cd0c3641e932f0cfd0c2e24281d886070e44206929885d3192c30a42e790524402161c5eb04310ade4008618856302940a942af8b8e19fa155c48103b10a9e1f7833910710a461c8939e851f4124a3b428ba486518c8074111889e05dca15403f822200fa142c06509fa1b5c890870e85071ebc81c42698cd24bc4412881f086e118c36290dc801b00e400642658eea17441b7874d0f89000e23d845f0cd6000a12fd3dd197509562db92c284a7094c0bb8181171d094e5bb81791971000e001844c8477000c286422b8006175a114c0030fcd089e0018434844b000c95a40978006025a10dc003247d086600192e683c3000c9b141dd800649ba0ecc00307a9039e00180e6801f000c00741d3800627da0e8c0032209073600190e88397000c86941b9800635920d7c0032175065e00190b08327000c4b6418f800641da0c5c00320a90626001890a82f7000c1d7415f8006130a0a7c003208d052e0018e728293000c80d4147800620ba093c003024d049600181248287000c7c6413f8006097a09ac0030e7904ce001876c823b000c7a8410d80063c7a07bc0031e2903ce001873a8177000c78240b780063b0a055c0031279023600185648113000c0c9402380061a8a00fc0030045003638786b51ea9000e00682890006023441d8f4c8007000c0068227044a429200dc66b0e2d00360018a89017602ac044801b08a6124447b888300063bbc6be838f001a007c11280f7031239fc3bc8f45016e0434a1e94c101e62882086c0030e96206c0e5903081ef000c7778d7d08c640c441d81ca81e7114c24788f7110653040fd865f02ee273a05dc0891382003400f818b000639fc0bc8a668037000c006801f00360e3c05d80fb01e6072c6be903108c606244df8e7e81e719a434786a1108e1d2c9fd91d5103d02ee08680031afa0e3c006801f044a072c81884631dde38940c4881b287a1de473f4089811202ec07980f7103a0436423808c81ef000c113822501460b14173815a81e7000c1c7800d003603ec07985db0cfd038e0818e128177022405d80e3082610645298a43070e24bc53340e3800638ec1bc8996817702ec055808900061a5c3478227044a038c1618e3b250e3acc77787a30f6e1eb45118ee91dc63b9c6b38e8881c7038c20c80f7149a0e1c4978aa081ef000c1c780f7103a20ec04640f788a6) (q (ReplayFast.packedGroup 6 0x4c8c43b42359a0602f4665849311ee220c6b88d26844f1cbc11a82f0832f141404c8197044e341432f8519273631bc7f6846902524b246734227832e141404c85b7044e0f941e383f50a5a14944d88bf701fe1e1c8aa85bf09bd0fd6984865f08a616dc26594531126220c44088f70272124407f8469042606d4625852519bd0f9604c8227032e0f1c9cd83c517ee19ac3ab83c7078a2fdc32f849311ee220ca2980cd0c664d0c5f743c5a6fe4fda153d4690ce9089e04c85b7032e197c1138c5501ae4b1496188930c7e19bc48e8be7261233dc3988560844f065c04c85b705aa119432f809927362f9c3378675126a24dc49d8ff7110622041538cf70eae40ac1e2842908e2080466980cd044e1b1c18b43c58f0e12141fa820d1afa03fc4c2834e854f4e6c5f3878705aa121406c8dcf28ee4ecc09c813d085232c40b880ff07ea417c832834f088e19546dc8305269e0a9c1e241978132065c2db83df1a0a328c229865f078e11ac7f78c03092231bc0fa88f706c6220ca2c4197a78214140cb809907ca14b41ff91ed11ee220c96243e58cbe14c461c89b107ca3fb2298c65f1fde14be3158c66832f4f0404c8505032e28fca24451b87fe28fca168bf6832f07d428d8363019a03a40788197042603fc431451b8a3614ae3158d1a8a3718ac28d43e58d060f9228dd4251935141e8aa94830b7e45fa0d4c1a9079f0f3c00243f5890a112c10680ff230e1e1c1fa834e8a0b02642838505174a340c05e8ccb18da144622a8f7a8a0b141404c852b0a361442296c3c7177d14ae28280990a0e432407f852b0b6e51f4637452b8c6a26c45b2452588a216dc32e80db0e6214ac925863f0ac2248447f88cb0a4914ae22889371282230c47f85258a4a10c48f6452982d6190a292c0db0e620bca291c7d502d617ba283c5070a462e946818c0108da4ba469345238a0e141404c8635078e2d2a283d05b0a0d147e94785138ea61d0401145078132141c2898ba51a06328405e8c0119960ffc28ac103153a18e420745138132144c28a851b8b6e14661e38c028a2b026428885139a0a322450a8be68a2318d451f8b4a8a1b067475045099912227c5f3450783ea02649558ba51a06328405e846b199650b40888d21019a0d8a282c635170d13ee31a8ba689ef0e1c49743f587ea1f5c80b44bd82761e6c92c8e510df212f2277c4570401139e333865689bf18cc5f743e588d60f9226cc41b06f912ae04c80f909963932216c42d09550fe622e83f8833f12840cf9470899b3b2c9138ef6898f463489992c48933536c26384988997036406b8c62899319bc432934a898f1af4a3f44c38b6e4f2a03dc46d00f500a62669278802b00540144011802a004225ec01510a512e600a87e0896b005475c44b3802a2902002c015000912c600a885a895f005442644ab802a23ba226c0150d0910d600a8942885b005442c4405802a21421ffc46d08d62f321f4c0d907d100fe01f869487f30db46c94347890607d43a7846105aa0d5c977951126de03c41a343e9820604e443e887f1fee246c91c918c87cb11a463f43478266048c1a343e1a6de40021efc5b70b5a348a1e3c9fd0ced0f0e24381f508be26f441f84ff0682454c85b4075a53a09fc03a8c90876711ec4d443a788ca07621c7c64111d24de41d343638cd640ac2a287570cae1f449f091a70d8a418400585ee861b3d1439880e1260a10c49e894aa84d3118c394881304d102661b18ac901320c3459b414f8e9a07d4815866b294215142e19437212e1b14078814f03a6457c276919e86c70d8c232838f0cde2cdc3349247011a20f4155882516722c641688b0f0e522cac1e18fde871f0e3c41e8099166d0e3e1c78b1908a611b41b1846505a22cac1d98669248e209459c872909220f0e47d88611f2219e459143b3966e0d8c1688b2b071e2c641d9949116710ece1c78d9f166e0d8c1688b2b0cca2c64229846d0e9a3cd4a6e8491147e2cc42a985f125610e3e1b1847b107e02344218ad7166e226459592711672492c2d5893b10c2421c3ad902886f3092c1e3436395ce0e3c58c83630cde2cdc41e905915ee4f542e08b2a86c70e3c58c846d15ce26948f688f511ee3fdc441820d04160de457b83b3166e0c2c23183628767005423691ed11ee220c32f94dd296a057406e801086f30e3c1bc831b06fe026459b883d1ddd0de641d92db10762b9ca2e8378871f2b9c0468b370cde1f2459c809b00062caa1b1c36316050de659580f913e90d8e6b88b3084d30f3411694b28137283c925401586c6005404d848704d10cde19b9350868b092c98c43378b2e084a04dc09b071e005217ac6bb0431026e19b82f50136114c1bc42f5866e11b41bc41318cd6160204dc33706f2005433793a9066e0de40ca82f5002a19bc32f84af096a12cca60848f11ea23dc47e8ff711da220c495820d1b0e07fc33a80ff02e2168c0988345076607ac414809b014a455426b42f5866e0de400a866f0cbe12d4259848f11ea23dc476888303fe12bc6c38195066e0de41b180150cde197c0b88d83091e23d447e8ff7125619d410694c10b46033409882f5002a0d141d981eb01363a0c052926509ae192c2c04379802a20fc1bc433789623c6c2578f1106c613ac00a865f0cde12cc25a8d9f0c92225c47f83df078611649828dcb002a) (ReplayFast.packedGroup 6 0x18640c888290156520c01d92ba81eb151427584f501ea4024276858f0af506ae0fb933881eb03c42c18041009607aa02cc0090a8a02b40d881bb08ca1d5c335805901160fa474c80e92845022e81591f125961d5c078904309a602ac3f687d10c2501662a2860d0c22195c0fc844307d220e4078858d234d00662a2859922e20862004c009211e002400c84eb015a17f404590270bda3c6c02c841f01e9066681385eb0ca6194432580fd2192121c8ff84ff013e0bd2045c4eb0bfa06c478d934100b313e40eb8289015237d402c84e3123221bc045918f004a064474640f583e207b404f81908013006427580ad0012031e0de82b68013006427580ad0ce6119400490270c32192c32886530bd617b43fe882b247620a42d093df0a260b1c0f08827018e1ae405583468013119427580ad0362002424291870f0e1ff43fc83eb02d6144c0fc864f0efe025c1f4882703c2134407a4009815a06dc0dd84eb001220ac1f58829019205ac32a92fc82d71fe43fe8513036e06ec0d8846509d60b1c9ef909505ae3a640f09487012e134441380f58d7214f2004c673015a06dc0dd81b109d6440432586530bd60e6c07a80091072161c2209413060206440b5841f282105aea09846501523f8c0b5947b061e144c15a829b0de105ae80582ad0a7a279418b4009a20217ac329864b08ca16443c0882d0432144c16388271d321ae400440f58ca645f40649457105a0b1a00cc673144e179c79286730bce289c0568465003206f4a0288010f024a8430b85eb0002144c41391c110123c7200cc67308ca179c51380ad1b1606640b591870f0e15ac3fe87f9270248ec90a851309ea006400581ed03d62c7c07a841f05660c4a0b5cea5015a075c1708ee3070206ac414938120ae3b44030863305123bd415c82ad057637b475d92d702d63c720d5cea50002186482b8ed107ae18cc3158cd88333362c23282e10c6606648c383eb0ad5066677a8ee3070206641508ed083330a240eb8ef503ca0ab415d8ded1d764b5c78e805702d7354404540ad8ce606ac056846509d650143c08801259a4f3c88086190c9617ac0b581950392086428988270d721b1c362933f0a7a14dc6d5800900fa168c74c8317019a14b409e887d26f64cac9c9400989d60024268824d099637ec0508381062502b60d58801280a164c12987570cd62c8405686190c2e13d42c685970bda50dc2c0804709d902b63358757259a50149e781c9015a438c0cc40ad838607243ab8801280a164c3c0848109da02b4078858d2086184c26982c284a719cc0c68a270bce094c74240ad89da43d40788ddd26ea02cc05682a3210615fca5b851889db13b4074801e835706342108e810a9211946c085710356461c2b5923b07d617b481341aba6f613ac76e8493070223d47fb81ab204e449430c8651272620a433792c1081d06ae144937b09d63bcc27c81951fca4e4c864943f0382049476580a100ca06ac6f38867231d15c60c684211d02094e31982528adf357455c8177160115ae16a8eae8ad311b4a6442f589d651e482882f50a7d15963378dd2868f4e0430a85e70bda0d1a2b1cfd11eb915861fa85410cde19d449a8ff72696154e3158c8683a70da43ba90ff27fa1fe409a81d30e0a1f022a4d08f07ed15062db85ad19f514ee3158b0c8a6718ac59445318c562c5a296c62b0c6a2ae228dc391080d14663aa8743004513b6276801e8a1318ac64f4505884a0f2a27fc1250bda165430a44ed9d32477226fc5b327fd132e8ab853d2909130e2f587da897b17ac88044ab889e371a251c94111fe53221f4c1bb07d111e63a987ec88531d34715418b831610fc0b743f58c562f921f4c1b1003d0d1e04b853c832f065c938806a832f08d40359251068e19cc11a809905a2065c32f94490cde19d449a8ff726960f7e3158c9a868f08d485b80fd0dca01ac23c81f508be0d1c80684ff0766228c3eb909929a50d1e3398072865f097437d84cc861710ec92a83ca855708fc80f831310264e9a11ac83f00d5065e26183df1a5901ce955944b174901ae03985cd00d503568fb91e4819f4dfca58407b89da532a035c06b0cf601ca035c073065e01ac04c807b1a465094651407b813201ac0398669046a2a2c64b846b08a620f40cb849108ca23d447b88fb104a3fdc441888110c21ca41858bf70206505c15582070c72337c0d0945300f6033c06a899909790c2e33484a2846b01cc41e823500d60ffca168098846b01cc33484a3032f0dfc255406b832e02646828cf70b5e01cc11a8c5501b61cc4332930512e2224c07f891d10c215842a087971f221d6c035423588ca0c2a035c06b19dd065e04c8d0519ee16bc03986691912065c5f3866505de0fa462a872908ca49720cbcd05191201cc67b8669107a128c1778c5480e7065c0398347280e1d2c33587011ba101ce0398d210132340c1a38c0108da4fdc44188f7017a5324665415f8a8a425c0af4073832e01cc11a83e58e9619ac2e18dd124f2011c8758076868f48440cb4235832e1a7c0394133a0560bfc36384650e9638ac02282d503ea0d1c2418f71058e452c3e9813314be008a039c235032e501c04c92110a3616b45fb8c9708a601ca11ac197046a4cdc67b42358132065c06c85ad1076484482c8508832f065c11a809885e3230c227846b059e)))) (q (q (ReplayFast.packedGroup 6 0x362f9800c819720ec0654101884202ac76e40cb944e19cc2f38ee3015700c441d837e80630024018834724a1020e82b822b0c2900c6004927100120d1c23d8837025e20d43fc87fd0586032c29b808300620ed4055929f08ba129c93a851304820404410902712fa07946f040ab85a202aa1dac45d243e2b5456884f729462b3a161c3470196002423d82c3252d0d960c68e8c85eb41d48d083ed0c310ba6a4783bf10410b0e84788370846528c09742499c2241d4a0286e9278a0ed2115d05728410666a5b91c709fd00c6004834724a20d1c1688030819700241b280ca82030d9422e830705ee0404410844b049a09249514031801200c41a3908682030c1c17b819902d100c6004803101970d1c04140318196165c2c88347001211741b2803125be04042658067217a4c949538411082e125c0f282e883330bd4410410180120db41b280cb0b22165c2768100806300c40048347254d04061a380aa8063002424b80cb06ca25ec1b68591068e11748478835025e108c352824b006204044be819900ce25244a9803d26990666528819880630d1c004836506da0664211839d1bc2019c4a9803083330b0c792416f88f608aa097c47b0779032e065834701060022065c009033204bc1a3845d08f6423c41a877b03c2032ca54929f1b3a437a065c0cb068e423c004847b06da11740b7824d04960fa46ce82e9015505be0658347211e002423d836d08ba0c5c36084a7253e3674055816f05d30ba4813419980120d941a3845d08f6423c41a877b03c2528c9b5412f8882066417c82d7088a04ba0b7c1e503c6013c1f4412f868e00241b6845d094e38e40558e69025e37d40f381e502de025a0ccc519073a0bdc17c82d9088200241b68347211e08ac352803185c217f471c8ec7015600c427c84eb047a3c6c45290a7033114de8478e108a674b2c4104519888200241b2834708ba423c9b542e789d6192c173948689ff144c18a44f18c6a2d52276c53f0a721aec85544e18bd60062265d46b25be02ca098c5450eae04c221dc43b203d12f6a028801097a08620ddc4eb0c3206ec813430b847e0c2a23cc4eb2361018e0e180628887167c2cd882922ad07c616481f105810ed6414861a824b08540e08124868f20fc0044339a9163b246af8ee0851b3e0c7dd828d1eb10bd61da844a83ef07dc42e42e9a97a112a161c5b70b5a309a0f6c3b903c2008c3b7883082770e1c0bb83a880771e049fe4009807614c409d8009255e04ec00482e9058615142e1874f03a64fbc0f642e980760ba42d6862b19e90ba609d800900763c942e48dcc8587484409dc13b0012416209dc03b027614c2104c0fd216e1fe410c413b80120b4417441398c563402004c03b0a6204ec0048485024600ec230867320b6461c3c3883b05861fe43fe85410a261dfc0e880bb03c2192c326824b006e1d2498c80ff024e033402386cb02721c4c43e83f5204e3fdc104413b907600ec09d8530837720a496c413b8376544c004813b05d306eca89803b0cbe15820ddc03b26f505ae3c0817b07c60864289949c808314dc020853e825706ac09340858e821d4c7e881e11d9d01be3259330807700ec00482d50cbe11848c387f90ffa144c3bf81e104960c5c066849311ee220ca29403b867201bc01d80092a260c0c0958b210a764e346d5866f01fe0214106413ba0561fac09d902b0fd61d5c2a2817b14be0adc27986190b4206eca0990e3116104ae234846b15dd03d6883909280df01bc19c803b1642544c095406f867201bc01d80ab0a6603d49c6862b29222cd2037c33900760024a898b2105ea20ac41487f90ffa144c23084eb02d64e640e881e10c96521c125902700de438c18b416b89d61fe43fe8513088a112416c816b05d2074217ac3390076002459084f10606544c32f84eb220218648ab85eb032a11e417a8381068e144c22194ca85eb544c32f8fe3015205c417a85a301162b0423594dc88f30654181951303ca0bd4221c5a301164e321a3c461145a51ec86b92d90496086219cc03b0a590ad626a86c5142d0ace3a99474827720a4159403b80760024161813b078e114c9af937f1b9d00ee249803b02760f1c00488f711064fdc230945d26bd07b63ba883b0b8607b42bf91430f7d00ee1e3813b08a6002401d90a909222f2c23480cf178a0c0c59f403b8276197c1e3800911ee220c9fb94531fce03340b8935f20561fac3ab817b1162297c01d83d51071077e25f857e8277484482d82b5259a114c09d849108d211ac3158c7c8277432407f951311ee220c7f393f711f6220409d85b71a3e033c5ce413b8276077c180c62b172d0b0e3c382290fd640aa15bc66b03a10ad6004902b02f61fac9a882b394be078214dc63b249506260c4822884a733b46b88caa8483119432585eb104611e441241f18d7a1c2a0f6c5450b861662004c009288e20ec0e9841f1e0104d641d854882571dd42e494790a9a19442758fdb0b3e44049c087f90ffa078403781350e060ce409541c9831a15bc74641b197da18b45a240ab8ce602aa0ccc4e3219e138402f8edb0da639a44e18f3a81eb06dc0cc40ad88d65322055ca270e6d022e33786752a2a24d49958b0880b317ac289403b886e110418a831704820e02004c00905a200242a280ad00b21d5c815866b259647c40d580f50116) (ReplayFast.packedGroup 6 0x4f545c4411da4c204741f982fd15790fce930811d17362ea41f982e716cd0fce41f83f2879f0aac25d830a86cb200407b41a7879e069a08ed2611736047455e80bd16fa2e2424982df91ee220ca3b411d906649845cd811d169a2e241618b6705be528c5be93bf06c90b7e77783671e02051c21242c388da3d1208ed26117122d342368ba9173619942298f4516ce124447b88fb11062184a2980cd05861ca42ad855d05be172c01f8ee306ce2d6437d90291dea3c743ad84250d76241408e818e85bf49845d48b9b169a11b43329453019a3d145b38b930df20b7c5be95070e260ad478342dfa4c2005a161d26117122ea45cd846d0cca114c24888f71106514c47d88611e8a2d9c7c88b930b960b0c2ac8ee324b20d9c5ac42c3a4c22e6c5d48b8908da3d145b38453092223dc44194950cca514c06688fb10c23e445c985cb058605c423282df2a0e3c245ac91f90df63be418b87951e4e109422082d90eb61aec0a1883885bf11944098753084e0b7c18383910799109e2e5815b218e3b7a161cb7d05860d9c2138ef910260c1c77e83a31d690b0e0ad82c31db911e6332945288bb13b4a3c44438f2a156c81444298ade3a02211c4650ea61ae4413403788ca1d4c01b43f385de41645b94213a16e084c40142df860e0d9c28240f7890220e451c840681071fec0a180f70105091e2318247107e26f420490b70e4a1ffc0a180bb01061b0c9d3421381fa1da43bb90b7090e07d43e787d70ee6112c16f935904250fb62108ea0877f08bc71043bd8b5653921ddc40b29250c062d5830101350e361c68978842749fc109439588b6073c25b8391081209b4a52426f823609ba1a3cf9714a10c06398923885b7121ca469125219207d422f89bd252e0d0451b426f86b609bc1a6426d86e21292134c0092555071680c83551af9070637283e082df0b6c1d54123859e09a2080c4330749030e20288788127045c061939480672494002400d822a024a004c1230c6a0034091816f0c6a2e0c080803116c2114455b80090ce60e545ce85b729ca00ca080c635024600243c3837d060100ce5a3918b279e461c3c3812902021d240e081c50c22183c2f3854b0a9a007c0f0834700660d341368382868f134405087070a79048e004905b024506c623492e8824718d4091816f168600240d88031155e2cf42929407169d06c609181b10011024e04981588587029c21341238c6a0e5409182c3006219bc32e8675077605be38d8008824718d41ca816f02460d1c1de410f8176043a1dec65d0cde19d449b8883077a026c51f8b5e82df00241af81230cde19741a38675126e24ec41f94c5137a02d444188610eb61df41de816f077e105404187290f261bec04d8b50877f026c5ae8b5b09ee2d8a091c0090b4a16ac0918b94877b4c145b443bb926e220c9828ab1078e2d7a1dac41513690eae23e90c483b7114c0ed8dca8363046c3c380410361048e3c3837c810b12141aa81231afa12141aa82d5010a3dbc7f880eb0496158a1cad40700110df608d8040868f49ac004421588f608540e0826d03ea117c41f83b3252e26f441a83410ff21ff422583eb20fa03241be433988de09741d5432988be45d200ec5a50b5a2b82004c00900390c063198b8c85eb18d43158b628507065411d424d8c6a0a0a11dc5cb216506c631981b082971e049e24063838e018c0a541c9816e144c18a831305b23a641268022828b19bc04d4009801204be31a86332515002600481c90b4616b429694c5107e421c11d8479025e11ec327845f022604541738341076605040a28371252e108c041935321b20eeca2d42e7907e18220e4c0090f9220fc843847b08be0b9c01880f91e4a4a5c254859106fa0ae4834803503910b9e2e58f24858716ac2d68abe850718ac5b74249849214da132c4710651076e32f81da809f20ec027424f85ea3842097c12f210d04ee22b813a848b20ec13242418d6e0a0a115c3f320c507b62328428832f00c40cb41bb8a4e47aa09ac487148d049623693a88203234c9a840098c6a0022045c46b08da2f22004c3010c6a00242d5808b019718ac5d140c990760ee423180c90176192c410874501ee07849d040c988c602ec41140098012007631a830080134dec004865d0039022e3ba83b9107620c49fe87f903c203dc045400980124e4a055c887000901062e593e4801b196c5cb40098012484441992cd21920104006932e8013121c85c8008811704d4041c4630fd62082033c0bb1041017e0868214809f43fc3fc81ec80830dfc771400d801a010407f865f009e168c9c98565271e31ea027c0cb001a010469a8031278e13ac055804f00ce03244148618809f4dc42964041801a032c27584f9015600c407c8041009e06ec173946729020a242f681ab0106162419c404f8b4613ac27c85fd0686197c7708e591c4a017c27180b9122621ec084808b032a06ea020c0cb09d6110a006c83b219207d408080cb015600c4243943f08c603e48928125001a01042c8858b26a21ff43078657103220549938395049e13441e586cb007a1c1ca6d84f08083049401284eb09f2010414e804f014200f4881870c809f4dc41158289093101062758040801b00941ce84eb09f2109414480a1048a0b1414e822b26e243f4027931f1d663b7c0068eea84573b2477091371bc9)) (q (ReplayFast.packedGroup 6 0x20e467f92f11026110426087e503023f6474d830f23923f020ccccff0332187c681880107f608c63178cf0833333fc79594050f020662111c39108ca1ffc0a180bb06f106ce16c9316835b06b46838c5709f21cc43c388b51a060df46788cff1f220c6420241ad98ae126464541a387f6340a049d39514d6120c08b81ad0366024c05b835a80ab12dc02a926b034607264198c04834704740e48ce90346138c696803b0a8634aa0d1cce9194a11ac229866504ca371ca608d2d11ee033444188d7292a05c469582ab199a068c1cb8c311c22346415a825d05bd0726652846b08a607241818d2b27ce33320e4cca508d6199469686712982103c06680ff0562189468c4055896e49ac02a414b86ce107a006c6e3001a41aa02ac833023a08c40a5938508a6015464084af18f2371c65089ef11ee03344418c9d292a05c421d8397056a324c38994f90391015608e823102960154111432f822a3752111c83317c22f6c0e58baf08a642a447d88bf0df6097414a8293005623e442f886111ee220c47a88df270a0b844f79495019a05c40d087f5074630020d0d37d27ea0e34406405590660474118814b270a114c096849111ee23ec441886108f25254066822302e2015419781a1074738441d183978b96029427583fb09da1ff41cb43a3856a1c4ca7c83a31e0e3b4c12e855d1f22336a1fdc5cb014a13ac8ab845c874730ac15a871329f2307c0e4c4c11e0d068606688fb10c222fc23282e1185e2a9c67286fb034209740e487ef05261d6c116855910610cbe6078ca9083e0cba02ac453092223dc44188f51fee015211ed4a3028d052e0a58c79060607c664e861f1941052e2358453092223dc441949502e211e406980df11f621840f88833025a052c29d940d0745052e2408465081a0e440a593a31b024f7c3ff80ba83e3120422983670146104c24888f7110611e4a4a80cd02e248c40ad81e91072172c1fd87ff03e108c61ce8833047a13fc20f8525106608f49c28453091a23dc46b84e9106608f49c2845309fe123447a82d311ee220c4f794951ae2037c0698171215a3b2c10f8c2b0462146227fc833047a0e742928833270a114c85488f511ee3fdc44188d700aa13a65f08bfd055706042af405581460d9c144812d13de088c6f29495019a48c40a8815b1dd203fc2d1875f040e417402a92eb216a13a211ec39d106608f42928453215223ec43088f7110611ac1ce8833025a27bc6b880df01a60e8c61594050eb6072211ec41306ce3b720d2c2b50e2613047c541a184ba1bec47d88bf052a0a4c015886111ea237c19a93cd020a0682043c25d034a1fd419a88e511ce237c45f88a112ea0a4c14a936d101a00ac08386250d6608f44538086839711941b380a3083213fc185930f05564c1c46086e301ca072c006c70b0b9600320a5c48120f245ec0a58838896f12dc6388833058630122b1c6fb27e90d6e051835b02a112de25b905b096e0474332830d178211b408d91870fde53045e0846d08a603341588c5d0df2124447b88f91106217ca4a93f518d10f8623183e0896f20cc25b8bc105de2f3a25bc11d096e0c3461d44b788da114c177849111ea3fdc2b18c43096e31743178c68896f12dc06685cb014a0ac40ad80ff06f6081c20c87668ac711b4a0044058b4e4f8a0c3c40525f506160c28187003d15867fb85f88abf1f944c142b18b960ac22acc839087e1104a1983cc8a9b0c0c63484431885152e27b8cfe8a93315c27c930505de1cc44498c8b123a1e1c1be8cf10b4e157c2608cfe88770d9c21d454389ee3334a51853d10621fe40f08513095914f63bd817b043207841f1443b847e106421d451988a6320428c8ce28a770724607452785ae499a1cbc7f907aa144ca304231895623ec45f86fb04ba08c414942738b9602948284199900206f4209929908060e5c13980b7033114965e78c9d18f2110e6b8888f12ed072637d844283332004240846506ce104c0cc929904e60e640e44519a81e35c2282d3e717f913fe1b384191f31138e30f8d2a895f32041328bce879f138c5e041a388ca0d9c20c83ce834306840d18405095e21a44528087047a1cb47c8442d8796204c98d423182e6261c402823103461fc43f9842c85a7150c3ae872b05a61c72111c0d301be114c170812d0ce209946748a57092223d447b88fb11f23fdc44188bf10c2217c9a2820b292a041c00a8867114a13fc60986fb0306302c11144ff86ce028c0668453092223d47fb889d268a03fc0aa85cb0c4a336a27cc0e118ad13c663684e384ca3132268cdcb091e11ac5e74423853a108c38643a388a611ac24888f71106132ca36845308d6124447a8ff70ce2082c9a2810711ee220ca4a88f910be23ec43088bf0746187c66343a383022a7c61580150df6219c0c183a304470a5c14980870646169c81441838c0e2032055c0ab03050886110822311d1132e6938d71199512ee65982cd08c60eaa25bc665094a315c61d8453281e514a252c49919160c34652449985de4f546834135a15223d446688df0269125e07f90ec884f23dc23a41d988c6076216dc21505b50b7e2608ecc823b0b7c2e6811c85bf04743e482de87e711ac1c389ed08e90b7e16f940702390b7e5cd811d07e62af405e8b7d1712113c5b9846b05be122a1f9d40707e609145b343f396e6) (q (ReplayFast.packedGroup 6 0x122400681e700c2332c63c8671268a1714167820b01fe06548aa8029041d01862368453091623dc44188f5119a3fdc1e881b901fe4d141068207154e32843209431059e0bc4192817d02e6034403081a8837311b4229848b11ee220c47a8ff70372082c33884ca837308cc244800d03ce0654014c43d0872120433585450b8a166c8aa91a50052104c83a8407028620a40dc831f24f100a62a2843d0872120433583fd0802413c0a18029037108ce244800d08da114c24588f7110635c447b888311ea23347fb85c522aa327426582cf0ce250e4107c545090219ac3f181dd01ee111c1cc946483cf2e9430f8ba080f301e422981e683d332a444e8cca83cf05c423681cb0cc6368c0ff41cb99c609946934167974a09945c04079891201e400641438e7e1d440a1407982e211b433584530a8a072c21e865702ce47b43358545087a195c21c85c5090223d447b8ff7110650c4106820b01fe06542cd81e7106a101c40d807901ce469a0f3c7fb0bdd072e2e28545090205c4236866b08a647b447a88f703963fdc4419431041a082c07f8195035a45542cd818f03ba102c83a851a83c7208c41286bf028d072e0b888f511ee3fdc4419431041a072c07f81ac83971714240820d041603fc0ca9155031e1f8c0c690db03ce039c0a9418f8b8a1514240866b22aa166c0ee87e30806100403c839901ce17148b8818e83831d4415b41ad8f0e179208bc2cf08ea4c4ca594055822e06b4419938500a9045e0d684890a9e00340e08c71180a129408b913b21e507060d6830d110a2f020d6c1ad058631c20d6c4890a9e0034236830d25d231a20d2c0cf18d1068e0ee8834834332846728c6d039e06746ba83f28333199454e413fa45e06043b84027801a501c0068027023904d61178c12810720ec2e890ff098a46fc2cf86eb027d013e41d85d10eea013c69c87451041009e1dc883b13a6009c0418bcf190230ec0fa95132192449424390b701fa4d640ca87ef0dca327409a83e118f104d68129463245d020e01383b91076020c23180c902a204d45e0415183ea432424390b701fa4d640e04135819220ec23183b908ea23dc46180e125721ca441080bb0ede03f4072cbfd0c3e3002041c83b13a6009c229808317b604d465440839076274c013845301062f046269125216e06543f7902511c2235c1558c68810719940708427059e220c461820305da0bc41178dc31aa60dd40a090c9175d009e4e99373004e3d1461d402793a6009c04180c927aa13c2064c83b0191009e4e98026819300ec0644083a7aa310a013d3d5189a4e942554015877220ec87d87ff01050036006801510662fe200ac00d19f2047400a926b1a4a039467084531b8e23e442f88fb117e23dc44188f511be099469082e11932054466181cb184a384468e86fb04ba3b4c331829505261c4c10081ff004e06843f783fa82a313dc68e40e588a611b424888f7110603946618303016d03966b88d1c802b003400a8c6501ca338467c846d23da23d47fb889d0332348200ac00d0346326467c8c6508a242a447a88f71fee00346708c6519320b3c67c845108da158444e8d21002a30941bd8e1120210056082810711060b3c228846d151a04b408e8289014600541f9885719860e2c20c8d1d02a2379a00ac4510c8218f46998125040207fc90280dd002a219a0d1c00d1932349467c8c65023a47d447a88f7034630941bd86fb1dca3b742068cc324423e520d1c8831fee1204228846d151a04b408e82890146104c0d18cc30606348468e86710cc6082ca4d81fe8347230c167845108da379c6c18877070a0e246f78107020a061c11980dd05d9066608d87870082342c3178d1c82a3061c33180dd040103969e780b79a42187c68e409386aa0b5404940af911203b425d82f28123046c2e5868c810f114c9f340559e8a2f02006c055023a06b49358c8b033233543328d07010e003460c825d0df602bc20f8cff0122187c6818e1107f60694678409199fe49ac8d0861f1a063dac0a880eb01ca02dc1f48091065d05460d987fd03a2192c29383d503c60e7c0c240af99aa306468386fb1916097418786870502068c7c293690e261aec139400d99aa1194051800d083232cc1c381e9070e06cc4198be905960d9c1898151048603fc0f0820f1a050036051836724d602bc659823f24a61fac00640af836633542328387015e07a61658367062a48c49ab40af99aa0e1c22b80a306ce49ac645883317d211cc3f780af04b6375c14383db02a207a447080cd02e25352057c38706ce20cc5f482c905821b7c121870b03c2172c68180af02b1021e02a811d035a49ac645883317d2066466a82e11a0e04b43a982b118321bec16f830f06320de41ad8e11010d0de660c8d070df604b438983fb010f021c681435ba4d6341c60c86fb1916097476943199916306412e91a1120a3b4a187ccd51832341c37d8c8b04ba0c3c0d18e112606340c3fa8fc88347306468386fb1f0e3e143fa81a30e250c3e95489051f090b7e66a8c191a0e1bec9358c8b04ba0e7420f84cc85631d4c93581991a0e0d9c05182b1083208fc00642b199aa32cc1c382b10597033415a8cfe801b0b2c00682c0856b115c90387e520690ac61c3836701461d4c3a0883317d211940a8815b246203fc2e5820f19e2340c37c81e11062) (ReplayFast.packedGroup 6 0x20cc072801718ae015434d80e5002e03b2072c12300aa1a6c0eb800d002e0392091c055002e048c5f48bdb08be051c5e7835f207a06ec5d7414797b6276c5d786fb045e051c2088be1070e097423782931176233446f833907b61d6c3f78a828247015409183a1034906ee37d8f9524423b920d2c1d700c200320c7c7e5030235c48209292828f08bc37d8e908247015412b80171966152c66a80171916075c0068473196633fc6b8861f111a340c466940500f21d6c24b40af97c213dc5fe40558aa20154057883f0006416409182ef076d048e3188d1c816b189c03940af8006047202ac0af002e2fa402a8c8b016a018467c40b5802e33542388b89260a22347fb8549223e340a02ac01700aa02d4072c04d12b902d600b82ef19f102be02a8463072202bc204883f298a09b405a839506be505453887650026001ca1740af815e005c5f48b8900aa01840268c8b1a0611cc88f889b110629dc67f40af802e33e4398801709f2116498282ef1126322c463826f015e306202ac01700aa039412b84e4823352ec1f6405580aa005c12b8b890cd615142e286271a0650144008079035604542cb80e700324e5c1cc8d3f212e130a02ac01700aa03b612b8c5680ab047400b80e500aa095c5f48cf919aa1994177847103360a2ca0d8c8a80ab005c02a80e584ae32ca02ac25719f21cc427c930505de224c64588c704de03b460c402988d21144072848a802f005c02a8d2500c2005c02a8d2518e232940148ce903920b3c235845108ea23d47fb8561113a03fc03c8d2c8053005c0148c0503ea329463880551a4a122480681bb201a2ea409184748053005c6388ca508d601546928029175211d447a8ff7223e34b402681188053005c6388ca508d64bcc00b8147060634b4338840d0722118c02a8d25090231c465282cf08d63fdc0148dee828f005c6388ca50233333423a88f7110649f200bc01700aa31940308833002e046461d805518ca114c0c781471885063e1e7804d18d9051e23590028233005c08c81a516cd04668068bc10a9a48ca014c20b01fe06540c74017805248ac0a3866b037e00a400b81e3023201e20f1c1d7090e078a0a3c01700aa32640a38474837f221401441bb88c6307433581f50a8e195c1c8846308fe046410892cd0b8a16748be81bf12fe155484d81bb218605546d9837a824723dc44192cd0c4e132a014c029002e015409141e7a5d234720d0c22f175d048e03080cf1a3900a600b845300aa00a49b9812302ce122c47b8883034252c45fe41a1809a4dcc24588f7110652c40e54167a6e6122c0a3c1e711ed048e22981230cd64dcc0eb848908a615142e284210916051c6c18e2711ea15f412c8eb505c623a40b38bdb070e2f820b3d37308a6075c24588f51fee447c0b38489084206846654123a6e632646618ce108ea03961c38177024623da014c01700aa00a422984d101ca23dc02681e7910652c468e40e588a6134447b888329622ff422993b91a4d00a602a8453002e00a40eb8489028e03941bd9268828f151433580cd028e07760d58079022a039a0a3c4531cb60772072c5c50cd612049cb917101ca1cfc0a1814703264d6440d8d3f20f507765ed93b9199503962e2915521ea19ac240939702a6055c8b8814304360ae415194b680532fe464c808b19860b3c54e94c90c7218f447a8ff7119a23a488f820b070a34840ca8364802f1224006806109120034072804d01ca122400680172a2607749b9802908a614145ed41dd8912003407281dd002f2dcc23591ed11ee0134441801681cb00a441980e483c707d42a281190422171432b852922f90776014900d179e11d447b8883202a51b20dccd71099601a467141a9910652d40fd863d05e100a6244800d00c200a20c4c1a90e7e1d440c481e10fd20f8a0d4c66b28ea4cec15b87eb0f0608a2019c175035100a60148489001a114c0198167009b118c33585450b8a01e40d58113022a039c00f91a70afa45c4025873f009a14f40f088311072204c9f8416782ce11b424588f51fee083432082050a4a0b3c5178519195106b65c08b7307e62df20b3c0ff00f1048e46b888303fe07ec1d283a90c7a0bac171827080f319ac2a285c522aa43d40d591a509ea039c2c09171043207842f58d3f0cad00ce0148489001a19ac229940500661dec3c0853d0ea20742019c46d23da23d446694050eb6081401990ed0a4900ce23691ed11ee220c47a88cd280a1d6c40083d10bfa08142448017037a14941678327020a041c07b821f04b60e1420188e90826190431e880f06f604940ff82011b82057406e86d900661fda00bc01716f900a6244800d08a601e401481ad00c211b4229816723da118c236866b11ea23dc09181cb110603fc33185450b8a45544f8820102f603341e683c92136106475641ad88da122c47a88f71fee220c0f48d710395048e7fb9345194233941678560805301e4244800d08a600a4236848b00c223d47fb846308da048c9d1840d035a065410380ff0b8a05ec8aa41ad8722118c24081ad1b92524c0038d3a824723dc46188f51fee0e44231846d0cd62e945b993450a8a17140f180ff0b36048c8aa91a50dce07420d6c463090219ac1dd840b0f3a45ec14f829903ba050ca394029891200340148061823606b2014c46d08a6122c47a88cd1fee))))) (q (q (q (ReplayFast.packedGroup 6 0x323a05bc62b1795009e2fe92aa801f20cc05b8027001e03f463992df0c4631da07ec69b00a230d407e9211191903f607e8af0801f009c05b800f24260422007c0b7001e18d45b541098c6a2db205bc833016d03ae3118098816f014407580b7004e04240728afc821303ac05b80272422039461e8cb501fb197c2db93db12e103d63ec839a81d7014405b80eb0c6a2aca075c0b7004e18d45ba8b5b258a224c3e488c716fe03b40018b78816f121c85c80b70d3602dca89804e816f20cc007c0b701d6091c864811f090e4494018845b03ea3654455800f252e20fc4de817b05d20f32075c2db016d02ee2db89b0816f4dec013c833004d01c60688070814f121c89d9405067e20040e3851b081625ea03dc66b02be0582038c3270656087c0844027804e01c403d8051186501ee013807128fa2bb2038c02700f6029c0288adb0912484457d830d15e601c402740a78a5a01ee013808b28fa18ac61b402780f6009c3158b0080f7009c028865f1fde01663158c40804f009c02c807b011700c4244804e810b07d48a8833680f711ac24486230c5601ac5728f45165201c623188c5036e2c841d68829075d01662968027804e01463118196804f009c32f8fef284a18ac63040278cbe009c23188c50912188c319862b00d606dc1d68829075e3fbc62d40278912009c004804f8c4601aa013d2ab092607d433585450cae11ac47a88cd224a432430780ff26a20bd43ad90ec802f07d424380fd216e432400b91248047002c00381d4802f0d046d34015978206845ed400d802e0154419800d05ce005a006c0b7002a008c00681d7002e0d5416a8465090a02140e7819d009e35bc212935526de147a011c00d03ae005401184251e02003400a802700f5013e0e7850c804f00340eb80150046109476e80b7002e11940138ef9009e022c0288305029a0f2c77a88150aae350477840519c4e10b42ae93f8809f075c07a896f1d424e140cd92e919c5009e00a80b7001a075c00b874110260c1c02780510795008e00b80b7002a009c006802300b201ea011d4a306ce08fc232882510424114895864f0fd24f7c41b88350dca008a02cc00d002e02dc00a80270e82016405d803b00e2072c67f4027802a0034013807b97d24e149748bfc804f005400b8367016e08fc23280271026495c3f487eb22560c442249165014e0a7403d40a784ee2592013c00d03ae005400b8367016e08fc02c95072482033407a944319aa4e14013407b802e0d9c05b823f001a075c16280a72889016600b8367016e08fc00a800d03ae11943a0875300b2073c07a81e107c60f34289843f072608ac14e948105890166006805900e2189c6934059802e1d0402c407183ae1884039405181ea3a82027c195002e005400681d700b2067200ac0b7002e071419680b7002e005411e403f8c9e068c0284015802a005c00680b7007e0b641c881d7009e01c4a02880102a214f40bd864b0496490430b831301d6424a038c0b50019013e3a9804f016900fe00b846500e2054c7b4807a802b00340eb801706ce120405b839100f60b1c18482fb05ee022c05a801509020e442329405100205440bd864b079a092428d81c3218605ac01f85cb0e25022e67c808b03cd01ee00a8481002e193c32a84231b1a53e42e58153036601ec0e841538e821d4c0d78d3f03250546a02853d02f60aca0a3c665298502d60eb80b4816f005c17380b724d6005a084c05d0186042205bc00d016e075c210814680b31d4c0f086190c2e13cc02c40b7816e25bc00640b782a2003405b92cd179e055c5fe40b7801a059c0a980b682cf331c63c815788d64ba20a9c00d0cca2a74217846b125e32720a8c00d08da079c23681510332331a0a8c46d25d1051e0eb818d034a46d4740404f902620042618192804f27bc670400d804e013c00b82e7001903be05292f680ab03bc3ab8146809f091400b40278cd6005c0778757272d005e00b804f08c651740138017009e03249194027802e0ca40a881d7009e054c013801700aa118c07e80c90ede084a0a8c153004e013c00b811d08c60ee43bb951302a1009e013804f002e03244ae40838eea020a08cc5e302b1009e08c81d7004e013c00b80c9016d04660278017023a01540ab94070231055e9c2845106363d140b34119819207c2027c04f0652005a027c04f0232075c0ab8017188620ec6f187dd18d239ac30f8c4d211e31b20abcc57004e3192027c0170652013a057cf8325523efa027c055009e005c41d8cb3195211a47a292f91985013e08c804f015e33fc30f95131a0502be08c804f00aa075c00b883b0772544c85b80fd26d21dbc01187cf1bc6009c05b404f809e015400b9407035a3202027c45500aa005c167804f19fe2fa466a87e50cc60604238838707520ad446a88db019a13e4474891f19f219142fd874b0bba077a027c0af1076124c47b926d110610dc02781b88233005c1948055002e055c908842116ce310c0bb8c4d1782066c08c415780aa055c6598b7d195206c4663415782ae30420d6c4f71939055e02a84211b06005c0ab81a5831a05dc7404157a80e06b20a9c83b002d01564e9801780aa005c683847b107e054c94f8d2b0c622ea20a9c055002e095c68341478cd64e5a091d5031a1d028e0a9815701460dea076c459253503961e190c880ab) (ReplayFast.packedGroup 6 0x7bc11d831b02aa346c1bd889d082633720bfc453006a05fc61f83bd188905fe3378035032619d40bf862b199105fe8fa830d0b6223d465f8cb71fee18747f282831981028e051807901f9028e03884530cbe47d447b8a3f1106168c10080cd00c2028a08bc46d03025372019c6290c3a114c32f846d0cde47d40ce88f511ee23ec47f94dd059e3fdc466888310c217dc0ba817f0be23f94106805b020a45543ad8327043e00cc25883d704c60f4c3e688571022113439781170d561e520cec4530cbe11b433791f511ea23dca6e8ff7110605d40bf8fe5041a08040088a451b56292a0c9c46d270d01c60418071003218ac5ff8bbd061a2fd2038c12d0032067422780610b8a45543ad8193177a2f2c23a82cf08d623d447b94dd119a06a40be817300e1064e30e8192833b00d45eb861d0c522f646d58bd283270604a6e807907fd05be4418115822a314c6b88c3c822b4c1408a8cf5030232b20a6d3d5280e02da09ec47517920c345e8412797ba2ecc1868bd48233029408c4121819a13ba06ec28f0ce9021625384d909510066419862b0032049c09092df2192314c07f80bb2422340200cd05b0c5620cc0fa81d7024206dc06e947d186e197c235942529823184066866b0a8a45e404285eb003216fc08f40dda19203fc2fe800f040a197c572899f15ea11ac23a82cf2982537447a80dd01a205cc466832b064a1d6c9a894050fde2c341f38261034d048641986230241049e0728b1682430394035409780261e1c0938545256d00d61ce80350c4602aa01ac03520b6025c02640358cde025c0af80fd06060624a038035032605ac3158fdf18d60a6c63040fd8c4614ba04bd40720b6025c07e9449029a0c340c4935e81fb416c04b803507e9025ea038096806b057c41f903301fa00d204bc09708da0f1c3158121027a188c694818902bb3d1468f413d878e11b432f866f063647b418694dd11ea23dc7fb88831fca0834a5a815d01ba00440308a848243122459a804f061a062459440978cde18ac04b866f02be04848198d012782026c0c48cf482432c5c7fa8034812f4b0c2db812d012e3fd409c403582be025c01a8b210c46048404c409782be00d4231813d033a105c0b781a11ed6068431581a30c6619bc96185b7012e344a0d1c097023d068633786230c56319c12a8d28833b057c0278f6b006a067404b8dcc833b0f1c09ec463006a01f482d815f2892013432f8f6b0346035c96283f51126105c0b78881027a16cc2db809717e5047e315811e832718ac62441219ed6025e04f80970242049c6d580f8821f036406b8bba806b057c0878417035a14c40d2815f021e105c20681a1035a064c2388dcd09d600d4a5c83af0b7e13b201ac65f01f200d407f8565280e150201ac035068606746ee41ad834a19bc0af846d035a4d84228848f024a23dc0ca888303d605c47f341ad878e06960af810f082e416c32f83f503470134948938c8343057c0878417009d06763de8382832718ac66841858c562eb20b7c8490661043e0af816f280e4a5c1c184850f0e461c0f981cd06920d2c8b186ed088a0b74a43810e82df501c0af839104f2118c0b7818505221fa494b839102be09e40b781850ed611f41c18d7d0756180413d87ff238d05be0fc816e82d718ac629415f82be09a20b3c459288252d2073c0e70afd058634386890381057e1ce8027255604bc3c383ae8257151409541578a6a15fa08ac4590cbe07fa07ec45b0769009e01380ab81561f2405580fd022a065c1b5910b032e0dac22d863508f64a5c41f803f210e102420a82e9294642ac92f828d16ad045605b80ab01fa045434d8635174e0bbc5b2411581561a6c05580fd000604520a9c62b02a318cc689411f8c66316a07ec0ab0d3602ac0018008815703f4035802f016e02ac08f824527aa14ba08fc0fd276902ae07e80ab0a55045631a8b98822718ac3198d0882130b3c94040fd819200ba055d4b9005d019e5de8629177101363158bbc803f171400f404188c612b4033402f816e042402093c108e619bc32f81db08a6537424888f511ee3fdc441820d1fca514c082810702ba00bc3158a990155007e27580a51b5614e408a8113003d010608480b701fa010408f804d001218ac3198d1f1a264f5427585cb014a31ac29f85390d761374023804b02a1047e05b84730cde01342298a3f092216ac2d888f51fee08347f280ff032a08eca264041827202dc08480fd009a002432f8dcd09d6172c052853f0a721aec315847319ea16ac2b280ff0a7a010206fc0df02fe07f2084c00f2892003c05b80fd0212047a0a6c62b17fd04260a6846b02120134315863317ea2fb4a6e89ef02e203340a8c43b072d0536026862b177a4f545fa411f801e0fd2084c04d001103f600780b700d600c4084814d023e03f43158b2915ca0bbc59a411f8cbe19bc08f82a7163a2b7c04d8b14829b00c41bf8d7d0cd605342d180fd164215146d584eb0cae4cf4270414d8cde047c32f82a70a61047e32f84c8821300c49c683f50c56529c5de40fd8cde46342db8ff711ea04e48fa862b18d502de05b862b18e9007e267801e816f093434d80b7019203f2019c459296a03440ff802f006502de05b80fd8c460f7a05bc00f016e03f4284862b021216ac64a41098c5628fc64340fd8cde18cc3158c87067a)) (q (ReplayFast.packedGroup 6 0x4b4236809f024a188ca6080ff0172065402d94dd0476042c0be8173146a030a055c46d21cd02a600082e7106600bc2e5839d014a197c00086230c562f2c5fd8be509d64144235853f0d765304a6e84bd019a05c4077814b03e5028e07f80cd041a44cc277402f800249ac017409f8cde3ff2017c00105ce026c04f8633014602a40178caa815300043118067197a28fc2d58055196d028e319862b19da027c3158001013619bc319856911fa24ac02a815324963422017c623005d027e319862b10662fb204dc2450001025e0ca840d090245ec0d781b30445024e00484fa811f001c04b408588de0422041c66101bd018e23f806280ef04bca22403f887a00fa038c0b718f1009e1ce802680cf0e74055405982da03d2023c45301a900ce2328236803f118418540198126003a000c0010f92007c3158c6b000218ac00f803315ca16dc00c8bbd0cde00d4620865f08ae19d449b88831b9e000c63040338002117c00f862b006a047c07e80a5107e4a5c9149237049e0d1c603401f8066000400f845f0e3611ec41f8084808720fc84240338f920002011c66f04a9007e000801f06ee006401a845f299a212445e92291f2e008c31580332076019a011c0a50bc604640ad80c101f6010c02381eb20a2008a019c6331971007e315801f0cde0164000803508be01c4208841b00ee029441f83b3000648dc7cb85370066294404d8c2c80ef19bc0a8809b0006044a038d2970001019e3198c1a803f016400f84550002006401a845f0c562ffc3198bed014a4a5ca62883f0006106c5ef92371f2e14dc9af8185070e2f2c0478731045e0b3c23781231b5a4a1202cc01f0c56188c000803508be4a5c41f841b1f2e3b1c1178c28803f006401a86230c5618cc5eb8cc5199232e4337809b197e19ac00f403399ba308c64a825d033d007611786fb1ec248847e3401182020bb2002c54524890006000801d000a00cc00c801100ce03fca0380588067001400e800101fe046c01980598cde00d40388114800b00440008021002200043ba85c3294205040024033803a0512008c001003200740198011006a046c0bf866f01fe0164239820d02de226a02ccc85186a026c6464033803a04e400e816b003a000407f80bb0a6200d400c8001003a03fc026811b07ea19bc01985b100b201c64468ff7041a11cc2a940598cd635c4129801f0c4633f2019c66f0cbe159433a8473126e220c019404d8c5632ba019c0b71ae2321a010c5c324ed007e2a281ab003d007601980210cde000407f846d041a3fdc47a83c7003a00d4a648adc80670084337800101fe099a010c019004200d45d9849311ee220c6b88bbc8043006400e947d27190076000801d0cde03fc236820d1fee23d408d8021299200d402c402188da11d4a6480b6803b007400c804c803b00cc000801d0236006441d8021179249b42338f44804300649ea935e803b00cc0008019006a049c08d801d003200040198035024e046c09e88f711060082019c001003200d408d8033176600765d8846b003900ce08d80ff003200cc24988f511ee23344418d7101fe2f2c311846b059e0cac5fd875b075e18cc5f64033803200d405b846b059e11d447a88cd0c460cac5ec875b075e2f5c3148bd2800b1d2c41d87c48003006401a80710002197c0028033176e2b7c6288c3d0cde16b406e4033803201c40008005002203e401a80670cde00cc06b92c31c26137c2d68e5f195a02a404f8c1504a20efa019c0f9162a03840194067802203e4562810f0065004601a8011176e2b7c6288c3d18b219bca5f94768023004433780670a824b0a033cb1501362c72008c65f022e2b1449088972579001603b865f000200640388035000a2edc56f8c3d18b219bc2db8675126e220c6b88c52800b000403880050cde14c412a92c30b6633cc6d5804e800b0514000c0710002004400283c70032043c07c8033907638e2002c001003201c4229865f078e00440879453110623dc8548035024e12aca3e800517622ed433693cf00d50046000807100ee004200ed4dd03022ef2008c3c7003251f4002866d00d636ac0334005878e2f0c2db865f054d000632f8071006a020c3378001000a00445718add014619d42d1801d0eea4f940754011800a01c4000808308da00d4008814d15fd001600080830cde01c401a800515c62b7457580a3249500160008071010600d4002846d00233d14a6e818116510016583830d15fd000603b8071000200d456e808308da53740c08ae48003075c0388083006611b433784530cbe28fca6e84910b4605f40b988f511ee45547fb88830f0e3f94106945306fe4d6c02d80d11afe20a411080010022001430383f3155900ce01a8b07147e168c0198b00810701c400c938c80e3020c038414580320fd2038c071003205140ae817f0cde18ac6808c53013633d20bfcbb717d62f8c1778bc682bb01c403c93c0828b01c400c80610c562f946808c53028a33d208bcbb717d62f8c070830080e3020c03840a388da128a038c0710146197c0bf815d022e31ac6b8888d1fee3f9430e8629032a31bc11d8c5e822f045ca488c6082bb01c4051865f08da064c315815c832705fc229846d0cde04b48fa830d11ea23dc51f94dd1fee220c2d185b102e206040be81731fca08341008d09150a06540668011014a) (q (ReplayFast.packedGroup 6 0x8c20b83b10782032c89887eb089600d41998179018a3fac30f82290131031608a9085032e03e40708e1c80a70d7c1b084a1010203440cf86fb06a6045424e8821104619ac0cb80f91ab60384727401d86c20d7c1a98477003a128424e8db701020344062888929a64a0c361935305ba014a062c72901f900761b08353009243dc91181570102127c062801d0212046c06b8e1b0302027a00ed283244a0354910801d025e4924083401da506489406a8731005a049c0b587e50039035606a80fb0e6200b406e415786a60124912928306c20d7c06280fd83a2117c01640c580920d4c94181cd1f95012622d8477252900464498891118e23640084007801a069401f81a5000e02041b681a303b603f4038818f02b100f60bb8fdd0391001e0d2803f094201c40038e8103020562003c1db094203f40628007007a0124a6d92e521f103160ed84a103ba068c24f849b034a03f40c8801303ee05940b182f705f60be469d8e27018a536c06c92a51c3e055c06141df9d02379c13a897283bb076c17088a883b70dcc046837106b2013c0d241d58cce49e20e8d28d032e0454398819e839b3be42508ee68397187c0ae41c9870e05dc1d241c58c3e00ca079c00d0701039e07980e6838706e424741c192fe51d208dd261023506fe0eb902c800300049db411d800204720ddc00104bd02060008080837300049c241b780024dca0d8c00120a506be0008b4c835b00045b341ab800226aa0d3c001162106960008af88347000461d41a180022dca0cfc001167506760008b1a832f000459641938002349a0c2c0011901060e0008ca882ff0004670417d8002336a0b7c00119a905b60008d1082d7000468e415f80022ff20aec0011741056e0008ce282b3000464e41538002340a0a8c0011a59053e0008bf0829b00045ed414b80022fa20a2c001180905060008aca827f00045c4413d800233e209cc00119e104d60008d06825f000462141278002330a091c001160904860008b7c823f0004659411b8002333208cc0011701045e0008ba8822b0004574411380023132087c00118c9042e0008c56821300046384107800231a2082c00116b104060008c0e81fb000460640fb8002302207ac001175d03be0008c1281d7000460c40df800230aa06ec001184903560008c3081a3000456c40cb80022af2061c001193102f60008ca4816f000464540a98002349204fc0011a55026e0008ce881270004592408b8002324a03dc4371d6d01e60c68428801b0004006406780020c74006405b800208c467f40558002315c9168cb2802b000400a40518c3e00d2027c00105f901360008cd50ada2fa201fc001017900d60008b328067000467f40318002331a013c001004d00be3389416804f04d46264023800209f2010c849003f00cc20b83f88033026c00bc1f5029e008410b807a801f0dfc73f400988320d4400f4001800200d40af801900a10006007805b004e003c004802f0002008c01883c7002d00c600080231566076c9848ac2805f022c0134017a61218d45a04009802e0022013c00f00b618d4011801716ea0144000400f804600fc0188019004e003c026802f092623dc44194b117ad013601f81db0062006401380230c562dea018c6350046013401780010062003ca24404d804602dc01f80510cde00d40008b5b299e2aca01fc023002e00fc00c80270c6a2dd201fc6350c46008c00b8067032e00045ba40238c6a008c4198023073a005c01f862300d6065c000818d259a10847808e81107615bc2db80ca807f00fc011839d002e188c03581972192000407f818d259a1084740856f10c6035c17a403f802e188c0cb800126f5008e31a8023003200fc3118b49089e027c07f862b009a006403c8b9e807f005c02a80238046024c01f8031009d024e3118197000218ac55c404f8002197c1e3929116790026027800900620002011c017012600fca03803100022d7c5a18ab500462e2a049c017007e00c40008b5f16862ad45b6866f098d00fe02780178e3602a431a8017001e02dc0018051006a00045ad8b791682355455940178c6a0e7441f847b007e117c04989bd000642dc02686e5252e0ecc89290c9002e0fc41f5803111460b1c8a694d28127024c054c0030099024e32f87c90006188c04981970001024e0048093015202644dc8b708067539c868836d088200ca060ce27044a3a0205dc2cf228102ae59a84f7162502a60048b4a81471dcc3a687cf0a66200a04dc66b294215140ee40918ea21cfc0f0406188aa08bc1c3813e80b70184026405580322e12026c01904d100be013800f16810066000802f00320d54048401980020b9c051801900b6013404d80010c56015465f94911991006602d80188147188c03340198002006431180670c562f5a02dc02f014a197c00080a90cde172c02d847301560dac0ad80a302b102ae00080a9005e016c23980ab06ce0dbc315866f0cbe015405d8c1714ca340467a86fb0b56492c2b28935126e24ec49c80ff020e04147fb82d31106218442f820b293e1bd40ca84b5097208ec0c18cfc817718ac3378457013e049431180ff032a08ec69494911a3502ae01785cb0c56029400080ab048a340405d805519e902ee337865f0b56492c2b2893701fe220c090815480b7000402d82e70aa5016e33784570cbe) (ReplayFast.packedGroup 6 0xa2015c83b24da10dc87f81d3014500a6015910d29f9007e0968088803b04b407c80891c4d006e00b8085001a032c00d8849003e0034065869b001a0454a668197034e048c4ac80d100c200d200dc0851076021400d800d006a1dcc3ee81a7017639ac091401b801a00d4042801b0fba003408a81a7033a11a47a28e6b032e52e4091401b801a04540ce81a708d2006c7a28196802f021400e800d002e48440a04017801a00ec00e8085007e01e401e8029029a04bc0c184691e8a005c0934029810a00f40148511022500a6042803d08d200a49748106807b075c01f800d02de042c08f845500c6035c0bb803d03f60154446889106ba2364053813b01f21f746f1407983ae00fc0068079023e02540bb8369083a01fc0754079807e027c0c1846900f1027e01f809f06ae06dca6488f71106235c41d877305a21f7405f81771305027e0eb9020812b1d34232803f02de052c08f8387013e02dc2378095045a0c4416694c702761f7441d8772812b0e1c22b9389012a00f204fc13305fe04f41168146813703e4712808981b20064087403b8f92021200ec0850f92003404d809f010a066c0eb9407007600740ce403b8772081401f83ed039e34d487f926d0eea00ec3088437290e022200ec1a50176007409140bb819200d430f806a813f026c0eb81a7007e0fda04dc83b010b02ec042809b007e046c27b809e810b02140a8861f013d021606d80bd0236021494c809f070a24ba05ec0e1028a02f409a846d0322045a070d00d0252045a04ec44f0139036e01f804980ce012203fc07f03bd02160428135017b013c05dc00d00910216244800d009202ec08b803f023602140a2846d1ac601aca0287870a2a02f2042c085224902ee206811b092623dc4418d71013d027606b81a8810b00342448195010a045c0de840d036a01ac08d8145089e19c40924085832a0034024803f0236113c04e81c7280a05142368dcb11ea3fdc103878701090276244809c810b040c05e406382ee035c73f91611c49017e01f9477023d010601f8108804b19a4006402388d212ac1c394c111ea18f447440118022008c08f40118022008e332929080230b8406d80550cca00440c080328023115400882028033035c0708196801f1b548cc4003810a01040018127259a05fc27b816a8007000c44c9513259a416c00180850082003c06680230032049a011d51301e203a402f810d031a062a00cc11d027a06dc088400faa264b3482d8085001e047409e81b725d205aa007c003008207d42a284650cd640ac3ab9343208600b426980048007008ca89800301ae003a001d5130006003e0d68631020d000e0428023025a0104a8980190f120204001811d024e03e472d80251c4a1284713400380320104a898789031a018c0018025001e396c050c1790061018e0fa866b22f217a4020951300460634090815d0cc647940c08891125213dc3f2818f023217ec03b810500c612fc2df80a120a1003e011812d20b6003a00cd5130176047400c8116817702ec00c81298c62027a05dc085242202a2042d21101764b34864819f2a26153c08e8129010a06dc0cc419f809e008a05dd211259a008c040883f0082008c82d811f036e50b2053c16f016e042c6a280ba80f34ba4018402380f220fc011407980820034a8992cd084201e2011c04120e2008a020d513014e00340208085007e032c0d384690361010600680410e360852020c833014e00fc02081a72736069423780852a2606c40654041907e067c01d804083634ba401a419f907e1d4c1044191a5d2027a0b9c0711ae205620b2c12302c735c401a40ed81da198c0b54149834e048c27b80348213047c07ec16f09ee00ca076c45327ee07fc093818102d5030e06193ab02fd030644784aa817f4fdc0bf4085810a20cc0ce4085807e544c9668421006606fc09f4025804a04fc4198085259a0276313806a810b00944199125219204fc0ce80d7007e047c21081770181009607e8833201a05bc8928195219203fc243948d05c21e2418d837f12ca03b43ad875d26a21fbc0a48025017e047c04e80eb010a23444718334817f0b843c4831b06fe11bc0ce80d7070e29e41c3846f059e116444188c310ee089c323863d101e36c405f820302e612ca076d00d02de11bc1678833033a544c03580d708b244940ca90c901fe07d419588cf118603b493d813d0e5219ac2a281c10fea0f7408f40fda0b602da06ac7950ab61e62062c437281502ae8fc83cd0d8236ea016d26509ae402401640a9815206c433e404981aa067c0848049159a02649668b1308d202ac0628abe81570124a898acc8093035404c8049033e20f484780aa818b4ba459a4049833e046c07e8abf108a2c7423680c50cd220f423188250fd22cd430f809902c62bac7a2804882c7067c41e81578076144a084c08d163903f63188b3481ab187c59a40c5833e046c029c669264101262e08b2e808710cc2158e19065500760cd84ab07b223d4320908c800f001c1b0804f03b6001c1b08049003a127c011401d8086014c00e835f06a604540688049024608bc7af8477094e0454068822f10263d843f280348093014c024404386be0d4c1b0872903a2117c021405386c20d7c1a984a1093a02040298729210a0742029c35f06a60d84250808101a2127423b888900a6)))) (q (q (ReplayFast.packedGroup 6 0xaa4031806100ae022408e8077173e159c30584e6811339c4144841910523e841a486d5001e0c8c38c88b9097231d2043d13d0d76016c3c487b70f5a136c7598fb51f6e1c6436a8e4b0ec208e2041c01700ba01847598fa71f723e0c89e895f0b1e480c3d78e4d1cea01fe902886910ce22bc8028239001e3ef2033c0670056001c24988f700fb220c07640799ae2041a022c03b00f22f9201dc067158e057c01d807d17ea4fdc44188f7248e2ef49598475179500ee033815f17fe01145fa830d00762ef423383a6808b019c563815f17fe011402f807f266625a203fc83d007a0aba03ed0f102bd01e6046815e80b71aec7a440458ba619fa01dcac7285a2fd200dd26100f2403403c840d0822006c052801d000e00ec08f814d08da122c47b888327ee049c2df80310cc64794a29812f019a04c201dc0790822006c05280450076071403540458036029403c8411007601ac30f815f09021034208801d000e11b401794c911ea3fdc9a280ff02b2461c3c3940707de0d341a782d5070500ee27580c6803701e4208840d003a01fc966801b01d603d4236919b020235c406f401b80f21034208800d000e01f400d803b092623dc44193f701d900ee003813d01b200ec03a8494803701e4208805b00f201fc966801b00c6057a00dc079081a006c0318030803701f403c840d082201fc022801d08da122c47d88bf052e23e442f81e5088608bc083902b0cd61d5c3ee880d0fde1864741801b237a36fc9f0407f80f21044006805700d501ee0318057032501e603c802b083d01e6006800700221e2402740178a2e005a03ac5a9002d018e317801680c318dc00b405f8b6a005a02ec51d002d015e312801680ab142c00b40538a06005a028c501002d011e27e8016808b1bf400b403d8df2005a01dd3f700bd003e02e800e806b183c2914025804a51d2016c50f002d004e04080068017002c00980b08057003400c4025804a19a400c4029801a001a013c03f0c6200c200cc03f000d005e0138017027220f46768029003232aa014c027002e00a467581390cd220f402987e903b2118c24288251906187c67780c919e60bbc0ab8c4e8033009c00b84f70c3e00648478cee8053009c00b867b0271005e04687c9107e005a013d261004d006e3ab84650036469a013c027001a06ec227848b11ee220c6b8816c804f11ac236808b20b6053a010c5d909a9007e00f81210302057200fc177014100660be883d003249340be401982fa00640468cce803305f441e8018803749e4078802c80332c2c00c8c4705a20f1466b40199616006400d8ca7008e336200dc0d702fa19a4231882519b21ca43318fed0862059a00cc83d02f9005e040800d0125005609b857a801304bc8f28030800f005400380090032005c83481a508f620d43f781a701a251bc12e8f8928e202ba003c0150032116c004831b000d00660a48017802e00248474015801200540a0819d00320264229846d1e02123c9dc826511ee032c0d38883081a059200cc19d08a600540a0846d001206ac847801b0f123c0424788f7110641649ad82d11dde065c01a83810572020c4f7949501a652c414482a11bea05d476d8057030d002600a8141107e002400f8123033a11b4229848f11ea3fdc00c802100d6118c47c885f11ee220c41d8085006a198ca6081ff019a05c401381b3005200ac41c817b0a7a53441a2402b82e21fbc0f085630fd653440684029818a01ec11f80f2804f00d423188130e821d4c3ab81e10a7a20e421f80ab1e19008623694ad113a4cd40658097034d00660d2819d08da114c24788f51fee04549ea819700320264a56889d0196069c20693288033067423681a50a8a058408a82cf091e23d441d853d06fe50146bf81a7145e03fca0f8a928013007c091883f002a05040ce846d08a6123c47c885f11f6218447b8883006a198ca5894c103fe032c00481150032062430f8098801320ec04281710012034430f86fb0ac601ac3f781891d9e065c3ad80d4803f20fc00a8141033a11b4229848f11ee220c0b14007834a001c91a4015802a544c00bc0510131005606586310069004604280170036004401f811d299a04fc08c8121070e113c234874b091623dc2108edd1df2360c42b8015035a035c1f982e51eea0d740d040158d3e0472008c01b010a00a401580110042006c01f8015003b115c229811e802b006c015803f002a05fc09e812708d2021c0b54015803600fc00a8183286a047a00ac085003600a40158011007e007400a8357003e05bc05f8185110623dc056401f870e373c446888311be23dc6e380b7249e1fbc19d401d820203bc06e80eb0182373a00ac029010a006c015803f025a00443a6801d062607b400a87852402107c7c98f8f0aba030a00ec74d08ca4f6400e82ff062209fc16b8dfb083e37f200ec465008a20ec0b44015883e3912008c011025a026a008c03f002a040407d80dd0022001c07d82cf01ba115407780e508de03d46b08dce802b00fc00a841f0039005601f801f025a03e4424845f06c2001c7cb8e21002a009c711401580ea4a740718014804f09740138182805700ac0424029810a00a4015c01b025a20ec16883e48053021400d812d0eea0a2400b803f005603e400e801f1c66026c15d82ad05720a847178e211bb2388c36680570a42) (ReplayFast.packedGroup 5 0x4fdc07680310a8a4f3c9dd878708a635c401d872301fe16742df807a802b001c00c802708a6005440087fb00d600c430f815908d600bc245803b11ee07d4441809d27ee03b4083866b028611941b18137237201ea018c61f006100560038019004e114c240943b107202143ad849311ee23ec441886127ee03b40b9866b002a00c433191e5040204bc0668757234e4d0c2d18046802b00640038027092623dc44193f701da1514335875b1ae2027408384650eae40ac3ee8033007607d48648003212e0d8c2c88014806711ac24988f711ae220c47a8453282e040c31c8043040203341c740278002003400c811f006607146b8892f02a622342198385085e06f440093cf119a03dc05b40018002416c0068001004e016c0d780cf0089016e4bb846d11ea3fdc9e7806b295a4d1408e805381fe15143c3859d0b7e015a013c13f0c4e4f3c0a9400193a60004419800701024b3411a81cb1066001c040862704690006000813f0c6200ca000c02b003a000424788f71106014c01381211ae20572013c00d000e009c9218639282e05ca029c883009b05346b88044803f00340038081031a007c41f8d56808f00f43cc402d9bd6011c6f44021829a22740c1401b809a047a005ceb3043a002c00d8289057e0aa4016805300b6015400b8fb100423dfc7cd86d912be480c7d98e491f5a204c7d58f130d5e08e438c92d1114a1fc421a405b805a018c6fc8e011c160a144038dff1c1a38244af92031bb6381c02d88131c09016e36d8065043a1abc11c8719114a401474a87f104d5014e01680571d6609040298df91c02381403286db008e37fc4af8ddb139608e2029c6df00aa005c7cd90fd0f6e3eca016c02d1c0601547d4402d80a60174700401b80c21c4c016801b023a43c403b402d805a017402a8fa9232e3eca016ce0100a6016a010cfaf100e3ec2005c0610dc20084388871322861a2c005802d00ba005c7ce91971f4d002e036801b0166047400585d101cd00b66ff802d00b7380c8cb8e0c80431b847598289057e0aa403f8df9004237fc01680390d6a380c2c78ddf00b61c2c35b86b91c0a3824007858d1c0d003e10e86d5001e1c6445988b90972390202dc2bf0f6e3832010c6bb09b6020c701913d1bb600842cb8e071ace38143d68e0c8043376c35d8ddf1c2a055405c80072212381c02d8020810744f44af858f24061ebc6ed8ddf1c0e381411c9007001d01fe154828900ba005c041807f1efa3e043db913c80ff0a241548083002e017437080611d6608740438f9d0b1e1edc738870b0d6e0224723858d00fd022637087b723823e8c4038fa50e161adc7cf858f1b7a)) (q (ReplayFast.packedGroup 4 0x1e1c1d78229006e0024031800a802f001c01f801d0002070c47b888311ea3fdc3358edd1b0245e40129187006a005a012c007007e05cc1bf801f000a514a005c4850cd6000404291870f0e1fbc04883af0016363c0ad83e7032a005e2428787075e002c8c3808f0a8a0004042803d1b1a3bdc8bc91510842006415c8507002e07ac025812a804300fc0108069005e1c8c0bf80530049002e190800b0e25009603880690309005680692cd00290066000841e802b02d40e5807280231e244e98010800b033409680190eae1194335902b0a8a005482183170d8a1124002401f8c72198c8c6803a802b19ac3ab93f2801f04b400c801d215223dc4418079025d00360968019025e007408590a911ee220c03c400b8e0e009c006800b0d7a1aec35b86b90d4a0a247e78f651f863f2c01c8f99057a0a947078f8900a23f142c7858d1cee003c7e6400d802a009c00686b90e0a1c1c2f3902b0e0a003438385e70cd61c1400687070bce151400586bb0d6e1ae42c1883f004a00048d9801f28523b72013c00b004e3bd200bc02d002e0154781400b8d7a0aec383800a804f009c3828707006602a403a804880671aec3828027010a1adc2d181d4804f1c1c02f8029002b1adc35c883d172100060068001000e00640138015279e01ac24988f71106) (q (ReplayFast.packedGroup 3 0xc07e8003010200fc41f811e80070014040812d000608d40048005092623dc00388831ae200540ad40078056001400a81f5025a0204244801d092623dc4418dcf000608d4033866b22f2016498488f511be121c9318057032a084400582cd004603341b18006801716fc33582c70896206c9a1940300dd00260158030800f035c00681a2800b12240968001800e00fc00e80010026001411a801b038606e447a88f7285a3fdc4418021009900160028001000e00fc00e8041038606e447b942d00f9001600080070082001c01f8001003a070c47a88f71fee220c00b8019001205cc00f92bd28a600140074009807e) (ReplayFast.packedGroup 0 0x93080290022013c0968001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34040 : (runProg 6 (evenMask 217) (s34040,get4 s34040 0) p34040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h80 h103 h106 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3044 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4270,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R u44 Z2194 44),(R Z6820 u24 24),(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z159,Z3395,Z159,Z159⟩,⟨Z984,Z4573,Z984,Z984⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5527,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2495 49),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z302,Z3620,Z302,Z302⟩,⟨Z1131,(R Z4831 u106 106),Z1131,Z1131⟩,⟨Z1822,(R Z5734 u106 106),Z1822,Z1822⟩,⟨Z2664,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u14 Z478 14),Z3881,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1252,Z4997,Z1252,Z1252⟩,⟨Z1974,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1974,Z1974⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7570 u24 24),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3206 u125 125) 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4346,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1462 u124 124),Z5378,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2246 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z183,Z3465,Z183,Z183⟩,⟨Z1020,(R Z4654 u106 106),Z1020,Z1020⟩,⟨Z1650,Z5572,Z1650,Z1650⟩,⟨(R u113 Z2519 113),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3679,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1166,(R Z4861 u106 106),Z1166,Z1166⟩,⟨(R u44 Z1838 44),Z5802,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z524,(R Z4022 u106 106),Z524,Z524⟩,⟨Z1316,(R Z5037 u106 106),Z1316,Z1316⟩,⟨(R (R u103 Z2029 103) u111 111),Z6350,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2870,(R Z7648 u24 24),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3298 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,Z4406,Z921,Z921⟩,⟨(R u93 Z1490 93),(R Z5436 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z6954,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1036,Z4770,Z1036,Z1036⟩,⟨Z1723,Z5619,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z3764,Z382,Z382⟩,⟨Z1190,Z4924,Z1190,Z1190⟩,⟨Z1871,(R Z6026 u64 64),Z1871,Z1871⟩,⟨(R u126 Z2769 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z551,Z4078,Z551,Z551⟩,⟨Z1349,Z5217,Z1349,Z1349⟩,⟨(R u103 Z2058 103),(R Z6487 u24 24),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2888,(R Z7694 u28 28),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3335,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z953,Z4515,Z953,Z953⟩,⟨(R u93 Z1531 93),(R Z5474 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3574,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨(R Z1786 u39 39),Z5675,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3826,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1236,Z4957,Z1236,Z1236⟩,⟨Z1948,(R (R Z6174 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7519 u28 28),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z593,Z4210,Z593,Z593⟩,⟨(R Z1385 u28 28),Z5253,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2074,(R (R Z6779 u16 16) u80 80),Z2074,Z2074⟩,(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 (R u44 Z3060 44) 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4290,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1440,Z5322,Z1440,Z1440⟩,⟨Z2209,(R Z6826 u24 24),Z2209,Z2209⟩⟩,⟨⟨Z164,Z3422,Z164,Z164⟩,⟨Z989,(R Z4596 u106 106),Z989,Z989⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3637,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1135,Z4838,Z1135,Z1135⟩,⟨(R u44 Z1826 44),(R Z5754 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2673,(R (R Z7448 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z506 u78 78),Z3974,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1260 29),Z5007,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2006 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2840,(R (R Z7587 u28 28) u64 64),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4354,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1468 29),(R Z5397 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2253 44),(R (R Z6936 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z187,Z3491,Z187,Z187⟩,⟨Z1024,Z4675,Z1024,Z1024⟩,⟨(R Z1656 u80 80),Z5593,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3710,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1171 u24 24),(R Z4869 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1850,(R Z5839 u106 106),Z1850,Z1850⟩,⟨Z2734,(R (R Z7475 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z536,Z4028,Z536,Z536⟩,⟨(R Z1330 u28 28),Z5047,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2043,Z6366,Z2043,Z2043⟩,⟨Z2875,(R Z7652 u24 24),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3305 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z4442 u106 106),Z926,Z926⟩,⟨(R u93 Z1496 93),(R Z5447 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6973 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1040,Z4778,Z1040,Z1040⟩,⟨Z1735,(R Z5634 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z3774,Z391,Z391⟩,⟨Z1197,(R Z4930 u106 106),Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R Z6054 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z7499,Z2773,Z2773⟩⟩,⟨⟨Z558,(R Z4095 u106 106),Z558,Z558⟩,⟨Z1356,Z5226,Z1356,Z1356⟩,⟨(R u103 Z2062 103),(R Z6518 u28 28),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u49 Z2895 49),(R Z7721 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z959,(R Z4527 u106 106),Z959,Z959⟩,⟨(R u29 Z1554 29),(R Z5489 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z283,Z3589,Z283,Z283⟩,⟨Z1113,Z4808,Z1113,Z1113⟩,⟨(R Z1791 u39 39),Z5698,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1240,Z4962,Z1240,Z1240⟩,⟨Z1956,(R Z6186 u24 24),Z1956,Z1956⟩,⟨(R u127 Z2815 127),Z7525,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4226 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨Z2083,(R (R Z6783 u16 16) u80 80),Z2083,Z2083⟩,(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4298,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1445,Z5353,Z1445,Z1445⟩,⟨Z2235,(R Z6873 u64 64),Z2235,Z2235⟩⟩,⟨⟨Z172,Z3454,Z172,Z172⟩,⟨Z1005,Z4603,Z1005,Z1005⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5545,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7209,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3644,Z328,Z328⟩,⟨Z1143,Z4844,Z1143,Z1143⟩,⟨Z1830,(R Z5769 u106 106),Z1830,Z1830⟩,⟨(R Z2678 u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3994,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1281 93),Z5015,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R (R Z6330 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,(R (R Z7637 u24 24) u28 28),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z898,Z4378,Z898,Z898⟩,⟨(R u29 Z1474 29),Z5408,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6941 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z191,Z3498,Z191,Z191⟩,⟨Z1028,Z4736,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z3741,Z357,Z357⟩,⟨Z1177,(R Z4883 u106 106),Z1177,Z1177⟩,⟨Z1857,(R (R Z5970 u16 16) u80 80),Z1857,Z1857⟩,⟨Z2750,(R (R Z7479 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,⟨Z1337,Z5208,Z1337,Z1337⟩,⟨Z2047,(R Z6403 u24 24),Z2047,Z2047⟩,⟨Z2879,(R Z7658 u24 24),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z930,Z4452,Z930,Z930⟩,⟨(R u29 Z1502 29),Z5455,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3539,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1050 29),Z4787,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1754,(R Z5656 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3800,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1228,Z4937,Z1228,Z1228⟩,⟨Z1925,Z6078,Z1925,Z1925⟩,⟨(R u126 Z2777 126),(R Z7503 u24 24),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z562,Z4103,Z562,Z562⟩,⟨Z1360,Z5231,Z1360,Z1360⟩,⟨(R u103 Z2066 103),Z6606,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u113 Z2927 113),Z7733,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3363,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z4536,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5499,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z7108 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z292,Z3595,Z292,Z292⟩,⟨(R Z1118 u24 24),Z4815,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,Z5712,Z1800,Z1800⟩,⟨Z2626,(R (R (R Z7434 u16 16) u28 28) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1244,Z4973,Z1244,Z1244⟩,⟨Z1963,Z6238,Z1963,Z1963⟩,⟨(R u103 Z2819 103),Z7529,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4234,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1396,Z5272,Z1396,Z1396⟩,⟨(R u44 Z2140 44),(R (R Z6789 u16 16) u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u126 Z3198 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z776 u111 111),Z4326,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1453,Z5368,Z1453,Z1453⟩,⟨(R (R Z2240 u108 108) u111 111),Z6903,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩⟩,⟨⟨Z177,Z3460,Z177,Z177⟩,⟨Z1016,(R Z4649 u106 106),Z1016,Z1016⟩,⟨Z1639,Z5554,Z1639,Z1639⟩,⟨(R u113 Z2515 113),(R Z7243 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3651,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1147,Z4853,Z1147,Z1147⟩,⟨Z1834,Z5779,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z516,Z4012,Z516,Z516⟩,⟨(R u93 Z1293 93),Z5023,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6342 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7642 u24 24) u28 28) u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z4401,Z906,Z906⟩,⟨(R u93 Z1485 93),Z5425,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1032,(R Z4744 u106 106),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3760,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1181,Z4890,Z1181,Z1181⟩,⟨(R Z1866 u108 108),(R Z5986 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2762 126),(R (R Z7484 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z546,Z4062,Z546,Z546⟩,⟨Z1344,Z5212,Z1344,Z1344⟩,⟨(R Z2052 u39 39),Z6426,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2884,(R (R Z7666 u24 24) u64 64),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z4494,Z934,Z934⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5460,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u14 Z262 14),Z3566,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1077 93),Z4794,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R Z5665 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3818,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1232,Z4947,Z1232,Z1232⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨Z2783,(R (R Z7511 u24 24) u64 64),Z2783,Z2783⟩⟩,⟨⟨Z567,Z4198,Z567,Z567⟩,⟨(R Z1381 u28 28),Z5241,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2070,(R (R Z6716 u16 16) u80 80),Z2070,Z2070⟩,⟨(R u113 Z2939 113),Z7756,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,Z4567,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5516,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7176 u24 24),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩⟩,⟨⟨(R Z297 u78 78),Z3616,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1124,Z4821,Z1124,Z1124⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u60 Z2645 60),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u14 Z472 14),Z3861,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1248,Z4982,Z1248,Z1248⟩,⟨Z1969,(R (R Z6294 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u103 Z2823 103),(R Z7556 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z5280,Z1404,Z1404⟩,⟨Z2156,(R Z6806 u24 24),Z2156,Z2156⟩,(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3049 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4274,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1410,Z5299,Z1410,Z1410⟩,⟨(R u44 Z2197 44),(R Z6821 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z160,Z3397,Z160,Z160⟩,⟨Z985,Z4576,Z985,Z985⟩,⟨(R u93 Z1593 93),Z5532,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z308,Z3632,Z308,Z308⟩,⟨Z1132,Z4832,Z1132,Z1132⟩,⟨(R u44 Z1823 44),Z5738,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2666,(R (R Z7444 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z483,Z3915,Z483,Z483⟩,⟨Z1253,Z5003,Z1253,Z1253⟩,⟨Z1975,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1975,Z1975⟩,⟨(R u127 Z2831 127),(R (R Z7577 u24 24) u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3207 u125 125) 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1463 u124 124),(R Z5383 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z6933 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z184,Z3467,Z184,Z184⟩,⟨Z1021,(R Z4655 u106 106),Z1021,Z1021⟩,⟨(R Z1653 u80 80),Z5573,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z3689,Z343,Z343⟩,⟨Z1167,Z4862,Z1167,Z1167⟩,⟨Z1845,Z5803,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z529,(R Z4023 u106 106),Z529,Z529⟩,⟨Z1327,(R Z5038 u106 106),Z1327,Z1327⟩,⟨Z2030,Z6351,Z2030,Z2030⟩,⟨Z2871,(R Z7649 u24 24),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3299 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4426,Z922,Z922⟩,⟨(R u93 Z1491 93),Z5438,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6955,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3528,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1037,Z4771,Z1037,Z1037⟩,⟨Z1729,Z5620,Z1729,Z1729⟩,⟨(R u113 Z2555 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3765,Z383,Z383⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨(R u45 Z1879 45),(R (R Z6042 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,(R Z7489 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨(R u103 Z2059 103),(R (R Z6491 u24 24) u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2889,(R (R Z7696 u28 28) u64 64),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3337,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z954,Z4518,Z954,Z954⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5475,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7077 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z270,Z3575,Z270,Z270⟩,⟨Z1101,Z4804,Z1101,Z1101⟩,⟨(R Z1787 u39 39),(R Z5688 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1237,(R Z4959 u106 106),Z1237,Z1237⟩,⟨Z1949,(R (R Z6175 u16 16) u80 80),Z1949,Z1949⟩,⟨(R Z2810 u39 39),(R Z7520 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z594,Z4213,Z594,Z594⟩,⟨Z1388,Z5259,Z1388,Z1388⟩,⟨Z2075,(R (R Z6780 u16 16) u80 80),Z2075,Z2075⟩,(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 (R u44 Z3066 44) 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4294,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1441,Z5329,Z1441,Z1441⟩,⟨Z2229,(R Z6827 u24 24),Z2229,Z2229⟩⟩,⟨⟨Z165,Z3427,Z165,Z165⟩,⟨Z992,Z4597,Z992,Z992⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5537,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2508 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3639,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1137,Z4839,Z1137,Z1137⟩,⟨(R u44 Z1827 44),Z5756,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2675 u124 124),(R (R Z7449 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3982,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1266 29),Z5008,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2007 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2841,Z7591,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3244 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4370,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5398 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z6937 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z188,Z3493,Z188,Z188⟩,⟨Z1025,Z4695,Z1025,Z1025⟩,⟨(R Z1657 u80 80),Z5598,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2526 49),Z7307,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z347,Z3713,Z347,Z347⟩,⟨(R Z1172 u24 24),Z4870,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1851,(R Z5843 u106 106),Z1851,Z1851⟩,⟨Z2737,(R (R Z7476 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z538,Z4029,Z538,Z538⟩,⟨(R Z1333 u28 28),Z5198,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2044,Z6378,Z2044,Z2044⟩,⟨Z2876,(R Z7655 u24 24),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3306 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,Z4445,Z927,Z927⟩,⟨(R (R u93 Z1499 93) u125 125),Z5448,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),(R Z6974 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3534,Z244,Z244⟩,⟨Z1041,Z4779,Z1041,Z1041⟩,⟨Z1736,Z5638,Z1736,Z1736⟩,⟨Z2574,(R (R (R Z7412 u16 16) u28 28) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z392,Z3793,Z392,Z392⟩,⟨Z1198,Z4931,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6058 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2774 126),(R Z7500 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z559,(R Z4096 u106 106),Z559,Z559⟩,⟨Z1357,(R Z5228 u106 106),Z1357,Z1357⟩,⟨(R u103 Z2063 103),Z6538,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u49 Z2902 49),(R (R Z7726 u28 28) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,(R Z4528 u106 106),Z960,Z960⟩,⟨(R u29 Z1555 29),(R Z5490 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7083 u24 24),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z285,Z3591,Z285,Z285⟩,⟨Z1114,Z4809,Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5708,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3841,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1241,Z4966,Z1241,Z1241⟩,⟨Z1957,(R Z6190 u28 28),Z1957,Z1957⟩,⟨(R u103 Z2816 103),Z7526,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4227 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1393,Z5264,Z1393,Z1393⟩,⟨(R u109 Z2121 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3195 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4314,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1447,Z5358,Z1447,Z1447⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6886 u16 16) u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩⟩,⟨⟨Z174,Z3455,Z174,Z174⟩,⟨(R (R Z1011 u24 24) u28 28),Z4604,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5546,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7216 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3645,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1144,Z4845,Z1144,Z1144⟩,⟨Z1831,(R Z5770 u106 106),Z1831,Z1831⟩,⟨(R Z2679 u124 124),(R (R Z7453 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3998,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1286 93),Z5016,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2861 u64 64),(R (R Z7638 u24 24) u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z900,Z4386,Z900,Z900⟩,⟨(R u29 Z1477 29),Z5418,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z6942 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z192,Z3500,Z192,Z192⟩,⟨Z1029,Z4738,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,⟨Z1178,(R Z4884 u106 106),Z1178,Z1178⟩,⟨Z1860,(R (R Z5971 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2755 u62 62),(R (R Z7481 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z543,Z4034,Z543,Z543⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨Z2048,(R Z6406 u28 28),Z2048,Z2048⟩,⟨Z2881,(R (R Z7659 u24 24) u64 64),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z931,Z4470,Z931,Z931⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5457 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2324 109),Z7054,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3540,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1057 29),Z4789,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1757,Z5657,Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3801,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1229,Z4942,Z1229,Z1229⟩,⟨Z1927,(R Z6099 u64 64),Z1927,Z1927⟩,⟨(R u126 Z2778 126),(R Z7508 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z563,Z4104,Z563,Z563⟩,⟨Z1374,Z5237,Z1374,Z1374⟩,⟨Z2067,Z6666,Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z7735,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z4538,Z970,Z970⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z7110 u24 24),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u78 78),Z3613,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1119 u24 24),Z4817,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1808 103),Z5713,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R (R Z7435 u16 16) u28 28) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u14 Z465 14),Z3855,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1245,Z4974,Z1245,Z1245⟩,⟨Z1966,Z6239,Z1966,Z1966⟩,⟨Z2820,Z7533,Z2820,Z2820⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4235,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1400,Z5273,Z1400,Z1400⟩,⟨(R u44 Z2150 44),(R (R Z6791 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 Z3199 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z830,Z4331,Z830,Z830⟩,⟨Z1456,(R Z5375 u106 106),Z1456,Z1456⟩,⟨(R Z2241 u111 111),(R Z6906 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z178,Z3462,Z178,Z178⟩,⟨Z1017,(R Z4651 u106 106),Z1017,Z1017⟩,⟨Z1641,(R Z5566 u106 106),Z1641,Z1641⟩,⟨(R u113 Z2516 113),Z7254,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3672,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1148,Z4854,Z1148,Z1148⟩,⟨(R u44 Z1835 44),(R Z5796 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2688 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z518,Z4014,Z518,Z518⟩,⟨Z1304,Z5024,Z1304,Z1304⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6343 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7643 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z4402,Z907,Z907⟩,⟨(R u93 Z1486 93),Z5426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6946,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3508,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1033,Z4745,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3761,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1182,Z4894,Z1182,Z1182⟩,⟨Z1867,Z6006,Z1867,Z1867⟩,⟨Z2763,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨(R Z2053 u39 39),Z6434,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2885,(R (R Z7677 u24 24) u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3327,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z4495,Z936,Z936⟩,⟨(R u93 Z1527 93),(R Z5466 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z263,Z3569,Z263,Z263⟩,⟨(R u93 Z1082 93),Z4799,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1762 u106 106),Z5667,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2591 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3820,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1233,Z4953,Z1233,Z1233⟩,⟨Z1940,(R Z6122 u24 24),Z1940,Z1940⟩,⟨Z2787,(R Z7512 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u44 Z569 44),Z4200,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1382 u28 28),Z5242,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2071,(R Z6719 u24 24),Z2071,Z2071⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨Z139,Z3385,Z139,Z139⟩,⟨Z980,Z4568,Z980,Z980⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5521,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R Z7188 u16 16) u80 80),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨(R Z298 u78 78),Z3617,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1125,Z4822,Z1125,Z1125⟩,⟨Z1819,Z5721,Z1819,Z1819⟩,⟨(R u60 Z2646 60),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1249,(R Z4984 u106 106),Z1249,Z1249⟩,⟨Z1971,(R (R Z6298 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7567 u24 24) u28 28),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4258,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1406,(R Z5292 u106 106),Z1406,Z1406⟩,⟨Z2161,(R Z6817 u64 64),Z2161,Z2161⟩,(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3054 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,Z4278,Z724,Z724⟩,⟨Z1411,Z5303,Z1411,Z1411⟩,⟨(R u44 Z2198 44),(R Z6824 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z162,Z3401,Z162,Z162⟩,⟨Z986,(R Z4593 u106 106),Z986,Z986⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5533,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z314,Z3633,Z314,Z314⟩,⟨Z1133,Z4833,Z1133,Z1133⟩,⟨Z1824,Z5739,Z1824,Z1824⟩,⟨Z2667,(R (R Z7445 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z488,Z3923,Z488,Z488⟩,⟨Z1254,(R Z5005 u106 106),Z1254,Z1254⟩,⟨Z1976,(R (R Z6310 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u103 Z2832 103),(R Z7582 u28 28),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3208 u125 125) 126),Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1464 u124 124),Z5385,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨Z185,Z3488,Z185,Z185⟩,⟨Z1022,(R Z4656 u106 106),Z1022,Z1022⟩,⟨Z1654,Z5577,Z1654,Z1654⟩,⟨Z2522,(R (R Z7299 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u103 Z344 103),Z3691,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1169 u24 24),Z4863,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5807,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,⟨(R Z1328 u28 28),Z5042,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2041,(R Z6358 u28 28),Z2041,Z2041⟩,⟨Z2872,(R Z7650 u24 24),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3300 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,Z4429,Z923,Z923⟩,⟨(R u93 Z1493 93),Z5439,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R (R Z6971 u24 24) u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3530,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,Z4773,Z1038,Z1038⟩,⟨Z1733,(R Z5632 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,Z3767,Z385,Z385⟩,⟨Z1195,Z4927,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6043 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2771 126),Z7495,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z556,Z4086,Z556,Z556⟩,⟨Z1354,Z5223,Z1354,Z1354⟩,⟨(R u103 Z2060 103),(R Z6494 u28 28),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2890,(R (R Z7704 u28 28) u64 64),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z957,(R Z4525 u106 106),Z957,Z957⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5476,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7078 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z276,Z3577,Z276,Z276⟩,⟨Z1102,(R Z4806 u106 106),Z1102,Z1102⟩,⟨(R Z1788 u39 39),Z5693,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,Z4960,Z1238,Z1238⟩,⟨Z1950,Z6178,Z1950,Z1950⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7521 u28 28) u64 64),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z599,Z4215,Z599,Z599⟩,⟨Z1389,(R Z5261 u106 106),Z1389,Z1389⟩,⟨Z2076,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2076,Z2076⟩,(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4295,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1442,Z5335,Z1442,Z1442⟩,⟨Z2230,(R (R Z6828 u24 24) u64 64),Z2230,Z2230⟩⟩,⟨⟨Z166,Z3451,Z166,Z166⟩,⟨Z993,Z4601,Z993,Z993⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5538,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3641,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1140,(R Z4842 u106 106),Z1140,Z1140⟩,⟨Z1828,Z5757,Z1828,Z1828⟩,⟨(R Z2676 u124 124),(R (R Z7450 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3986,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1267 29),Z5012,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2009 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,(R Z7622 u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3246 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4374,Z883,Z883⟩,⟨(R u29 Z1470 29),(R Z5399 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2255 44),(R (R Z6938 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z189,Z3495,Z189,Z189⟩,⟨Z1026,Z4696,Z1026,Z1026⟩,⟨(R Z1658 u80 80),Z5599,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),(R Z7308 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3715,Z353,Z353⟩,⟨(R Z1173 u24 24),Z4871,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨Z2746,(R (R Z7477 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z539,Z4030,Z539,Z539⟩,⟨Z1335,(R Z5201 u106 106),Z1335,Z1335⟩,⟨Z2045,Z6383,Z2045,Z2045⟩,⟨Z2877,(R Z7656 u24 24),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,Z4450,Z928,Z928⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u109 Z2315 109),(R (R Z6981 u24 24) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3536,Z247,Z247⟩,⟨Z1042,Z4780,Z1042,Z1042⟩,⟨Z1750,Z5643,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z3794,Z395,Z395⟩,⟨Z1199,Z4932,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6062,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2775 126),(R (R Z7501 u24 24) u28 28),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z560,Z4100,Z560,Z560⟩,⟨Z1358,Z5229,Z1358,Z1358⟩,⟨(R u103 Z2064 103),Z6546,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2916,(R (R Z7729 u28 28) u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z962,Z4534,Z962,Z962⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z7092,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z286,Z3593,Z286,Z286⟩,⟨(R Z1116 u24 24),Z4813,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),(R Z5710 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1242,Z4968,Z1242,Z1242⟩,⟨Z1960,Z6210,Z1960,Z1960⟩,⟨Z2817,Z7527,Z2817,Z2817⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4228 u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1394,(R Z5270 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2122 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z3196 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4318,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1450,Z5364,Z1450,Z1450⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6889 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩⟩,⟨⟨Z175,Z3456,Z175,Z175⟩,⟨(R (R Z1014 u24 24) u28 28),Z4606,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5552 u106 106),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7235 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3647,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1145,Z4850,Z1145,Z1145⟩,⟨(R u44 Z1832 44),Z5774,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2680 u124 124),(R (R Z7455 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,⟨(R u93 Z1287 93),Z5017,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R Z6335 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7639 u24 24) u28 28),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,Z4397,Z901,Z901⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5420,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6943 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z193,Z3501,Z193,Z193⟩,⟨Z1030,Z4740,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5604,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,Z3758,Z366,Z366⟩,⟨Z1179,(R Z4885 u106 106),Z1179,Z1179⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨Z2757,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z544,Z4036,Z544,Z544⟩,⟨Z1342,Z5210,Z1342,Z1342⟩,⟨Z2049,Z6410,Z2049,Z2049⟩,⟨Z2882,(R Z7662 u24 24),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z932,Z4476,Z932,Z932⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3563,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1070 93),(R Z4792 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1759 u106 106),Z5658,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z402,Z3813,Z402,Z402⟩,⟨Z1230,(R Z4945 u106 106),Z1230,Z1230⟩,⟨Z1935,(R (R Z6110 u16 16) u80 80),Z1935,Z1935⟩,⟨Z2779,(R Z7509 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z564,Z4190,Z564,Z564⟩,⟨Z1375,Z5238,Z1375,Z1375⟩,⟨Z2068,Z6690,Z2068,Z2068⟩,⟨(R u113 Z2933 113),Z7738,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z971,Z4555,Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5514 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7117 u24 24) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3614,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1121 u24 24),(R Z4819 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5718 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2633 60),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u14 Z466 14),Z3858,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1246,Z4980,Z1246,Z1246⟩,⟨Z1967,(R Z6251 u28 28),Z1967,Z1967⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7537,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,(R Z5278 u106 106),Z1401,Z1401⟩,⟨(R u44 Z2151 44),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u126 Z3202 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1460,Z5376,Z1460,Z1460⟩,⟨(R u44 Z2243 44),Z6912,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z181,Z3463,Z181,Z181⟩,⟨Z1018,(R Z4652 u106 106),Z1018,Z1018⟩,⟨Z1643,(R Z5567 u106 106),Z1643,Z1643⟩,⟨(R u113 Z2517 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z3675,Z340,Z340⟩,⟨Z1160,Z4855,Z1160,Z1160⟩,⟨(R u44 Z1836 44),(R Z5797 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2705,(R (R Z7462 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,⟨Z1307,Z5025,Z1307,Z1307⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2867,(R Z7644 u24 24),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z4403,Z908,Z908⟩,⟨(R u93 Z1487 93),Z5432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),(R Z6948 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3510,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1034,Z4746,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5613,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3762,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1184,Z4922,Z1184,Z1184⟩,⟨(R Z1868 u108 108),Z6018,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2764,(R (R Z7486 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,⟨Z1347,(R Z5215 u106 106),Z1347,Z1347⟩,⟨(R Z2055 u39 39),(R Z6454 u24 24),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2886,(R Z7678 u24 24),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z941,Z4496,Z941,Z941⟩,⟨(R u93 Z1528 93),Z5468,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3570,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1763 u106 106),(R Z5673 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3821,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1234,Z4954,Z1234,Z1234⟩,⟨Z1943,(R Z6126 u28 28),Z1943,Z1943⟩,⟨Z2791,(R Z7516 u28 28),Z2791,Z2791⟩⟩,⟨⟨(R u44 Z574 44),Z4202,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1383 u28 28),Z5243,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2072,(R (R Z6733 u16 16) u80 80),Z2072,Z2072⟩,Z2946⟩⟩,⟨⟨⟨Z141,Z3392,Z141,Z141⟩,⟨Z981,Z4571,Z981,Z981⟩,⟨(R u93 Z1590 93),(R Z5525 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R Z7189 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩⟩,⟨⟨(R Z299 u78 78),Z3618,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1127,Z4827,Z1127,Z1127⟩,⟨(R u44 Z1820 44),(R Z5732 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u60 Z2648 60),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z476 14),Z3868,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1250,Z4986,Z1250,Z1250⟩,⟨Z1972,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R Z7568 u24 24),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4260,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1407,(R Z5293 u106 106),Z1407,Z1407⟩,⟨Z2189,(R (R Z6818 u24 24) u28 28),Z2189,Z2189⟩,(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u60 (R u44 Z3055 44) 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4286 u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1412,(R Z5320 u106 106),Z1412,Z1412⟩,⟨(R u44 Z2199 44),(R Z6825 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z163,Z3417,Z163,Z163⟩,⟨Z988,(R Z4595 u106 106),Z988,Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5535 u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2506 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z317,Z3635,Z317,Z317⟩,⟨Z1134,Z4834,Z1134,Z1134⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨Z2670,(R (R Z7447 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z499,Z3959,Z499,Z499⟩,⟨(R u29 Z1255 29),Z5006,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2004 103),(R (R Z6311 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7586 u28 28),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1465 u124 124),Z5386,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z186,Z3489,Z186,Z186⟩,⟨Z1023,Z4673,Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z5588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3708,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1170 u24 24),Z4864,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,(R Z5838 u106 106),Z1848,Z1848⟩,⟨(R Z2731 u125 125),(R (R Z7474 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z534,Z4026,Z534,Z534⟩,⟨(R Z1329 u28 28),Z5043,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2042,Z6362,Z2042,Z2042⟩,⟨Z2873,(R (R Z7651 u24 24) u64 64),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3304 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z4434,Z924,Z924⟩,⟨(R u93 Z1494 93),Z5444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2309 45),(R Z6972 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,(R Z4777 u106 106),Z1039,Z1039⟩,⟨Z1734,(R Z5633 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3773,Z389,Z389⟩,⟨Z1196,Z4928,Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z7498,Z2772,Z2772⟩⟩,⟨⟨Z557,(R Z4094 u106 106),Z557,Z557⟩,⟨Z1355,Z5224,Z1355,Z1355⟩,⟨(R u103 Z2061 103),(R Z6510 u28 28),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2893,(R Z7720 u28 28),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z958,(R Z4526 u106 106),Z958,Z958⟩,⟨Z1553,(R Z5488 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3578,Z277,Z277⟩,⟨Z1112,Z4807,Z1112,Z1112⟩,⟨Z1789,Z5694,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1239,Z4961,Z1239,Z1239⟩,⟨Z1954,Z6182,Z1954,Z1954⟩,⟨(R (R Z2813 u39 39) u63 63),Z7522,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z605,Z4218,Z605,Z605⟩,⟨Z1390,Z5262,Z1390,Z1390⟩,⟨Z2082,(R (R (R Z6782 u16 16) u28 28) u80 80),Z2082,Z2082⟩,(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z750 u13 13),Z4296,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1444,Z5347,Z1444,Z1444⟩,⟨Z2231,(R (R Z6838 u28 28) u64 64),Z2231,Z2231⟩⟩,⟨⟨Z167,Z3452,Z167,Z167⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5544 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7203 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3642,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1142,Z4843,Z1142,Z1142⟩,⟨(R u44 Z1829 44),(R Z5768 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2677,(R (R Z7451 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z509 u106 106),Z3990,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1273 29),(R Z5014 u106 106),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u103 Z2010 103),(R (R Z6327 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2846,(R (R Z7633 u24 24) u28 28),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3255 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,Z4376,Z894,Z894⟩,⟨(R u29 Z1473 29),Z5403,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6940 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨Z190,Z3496,Z190,Z190⟩,⟨Z1027,Z4734,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z7310,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨Z1175,Z4872,Z1175,Z1175⟩,⟨Z1856,(R (R Z5895 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2747,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z541,Z4031,Z541,Z541⟩,⟨Z1336,Z5203,Z1336,Z1336⟩,⟨Z2046,Z6386,Z2046,Z2046⟩,⟨Z2878,(R Z7657 u24 24),Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z87,Z3318,Z87,Z87⟩,⟨Z929,Z4451,Z929,Z929⟩,⟨(R u29 Z1501 29),Z5454,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z7026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3538,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1044 29),Z4786,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z398,Z3799,Z398,Z398⟩,⟨Z1200,Z4933,Z1200,Z1200⟩,⟨Z1924,Z6070,Z1924,Z1924⟩,⟨Z2776,(R Z7502 u24 24),Z2776,Z2776⟩⟩,⟨⟨Z561,Z4102,Z561,Z561⟩,⟨Z1359,Z5230,Z1359,Z1359⟩,⟨(R u103 Z2065 103),Z6578,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u113 Z2921 113),(R (R Z7731 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,Z4535,Z967,Z967⟩,⟨(R u29 Z1564 29),Z5495,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z7093,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z289,Z3594,Z289,Z289⟩,⟨(R Z1117 u24 24),Z4814,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),Z5711,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3850,Z455,Z455⟩,⟨Z1243,(R Z4972 u106 106),Z1243,Z1243⟩,⟨Z1962,(R (R Z6234 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u127 Z2818 127),Z7528,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4230,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R Z2133 u106 106),(R (R Z6787 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3197 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4322,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1451,(R Z5366 u106 106),Z1451,Z1451⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6902 u16 16) u80 80),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨Z176,Z3458,Z176,Z176⟩,⟨(R (R Z1015 u24 24) u28 28),Z4608,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1637,Z5553,Z1637,Z1637⟩,⟨(R u113 Z2514 113),(R Z7238 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨Z1146,(R Z4852 u106 106),Z1146,Z1146⟩,⟨(R u44 Z1833 44),Z5775,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2681,(R (R Z7457 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z513,Z4006,Z513,Z513⟩,⟨(R u93 Z1292 93),(R Z5022 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7640 u24 24) u28 28),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,Z4400,Z905,Z905⟩,⟨(R u93 Z1484 93),(R Z5424 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6944 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z194,Z3505,Z194,Z194⟩,⟨Z1031,Z4742,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5608,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3759,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1180,Z4889,Z1180,Z1180⟩,⟨(R Z1865 u108 108),Z5978,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2759 u62 62),(R (R Z7483 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,⟨Z1343,Z5211,Z1343,Z1343⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨Z2883,(R Z7663 u24 24),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z933,Z4493,Z933,Z933⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5459,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7069 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u14 Z261 14),Z3564,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1076 93),Z4793,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1760 u106 106),Z5663,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3816,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1231,Z4946,Z1231,Z1231⟩,⟨Z1936,(R (R Z6111 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u126 Z2780 126),(R Z7510 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z565,Z4194,Z565,Z565⟩,⟨Z1380,(R Z5240 u106 106),Z1380,Z1380⟩,⟨Z2069,Z6694,Z2069,Z2069⟩,⟨(R u113 Z2934 113),Z7742,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3382,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,Z4556,Z972,Z972⟩,⟨(R u93 Z1581 93),Z5515,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,(R (R Z7127 u28 28) u64 64),Z2475,Z2475⟩⟩,⟨⟨Z296,Z3615,Z296,Z296⟩,⟨Z1122,Z4820,Z1122,Z1122⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨(R u60 Z2637 60),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z471 14),Z3860,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1247,Z4981,Z1247,Z1247⟩,⟨Z1968,Z6270,Z1968,Z1968⟩,⟨(R u127 Z2822 127),(R Z7538 u64 64),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4238,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,Z5279,Z1402,Z1402⟩,⟨(R u44 Z2152 44),(R Z6805 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 (R Z3205 u125 125) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4343 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1461 u124 124),Z5377,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6918,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨Z182,Z3464,Z182,Z182⟩,⟨Z1019,(R Z4653 u106 106),Z1019,Z1019⟩,⟨Z1647,(R Z5568 u106 106),Z1647,Z1647⟩,⟨(R u113 Z2518 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3677,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1161,Z4859,Z1161,Z1161⟩,⟨Z1837,(R Z5798 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,(R Z4021 u106 106),Z522,Z522⟩,⟨Z1315,(R Z5036 u106 106),Z1315,Z1315⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z6347 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2868,(R Z7647 u24 24),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z4404,Z920,Z920⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6949,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3512,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1035,Z4747,Z1035,Z1035⟩,⟨Z1712,(R Z5618 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨Z1186,Z4923,Z1186,Z1186⟩,⟨(R Z1869 u108 108),Z6022,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2768 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨(R u103 Z2057 103),(R Z6458 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2887,(R (R Z7687 u24 24) u64 64),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3333,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z944,Z4514,Z944,Z944⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5469,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7074 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u14 Z265 14),Z3572,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1765,Z5674,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨Z1947,Z6146,Z1947,Z1947⟩,⟨Z2794,(R Z7517 u28 28),Z2794,Z2794⟩⟩,⟨⟨(R u44 Z580 44),Z4206,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1384 u28 28),(R Z5251 u106 106),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2073,(R Z6736 u24 24),Z2073,Z2073⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨Z158,Z3393,Z158,Z158⟩,⟨Z983,Z4572,Z983,Z983⟩,⟨(R u93 Z1591 93),Z5526,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨Z1128,Z4829,Z1128,Z1128⟩,⟨Z1821,(R Z5733 u106 106),Z1821,Z1821⟩,⟨Z2651,(R (R (R Z7442 u16 16) u28 28) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u14 Z477 14),Z3875,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1251,Z4987,Z1251,Z1251⟩,⟨Z1973,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1973,Z1973⟩,⟨(R u103 Z2829 103),(R Z7569 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4262,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1408,(R Z5294 u106 106),Z1408,Z1408⟩,⟨(R u44 Z2191 44),(R Z6819 u24 24),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3043 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34040 ok34040)
