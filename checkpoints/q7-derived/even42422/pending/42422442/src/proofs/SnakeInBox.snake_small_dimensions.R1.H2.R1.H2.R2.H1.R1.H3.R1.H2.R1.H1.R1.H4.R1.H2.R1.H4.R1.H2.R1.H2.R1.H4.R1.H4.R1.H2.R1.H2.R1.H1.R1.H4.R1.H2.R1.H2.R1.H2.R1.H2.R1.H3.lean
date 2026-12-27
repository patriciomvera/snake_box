import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 134152230699040) (lf 57349)) (node (lf 88255274378863047984037892) (lf 954858789453594670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1007677) (lf 7822320299542938452008) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 138001058758712) (lf 8523620447) (lf 8523620447))) (node (node (lf 22541129293831) (lf 3522875) (lf 7674674287159932289060) (lf 22541129293831)) (node (lf 128105521225897) (lf 1135017070347386952) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728433) (lf 7822284274044454305838) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986815079) (lf 1130537662861443182) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 3309941) (lf 1099008063262589036) (lf 96216999387271)) (node (lf 105015240155279) (lf 9297942718657935556624) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638077641) (lf 9371900858127027437632) (lf 15638077641) (lf 15638077641)) (node (lf 7315726417) (lf 9076861008551869251592) (lf 7315726417) (lf 7315726417))) (node (node (lf 47832447000599) (lf 107213926793240) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 1008901980485435416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 1130493676355878932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007273) (lf 7674728321559367811092) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1335435) (lf 3457297) (lf 1071964470836232224) (lf 1335435)) (node (lf 30239724216359) (lf 954870335466537012) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056363) (lf 7895990184446622285868) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 891813885987192859) (lf 15101321425) (lf 15101321425))) (node (node (lf 92918464454789) (lf 3260743) (lf 8781587017975575740452) (lf 92918464454789)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7231799291609604079624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 1153051259327840312) (lf 10035172900632860393480)) (node (lf 106114751783081) (lf 7379562399781945344016) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027366541) (lf 9298122900026426048596) (lf 14027366541) (lf 14027366541)) (node (lf 68727329169461) (lf 7674584201973245181964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 123151745310744) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104703966975552176150) (lf 954868679756480536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12617996332616565440534) (lf 1130517865746268182) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050138345532) (lf 1107967979624333334) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 1071984262045827104) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 1008906378532118582) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548461) (lf 7379562415175108132908) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3424599) (lf 8781478932684030279718) (lf 11476787339)) (node (lf 97318390292621) (lf 810727101253746704) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 9298113875234985246772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315742765) (lf 6789140484234552836104) (lf 7315742765) (lf 7315742765))) (node (node (lf 936828446616682632) (lf 774698305241579536) (lf 1153035867104346182) (lf 936828446616682632)) (node (lf 12282405043) (lf 9298122862643030704144) (lf 12282405043) (lf 12282405043)) (node (lf 12322848423588385046542) (lf 882780298318929928) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2023543) (lf 1071934784021987342) (lf 2023543) (lf 2023543))) (node (node (lf 12684796045) (lf 900812295390167080) (lf 12684796045) (lf 12684796045)) (node (lf 9076626847213796245654) (lf 1144031961552699416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 138004547862560) (lf 15101255881) (lf 15101255881)) (node (lf 141304358953183) (lf 1153035863883120662) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 101716168335525) (lf 1008911876090257472) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325175) (lf 9371909854331165917228) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940485) (lf 3309923) (lf 1044942877501489220) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 9371702673355143708688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101424440460528091144) (lf 9298059833138968330294) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 909415) (lf 140749300629512) (lf 909415) (lf 909415))) (node (node (lf 46730922074117) (lf 954842291477438480) (lf 46730922074117) (lf 46730922074117)) (node (lf 93091568025198314593337380) (lf 783720896249823256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027399313) (lf 1130531059214909452) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 1153022669206519822) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 53330676293649) (lf 878307491996762156) (lf 53330676293649) (lf 53330676293649)) (node (lf 11511056563710617518104) (lf 7379508369780556333096) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 680011) (lf 1130534359360454692) (lf 680011) (lf 680011)) (node (lf 17249050817) (lf 828753594659684384) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 891813885987192864) (lf 155659)) (node (lf 125905692598437) (lf 1135002774548742190) (lf 125905692598437) (lf 125905692598437)) (node (lf 1007679) (lf 9371846801737359360040) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 138004279984232) (lf 17114603743) (lf 17114603743))) (node (node (lf 22541666230281) (lf 3440961) (lf 9076626836764408348708) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 963886874261880899) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151800) (lf 9371810776238875213870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 3252619) (lf 140753998577782) (lf 783705509597364358)) (node (lf 131403384971407) (lf 7379508356586416799760) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 9298167925027583557696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317388120144) (lf 6051171644292049518604) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 84023517546404981246148614) (lf 98960543219736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 864790088797028376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1130511268542185492) (lf 14295916693) (lf 14295916693)) (node (lf 2105529) (lf 8560181044298291658772) (lf 2105529) (lf 2105529)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 1044943972181000224) (lf 7158066364012550996100)) (node (lf 88859811120685952419553314) (lf 1008913530995081268) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3424585) (lf 8781695104366632828964) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 1135030259721961539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295834821) (lf 7822239241346715402292) (lf 14295834821) (lf 14295834821)) (node (lf 13282128667113555558440) (lf 96766150311944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10035389081661512712200) (lf 3408255) (lf 8781541999571487998020) (lf 10035389081661512712200)) (node (lf 97318390276241) (lf 9298023783451228373008) (lf 97318390276241) (lf 97318390276241)) (node (lf 114362766885004) (lf 9298167937122211463254) (lf 114362766885004) (lf 114362766885004)) (node (lf 16980549875) (lf 1153022669072302092) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301641) (lf 138551552344088) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957911) (lf 1144019866924613656) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134423) (lf 137999849668640) (lf 14430134423) (lf 14430134423)) (node (lf 139104664527037) (lf 6789140491931134230550) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 1099008059235991584) (lf 11074117765)) (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 4362592311) (lf 9298023798844391161900) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 1130517868967493702) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3391835) (lf 1153049059096592422) (lf 1155085)) (node (lf 103915728511141) (lf 954842291477086224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 9371909858729212428340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429613) (lf 8781388844198808289288) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1204243) (lf 810737552788455440) (lf 9076861042636729712710) (lf 1204243)) (node (lf 16308953267) (lf 9372080975723843518480) (lf 16308953267) (lf 16308953267)) (node (lf 12322920488879004368910) (lf 1130517864806744072) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 65427854778423) (lf 792723703900438542) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1540236) (lf 963877533915988008) (lf 1540236) (lf 1540236)) (node (lf 35737953558581) (lf 6641602578033813061672) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843413) (lf 135248185573408) (lf 1843413) (lf 1843413)) (node (lf 9445881521099734106334) (lf 96768029392928) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 828759099465728036) (lf 9597689991)) (node (lf 97318121824393) (lf 1135012667535679552) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1130533264412213352) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187981) (lf 3260777) (lf 1062958375522631750) (lf 1187981)) (node (lf 34637770711055) (lf 7084324422609508073488) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735087) (lf 8560117987306438590472) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645284720644) (lf 1008895936393117712) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 900814488306286616) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 137998239006734) (lf 5839167571) (lf 5839167571)) (node (lf 17249001717) (lf 6789077440436839301140) (lf 17249001717) (lf 17249001717))) (node (node (lf 303139) (lf 963864889196724268) (lf 303139) (lf 303139)) (node (lf 12416639157) (lf 7084369471799921393704) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 96768163627035) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 1044926379994693664) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1071957873766367264) (lf 1204357)) (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548467) (lf 9298167911833444024360) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 130853695873134) (lf 2089183) (lf 2089183))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 8560172045895129923620) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 1135023662652096579) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1152998479547695112) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3449251) (lf 1153029269094957112) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 9297969740255699828752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1925323) (lf 9371900862525073948744) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 828739301008474124) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 105557613084696) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 1135006070465789976) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416725) (lf 1130533258775068692) (lf 16443416725) (lf 16443416725)) (node (lf 1040507) (lf 9076861015148939018260) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3326231) (lf 140750776483872) (lf 2483101701)) (node (lf 96218610196615) (lf 1144013269854871604) (lf 96218610196615) (lf 96218610196615)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 140754334187576) (lf 843843) (lf 843843))) (node (node (lf 900812294115631238) (lf 3457359) (lf 1153052357497307172) (lf 900812294115631238)) (node (lf 33538124849165) (lf 1144037459110920259) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295801989) (lf 7822284277342989189172) (lf 14295801989) (lf 14295801989)) (node (lf 15638012073) (lf 1044909887320227848) (lf 15638012073) (lf 15638012073))) (node (node (lf 97316511015049) (lf 3539327) (lf 9002947964452679057476) (lf 97316511015049)) (node (lf 864788446912544936) (lf 8265042144118633463824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436432455) (lf 1130480481410842632) (lf 5436432455) (lf 5436432455)) (node (lf 16980549845) (lf 1153002877996924942) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338296188937) (lf 139651063988248) (lf 31338296188937) (lf 31338296188937)) (node (lf 135802102669463) (lf 1135017065582231576) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430036119) (lf 138001057775648) (lf 14430036119) (lf 14430036119)) (node (lf 1139548161054703804) (lf 8560027923010472411158) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221798021) (lf 3375405) (lf 140753461166112) (lf 13221798021)) (node (lf 31338833174537) (lf 900827140743299136) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341879) (lf 8265042159511796252716) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1130534361642156102) (lf 1990819) (lf 1990819))) (node (node (lf 1206973497100812292) (lf 3408225) (lf 1153052357631524902) (lf 1206973497100812292)) (node (lf 130304007577741) (lf 1143993478645219344) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 7674593206973476683784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 819734301515366416) (lf 1153052360450097232) (lf 12013707411)) (node (lf 31339638579237) (lf 819747494782369816) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 1130537656016338952) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 7674584203072756809742) (lf 17114783987) (lf 17114783987))) (node (node (lf 12751913102) (lf 1134999476013858856) (lf 12751913102) (lf 12751913102)) (node (lf 35737953558553) (lf 8264916056523206393896) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 96768029392923) (lf 778333) (lf 778333)) (node (lf 9408965512754617893054) (lf 936838887815544864) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 1044931881579905060) (lf 10134610055)) (node (lf 128104447402121) (lf 1144019866924638272) (lf 128104447402121) (lf 128104447402121)) (node (lf 1441187619047702584) (lf 9297969756748374245422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 140754334580840) (lf 15906676933) (lf 15906676933))) (node (node (lf 1417357) (lf 3375473) (lf 1044949474571255888) (lf 1417357)) (node (lf 11142328850567594852366) (lf 8264916043329066860560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012103) (lf 7822320312737077985344) (lf 15638012103) (lf 15638012103)) (node (lf 1144045712696983726) (lf 7305793433487435923464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 1134986279256612880) (lf 14295408773) (lf 14295408773)) (node (lf 134702322573461) (lf 1135001672419213336) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1130512367651176462) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 1098959680723746836) (lf 17249001705) (lf 17249001705))) (node (node (lf 1400995) (lf 1135001675037114412) (lf 1400995) (lf 1400995)) (node (lf 106115288703145) (lf 9297978760649094119464) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 140748628738080) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 891820483057057824) (lf 1204359)) (node (lf 8412490009117514285188) (lf 864790088998453300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564843) (lf 6715398563727063498796) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348640) (lf 138005219508342) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 8781541981979301953572) (lf 79791760605869320014209028)) (node (lf 7181017131) (lf 1144030866671910996) (lf 7181017131) (lf 7181017131)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015))) (node (node (lf 18143082815497) (lf 3391869) (lf 8560226100085774745656) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 7896026197850478526480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906463941) (lf 9298167929425630068808) (lf 15906463941) (lf 15906463941)) (node (lf 2007157) (lf 1107962482066194444) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 116559171977240) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 1008906378532012056) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 140754333892628) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 96767089836054) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3178785) (lf 1098992666072973344) (lf 2483200005)) (node (lf 127004935774343) (lf 878307492667850806) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980123837) (lf 7379517379178834346028) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 1130517868833275972) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3391829) (lf 140749300875302) (lf 80396297311661228071944203)) (node (lf 11068532857727317475340) (lf 1144052856904466556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6912811079) (lf 9371810779537410097204) (lf 6912811079) (lf 6912811079)) (node (lf 16040943819) (lf 1107960283042938888) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 79169333690384) (lf 1153052359644790852) (lf 114908697043081)) (node (lf 864788446778294416) (lf 8265096187314162008080) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7449747471) (lf 1130493675550572552) (lf 7449747471) (lf 7449747471)) (node (lf 16443416757) (lf 747675606019473422) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345598984) (lf 819747502097350696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 135801968320663) (lf 1135023662652096536) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 138001997414432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902398014) (lf 7674728322658879438870) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 792724804888477732) (lf 2617319431)) (node (lf 57728185999397) (lf 963875884313002048) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581247) (lf 8265096202707324796972) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 140754334302278) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 3514795) (lf 1062950678941237304) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 7379454313390888255504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 828759097586679816) (lf 1957999) (lf 1957999))) (node (node (lf 945853788350218387) (lf 878307490117713936) (lf 1153052362329145452) (lf 945853788350218387)) (node (lf 64325255864357) (lf 963862685005709336) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 137998104789004) (lf 6510223433) (lf 6510223433)) (node (lf 17114783959) (lf 9002749776382260445198) (lf 17114783959) (lf 17114783959))) (node (node (lf 122058542596238) (lf 810742501865848876) (lf 122058542596238) (lf 122058542596238)) (node (lf 31339638497305) (lf 8264925063722461151272) (lf 31339638497305) (lf 31339638497305)) (node (lf 761883) (lf 1130512369127571492) (lf 761883) (lf 761883)) (node (lf 17249067233) (lf 1098968476816801824) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 1107982276363206692) (lf 13355901063)) (node (lf 101716168319113) (lf 963880284506996808) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187618913452064) (lf 8264961095818015064110) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15369543845) (lf 1108015258960576620) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3506545) (lf 1062977067220303976) (lf 3154239499)) (node (lf 131403519221931) (lf 6715398548333900709904) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 1153030365385375752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238247673875) (lf 1144021517400522768) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025301) (lf 864786790262095896) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130534357884059662) (lf 1744981) (lf 1744981)) (node (lf 2023609) (lf 7305649324896429572116) (lf 2023609) (lf 2023609))) (node (node (lf 29140078338053) (lf 810743601377476654) (lf 29140078338053) (lf 29140078338053)) (node (lf 864792845495992488) (lf 7896071247040891846696) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 1130534359494672422) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 114361021104160) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 135251742343200) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1008901984982138926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516147) (lf 7896107275837910876200) (lf 516147) (lf 516147)) (node (lf 778327) (lf 138001864065092) (lf 778327) (lf 778327))) (node (node (lf 40133315338247) (lf 3350935) (lf 8560118002699601379364) (lf 40133315338247)) (node (lf 128104984289417) (lf 1144024267454660680) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 7896071250339426730030) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 3342709) (lf 1108015262517346412) (lf 11745239183)) (node (lf 131404458762415) (lf 9371729694952907980816) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399305) (lf 8265105220901695832128) (lf 14027399305) (lf 14027399305)) (node (lf 202317522370664) (lf 1153051256106614792) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 47832446984211) (lf 95668450738200) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 1135002771930857496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 1130494775867523092) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007225) (lf 8560172037099036901396) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1597579) (lf 3490065) (lf 1107993268392067104) (lf 1597579)) (node (lf 30239724199943) (lf 963869282075697204) (lf 30239724199943) (lf 30239724199943)) (node (lf 1126004373065187498) (lf 8264925065921484406828) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17248821471) (lf 1130512370469748792) (lf 17248821471) (lf 17248821471))) (node (node (lf 110510650499205) (lf 3293511) (lf 9002947946860493013028) (lf 110510650499205)) (node (lf 15772000427) (lf 1144031961552699459) (lf 15772000427) (lf 15772000427)) (node (lf 11953940559313576148996) (lf 9372080992216517935150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 8781325793804024987656) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 9076870042139403075640) (lf 10035389073414974177288)) (node (lf 97318524493969) (lf 7822284257551779889168) (lf 97318524493969) (lf 97318524493969)) (node (lf 15906513037) (lf 9371909876321398472788) (lf 15906513037) (lf 15906513037)) (node (lf 64328208916533) (lf 1153012773467504652) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 31337759301653) (lf 123158389325848) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 963875879145439256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 1130531059885998102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 140747554947094) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1108013059601661984) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1008913531129298998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091053) (lf 7822284272944942678060) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3473751) (lf 1153022670817132582) (lf 13624270987)) (node (lf 130304007577771) (lf 819734300642705424) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 9371900851529957670964) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478765) (lf 7674584199774221926408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 936845489248256140) (lf 878296495001272336) (lf 8781695123058330501190) (lf 936845489248256140)) (node (lf 12148170899) (lf 9371909838938003128336) (lf 12148170899) (lf 12148170899)) (node (lf 12322920481182422974478) (lf 1130511267736879112) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 69826975260759) (lf 1107963581577822222) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12617678988) (lf 900812289283219496) (lf 12617678988) (lf 12617678988)) (node (lf 9076653869361651826838) (lf 1135030259721961496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 138004682096672) (lf 1843415) (lf 1843415)) (node (lf 141304358887647) (lf 9076861016248450646038) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 8707610890496253411364) (lf 2617434119)) (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564847) (lf 9298167914032467279916) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1130538760359821392) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3342691) (lf 140750643134532) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 6420241635954756255760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 9371846809433940754486) (lf 114912455614661) (lf 114912455614661)) (node (lf 1040495) (lf 7231952413996934955016) (lf 1040495) (lf 1040495))) (node (node (lf 46732801155093) (lf 954870333050617872) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 810742494416699416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206673) (lf 140746883817484) (lf 15101206673) (lf 15101206673)) (node (lf 140204310323383) (lf 9076861011850404134926) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1297071879269580816) (lf 900814494413422636) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 11511056563710483300376) (lf 8264952085320225423400) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 614427) (lf 1130537657895387172) (lf 614427) (lf 614427)) (node (lf 141304224555201) (lf 882796790993436704) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 936849882931986464) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1144009973803499566) (lf 99517145063557) (lf 99517145063557)) (node (lf 417835) (lf 8265096200508301541416) (lf 417835) (lf 417835)) (node (lf 1843423) (lf 129754184122395) (lf 1843423) (lf 1843423))) (node (node (lf 40133852274697) (lf 3473729) (lf 1153022670682914852) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 1008922875703066708) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231151792) (lf 7822320302841473335342) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798631) (lf 140754334679156) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3277175) (lf 7305793459875714990136) (lf 1187857)) (node (lf 131403384938639) (lf 7822230214356251344912) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 9371954901322555981888) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 738667307118886924) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238889312262) (lf 100066497314840) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424645268) (lf 900818886352863256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130512368053829652) (lf 117112149942421) (lf 117112149942421)) (node (lf 1908921) (lf 1153030366190682132) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1089541) (lf 3162391) (lf 1062958370958917664) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1135006073083625524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389140541) (lf 7379508371979579588652) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181))) (node (node (lf 900799099506311300) (lf 3457353) (lf 1153049058962374692) (lf 900799099506311300)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 15369576645) (lf 8264961099116549947444) (lf 15369576645) (lf 15369576645)) (node (lf 15638257833) (lf 828737101985218568) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724190736521) (lf 3441023) (lf 9002902928456405270596) (lf 79724190736521)) (node (lf 106114751766673) (lf 9371810759746200797200) (lf 106114751766673) (lf 106114751766673)) (node (lf 129756332376204) (lf 9371954913417183887446) (lf 129756332376204) (lf 129756332376204)) (node (lf 16443662549) (lf 1153049057351761932) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143619751945) (lf 139646432731160) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 954873077803057176) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038151) (lf 11811422235) (lf 14967038151) (lf 14967038151)) (node (lf 1153060609606975724) (lf 7231862349700968775702) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 1108015258624950304) (lf 13221601413)) (node (lf 31338833174565) (lf 1144014369366499382) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592303) (lf 9371810775139363586092) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1044943972181000219) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3539291) (lf 9076861025044543668262) (lf 24740152582155)) (node (lf 97318390243469) (lf 963849490866044944) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 1153011673687425032) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 810727102260609040) (lf 1153052359779008582) (lf 1543675923)) (node (lf 16308920467) (lf 774711497837576216) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1130531058946473992) (lf 1712209) (lf 1712209)) (node (lf 13798732086116386390102) (lf 6789140487533087719438) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12617678988) (lf 1008898686447255592) (lf 12617678988) (lf 12617678988)) (node (lf 31339772813353) (lf 6715389554328785485864) (lf 31339772813353) (lf 31339772813353)) (node (lf 1745097) (lf 138005219033120) (lf 1745097) (lf 1745097)) (node (lf 9445881521099734106302) (lf 828752495148040224) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 882802294994272292) (lf 10134560903)) (node (lf 128104984289447) (lf 1135014321366990912) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356228129) (lf 7379508373079091216430) (lf 35738356228129) (lf 35738356228129)) (node (lf 15638241477) (lf 1130534363923857512) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021453) (lf 3309929) (lf 1098987172541661254) (lf 11611021453)) (node (lf 61026049777679) (lf 7379472327789397770256) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399367) (lf 9371909859828724056118) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485231) (lf 8707691939896383438856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147925139) (lf 1008885487811190800) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 954857684640038936) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1130494775464869902) (lf 14430150867) (lf 14430150867)) (node (lf 16577896681) (lf 96766955618324) (lf 16577896681) (lf 16577896681))) (node (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 106115288719529) (lf 7379517376979811090472) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 138000521805862) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 1062940778772611104) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3391755) (lf 1098979471933243424) (lf 1335429)) (node (lf 125906229502117) (lf 819754092724666420) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548459) (lf 9371954888128416448552) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 138004682637422) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 7674737337554715590692) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 6789041405042750504968) (lf 15638257831) (lf 15638257831))) (node (node (lf 18143082831881) (lf 3187075) (lf 7674737348549831868472) (lf 18143082831881)) (node (lf 8781442908838841073806) (lf 9371756716550672252944) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663115) (lf 8265105225299742343240) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 891789696731185164) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 107215269134360) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 1144013269854748696) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 1130534358286712852) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 1153055654958497812) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 1044949469739221024) (lf 4630585349)) (node (lf 127005338443943) (lf 1144021519816441908) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 891820483057057819) (lf 942147) (lf 942147))) (node (node (lf 900812294115631236) (lf 3490127) (lf 828759099599945766) (lf 900812294115631236)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 1062924286098145288) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114908697059465) (lf 10939293720) (lf 9003056050843736145988) (lf 114908697059465)) (node (lf 797232803100295312) (lf 9298059812248247402512) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6376005703) (lf 1130481580922486792) (lf 6376005703) (lf 6376005703)) (node (lf 16980549813) (lf 675618011578810382) (lf 16980549813) (lf 16980549813))) (node (node (lf 84626873552489231146975240) (lf 774711505823563816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 1144024264971190296) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 107756703186971) (lf 16577650839) (lf 16577650839)) (node (lf 2089087) (lf 9076536757075279380502) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1108019656671526944) (lf 1105927)) (node (lf 57728185999399) (lf 954868685058244672) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 891813893100847160) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 6641584550441164013584) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 8560036922513145774088) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 878301992559493136) (lf 1153056758496673872) (lf 14161191059)) (node (lf 29140480991253) (lf 864783491727163416) (lf 29140480991253) (lf 29140480991253)) (node (lf 794705) (lf 1130538755527983112) (lf 794705) (lf 794705)) (node (lf 16577880279) (lf 8560027918612425900046) (lf 16577880279) (lf 16577880279))) (node (node (lf 14899396750) (lf 1144006675268616232) (lf 14899396750) (lf 14899396750)) (node (lf 31339772715033) (lf 9297933724652820332584) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 138000521789476) (lf 761939) (lf 761939)) (node (lf 17249067261) (lf 1044925280483049504) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1062946280089419812) (lf 11208351879)) (node (lf 101716705222821) (lf 1144021520621748288) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806208975238779568160) (lf 9371756733043346669614) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3408241) (lf 1062963873080770640) (lf 1171471)) (node (lf 11142328850567594819598) (lf 9297933711458680799248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490512009) (lf 7896107289032050409536) (lf 13490512009) (lf 13490512009)) (node (lf 131407344877742) (lf 7674728314962298044424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295670933) (lf 1135014318145765392) (lf 14295670933) (lf 14295670933)) (node (lf 103916265447589) (lf 1144008871808172056) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130517865209397262) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 1107966880112705556) (lf 2105591) (lf 2105591))) (node (node (lf 1466531) (lf 1144008874291871788) (lf 1466531) (lf 1466531)) (node (lf 12953526453) (lf 9371765736944066543656) (lf 12953526453) (lf 12953526453)) (node (lf 137453853360330) (lf 1130517866820010022) (lf 137453853360330) (lf 137453853360330)) (node (lf 3285391) (lf 101166881374240) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 936856480001851424) (lf 1335431)) (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056383) (lf 7084333445201925619756) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600452128) (lf 17181311003) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 92918464454791) (lf 3342661) (lf 1153030367264423972) (lf 92918464454791)) (node (lf 3154468875) (lf 1008923970718318627) (lf 3154468875) (lf 3154468875)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 675614713043927048) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3416479) (lf 1153035866164822072) (lf 44531361882121)) (node (lf 97318524526761) (lf 8264961079325340647440) (lf 97318524526761) (lf 97318524526761)) (node (lf 13624713357) (lf 9371954905720602493000) (lf 13624713357) (lf 13624713357)) (node (lf 68727329415221) (lf 140746883858444) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782145159) (lf 116553870237720) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 1135007169977434136) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 82465519788054) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 828744798566613014) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3244321) (lf 1107999865461932064) (lf 4630683653)) (node (lf 100617059360903) (lf 900827140072210486) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3424597) (lf 7674674288259443916838) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 756683904919994384) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6912925767) (lf 8265042163909842763828) (lf 6912925767) (lf 6912925767)) (node (lf 16040943787) (lf 140746615422984) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 107212047581200) (lf 8560226107782356140102) (lf 114910844559501)) (node (lf 1466419) (lf 9298113855443775946768) (lf 1466419) (lf 1466419)) (node (lf 7449698375) (lf 1130494775062216712) (lf 7449698375) (lf 7449698375)) (node (lf 139104664461525) (lf 891790796242812942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345582600) (lf 878301994170105896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010591510958326464662) (lf 1144030862041055256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 138002668584992) (lf 15101255893) (lf 15101255893)) (node (lf 14093884496544365527102) (lf 7674737329858134196246) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 6789149506826970382372) (lf 4764803079)) (node (lf 57727112224777) (lf 963875879145463872) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940491) (lf 3539297) (lf 140749837828152) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 7895963147455695224848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735147) (lf 936845488643768328) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 900799095143686160) (lf 9076897092324469669996) (lf 1220629)) (node (lf 64325255864341) (lf 1008898681950502936) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783927) (lf 9076536752677232869390) (lf 17114783927) (lf 17114783927))) (node (node (lf 35736342700049) (lf 810742495423397932) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737953443865) (lf 9297942731852075089960) (lf 35737953443865) (lf 35737953443865)) (node (lf 778323) (lf 1130517866685792292) (lf 778323) (lf 778323)) (node (lf 17249067201) (lf 1107975676205760544) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 140749300858916) (lf 13356032135)) (node (lf 128105521160357) (lf 1008916274136809539) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 9297978763947629002798) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074085041038983332) (lf 1130538762238869612) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956875) (lf 3539313) (lf 1071984266475061352) (lf 9731956875)) (node (lf 105015240155303) (lf 7084333429808762830864) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012101) (lf 7896161332227578953792) (lf 15638012101) (lf 15638012101)) (node (lf 7449976937) (lf 8560226073697495678984) (lf 7449976937) (lf 7449976937))) (node (node (lf 47830433718291) (lf 92369915805720) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 900815587817930776) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 140754333843470) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985321) (lf 7674584206371291693076) (lf 17248985321) (lf 17248985321))) (node (node (lf 55528894341157) (lf 819750800632234030) (lf 55528894341157) (lf 55528894341157)) (node (lf 516157) (lf 8265006128515753967656) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1130537658029604902) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 127555160834080) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286727) (lf 3383707) (lf 17181311008) (lf 286727)) (node (lf 99517413531813) (lf 1008901980485607470) (lf 99517413531813) (lf 99517413531813)) (node (lf 516139) (lf 8265042157312772997160) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 138001998282822) (lf 8523604055) (lf 8523604055))) (node (node (lf 13745036271621) (lf 3375425) (lf 8707691955289546227748) (lf 13745036271621)) (node (lf 128105521160329) (lf 1144024264971190339) (lf 128105521160329) (lf 128105521160329)) (node (lf 869299194305118384) (lf 8265006131814288850990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 140753461166107) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3162487) (lf 140753327489132) (lf 11745222795)) (node (lf 131403519221903) (lf 6715425569931664982032) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 9298122889031309770816) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317522370640) (lf 9076870015751124008968) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10256632912558071889926) (lf 107214061027352) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 1144009971319816216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 138000521658388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105577) (lf 1153029266679037972) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1335443) (lf 3522833) (lf 140750642249760) (lf 1335443)) (node (lf 56628540203047) (lf 1008905283517022260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548349) (lf 9371729710346070769708) (lf 1548349) (lf 1548349)) (node (lf 17248821457) (lf 1130517868027969592) (lf 17248821457) (lf 17248821457))) (node (node (lf 110512261111941) (lf 3342663) (lf 9076734923155465437220) (lf 110512261111941)) (node (lf 11745452171) (lf 1144031966183538774) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 7084369478396991160372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274569) (lf 738665108095631368) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035389081661512728588) (lf 3359103) (lf 1153052358839484472) (lf 10035389081661512728588)) (node (lf 106114751783057) (lf 7896071233846752313360) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906414733) (lf 9298167936022699835476) (lf 15906414733) (lf 15906414733)) (node (lf 13724936101522781798484) (lf 936845488912203788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 18143619768329) (lf 138549404860440) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 1008911876090232856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 140754333909014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224719085) (lf 6125057705276382412822) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 140753058463776) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 1135007172595253302) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2072765) (lf 7896071249239915102252) (lf 2072765) (lf 2072765)) (node (lf 1892547) (lf 140754334285892) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3490135) (lf 7674737338654227218470) (lf 13624500363)) (node (lf 130303739125925) (lf 864770297587499024) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035937878814244998) (lf 8265105214304626065460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 8560027915313891016712) (lf 7315693613) (lf 7315693613))) (node (node (lf 936845489248256136) (lf 783715955024183312) (lf 9003056051943247773766) (lf 936845489248256136)) (node (lf 16308936883) (lf 9298167898639304491024) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407054862) (lf 891787497707888648) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826975162455) (lf 140747018076174) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1212556) (lf 954870334661230632) (lf 1212556) (lf 1212556)) (node (lf 9076653868811560468630) (lf 1144037459110920216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761481) (lf 138005084799008) (lf 1761481) (lf 1761481)) (node (lf 141304358887615) (lf 1153052356557783062) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 8781397866791225835556) (lf 4764917767)) (node (lf 128104447402149) (lf 1135012667535654947) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325167) (lf 9371954890327439704108) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 140751447654427) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940485) (lf 3178857) (lf 936857585956028486) (lf 9731940485)) (node (lf 1433647) (lf 6641602564839673528336) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 8265096208204882935862) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 7305739390291907379208) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 963859940119330832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 819749693805658136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085524113) (lf 140754333827084) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204310192311) (lf 1153052356020912142) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1297089471455625232) (lf 954857689941966892) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 106115288719541) (lf 9297969753449839362088) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 1130538757407031332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248821441) (lf 891803990382395424) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1044936275599491104) (lf 1106053)) (node (lf 125906229469349) (lf 1144009971319988270) (lf 125906229469349) (lf 125906229469349)) (node (lf 94905178124558540946620442) (lf 9298113868637915480104) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 138004548419692) (lf 17114587351) (lf 17114587351))) (node (node (lf 40134926016521) (lf 3506497) (lf 7305793448880598712356) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 1008922871206674499) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231119024) (lf 8265042160611307880494) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 140754334695542) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3309943) (lf 7674728341350577111096) (lf 9346855575561)) (node (lf 131404458745999) (lf 7896017190651223769104) (lf 131404458745999) (lf 131404458745999)) (node (lf 876619) (lf 9372081002112122585152) (lf 876619) (lf 876619)) (node (lf 16577896691) (lf 747674506507845644) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 100060054863896) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 963869282075574296) (lf 1499191) (lf 1499191)) (node (lf 16443416773) (lf 1130517865612050452) (lf 16443416773) (lf 16443416773)) (node (lf 1153056760913526968) (lf 8560226080294565445652) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 872488965) (lf 3211543) (lf 1071965570347876384) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1135006070465912884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 1130537659237564472) (lf 827459) (lf 827459))) (node (node (lf 7379454313395251101828) (lf 3359055) (lf 9076861023945032040484) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 1144037459110920227) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495621) (lf 9297978767246163886132) (lf 13490495621) (lf 13490495621)) (node (lf 15638241481) (lf 882780298318970888) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 3473791) (lf 1153030369411907652) (lf 97316511015053)) (node (lf 106114751733905) (lf 7822320286348798918672) (lf 106114751733905) (lf 106114751733905)) (node (lf 129755929673868) (lf 9372081014206750490710) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443662517) (lf 9076861010750892507148) (lf 16443662517) (lf 16443662517))) (node (node (lf 31338296188949) (lf 139648916504600) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107859607) (lf 963880277192015896) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038103) (lf 11812167712) (lf 14967038103) (lf 14967038103)) (node (lf 1153060609606975676) (lf 7305649325995941199894) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 140753326932000) (lf 11074183301)) (node (lf 22542605918217) (lf 1144021519950659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523358271) (lf 7822320301741961707564) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 1130531063107223622) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582149) (lf 3318163) (lf 1153051258119880742) (lf 24740152582149)) (node (lf 130304007577765) (lf 1008885487810838544) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 792724803009429512) (lf 15906726061) (lf 15906726061))) (node (node (lf 82814444134824463330082835) (lf 878300893047848976) (lf 9003056057440805912656) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 783718697226534936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 1130533257969762312) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 7231862345302922264590) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12819030159) (lf 1008898681950724136) (lf 12819030159) (lf 12819030159)) (node (lf 31339772813337) (lf 7084324435803647606824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 17181925408) (lf 1843401) (lf 1843401)) (node (lf 9445881521099733975230) (lf 882795691481792544) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 891809494249029668) (lf 11208302727)) (node (lf 101716168335497) (lf 1144019866924613667) (lf 101716168335497) (lf 101716168335497)) (node (lf 35738222010401) (lf 7896017207143898185774) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638241445) (lf 1130537662458789992) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988677) (lf 3342697) (lf 1107994371796418630) (lf 11610988677)) (node (lf 11142328850567594852390) (lf 7822194185559232315408) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035271) (lf 9298167919530025418806) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 8781478916191355863048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 963864884028997656) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 138000521609230) (lf 16309199059) (lf 16309199059)) (node (lf 2023669) (lf 828743699054985236) (lf 2023669) (lf 2023669))) (node (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 12953526455) (lf 7896026211044618059816) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 1071947978161569824) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1107986671322202144) (lf 1597573)) (node (lf 6641602578041397330052) (lf 864790088797028387) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2056381) (lf 9372080988917983051816) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 134152230699035) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 8560181053094384680996) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 1144030864524427348) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3219847) (lf 8560181064089500958776) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 7084369458605781860368) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415749) (lf 9298122893429356281928) (lf 14027415749) (lf 14027415749)) (node (lf 16577880243) (lf 1062926485121400844) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 109955995164696) (lf 12282159239) (lf 12282159239)) (node (lf 65424767508503) (lf 864791188308672536) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 1130537656821645332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089211) (lf 1153056754470141972) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 1062963868517138464) (lf 2483134469)) (node (lf 100616656707719) (lf 864791194952532022) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559213) (lf 9371756731943835041836) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3539279) (lf 1044931881714122790) (lf 1138699)) (node (lf 11068316684945203691532) (lf 1144052854756982908) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1071931485487104008) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559503) (lf 123156241842243) (lf 1153049061109858372) (lf 114910844559503)) (node (lf 864788446912544912) (lf 9371846788543219826704) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449747527) (lf 1130484879457419272) (lf 7449747527) (lf 7449747527)) (node (lf 16443547861) (lf 6051207674188580175886) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330320810210796666888) (lf 783718705078321192) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968418967) (lf 963886874261880856) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 138001863180320) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093884496544902529118) (lf 8781478923887937257494) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 140753863868448) (lf 1006706695)) (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 9371846803936382615596) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069))) (node (node (lf 1206988890263601156) (lf 3473761) (lf 936849889374634040) (lf 1206988890263601156)) (node (lf 130304812884133) (lf 6715371526736136437776) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484269) (lf 8707610875103090622472) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 9076861061328427384936) (lf 12013723795)) (node (lf 64324987412517) (lf 900812289282998296) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 140754333794312) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 8707601871202370748430) (lf 16577880247) (lf 16577880247))) (node (node (lf 14899724438) (lf 1144021519011135528) (lf 14899724438) (lf 14899724438)) (node (lf 35737953542185) (lf 9371720700947792756776) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 1130504672546062372) (lf 761931) (lf 761931)) (node (lf 141304359002337) (lf 1062939679260966944) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 1071953479344177188) (lf 13355835527)) (node (lf 97318121808009) (lf 954873077803057219) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187619047702560) (lf 7084369475098456277038) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973579) (lf 3457393) (lf 1071971072335528016) (lf 1140973579)) (node (lf 97318524510375) (lf 9371720687753653223440) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 139654017663150) (lf 1153029265873731592) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 954862087049461892) (lf 1144003925214478352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 810743593928343576) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130531059349127182) (lf 16309182611) (lf 16309182611)) (node (lf 17249001657) (lf 140747420729364) (lf 17249001657) (lf 17249001657))) (node (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 12416622761) (lf 7379562412976084877352) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 107763951239200) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1044942872669356064) (lf 1597575)) (node (lf 8412526040113556504708) (lf 900827139937992756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 7379481350381815316524) (lf 1466539) (lf 1466539)) (node (lf 1585320401457250336) (lf 17181925552) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 110510650499207) (lf 3162439) (lf 8560226089090658467876) (lf 110510650499207)) (node (lf 7181033515) (lf 1008923970718318659) (lf 7181033515) (lf 7181033515)) (node (lf 1663171) (lf 9371909855430677545006) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927))) (node (node (lf 44532435656717) (lf 3441021) (lf 1153049060304551992) (lf 44532435656717)) (node (lf 106114751783085) (lf 9297978747454954586128) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906463885) (lf 9372081006510169096264) (lf 15906463885) (lf 15906463885)) (node (lf 64329148440629) (lf 792723703766220812) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 963870385950048390) (lf 117653516083224) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 1144014369366392856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 137998775877654) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 891795194289324054) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 140751447654432) (lf 4630814725)) (node (lf 127005875364007) (lf 954863182198366262) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548469) (lf 8264961094718503436332) (lf 1548469) (lf 1548469)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3359063) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 774698303697911824) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839052807) (lf 9371846808334429126708) (lf 5839052807) (lf 5839052807)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 756694357259911184) (lf 8781587036667273412678) (lf 114910844559497)) (node (lf 3691421747) (lf 9371900831738748370960) (lf 3691421747) (lf 3691421747)) (node (lf 7449665551) (lf 138000521560072) (lf 7449665551) (lf 7449665551)) (node (lf 139104664330421) (lf 936826793187606542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 864783498371137576) (lf 221203) (lf 221203)) (node (lf 9076653869361651925158) (lf 1008923970718318616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 138004279394336) (lf 14430150857) (lf 14430150857)) (node (lf 115457101795695841518534718) (lf 1153030366324899862) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3408175) (lf 7305658340891777351716) (lf 1543626759)) (node (lf 57728185999369) (lf 963877535526600768) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 1130533262801600592) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988683) (lf 3162467) (lf 891820490170613828) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 8264898028930557345808) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 909419) (lf 1044931879700856840) (lf 909419) (lf 909419))) (node (node (lf 29138736029715) (lf 900827137522073616) (lf 1153056760375722092) (lf 29138736029715)) (node (lf 64324987297813) (lf 1134999473395925016) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223377) (lf 138000521592844) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 1153011674090078222) (lf 16577781943) (lf 16577781943))) (node (node (lf 53328528744465) (lf 819749701120606252) (lf 53328528744465) (lf 53328528744465)) (node (lf 11511056563710617616424) (lf 6715425583125804515368) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778315) (lf 1130531060825522212) (lf 778315) (lf 778315)) (node (lf 141304358772929) (lf 140748494503968) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3391803) (lf 7231952429390097743908) (lf 1122313)) (node (lf 128104447385737) (lf 1135017068199903304) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744817) (lf 9371765740242601426990) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 140753326931995) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387275) (lf 3178869) (lf 140753059053672) (lf 96216999387275)) (node (lf 97318524477583) (lf 7895990169053459496976) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 8265096213702441074752) (lf 13490495625) (lf 13490495625)) (node (lf 7449976913) (lf 1153035862943596552) (lf 7449976913) (lf 7449976913))) (node (node (lf 30238247673863) (lf 94568939094040) (lf 30238247673863) (lf 30238247673863)) (node (lf 134702859460773) (lf 954858784151683096) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045589) (lf 81366008160276) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105589) (lf 1153012774004375572) (lf 2105589) (lf 2105589))) (node (node (lf 88253503491431971867082756) (lf 864786796906020910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499755) (lf 9298023796645367906344) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1130538757541249062) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 129754184122400) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 882806686598234144) (lf 548871)) (node (lf 95119098552453) (lf 1008913530592428078) (lf 95119098552453) (lf 95119098552453)) (node (lf 516123) (lf 9298059825442386935848) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 138002669371472) (lf 1040479) (lf 1040479))) (node (node (lf 40133315338245) (lf 3408193) (lf 8781478931584518651940) (lf 40133315338245)) (node (lf 6789194545579406164104) (lf 1144024269602144328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 9298023799943902789678) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 140754334629998) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3211639) (lf 140753461706862) (lf 11745222791)) (node (lf 96218744414351) (lf 7084360451406527102992) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012041) (lf 9371909865326282195008) (lf 15638012041) (lf 15638012041)) (node (lf 202317522337872) (lf 1153052355618258952) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10256777027746147745798) (lf 98966985670680) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 819754091852234776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1130504671472320532) (lf 14295916741) (lf 14295916741)) (node (lf 17248886969) (lf 7674737328758622568468) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1597587) (lf 3391763) (lf 936857579513495584) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1008905279020490804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575925) (lf 6715425585324827770924) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668560) (lf 1130531062167699512) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261177481) (lf 3375433) (lf 1153035864822644772) (lf 110512261177481)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 11953940565910645915652) (lf 7379517383576880857140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258185) (lf 747672307484590088) (lf 7047258185) (lf 7047258185))) (node (node (lf 10035389081661512728584) (lf 3383707) (lf 7674737355146901635140) (lf 10035389081661512728584)) (node (lf 106114751766697) (lf 8265006115321614434320) (lf 106114751766697) (lf 106114751766697)) (node (lf 129756332376260) (lf 9371954912317672259668) (lf 129756332376260) (lf 129756332376260)) (node (lf 13724904574675183108148) (lf 1107982274752593932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338296188951) (lf 138546787147800) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107957927) (lf 1135012667535654936) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 137999715434528) (lf 14430134471) (lf 14430134471)) (node (lf 141304224653501) (lf 792723704437309462) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000375941) (lf 3162407) (lf 1071986461069115424) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 936857579513495579) (lf 1892515) (lf 1892515))) (node (node (lf 909820592747806859) (lf 3359067) (lf 1153035864956862502) (lf 909820592747806859)) (node (lf 130303739125901) (lf 900799095143333904) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 8707601867903835865096) (lf 8389500973) (lf 8389500973))) (node (node (lf 936845489248239752) (lf 878297594512916496) (lf 1153049061244076102) (lf 936845489248239752)) (node (lf 12282388627) (lf 9371954874934276915216) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407022094) (lf 1130512367248523272) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1540244) (lf 963862690173468712) (lf 1540244) (lf 1540244)) (node (lf 1515577) (lf 1144052852273938456) (lf 1515577) (lf 1515577)) (node (lf 15101239497) (lf 135247849324571) (lf 15101239497) (lf 15101239497)) (node (lf 140204310388959) (lf 747687700647411744) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 1153012775078117412) (lf 4765048839)) (node (lf 101716705222823) (lf 1135012670153392192) (lf 101716705222823) (lf 101716705222823)) (node (lf 2089151) (lf 9372080991117006307372) (lf 2089151) (lf 2089151)) (node (lf 15906709733) (lf 140754334384208) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611021453) (lf 3211625) (lf 1044943977013116998) (lf 11611021453)) (node (lf 25841409253391) (lf 6715389541134645952528) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 909359) (lf 7674674271766769500168) (lf 909359) (lf 909359))) (node (node (lf 83418980840614172431630340) (lf 963849490866397200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 864785690750451736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329702032) (lf 1130484879860072462) (lf 123159329702032) (lf 123159329702032)) (node (lf 9372058511608756486326) (lf 675621310113693716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1335331) (lf 954857684640227372) (lf 1335331) (lf 1335331)) (node (lf 101717107974313) (lf 9371756729744811786280) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 140754334023716) (lf 1827027) (lf 1827027)) (node (lf 1157564759124213952) (lf 936839987327189024) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1062950674377408544) (lf 1138821)) (node (lf 125905424130181) (lf 1144021519413788718) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564861) (lf 9298122875837170237480) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 130853695766555) (lf 1827031) (lf 1827031))) (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 7674728330355460833316) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 1008922877850550356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620096901296) (lf 9371846805035894243374) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040927463) (lf 792710509358055432) (lf 16040927463) (lf 16040927463))) (node (node (lf 18143082831885) (lf 3342711) (lf 8560172056890246201400) (lf 18143082831885)) (node (lf 7010555477762724118670) (lf 8264952072126085890064) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 614411) (lf 8265096218100487585864) (lf 614411) (lf 614411)) (node (lf 16443662547) (lf 96766418747404) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 105564055535640) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796967) (lf 1008905279020367896) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 1130531059751780372) (lf 14295802005) (lf 14295802005)) (node (lf 1024123) (lf 1153049057888632852) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 1107994367903711264) (lf 1409359877)) (node (lf 100617059377319) (lf 1144013272338382900) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183))) (node (node (lf 900812293645844612) (lf 3408207) (lf 1153051257985663012) (lf 900812293645844612)) (node (lf 59926403964965) (lf 1144037461594194016) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369674949) (lf 9371765743541136310324) (lf 15369674949) (lf 15369674949)) (node (lf 15638241449) (lf 891787497707929608) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697059469) (lf 3506559) (lf 8560226106682844512324) (lf 114908697059469)) (node (lf 7084346957107568115856) (lf 7896107262643771342864) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 129756332327052) (lf 9372081019704308629600) (lf 129756332327052) (lf 129756332327052)) (node (lf 16980549861) (lf 6051198666989325418510) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 139646432993304) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 1008916274136809496) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650887) (lf 16845766688) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609606910140) (lf 7674584207470803320854) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 1108016358136594464) (lf 13221666949)) (node (lf 57727112241189) (lf 900825483422752832) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 9076870032243798425638) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 1134986279256260624) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 6789149491433807593480) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 9076861048134287851600) (lf 10134659219)) (node (lf 1482805) (lf 810740295393411096) (lf 1482805) (lf 1482805)) (node (lf 663625) (lf 1130534357481406472) (lf 663625) (lf 663625)) (node (lf 13798700558169410289718) (lf 7305649321597894688782) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966513807) (lf 1008913530189774888) (lf 14966513807) (lf 14966513807)) (node (lf 35737953558569) (lf 7895981175048344272936) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159665344712) (lf 1130494776941264932) (lf 123159665344712) (lf 123159665344712)) (node (lf 9445881521099197104318) (lf 891802890870751264) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 936845490522816548) (lf 13355786375)) (node (lf 128105521160359) (lf 1144019869408149568) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208975238779568160) (lf 8264952088618760306734) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 1130538761970434152) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155205) (lf 3285391) (lf 140750777352262) (lf 1155205)) (node (lf 11142328842320922066958) (lf 7895981161854204739600) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614601) (lf 9371954895824997842998) (lf 114912455614601) (lf 114912455614601)) (node (lf 139654017663206) (lf 1153022668803866632) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12147925125) (lf 1134996725959720976) (lf 12147925125) (lf 12147925125)) (node (lf 134702322573477) (lf 1008900880973791256) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 1130511268139532302) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 1062930883167911956) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 12416639145) (lf 8264961092519480180776) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 1107976775717404704) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 140749836845088) (lf 1138823)) (node (lf 8412526040113757855906) (lf 864790095440904244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564851) (lf 6641611587432091074604) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600452128) (lf 138005085290612) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 8707755005684329529380) (lf 79791760605869320014209030)) (node (lf 3020251147) (lf 1144030862041055299) (lf 3020251147) (lf 3020251147)) (node (lf 680003) (lf 9371900848231422787630) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 666607513789169672) (lf 16040911047) (lf 16040911047))) (node (node (lf 44532435656719) (lf 3375485) (lf 1153030368606601272) (lf 44532435656719)) (node (lf 8781505959783715618958) (lf 7379517363785671557136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415693) (lf 9371909869724328706120) (lf 14027415693) (lf 14027415693)) (node (lf 9224480056519836713138) (lf 1098955282677235724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 109964249595928) (lf 14429642887) (lf 14429642887)) (node (lf 65424633258023) (lf 900819985864507416) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 747680004065984534) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 1071971067906097184) (lf 4630618117)) (node (lf 127005875314855) (lf 864791188510081078) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581245) (lf 7084369473998944649260) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 936856480001851419) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3375445) (lf 1062946280223637542) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 1144052852273938499) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839069255) (lf 9298023803242437673012) (lf 5839069255) (lf 5839069255)) (node (lf 15906726059) (lf 1098953083653980168) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 89619861536784) (lf 9076861041537218084932) (lf 97316510998665)) (node (lf 864788446912512144) (lf 7896161305839299887120) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5436399631) (lf 137997836353544) (lf 5436399631) (lf 5436399631)) (node (lf 16443547829) (lf 738668406630514702) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428900450345598996) (lf 810740302842593320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 105015642742935) (lf 1008922871206674456) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 108856349032475) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 7305793441184017317910) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 140753998102560) (lf 1543577607)) (node (lf 31338833158153) (lf 954870336271843392) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 7896161321232462676012) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 140750776483867) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940491) (lf 3490145) (lf 1044936280431722552) (lf 9731940491)) (node (lf 130303739076749) (lf 7084306408210998558736) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1153012773199069192) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161207443) (lf 864770297789153296) (lf 9076870070726705397868) (lf 14161207443)) (node (lf 31339638464533) (lf 954855485616750616) (lf 31339638464533) (lf 31339638464533)) (node (lf 663569) (lf 1130481581190922252) (lf 663569) (lf 663569)) (node (lf 17114783975) (lf 8781388847497343172622) (lf 17114783975) (lf 17114783975))) (node (node (lf 14899724430) (lf 783720904101576748) (lf 14899724430) (lf 14899724430)) (node (lf 35737953542169) (lf 7084333443002902364200) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 1130511269615927332) (lf 1007709) (lf 1007709)) (node (lf 141304359002305) (lf 1071946878649925664) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 1098975077108449316) (lf 11208417415)) (node (lf 128104984289445) (lf 963880277192015939) (lf 128104984289445) (lf 128104984289445)) (node (lf 1441187619047669792) (lf 7896026214343152943150) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547813) (lf 1108015258624950299) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 3482023) (lf 140751448440912) (lf 3154255887)) (node (lf 97318524510351) (lf 6641611572038928285712) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399365) (lf 9298059838636526469184) (lf 14027399365) (lf 14027399365)) (node (lf 139654017630382) (lf 7674737322161552801800) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1237015) (lf 1143993478645571600) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 819750793317302296) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 1130533258372415502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 792723704303091732) (lf 2023657) (lf 2023657))) (node (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526441) (lf 7822284270745919422504) (lf 12953526441) (lf 12953526441)) (node (lf 8389402717) (lf 1130533259983028262) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 108863462883360) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3440913) (lf 1062957271447273504) (lf 1204363)) (node (lf 1368103) (lf 954862087988478004) (lf 1368103) (lf 1368103)) (node (lf 2056371) (lf 7822203208151649861676) (lf 2056371) (lf 2056371)) (node (lf 1585320401323032608) (lf 1130511270958104632) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 110512261111943) (lf 3211591) (lf 8707800041680603316260) (lf 110512261111943)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 6789077433839769534472) (lf 15503777959) (lf 15503777959))) (node (node (lf 44532435656713) (lf 3473789) (lf 9076861034940148318264) (lf 44532435656713)) (node (lf 97318524526737) (lf 9371765723749927010320) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906513093) (lf 8265105231896812109908) (lf 15906513093) (lf 15906513093)) (node (lf 68727329300533) (lf 7305649320498383061004) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 18143619768341) (lf 123156241842200) (lf 18143619768341) (lf 18143619768341)) (node (lf 93696104730989123407855638) (lf 900825483422728216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 138000521674774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050675216444) (lf 1071939182068498454) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 1062977062656868384) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 1008906383028650038) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16980091061) (lf 9371765739143089799212) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3408215) (lf 8707691956389057855526) (lf 13624254603)) (node (lf 97318390292645) (lf 783705503086870544) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 8265096207105371308084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 792723703497785352) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 774708755769425936) (lf 9002947965552190685254) (lf 792713258540826760)) (node (lf 7717969971) (lf 8265105194513416765456) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879407054918) (lf 1130504670667014152) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9298262528114529304756) (lf 1062927584633028622) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 221195) (lf 878307491728326696) (lf 221195) (lf 221195)) (node (lf 9076653869361651925142) (lf 1135024762163740696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 129749620097051) (lf 1761493) (lf 1761493)) (node (lf 141304358953199) (lf 8560226081394077073430) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 97318121824421) (lf 1008911880586788928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564855) (lf 9298122878036193493036) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155211) (lf 3195235) (lf 936856486444400708) (lf 1155211)) (node (lf 8707709976289488486540) (lf 9297915697060171284496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 1071953477465128968) (lf 7449960495) (lf 7449960495))) (node (node (lf 29138736029701) (lf 954852740864573456) (lf 1153056760509939822) (lf 29138736029701)) (node (lf 93089501971846011145191444) (lf 1144006672784883736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 1130511268005314572) (lf 15101206729) (lf 15101206729)) (node (lf 16577650871) (lf 1071953477867782158) (lf 16577650871) (lf 16577650871))) (node (node (lf 53330676293657) (lf 864785697394393132) (lf 53330676293657) (lf 53330676293657)) (node (lf 11511025036863824265240) (lf 7084360464600666636328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778267) (lf 1130533259848810532) (lf 778267) (lf 778267)) (node (lf 17249050849) (lf 96768163627040) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3473723) (lf 7305739405685070168100) (lf 13745036271623)) (node (lf 101716705222793) (lf 1135017065582231619) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 7379562416274619760686) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449944167) (lf 140754334613612) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 3195253) (lf 1071986465498316908) (lf 9731956871)) (node (lf 131403519221927) (lf 8264925050528321617936) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 9298113881832055013440) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944145) (lf 1153049057083326472) (lf 7449944145) (lf 7449944145))) (node (node (lf 47830433718279) (lf 94562496643096) (lf 47830433718279) (lf 47830433718279)) (node (lf 134702322458773) (lf 963865983540641816) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 137998641659924) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 7305793440084505690132) (lf 17248985273) (lf 17248985273))) (node (node (lf 88255274414894044227608610) (lf 878307492130979886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 499739) (lf 9371810772940340330536) (lf 499739) (lf 499739)) (node (lf 794719) (lf 140754334040102) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 130853695766560) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4937527b8926019c25f52798682108a93bc1ef0d32194a93ac6f7100d49ce0ab85a90aed49c63e186f4a4df07a426a824d00b20804049883f907e49b648a8808a4d71bdc472526989be134c6a35267853e0c3a932ce2d06ae3652931c58124c3247445dc9111175497e3c7917ca4bb126427e80450965496e32987970e2617ca92cc00b107a244c3f45257924e21ea92ac44b08e11fee48c87fb11a21862929c42b0f39494624884a2a49f244c44e524d9f923fec1278fdea4970e4c5f5524783d208023cec78f0f393c9608c811f1e493da60d581a503623da2922c78f085e1e72387c7970e1d48e6248865b09b2128a387c70f0be548be1ab865d0072080a8f7c3df2383211c4898874a05b07547f3c46708c61bd27cec61108ce1f3a799cf330c313e5e25485289e77112c91c4f398c363cce23a87af91ae2364446470d8f261cc43d8448f8aa61b8c8a8448d8f261eb43d7870d0cde194a059c48f081e1232058c0b3001a02c25a6c06b01611fbe00587ed8fde1fb20e7c079039d179e3ca87510f9a179c38b48798c361eec41ad179119d1fce18e91c0876f234c137c9111069073e24d85b70d361322041c4652459020633682650d6501fe0f783ad04de0912002c05700b2016c02a810b010601fc040811923de3ccc79d8f9d1fee3f9402982fd03de36e43f9867d0d3a1a648168005047e0edc0e747d18cba08020e7c1cf0fa22d343748b5e800b014c9219029000a000412f82671f9e21e480447f380a6490c81481ef000a00047f38243048e402412f83b91f9e40bc32e86810fe53cce08c805700b20154029849b1e723ccc7cb8f9905fa1a7c26491f30c1e485622f81d49fcf07bc9224f418936485279cc49b0232046c02c805500a6492c9178ff91fce3ce434f924723e53ce67a08f39060a3fb27a0c2ff05fa3d02924c30b2491492e8f781190236020403f80830216016402a8053000a00049178ff91e7a3f9c17e81ef0d3e490c8f9824320660eb412f867f20163f4443cc65d0fe71aa447388e90fde1fcc41f887904020f841558469066949268f9869f0936491e0cc84c8a48b099c1d68244a48707bc349826b048549063a7862b0d5148fe1a48422a47b0d041de523b809e05d291cc42b08e90df633a805105920df410e4877a43e21da91bc91311c948d61558334a467053c0ce5231885245ba916c7950fa1480e4778878a3df046402b805900aa014c1c691ef245a3ccc7cb8f9905fa47ca8f7c38d0232046c040808300b2016c02a8053000a00048138f3b1fee3f9417e81ef048e08fc33e86990d26097c81690291f9e19748f786a92406239c3f7883f04020acc28f902aa45f014c90d522da45a016408c805302363f9c90dc49b243548b61c681190236015402991f3245a3fe417e8f3ca45b1a7c02984eb241d48ae24c81ed00a200a2914c56b0be5489e1b7837d0845240691186a89053245441447f78fee2402912cd790be5488e90f88e6a443233444c521f922a20fa90ec3c9169d486e2d884eb0985486627692178d22483a90ac5b109d6131a422c15108451fe63fc8844a4270bec17a8422a423126c261520f89361312906c6970d3e0c42902c49b2409482e1b786770e221cfa8c4c6010f221b8c2a387bb1163462445852098d6a1bba903c795048e1a6434e87d0a40b1a7c2625203a03247cc7f1520183de091a456c8ad124e233a8ffc17102da00a28fec69b23f7126c26451f9918a186a8fbc49b23eb1a7c26451f383de1a7c12351f18fb21f6c3e98d08902f242440b51ef8cfe001a437c9271159200e401886ea3db1e4c3d751eb922a22528f4c69f0489479e46788bd924e22f23ffc7ff1161479648d8852918b45ec46848c191b223123fec7fd1181478e21b81c8a3c322644668842a3bf10d48dd47cb8f2a1f2a003c0070002196c25191dd8d52476e44a891511cd476622281c8a3af022475f51d5a392474e35a86d6924b249438251d190d2244448e51cf8d2a1bba8e6c29f0621082614f86d304120b6a8e5c6430c921bba8e4c6370c721bba8e3c6e3238647163838925924a249c47848f58ffe23d28e1c7910c0e1b8c3da51c1886a12128dfc0ef039146f60f881f3084546ee14f82dea2df1e44371916ea3731e4c22186d50f6146de1278fdaa32711248c951b5a32e11ca8d9d19708e1208e44681251003200441151b1840a10ec16c51af885610a462951ad820e075a8d5c15703a946a644388679236219a8d3c49d093e17ca8d2c5690b09468e2b485a2a34301e4262519f8d8e0aea8cec34123370a7c21d8422a333056c0db5197a2f6221a402c78f08621b1c38288f111e620143fd88ad12321e842e89176a32b07240e2843d02e9464e19e839ea3230a0419b518f8cea12ca8c6c83d0def244c42346f58dea190437b48dd926211c4447c803111d219640188648fd71fac46e8634a31746143dd518991ee24b28c3c2f1230b24b4430c8f710c1460e37382950e0a0bc4478885b924e216a8c0c14f005145fe105828ca2fb1c143d088f322f7246c48c5179924e24928bbc5d50a8945d61f89173886612128b8c63511ca244c46e516f889a181c3dd916d88ea45ae4928927110945a60789167888207228b2c55308f317fc30d447788f20fec23b51638dce1c1a30fc5110a4d187630f85d10c3945861e8844908ed) (ReplayFast.packedGroup 6 0x6a44528097012a000c01992e7211e091c852868925fa4e32123cec3035207bc02d849320de1a74415938d11ce245444a9305048e4c7e17e82ff263d4c16761909d26064c14167482b871a4e344728913105606129c6d09d0d064c04292909e914b3b0c7d7909d00b6124c4088883114a23b434490a5256a19649c5c76d21454906476890f24814e26408883125dd4e060f793809bb7025c6ed809489931a6c24d84c8a3eb014c02c91f520bd4e1e03c84c2a70b427403d92e320be4c1c851538380b24e0c0f7905e899301ec264538380b2015c82f8faf27030eb48f440bf817e17ca9bfc07523f522be851877d214d204e32c92b48173151405c88af1236204a993cf7b005e4c9c04a537da3b64ad29bdc68125d14de69368094a6ef132c90744f180f213c22c4c5890be546868d08faea6a3126c03c85b7098d4b3603192cc898b1a4424d806f09891a2e12880590d164d429bac49b00f613129b9c68f0d654dc614186b2a6df06bc1ad936aa6db19842bf8726a6d709441c991ef01314da602080aea63319ac98c4903909e1c9c4418902a663019c99853198b1e4c6243dc92710f610329b1d36316f54cbe997925d211d4d9e35d86f2a6cb10f4211536388c607429aec1a926b94d8632486f2871716741ca838aa6bf11640e8535d84a2025493a935b87224c729acc04101554d5e35880aaa6ab3dec0a58184a6a707bc8f4535181321c2c3a7932d109d4d3e21a82d8a69b3dec84090a3070e0d6c5c5534b9ef6067c7e85349893212ca9a3cf7b268b06b47e85331a63a02641c6933121494d0e31c86f2a68310dc0e1533f922620aa99ec39104592436316862b0c5216743448395114624343a7532f8b1e1644997908ea6770bdc211409983d6026299cc14b031113c6348849b09e24b5299bc2fd24854cd61728108a61b124c1cc8689263a4c3445153338a3617ca998c5b303390b0e17b82c301820aa2997c66121454cb6441890e91bf245446f8634921b2334486532b83de091244cc7250fef1fdc44c49058e9e23f647e891312094ca67bd932783563f42992c0bb025a0422941c1eb00b202663459282812f025c0008098a647124401984a4a6431ad4379531989324c6298dc2a7084549b69368894a13b4c6c84e531fa14214f47a85319809e4c6298ec1eb0d1a08b203fc69300fd4c6e3c290a6a63313ec259531783623f42938c2ff2485431617f8242859f042c1678fd1218a132c9388ec300da417c83793152102094c97890a300da417c0358faf001a00641c881a7260e4b447bd88470b1e244c0ba8875069e0f7a938c11309ae3d4403a9092a18b0b3c085805324e23b0c037806d00d2417c8628f51262e092427e80b0a62f4a6c48988e50d514c5613f80b0a4e33f4484f81131ea241bc03886fb2142429c182927120594c4e23393118c22075294dc1eb25354c3e47586a8a60f0e441ad91ef25a14b8e006801d0cea4a762c684b2859f014c847929d1d8600cc26e8fd102263d44039807500e2417c86290931f5e095498381a525c50b0616782c108454b2e0f581a70722094c0c292cb04594c36466884ca53b014c847806f212601b4862905f00d23d4494e825326174be484053098bd2149a94ec1eb253a4c1e26786a8a60b1494847803309454c0e32b909f0cb6149484753018cae1aa22d6c6950ece192437c45a98b5a16a42f952ff8d524bf692788e4a5f70fd419752f98f12429a6edcfd1005e3dec0a78033211e1264973802b1bb6044c7a880bb005207cc0f881c1039a108a97bc07b24090e2e344838b03114bd684092f3834e3f42978c6750b1a49728c7c499231d4bbe02b818900060252976c1a51fa14bae1cc92d0a5d3132c27286a90cb6423a973c031005a3c821c5c38b11411a26344859d097d4b9695a805b25c723ac970c09525bf233440752dd80d602ba1e1c69b00de131a1e0c3c1082e0f0a96dc05d030d4b6602e80b7001548be0f4922ea5a307ac96852d785ca1bd296ac5b1098d4b4e0f58251045649d404a52d18d0a018c11652cf89361302966c1eb0296068c1c8822d03124b2e425838b91de20ba142c2850a0e02c21c3c38b08220e1a8f4c07b23d14b262d784c0920f18d43a588df122a241a963d2c5196e10c461452c58856109c2148c32a5874b0c9628fd304ae4032962c25b04ba3f2a961ceb11d56096475252c191ca244c482874c9eeb41547ee835d1ee93ade74b8eb706ba3a9295fc1ed0092085295ec3d907960f545ca52bb803e037c8ca52b9923e215e47b8856a56f17a40eb52b58d061aa2959c29505e14ac633c821ca55f1b8c956c5571009246648c891b10b94aae2ae8804a553103c953c60b03ad4a9622f8463048d45f63c8917ca54710c4950c5570f2217e4363917d8dc645f294fc45d07754a7647289132537211c07b822aa5270f245d2518b85e21e448c54853a526214a862c6830d0a4312100c1e9006a0acc1005299829e05d294bc0bb02114a563719106a1e743cc87a86fb21e1495e2069257122d4a4e48d8928a35746ac2f9529182da071a947c69d048d4a3608482a101760b82945c4590909263e0ee898e910324c4206889111014a261cf892b10e7244443952878f2a46f22b6c56d0e2d23fe48a88fea50b07c41508028a5070e4c116528188ae121293fc2e50de549f600d8652a4df)) (q (ReplayFast.packedGroup 6 0xe2c82f8253260e2d3c7d7828900d602ac09b81c48717000c265909d2126133c8478045059f01b416780ae848f42047bd909d21260e2c847865b048e417c1298895a56a00ec24988e7122a2254251490f84a60264486d26b0d51091e00182471f5e01ac84984c120de2434345c68b1ea12436001806b026222be17e80a9001e0422345c1ef263e14f412186992141130616780028717000c97884fd2699091e8408f7b2126000c0a5838b214a091c82f806d09821a2c8374247a13a094c123468ba1261a74345438b89260e2a345c1ef2729130684980031ef64204124824720be0b3e134906e848f4274986930727164292001d09d1d86000c12e930a848b07bc1228243074e484a001cec3213a091c26584dd09ae423c84984990006014c02c805720be3ebc34f92d480073b0c84e824709ba423c24c84d72126132c8378003059e163c02784b30c7e18dc3388675213e428c26085970b5e16c48528faf0d022434385874f121623bc42592d120be1bec133807b218a4282167cec3213a091c26e908f09ae424c26582cf0b6212649c342cf9d863dec0178003213a091c26b9093099641bc7d7814b03420b3c2cb85af214a24340c4882f11de212c96892f720bd0b3e84e8ec3048e135c84984dd211e132c34590a5115e01d4971807b1ea2428c82f8659059e4baa457d09d1d86091c26b909309961374847849909851a2e24c869b25910b3e4238913100e023c167810d0a4a3c82001cec3213a091c26e908f0932135c84984cb115e163c02784b30c6e4684761909d048e13748478499115e163c265804f096619d4851863709ae424c84080030b2e16bc85283950d164dd482f40039d8642040d4909d048e13748478499115e163c265804f096619c431b865509ae424c263807b059e417c3428ddb108e244c7e88807011e000c96548af848e132c761909d09ba423c26b9093093222bc2d89386915f42047618f7b035e091c84e84d721263ebc0a5929d0b2e16bc8528681072a06244188883121e1d3c38588aea53b091c265909d1d86135c84990811ef606bc26e908f1f5e4e1424c86a3098e1a6c34f90a507820a341ca8b50a51f1604920c8d11173246c45c51e984ce4e02450c07923ed204638785f302ae15da407c2fd252d132603d91f6875f054c2f94247a0de3b0c84e8247075e165c2d785b1214a3ebc4079081121a1324441881110622282486c38d0732417c133935291434bb4977480f872a06a42648883271113263409240875f091c8378ec309920ebc02c938304ce417a1d7c4c9048e3b0c84e91e91f5e0ebc40790a50d024c9c03c909d24660e341d6905f03d62434116480f875e091c8f48faf00f21324761869b0762228497343af848e47a47d7807909364274408880f075e220c466905f11da21340f58685045a0e340ce80110d524ba432a86590cb6428c94e908ea3eb15fc252c491094947a6264909d251e417c34291e9214a4bac486c84f110623b43548659121947a676191e9048e1a6c8fa528f9d8647a4123869f23eb4bb497351e98992427440788cd109a0ebc82f92eb0ef242921d7c811110623b42648247093641bc84e81ef00f61a7c13384c723d20ebc94744c9848e126c76191f5213a420497e90a50d02091c264869f20be026442790a7110623b435486590efa428a97ed06f1d864bf402c805700aa417c7d78f5105fa20aa97ec2470d3613262648ec3262e4b9e123849b1d86427404b809500664b9c84784e5098e149498182ce8993091c24d906f1d86427440884c91106014c02c805700aa23b482f8faf1ea21a7c17e84c710564a3a264c247093641bc84e8811101e220c46688ed109a132403c92fd214a1a0404c92e920be1a7c26352fda13a1a6c9a892e90cfe1a1485088a520bd4a6e0f5822c8993203c466884d1022220c4768247093642747d78ddb20be01ec34f84c9098e4a3e9bd90a49bb707ac342933c8993132412342c38d6e0b0a123d09325f2091a486c7832145229617f882a914348cc9944247848e417c8408ec300b6228440788a5119a429442680989143420476193172102091c82f88a11f5e3b0c02d909d0d06376c04b890d00e2224c7a8891325352436761805b0926376c04b8095260a4b9a452c1eb213a1a0c408880f11062334476884d04560b94980909f0dce428434a932091433b0c02d81a926ba0e449ad8003109618ae477882f0309091e8408ec300b6427434184930c56165c25f88a3113a233448988eb100e091c85292b5121a4a3a123d09d0d06124c761805b0c56165c25f88a111de20bc44e8913100e227c48a889503de091c84085b30d3a3ebc0d492ef012e02541c692e7260a0912315c24721023b0c837938d1f5e01dc97e90a5272607bc84e868311da243c98f92b5048608fc3158699071a22943a6538d848e420476181a9271a42942ce8b58a71b07bc1238ec300b6124c837869d2722220c4088097012a00cc973908f271a239c48a8895260a4e5698f8242a7231a740f7909d0d0623b498f824300e63d4429e90a126024c8484f528f9f5e01dc9c84247a13a1a8c14690811d86091c03b928f2727220c4089391a62e376a9c7c10d0125376e02d8ddaa5fb4c7c415528fa13a23b440988ae914b1b8c850482b80ee07bc1dc928e848f4274351828d21023b0c02d84931f5e) (q (ReplayFast.packedGroup 6 0x1e0438b8652a32711741de51898d1e1acc3ec91c8a14b428c001508fa5ba01ac001908f04d24292853c0d70051423e847800300d6429690890a3a0da14dc7a4509d8a9e000a848c45f254d423e124806b00060a0c84890a1064604dc196908f212614dc37a85532146173c5d78cf5035a0f5c79781731975423e908800320ba425484786850dea4274851c609038a053c0ce845f03ad427678f85cf213a423401b865b23ba48e2850c06b0155425e3809096a12714dc29a8f56a1230a0c0359211000602ac191813721261bd485184d3099a428484850a38006425426c908d214342742e786090fb2189a84ec58f0389424e84784d30a6e3d4a847cf4f0a724262840d07104a641626edc2ff124f1a64121491b8f0a41ea48ac69f098d244e34884c69023469c408424584ce0912488c05925a5243e26b92e489471244251490b8d0a243a484c05926d523de2a9918891df07bc90348e38862467a470c0731bb5227601f889c905f01a441748d98d1e4dc246bc05926dd2336033930c8d13124c34448cb80ce4d6a3e8c1e90fa11e8e3c787a283ff07a40ff41fd83d207f2101c1e90405129e24884a691930f248c9422783d6089a25fc493097d08ae0f5822a845307ac114489188c646b23dbc7910f6d1ef63c887bc8f731e443dc47b58f221ed2104c31b04111e7e3c7879e8f431e3c3d047bb8f221eea412c891104922ce46c88d691072364459483791b220da40dc88310351fd646687f4914723344514819919a2062455c8f71155208647b8820915324444544869922221a2413c91b104d1fa648d87e8829b246c0a6487d924e21f2438c92710e1231e477890a9077242441d4815922a2052005c913001518d6471863490ff238431a45e59196179243ec8c70bc9209e46485e4881b21fc20647e990fa10320a6c8270299002e3f4800a8feb1fd4005506f80ce4c7282fc1ef25493f460f692b08adb1e5c2b642018cbe08027d7c49f24e53e7612c922e8fe7115c3f9437d83da0df27a8c07924353d0603c8f4081031a4c04047178f2e1c5a154c1f105511f263ca87c88f9b1e543e647cf8f2a1f3a121c1ef048509060f78240843b07b410e421b83da086a10bc1ed042d08660f68218847f07bc11f46bd8f321af23d6c7930f591eae3c987aa898f126c263434d83e60d322bbc49f0aed08560f682148f631e4c3d844c18d364d4203fc07700fd0b0e0f882c2873301cc99b42478f2a3e72032c07b23e5018603080671e8d001e20e84190779000e1cc9093048e01847a880030982000c032806b000e09240548b4d808200fc0e2400780060e64849824700c23d4400384c1826241ba003cb4d0996000c032806b098202a40228007211d2d3626083992126091c0308f51000601940358b4d015e04ac7bdc041038913061cc9093048e019c260905e800f0e648498247213a1a0c0034f2184d204c45a64ddb84d204c4056489d84fe130e09b80a887330e6424d800300ca01ac2d884c2909703ec014462b8e621f9a1ccc4f3000508b634281eb121a08b2171c06d03de09a417e824285bb0b7420982e280cb212c001839900da3ebc032862b2125212e001839900da091c315c69f09e6483a1cccfaf20be0e64315482f84fe04c405443998006018c123806f09e60e64837800304fe4da49a543998006018c12384f307323d4483787ed82624c521ccc00300c6091c1e190a5073207ac8378003048e13cc037827f262a4da405781371ef600ac0228f210296423c248818525b21fb4416462b9f5e417c031862b0996091c00183c307824bd482f90810722427412992d1109623bc417800300c6091c03786a316a20a2444e8f5102624d649aa489d8006018c123806f113a1fc4850489d872242740018063048e094c5a8806f05d62ddc85383230efa4d6485193071ef518ae3158fae8fe31a5c907462b8006091c1e190a509e62274037909d1bb607ac1cc919d04924da405780b120de3dec0158045007e04c40a5908f1e423f447a8849125b2067c31587f0a33b1a0448692ea9bb7000c12384f300de481482f43c389e6126c2d783c2908f1a0c42392372569091e97c82468d170cdc8cd8338896711748ce4247848e424c84e90810d16132c267908f268e000c02284992102163c259863f0ce24b9c974468b8d164204123909323424d1a345d05f1bb6000c7bd804100da1a2c84952e9a5e63eba94ec34f02e9376e97c8247268a420244ec003213a196432d90a325e2423a427c883109d21d61298dda908f07ac2498847113a08b425f838d0e9f165c0ce42cf88c6075a123c24721264c2c84e8683253a132c267908f0932163c00192f12146497431f8671059e417c9738faf0082094c1c88ddb108e244c43a83df069e429c0ba877302921d3c85252e7808201ac96a80aa859f000c02082cea5ab053c01480e92597144c29552c9874e108a94ed29d20be4c2c8d0d1a10006427434182530d52239448988471bb63ebc035814f26614a76001806d00821a2e8378269015204c434544a3806e128a8d0c003213a195432d932ea18b011427e92dca13f067400f8108848f4be41234ec38c1a020a43cc0c302110e2e3008878848f0e2c123483184a64c1a3a7c70b072a16740c4874f265a20c21c5cf7b2102000c84e9093099e423c97890a306b60e1c02284cb0d46) (ReplayFast.packedGroup 6 0x45248468067045a23941c88fa91f86007c423509ba31a21d284cc0690262425602280aa9eb704c40348f5b226e011427e80ac9eb704c484a80b10a0e140c8aa8f5b229d42560988069015a132c005507f808a13fc05642e38cfa1a1417190ca801704c403480a901560a0c13491552196203c00586851e5a007c84688e711ca47ac7d48b4d229213bc8a7400b901e3cb413490cb0d0a002c8a78b4d23d6239c8464f1f8b2205d2005c131101e3cb41348275215a00d432e90cb00d202ac277914900ce3c7c00588471f85203e407907f229d203e01f813100d2203c12480a8a0cb10f40e3480f826201a401f880f20ca02b2407c0bb026201a426584ef09f2452489b8f1f1f52203c8654f1f8cb63c7a832c0bb00d209a48658685027a4254265906509f2452489b8fa911ca425a84ac13d22ba18942b35093860a0422846c275215a422632e86a8a0cb01a42779065229d41fe0349064a0fb3ecc8815065a2061bfc8ab8fb3860a4c927adc043008200fc8568f911e5a2d3444d86ff0ff2455c8ae91031f3a0c14098911f04fe3d6a7d6c03d094a080c2bc929c912f1a1412a822a816b1bdc7d4906f003e225a005c68d00ce07ac24986f7249e3ea483784bf016a060c0054fa98d1a019c37b933504553e9632d937d16993d7618586992401212e0a7884a924f0c2c4934f4f91ce47ac91c41858296068c0c246898e52194a01bc689213a3d3c01b800321263eac7a442c788460b1c44ac6b711293d6630c882711a13d560a7923a9ea71bfc83a48e98d3a090a463c8c711d13d361a4856c9e9747ac9284f47854e194a344d2f90d113c2635d8895817a0aa2344c03700da1a240018037112a01b46ed909d2131225603682690d1347dc836406188b2122a01bc061006e3d22030d2f900c103e6347932080c300dc001906d00de14e48fd869720e900de3448507006e1a24001909d112a3d1c7a98f4f25da018427e8f4d0cb6132c07c81371e123e945a64f3588c2108a07cc65b1f4a2d347848f5511ca1bdc92784bf01f201ac79a88750b3a4c0c7a54f558e024ad47aa825305a23d747ac8f4a9f4b47ac47391f32569225684e80370d12000c27e92ef0a6e4bb42659095211a225484d4f5b89060cda7acc4830671225632d82530d52239c47291eb112a2d3403580f91f653cbe20981c8912b017c37b88751f510ea61d4819c8987018c43a40f9807e130a02ec69723f500de34486b1006e1a2400184f3214500de3448003006e3d4c29b90951ea6027c7d64037806e09fc1248689099601747a38f4b00c60e4411686590cb63d649788f4c80bb00dc344800300ba4bbc04f906480bb13f402e827f20fa196c04f824909964674844853723fa41fa02ec05d0492132c1c8853709e63d6c84640378d12027c12484cb006e3cd47a38f5309e63d3c03084fd1e9a196c116838d033a053c44a8f2e806f1a2400180371f5209fc04f84cb09d247f47d240378d12027c2658003213a00dc917800325de4bb402f8249000603e40ce838d21524a6a07cc05f0492000c0a4814f215203e411551ad88ce3de630881d681f3017c0f580030a6e09248468f790922196c01d86a911ce03e43f750a98dee239429b908d212f196c3544037a13a00dc001922f0a4a000c29b9096a14b0e3411650658a7247ec34b9064806f1a2404f82490006427491784fd1f664bbc0f58537006e12448464f1f91ca4ad201bc0b700be4bb429b908d006e3c7a84ec4f30d113eb629c91fb0d2e42a27adc65b04593c7e5a688930dee002c94d8149112f0e340ce4689912e000c344806d122a3d3c85291ac912f1a24036889704e202c4057803f122a4bcc00148978d1201b448a800325a202bc0158045007e14dc058810b212a423444b8f1e9eaf19643544b4d806e48e2344cfad1e922d347d68f351e8e018c7ab92731e9e42740018283016204dc784909311b219543358f4d006e49444498f5d249e1dc43448f5a9f5b3eb497cc53700054bd633084a4a0bb069c7e44fad9eae3eb4939906c9f5b3d5c939909d169a000c14185371f5a41747e792f525f2069c3c5907e9eaf4bf47a492fd1e8e3d4c5a68f35213a000c7ab92f523e7094c8f98f4aa6071de47ad4f579e6a3d1c7ab8f4f04fe3d2c98181a71e6d4c0e12488cd1eb6424c34a93030aae2b1a982c58f26914c0e19193210e023d5297ed2d1254a42745a680030a6e3eb484a905d25ea094c84dd09b20fd4be69b181d10442117c5cb52f5a5ce4bd2968d2a525a24a9484e8b4d000609fc7d4853720fe3f3c2a981a725a62eba97acb55180606045f54f5780de468437f8f56a5e7050c9389098a5df14dc82e52ed8d0a1a3484a52e9886e071a968d2d100054b9e22f81d0a5cb0d0c0ac5081a10241a27d9c5371e3d3ec62f685289f5709a40368dda9f5314dc7d64fa59f623ea47d58fb31f4a196c02f890aa5b3196c48552d38c16074a968c53720d9426629c853721314ac62c9918ea54b01bc908527380de244a91bc61103b148be29b9094a437144c06352079bb217ca847c6670d652d365a6908ea35b424c6ed8f48a14b09a47a44897816e48e444b881701a1423e03580af00d6000c84791ad242242928f9c7891eb946b6035921104fe3d2c29b907ea1371e2484d51a18d2e131a847c003211e01ac9088f370a6e3f3a8cfc6af0eee)))) (q (q (ReplayFast.packedGroup 6 0x4d363318202a6970d5c5f053478cca494235ec5110d794d161a083be87bf21dc1ef5235a46a07f299ec00b1e024cde0d8904aa66b0e445f55329823e412a93ac66b226d47f6175809324ea08aa17dc53522ad01fe8ab807f22060bec8aa800d00163c048fe9328a66306ac825530d80163c0490cc119209547f61cc8f630a7a48648a442fb80560034007800b1e02095412d90cb220642b4028804d009244dc7c88f2d05f6452429a853d229e3d8c17e91f5826a042217dc65b00163c0426e825b215a440c12e911f04aa432c1248e7b261a4e0434f8f631f86091402a810d03420b241b98091042e202433b91eb010347d48ad407f8492455c0058f011cf60bec796807f23fa42b4040915504aa097426b90cb223e440c9989148810347f485684cb00163c043c5911f04a20204865530b8d221aca8fec00b1e02096c12b80d3a64e455203fc00b1e02034c985915523fa42b412682572196447c03f93171f8547f6124800b1e0239ec336821b265a3f0c994807723f94cb60058f010352068488f83751f214c2e0058f01049239ec12a825d04b6432c88f9103215a4c2c180d32f048a18dc10d821906d20afc9098423075608fa069c00b1e0200b41248e7b060245249968f6300aa04340488809102a034c8aa825504ba096c865911f220642b4998c07b0d3e0914997c2c906e60852069c00b1e02043405b80d3215a0934865807b243314e490c40d380163c0401682490cda086415580d2a65b002c780930d22aa440c1cc9329a1960944993d11f263f1e1c8ae530d80ea09240058f0104aa432c88182fd0d3e090a180c24900163c0473d8535229e14f47b1830122aa095412e825b2196447c88190ad00e60bf411f8243074e0eac31b9243843608641b99191857e108a180c24900163c0473d9103026a0e64865824d04a242b488f866d0436086416482bf06d2108c180847b23212106089904a85f7002c780930d215a0934865910304b645541cc8257223e01fc8ab884105f60742420c3991082490a98ec00b1e024c5e0d2904a90833d8c03d8840a61b09240058f01263a447c98690cb04aa4c5a98ec24900163c0412e9317a206455416592d4a61b092473d82d322054c2e03d8073229214f47b142d385a60b2c10c92bf0c6e18e41b482452426005c12082a90756108a169c37305a54c1e03680aea60701a409580aaa5fb1e048ad52f980760d5c10152f380c60e4494d52ef8b624a92968c03d099e4b44101508da11a239a976c63704314b563368218a5a3487c47392b4a59b226c3fc8202a43348648a7400b8016440a94ec65b226d49ce1ab8f9d24bb21dc1f142d385a60852917c521229d47f6349866d115f4cac121821b09660862171c6790435002e17190cb1f56455c0058f63115e210227cc04509f202b28f9c6790431468637f914e915f0b8c8658269115e04f427780b0915f002c7b1914f05c622ba854c2cb0431428e03580a885c7002c7b182e309e6140c40bd09922910b8e40b82e31f22428c09e8137209642a488f827f212a45548d0819f1f86431429751a196aa093c0e190ad088210f48cec043042942a61718f912146412c09b8817035a42a413a90ad06ae070c21e8b8aa153412c1718f91035a205c84a915504a62d52851c0b1262a447c40b82e31f220924141827522aa42b4342882d9f3a1974480481780163d8c02f82e31f22132c40b914f027a4c5488f90a3226e00ec41690ad0cca092c1ab8203107a1bdc058828322aa1a1443a84cf04563f0c8a482eb1e821a5c8ab418587220612416c2e31f22428c89b803b0922132c40b914f027a4c5488f800b1ec6017c0f5804304ea02b496e806f1f8645240a58391099e06148aa882d0cda1fbc10c80b705963cb2851c817229e0b8c84ec5210389210629e9148902f205c4209155212b1e148ae48418996134c26c9149226e01bc02280ae902f132c1718f9100163d8c141827f04ea455488f90ad09a613647ce8039229244dc420806f212a205c085813721373cb405b80d085c7002c7b18041213a452424d806f09e64d64057813d026e0924141826904fe09d48a78f2d22aa432c88f90ad00be197401a82e309b244dc958858f22b649741ac863f25aa080c84d8fc285c742748a4806f008213cc057827f223e0a0c8aa9359209604f48a786ff22ae46842d88fc3034e0b8a84ec00b1ec6427402090a92196428c9ac80b1262a01ac124828304ea447c1e08fc322aa42b4465865d1092487c8ce84d3099e453c89b92b122b60d642908203006a3cb28cec391172e069c82550a980da09a405450a38a06453c00585371ec5427609e90998a6e453a846d21f04053d6e29b9148915f432c7d5853922ad0b8e0bb826904fe029c86583c1223e0e445cb400b801609240988069015222bc86582e3001604c4034800f008642b4127915509ea14148a4914f0a6a04241829156915f002c124813100d222ba407c45f08450b8e0058249026202c2005c13100d23d6c141826904fe4554865911f05c6423489b909900161364267914f22924d647c892111ea2165c9668fc28017423489b8f5b04ea42b41419155101e3cb401a865d04fe447c00580411f223e74421922124a1426684691371eb6132c052800aa11b3d6c13a90ad0506455432e82e304fe447c13490cb026201a484c84cb09d2) (q (ReplayFast.packedGroup 6 0x9447b18055035e045404792df11d61a1426f86a89e833d047c8529da6f63d8a7a0c00b1e023d8c420931f22aa440c16990cb0d0a002c7808255005e3d8c02a8f4101264b7c4759097226e1aa432a865d0cb242b48ad8051253947f633c91fc9e83002c780802f00aa01fc26584df09ae453c8a486971e824b3c7e18597029606840478807267e4b6a9bdc00b10823c02169c2d322053eb63328faca6eb183c0eb530f88461c46388834ca60b4d3497e4f5b89ce3d6a457c67900a222ba040c6550cf219dc0409136a4f3013433b837f043549c62729304a48719640179099835e243a1f0c2a908450b4e1f082d28b4f1aec15443e180fe0bfc34c934300fe0bfc34c824904860034120800b1e0239ec1f0915504ba096c88f90ad07560e9c92143e18492002c780807f1cf64c7c88f8257215a086410d82c9057e0d0421184610de90b4e03f82ff0d323d8c2d3915524e209ac006807b00ee09048a4927505a6203490192790de61bd435d8461264e0e347e1800b1e020f1c0d483bf07c210441a0846904360cc419b82e10276426293cd34300fd49d60058f010996134493a86b28b4f01fc34c8f6300163c042d382d30996135c9ba914885a7002c780805526de3cb416990ad00624e1a169c07f05fe1a640058f011cf6097c16580490486086416980770cf2447c7e19137035247de01980948b4f01fc17f86991cf6169c856825f0486090400686f50de6118431c86bb0432086c16492788b4f01fc34c865d025e452403d85a6a34317cc8abc1530aed169e8fd85c5241d04be96f88eb00163c0426b92b480ff4c3c2d38fc322ae42548aa800b1e0246840058f0100fe04bc79691f711d64b7c9bd530fa2ae01fc8fb909522aa4c3c856865d0cfe1aa29bdc02d26194dbe0168055271d4c3e8fb9157212a455433f807f261e4b7c475936f212e44da9b7d157212a455437f914f261e4b7c47591f70cfe01fc33c805109ee4d242c68f5722b54c3e2d38fc322ae42548aa800b1e024c3c8d0c05900b6432c8a4936f23414dc62d884e512294dbe34f8f40a61f47dc0058f01025e3cb4016807f261b486404945a7a3ee002c780812f1e5a00b403f8057261a455c84a91550b4e468294ec27306ee086a2d3c5a7220548162c691fd80a24d222d3c8070dee002c780805723ee04bc796807f22ae4a747b1853d23fa452486585a709d6481294ec80923d604d494e862522b94a7684a91550ace4c3c27b929ca61f47dc0058f01025e3cb4016856709ee494489b530da62e02520bdc49303d2015c01688e711ca23ac90f924f25be1f4425f8095012605ec06587eea3ef4c348fb8fc2a61b42548aa800b1e02137c8a784d71ea245228fbc12f1e5a002c780930d005a01fc02b91f725634c5c04751f780163c0484a915509ba44dc26b914909be453c73d88070dee169c8fb851505f5169e84a915522ae002c780807b00ea169a8fbc00b1e0242548aa84d72292132c90845a7a1964e147b142fb8b56169c2f9412fa12a45540058f01025e137c26e936f229d04be881800b1e0204bc02a8f6300b2432c029818785fa4c92097c187212a455409790ad0cba4dec8ab867f00fe002c78088a10129061e84a9155025e42b432e91570cfe01fc17d818711434b7c98742fb85f645240058f0100ae01647e190cb0b6222820c3d37b00fe002c780809300163c040c3818da652453a0c3c2fb2292002c780904b034a3d447e1412fa6f60bec8a4807f00163c04024818d1f2204bc7b18055030e025404981a1035e04547e1911f229e440c1398f4105964bb20c3c12f1ec64ac4881412f831a3e4402481ed26f60bec8a4849b212a455403f800b1e0202ec03a8029029204bc9c491f7012a201c37b933f26e2165c0c881871f8547de0058f0100ae01647e190cb032247da9c4c00b26623c02097d157212a04bc8aa418da2ae42548aa93891ec60634097c12f234106360058f0100920bec8a4849b03da4e247b18075017600a40a78fc300ae4dec03f938b0126201c99f86f7029242548aa810926e20b942cb8187112e06340d490cb071a447c1309352a6e301d40058f01021247ec172869f26e14e2e024849b03da01d405d802902a239ec085810908c6440c0e0933aa713440c0058f0100aa4dec03f92b1270f210404952b180163c0402a8049212a45548ab880725be1bdc47592b121964e161758896a6f7455c84a915500163c0401991370a42468217dd15705f614f429a8f63025e453a17dc2fb0056012c0248047226e42b47c8807f00163c0402d937b25be4cc404a537ba12a45548ae91030cb601fc0058f01109a210c97c87d1223e0aac2418339066a099c1729371912e432a958d157212a455433f807f0596097c10c86550d510bee0058f0105f6453c9b8800b1e02016c84a915520960bec8a7807f25623e440d58095101247ac9c0936ea563455c84a91550cfe0bec8a7807f26f64ac489b865b270747749c052b189ee4ac29c0c65b24a14dee17d909522aa456c32c914f26f6239c8f5937da4a24dba9bdd09522aa456c32c91570cfe01fc354537180664dbe2909136a6d709cc99e911ea6c7013c958535da68e44da9adc27b0cda4d561ba821aa69b0d649a6535180163c04049808f035206bc7e18f9109e24c648a484d1226d485e03c9216a3fb1a1c016810d23f9) (ReplayFast.packedGroup 6 0x34404780f300fe1b6473b8e79069e0dd41bb8f9122b600bc04a8809100e20a43f786f702ce08ac2be829b0a620bc443285e48173002c780808f00ea45240b4915509ae034405c80971012060c89b84f701fe2b620c1d1eb00664e0205cc07f011e034c865807522921a340058f0100b203440388fc302d2455426b837d109a08ac837854b092607ac07986d91cee0b4c04a8809100e493c25f859b03061fbc825850f0536046405c42d380160b4c780437d81a2002c78092df012a0b4e019802d226e1484796418b80fe023c06990cb1f86002c78080d1223e0f040d4839116a105a603f808f01a6432c03a914900e23f0c00680d10cda086c1a7932d0f16447c465839123dd0346047807f0492034c06890ca81a701cc49340d180163c04128825501a5023e0058f0105a6432c04780d1049a05a402690ac830b1a1435440d1830a002c7808f6300aa034489b8033253a024c96f88eb06fa062c84b915483171e2c0c5437d83160b4c865868505cf1e2c8aa418b830a002c7808f6300aa034489b8033253a024c40386f705a6432c0c5838d07824a6c837837c8317062c17381d7011e053c0c2800b1e023d8c02a80d1226e00cc94e8093100e1bdc16990cb00fe1844307819d00f2452434682e9a5ae08aa173c1d103173f9c03f41859ec6002c780884100fe002c78080d1226e13748aa868f09a2452426592cf0b2e13c47e182d321963d8c02a8185100e4cfc82581a503160e44993418581a244dc0058f0109a2452426e915509e23f0c0198f6300aa4ac2068c08f05a6432c0058f011ec6015473b8e79009e03447968169263245540c290ad00620b9c9bd809309be48ba173c65d00621a1402a8809100e487c37b87d10406225c94d833d085a0b9c17483e390f6214415d4185811e013c0688f2d1ec619e49388521102d05a604782d32196002c780824d04a20954856911f26b64552068c16922aa023c027818505a6432c342800b1e0209547b1810d016e015403f858f269218dc31c80d1109249fc11540d180163c04016881501a1061616990cb00163c040b491551ec60954265936f25be23ac0c241fd8c864d820c2c2d321961a140058f0104aa023c02786a90caa197432c90ad22b60dfc8b4821c82d34c64047c2d32196002c7808f6300aa3e440178f41223e09440d781fd0216023c0c28fc302d21a341bec685229213c48aa41699ec6002c780805505a6432c7c8802f1e82447c12881af03fa042c047880910520df48aa83e3226e002c78081af005e4bf42bf835b02d10f8e16990cb00163c047a0911f04a23e440178f6300aa06bc0fe810b011e440c1be91551012487c1f1930521590f8e335807f0d1e09dc31486b31eb6453a1bec2d321963d0488f800b1e023d8c02a8f91005e09440d781fd0216023c881880d2406202490f8f9d215a13b489b80510cf218a48a7837d07c60d3c902821c86fb002c7808f631f223d0488f82d3219609440fe8055005e06bc085808f100e1bdc94d91031012487c7ce90ad09da44dc314914f09be19e4028838f04560ba417382e525be23ac03f86d91cee39ec73c86a90cb24574902915b043a0df41b7887501923c24825842308da1f14206887b0fd2215c48b8929056a1e743db873318cd21d67b18f911e82447c16990cb00163c0412881fd22060504314c00b1e0200bc02a81af0216023c40488150276426a276c2d32196002c7808f41223e09447c8802f1ec601540d781fd0216023c96f88eb242d0616403933f030907f60058f011ec621048818f9103fa13b4234800b1e023d0488f81af05a6432c128802f1ec60154047880d25be480c4758875215a18a489b83e3069e0d6c8ad8677042e09dc8aa8685242f137484b462980a218a47e84875901a480c0058f01035e0d5c1f14629869e0f8a0fec4ed1f22002c7808f41223e06bc16990cb04a200bc7b18055055610d4881937b011e202490f81fd215a0b2c0e144ed9f22002c7808f41223e06bc16990cb04a200bc7b1805510ea18a4276914f022a023c4048807243e1bdc115910305ca0cd4155920503fa42b2902c00b1e023e4401782d321963d0488f82511ec601540d78115011e202440a82ab05963cb405b80ce89db21d43148f9100163c047a0911f035e0b4c8658251005e3d8c02a910309da0254488880905ca205490f8335055607f485682cb1e5a02dc08680ce83fb0d5c0fe44eda2063e4443a865500163c047a0911f05a6432c128802f1ec601fc265920522aa1a3c90b86b31012201c13b921f0dee42b4276835705ca48d2902c4cb0caa196c32e8659226e42b4902915a90eb3e440058f011e82447c0d782d3219609440178f6300aa21d4420808e90eb0b4c86592db22aa1a147c8800b1e023d0488f81af04a200bc7b18055100e4b7c37b88eb10ea3f0c98f890f22914c7e03f869700f24ddc35452dba5b6453c8818f9100163c047a0911f05a6432c128802f1ec6485c4048807243e1bdc98f82e509d9485e0058f0100aa21049a844ed85a6432c0058f0104a23d8c02a822b044e1a341c891491f8613b490b52dba2063d0488f82d32196002c78082511f2200bc7b18055035e045404788070dee202490f92db22aa4c7c172822707223f0c29b84f122914c7e19b833504ee0aac92390aca5b7002c7808f91005e0b4c8658f41223e))) (q (ReplayFast.packedGroup 6 0x135c09790ad02ce201c92784bf1f861bdc16990cb112e202440a8829101620ec96f88eb02d2002488f8081019f09cc881400981a21bdc865906f071a023c038800b1e02455426b8683025e42b404080f300fe39ec1e38f57051e456c7d986771e5a05240e6904b023200247c8804d06fe087415f82c9261d002622781e303ca0f240b280090aa6460c0674149811e01c404080d1003e00440a4814f1f523e44194840d04390b4e09790ad010205ee12f910282d3165c09790ad0102002c780817b09da3f0c0b4826105a505a606890cb20de0e34919816889db0204068800b1e0206a40c0911f20de0984865417b81a2023c039807121963f0c0c0906e82cf03440058f01012a440c9b58080825f4554068808f01e601fc36c800b1e0239dc73c803102ce452402d84d7025e01cc86580b902f6025205cc65d00622024403921f0dee1f441018897085a0a5405c417b811e01c498e8fc2825f002c780915502ce452426b868300b600c4068808f09da3cb409790cb02f620f442186f7249e4b7c83784bf0562024c2cb8181021602d47e1412f80163c0406884d7220600c40408267223e04bc99b82b0825f1974068812e89db023c83e807e861b023c03a807f0d2e47ec276807f011e062c068800b1e02015c049830d09d6453a276c5b11f850ac604a8005012d059e047807f00ea059a0bdd15500163c0401880d10fa20ab4158865d040601fc04780f30db239dc73c80590172213496f930c81731a1402c88970af64a6a040c0d1011e03cc03f86d900163c0473b8e7901a6432c02c8081215a00c405c817b00ea13b40498809100e487c37b853122064c94796853322aa1a1432e87d1112e4a6c10182b1055a15ee19e844f08d914ce03f808f02f602e40058f0101a6432c02c80d1010242b401884ed012620248f5818b09ce4d72298c07f0a62023a276c07f011e13b4298c305220513b6047817b021601d40058f01021202ec90c8f2c861b023c03a807f00163c0408d907d1e5905ee186800b1e020204856803101a205ec41e9247055614c4085807f09da023a0bdd149061a05ec03f808f01a6432c34680b900163c0404090ad0062016406880f30dee41bc115844f0a66453c27b913724a2226c3fc9183248d14ce0058f01265214c68a4830d00fe023c06990cb0d1a02e40058f01010242b4018805901a203cc36c8e771cf2024c4048807243e1bdc923820320de08ac278c42d067a113c14a846d8fd22174178430d810242b432e91550cc64bf20bdc17b22aa0c348a7807f0d1e023c06990cb0172002c7808081215a00c402c80d10d66195433591370aae024c7a58808861b01fc347808f0d6618e48e4846d0de6042c186856723120b9e30487cc82f7034405c808f010242b432e82e700e23f0c278914f256a0204856865d00fe023c06990cb0d1a02e40058f0100620344473817b23d64df479642e785ce453c278c081215a197403f808f01a6432c05c800b1e0203448ae9103060a412c08f926f0aa60aac37a8c050fba0cc2173c081215a19740058f0100620344047807f08da042c173883d248e0aac276d103060a0cca173c10b00163c0403f808f01a6432c02c80d10dee3ea444b80c105cd11b605c808f01a22b6409a910285cf0b94040807f011e034c86580d102163ea488180bb06660cdc21a82e08173023c03f800b1e02132c0c5914909ae02e48aa418b80ea1fc205cc07f0d1e49d2040c07f00163c0405c808109961fc48a484d722aa1a3c33686b2810302e403f80812292059e34b87f10b8a47ea040c16701020b9a0b3c00b1e02059c7c8802f01024554336807f011e034c865805901a2447c0d78095101220a40c580110292086c206c34f02c9062e03f808f01a6432c346800b1e0201640b38f91005e034488f81af012a201c92784bf0b2e1bdc837838d031602e40ce41838afe4bd20b3c08122aa19b403f868f0172002c780808f01a6432c02c80d1009a4d6c10d911f03160db41bd814f02ce201c99e846d0129059e03f808f01a6432c346800b1e0201640688e7b0dee08ac17281cd26ce108a040c00b1e0203440b384ed01023e44026927906ea456c10d865908190206276816700fe023c06990cb00163c0402c80d1005e0254404808106ee456c32c890e8103002c780802f23d6020410d8051030644da276c16700fe023c06990cb0d1a02e40058f0100b2034473d818b09da3e44017809510124b7c8f5882911d602047ab915b0a62196c89b805104360d3c29981cd09e114ce0058f01005e48ac0a481648a6303440058f0102ce062c2768f91005e243a278c00f0182489c10d44ed81720344047800b1e0249e40a7915b0cb2243c236c033005a44dc79680bb2455059e0058f0102ce0b4e99b911e82cf002c780816706ea4cc47c84167a63a3f0c0b38169a7123e420b3c0b900163c0403f808f01a6432c02c80d1009a053c10d8655108d02e60058f01011e01c47e19317011e01c403a914900163c040b4915509ae062c03f80d321961a347e1805901a202e48a7846d06ea3e440178095100e1bdc115814b20de113c0058f0109ae034402c83751f2200bc04a8533101220a41bb915b069e059c2bd82d288db002c780808f00ea45240b49155001a034410d8655081b19e489b8033121d0b4e0058f0109ae1a34249805903d6) (q (ReplayFast.packedGroup 6 0x424e09a9092a68f00d49a343a982aa0ea20a6c1bd029920c60d1883086fb11441be418780e6061a847c03d268d3d8e135908e8017019c00548a38646228a0c1c5f91ec500ee01d8182a4e3013c938532f84e64cba9b8c07926e14f3e22c92a6a48b46cc92247118ce64f3a1b8c3710e2147ce02891f2a4ff10e493f491580f624527e8c0511fa1319e300855318cd4fb60e381c9017647fa9f5c17103954ea61a0817327514a7e117929e86fb18141be53e98c1211843e653e7885211ba9f2c8e727414f8e3ad83bea7c3154c9ef47b7a2f21eec3db85df072e21ea9efc1df0c394f76195848aa7b7186441a87b881a3117406853d98c22119c3e653d788be0eea9eac6d523d948de2339236a7a701b413480aca7a3010c13a929ca79f012416b821c8a3314642f943a3833205221d0c3a308060e829e6d05f03a94df6301856926fa16829e5c0310cba243a388c1510e21225e02c88969f5b47ac90f8fac898b13fc26253c980d648ca9e3c6970ddd4f161ae8202a78709cc1c253c1872208b29dec66527794efe332803d277d4ef601e93bca77f060c1ae92cca4fb007493e53bda4a2478492352e1a5f206bc9708842a5f3199497c4189907a4cfc0c451f9a3f21e829b6c7830f121eb23fbc7f726d94eee34c82ff26414c2e333930aa53b0b3494e483f907e3e729dcd18d248d4ede09c803f01594ed61268092a767215c44553b18fc2122a847c693211d4ebe3af83bea4c3058c93053ad835e0d5c5c553ab8f5e45929d4c3e907094e260269388a74f1a3c37753a580b612fa9d1c6b524ed4e8634086a8a73b1b5c3c0939ca73f1fe431a539d8f0a1eb29cdc35707262f729ccc4eb0fe14ce62cb838d00ae068499c44e98b5e0efa273c4e909ce0a2a9cbc0a705154e564508092915f1a7c03d88aea72705cc1fc51b58bee46d43d0439b88920e6c9c8c47310e6222235cc7990d7217ca9c7c0c3017617cc20a81c8a71b4764023931ea71706440cb8028a7130dfc9a85387811204a29bbc29501ee4dda9c2c45f0c1e06640ea537d8a824dee3ff88c2a6ef114c374918aa6e7117c0ca81d0a6d718740928825904a236a9b3c67526c64d2415ec0ef03950ae615e83fd057144be2b3852e9df744bc77d84d1227549862fc87210f4649848d25361888a1eb29aec7d90f9d4d6e214915c9147104c207823111454d4633b821c862f1d6430687cc86270c5c20c8312a67b03240a05337819214a2998c56910f94cb611783c0a65318243ec84650f9d4c9e07491d8a63f11140e3531d888a476429191eca62f1ba4178530fa2d61ee2986c0e90389461e37491870f794c1634e8240a5fb1f8424452f5887247b296dc1f706bd4b5e039823ea0fb41f448e52b188ae0c94242529d8ce608620f1c2f103c6151293fc7e323d949d63898576a4df10cc24452498e660e0a91ac3f309114526216914881670fdc0595149867a0f2c0fb835f22920af2917c6c7245741ec88292278ce6085a90cc4370c51485e48b9205a2f2480e228889aa3df10dc24451d190b60bc28c1c6770ce61ec28c0c0e923c545ce190848a86cf0af48a48366a2bb0a5415d515b888a47b28aac557229f1b1c856514990d2215289bc47108060d8a88fc8b32207154c30a50cb82b6160a276c7df09d942b622686e32137181c3f750958e820f1283ec8bb0b09412e2388fe7910a45e444d423b84764a7a7e1c7f510fd3ece22687b89f230f5492a489b8c0e226a7b1c42f0e421e7a7aec18d0b453d6e35f82e09e8345e444d4f2d86820e12780c5e90a5519c633893489cf746cc3cf4235846a0eea493c33d124d39e62388e77a32e1e82633c6e30fdd249e390857b885e15ec3cf49258d3209020b4c44102d115be8bc87ba82b315bc0ac48c1849a42d2451c101061d226e37187ba90eb476416891ec90cb1afc3d04841840a0e0a1efc435063a0f7a41dc0e723b120a607381c2902f1b943f7480d924222cc30a480b8fb6122a3f7c9250f751f7622a83ed090918a622a83ed09110c36231830c8bcb1a6c967459b916214fa2bec6e90f7515ee8e883628a671eec45885448a6305cc0e344ed8e661eb2206c7310f590f7e22b848a86fb1d1c3dc430d82064a9a059c32d01650b4e0818314859347249b941e390ca22d20c6c8c1125d05ee33b821682d3039c0e4416788aa0f948b9412f809a0852068c22f061d033e03c9210811f4d341ac83de8103053c0238f1e80134254004407f80e24602005c68d04550026047807f00163c04004805300ae016402d8fc3219649248a440098012452403f8697011e01d49bb800b1e02059c796802d01024b7c1864081a2aa05a489b865b0012452403f8697011e01d49bb812f215a020406888eb0d521a140674169801245240b3807f0d2e023c0c584e322060c1437986b90a55059e03f808f00ea41f20b2c151069900268aa800b1e021a0c26b8009005600cc017802d226e3e44796816722aa1a0c0058f0109ae00240158033226e00bc7c8802d1e5a05ec25f80d111ca23ac37b92df02d205920bdc00b1e02455426b8683114623ac0b3c12f215a19e48aa80d11eae456c1bf80f1043905961be818d012d05260398f5c801304bc85680810012033e0bd90ca801345540058f0109ae04bc8568167100e002437b808101a2232c067911e80134554341800b1e02) (ReplayFast.packedGroup 6 0x1dc121877d10810a8e1518422a8c308841e790b2a8bb4f643ad909e8bcf179ca2c868aa8a710742098f08a8a308c404f828ca7ff10742098382a1ab0414014486583aa46ac0ce467b8e321ce433d46ad868a1c5a33dc79d0f3e1b1c2fc8c588bcf1a2c40d944f0dd651443ca85e70f8619ec36b863b0cde19cc1c385c50b9605ac2bb816f0be614748ca467b8d16206ca27945110ca12ac35687370cf6083419c90d48fef1fdc01d52cd805e06bc12e890e90cb1a2c40d944f0bce1bac376945108ca1e5496693ff0b8a21943638ffd060a0be49b28345068649f40ce9236a86f0e0c1c2804d0431219661e8b6f27ee31740c0916107a20d14444826f10ca06da9ffc42b0e321cb49fb86c70f3a516c4918653111e290c2248474a7ef27ac4f78652a59b1efca28846506820ef417f822f21ab50dc7a2cb6f17a2155c1ed808927ee4352432c15b27fd179e37594510996179c36b8655095619cc333886506720c1417f828d0a0613cc7a24865a0f6436c87190fd211e00f412c92cc8bcf11942f386eb0dda5144a2e86ad0e6e514c432875b041a0ce488290db0d8e517e61e83d116dd51763ca861128b6469c329545b887a46f22f3c3450e5a179a761c7591d855146a289459848e1dcca1c5455868600a2a28c4650f2a1bb437594550f86516436991a728a15166a2c846528b60c140eb545b8f2a119437586ed053e10ec16d82051fe612cca288a43079e273aa2ad4550da6516610986ad0e6e2192a2ac6eb0dda401418d84650f2a12cca288a4328aa273aa2bc36d039551561e79016a8a71cdc3c654518876466c8de83450ca53d1681e8f450a6e40c2a27c81b06d61a2aa26c231020e0c4a298c43d0a6246fc0e388912576512e0b58028a893108c14982ba9003200444654478a22144c1544f47854a0c623b1c4650f2a1d8c3b08f09a37a3d1c21140c59e120aa4062852aa88b18440ea83b12459510e225844918f1510608d8f0ea87b0d14211541983aa075c0388108a13f184423393d903aa075c3ac8071213d23b600f819c86d750641b58c470d8e50f4476543fa07a148c0e4543d87ea0ce4a1e5435a31a080a476c3f506723ff21b5d41911da0fd41f48bfb174a3354044836b286923b6a0c83f507d22fec5d28cd5011223b4a1a543d8aae10f4a1dc1c90a463fe2a1ac337190a0884a13cea9284e3f7a1b5c79508ca466c1b5855708ca10ec3ca943b0a4650d2a1dc1c305a23fe2a13c06d047d5066a138789283150d621d81cb06d6466aa0cc3f528560fd4a0c843b0f2a11948cd836b200a0b440e55433866a4012a15c3392009509e21583c707ea509c23b888722f650ac2158477110e45ec21e85cb2866022423b888904de222c4108467286950e63088467245950de3638ffca86b155c093812901e603240e5861103b2056c0bb81b2a867302c5e894318bf21b1c3d0542f82e6072aa15cb6f0d8e1e842fc85cb176d509e1fa88ed066e1e2480248ed8f2a119447654258dda194a476c29f087603c48cd836905c1206e3458ccb196a206c4768c6f0d7e32d421594251e7523b635f8ccb085623b43ad8cab089211d4a12c88722f6509a476cccb0d7e10aca13891f11ea1844a12481b996a50ac6378f3b110e45eca188cb5285631bc5c78f3b111623d4410888510b60aac22584cb0aae1b9c07b91630e0a0bc4092812705e6195c14d8089010a1a1406a86a9103623b2a15ccb5085650bc61886c7285650c661886c7196a10aca13542f853e11943ca844101e2108c17081cb009a0544a16c5cb02e950ae48f892311ea223c23a8449195618443ad9424a853223c23954278f4217e42e58cbea84b020ca11c6d92843155c382541f8db21c12a0ec44101e20b7aa0dc0f31ef1506619b9004a82f1bac35e54158eb64f62345c68b1999504e4478474a823118c18c50a9809242a2a07c0f705e1503621e8530a80b10ec0b993f381e2072a432c4ab0cf51a2e6978d0b08561f9c432868b0d7e4fcca028bc5281a33bc8b0888722f61e842fc85cb1a4d503621e86bf1a5e10ac1a093a90706349c33985f90dae1e843cc86b71246108c447844708e950166858bc5280a33bc1e89016a8170f6c23b53f388562acc55787370e5a4fcc491888f1e7611d46508447089233bc1a094090f321adc9b254098ca64ff411e83bc8d171a2c5e2940918ca1b1c82654099a16405c1e883db19de304c1a08840a80f0db417054059a160d044208c1307b638c486d84b3066d1a2e685842b0e321ce439b93f31a4e247448f89230bf222ec42b888f1e7611d423b8ca1080a111c2248cef06821a2c0cc8d2b178a46941ed815b182610f40e58381019208144718c648d170d045598aaf253e0efc9fe879909661a2c63294038d8e4412432cd0b08560f1c1fa8477110e45ec2e58d270bf22194685842b0bf2500c3d086c718c9500e21d80f103960dd4a00c2dd05c20a7c19b53f38e321ce49f9879ea7ff10f41c253fd8eaa1d7432953fb978a0f4467753f980fa04a29fbc5031db14fd642d8884a7e717e4693481788a6205a180c26106010e2e3c8838aa36b10ac8da52d18cca4b427d2c4d31f494aee00792baa7531ce49d453f188a615f29eec45927b94fbe2fe91a2a74319649d053c58cc64f12930c42f24c14dde303937690eb110c43a42b1805a0ac2420c43b1081))))) (q (q (q (ReplayFast.packedGroup 6 0x2e640448beea8e70fcc44a53b3a76654baa38d15b28ea1ad412353f58e661f4c9b052a381e6526a477c17711dd3de621e8f78912b042c95188950c22119c40d91d89da710f40b79472912b45a49fa92a30f2610f408587330f620cd4a7a91d91b5a3fcc6d580c9112a5474769945f052a5204214952f28e2221aa2fd45f188d53d6951843d0e661ec435f810b27ea45a419a879318463284642844d085254bc5c0888723ca5494a7a8c78aa4b0d04a92552f885211d29fad2a30fc24fd2951d2a32a5b1e5421e861108ce46f4a6e91a72897503421e91bf2576512a951d3f50fce4a8ca9794fd2a59512ea259064aa631b94739552fa2d2319422991e30192226c496882101ee51a2951d40d22d2327c6118ca12546324a8bec5f90aae45f2a96d3771a5d54ae38c815b2349526622f9498aa531814a8dc74706fa15a40c08f5ca9034ddc68553f5aa32546ca0a95292902546c8b482470db24fd2a40d51b2a2645a4a94810b066a091c9ec869529024c84a015481a1b65054a2f53f5a8862f0ca4093f4aa53546c8b495130216091c9ec8695066a311c99094031a11546ea8c951aaa4f117c1de552588be5452a91c43d02de0e1c02481c2aa4301e40ce551fa70a335211ac45f046954761a0880ea8e34794a3887e8aa3745a4a89810b2a0154663999360aa2f056c98f55158706108c0fa8293056d544e21e8752aa230e0c3399436a30f181c8c3550f8192478aa86c0891821511ea238422a9f3225421148f18d8e214447894f88f6f114c42d87b69f87113423a4223844a088c7e1550b852a0ad2a84c7db282951c619d94710569541e04481b2aa0b1e443c78d2eaa07465c23a54b1a9622e92a80c33529ff1f9c80254978682525a98bc453262d53f607b85570dce2012a7dc45903ad53e647181110e0942d6307819903b13b4e227845319dd3b3e12c90b49d7b3b3c75e82591da5530ea618eab1fc2095480654f782ee06daa7ac3d11fe553ce4108128a9e321d480254ef8c22469a76ec379263d3b3607b812485b70a7c18d82da91833b3483888c11db953b607981249d9b3b3412a825b20b114ce3038532a9d71ccc8dc54e9a3b20b443d854e78682117421154758f264f6412386110d2a51d2766cebf049e3b32a72c6450c961bba3a9c45909111ab634c86f08ae315c43a9872d0d59538e7f88393202d538637190509def133c77b54df86820eeaa6ec1d500e2075aa6dc0a929a6536602081c2a9af45e41be54d5a52e0742a69c03f0151534669e8e0104ba3822a67c03f01555236a468ed6a99b10ec16583750395532e7188e7104b2379aa64c069252d531e2bb85f2a98b531412b82511f8d5316753824b1d49530ea61825304a23ac2a61cfe904ba3a9aa60c343295952fe1b68422a97b4c8494654bba1863b5c12b9066a9730d141c154b7887608440b78380a96b0d043ad83bca9671dec14654b1811633d2a57d483295b01ac0ce54ab9042049aa54c87307414c1649293050f9520ce45c8832a94f01b499554a589961aa2a51c041070d08d60ca8234a9431afc384549f81623aa2a4ec0ed05b1526e0bb81d8a9331d7ca4bc199077d52560bb81d4a92711d4a48c88522f215f2a47c08901163012a46cecb049e3bfaa45c551024d522622483d108e5521ea4383db07a22fbaa43cb99079e2d6aa42c089011a2eba16bc61108ce0b5aa41c343029e0e02a40c3d119d9519ea338ceca8ff03cc178547d88561e7aa3dc765245951e630293f0a8ef1a543b353b3a7664d6aa3ad1a7091951ce1058380a8e307d41c1546f8d9e1ec2a36c4650c22469c32990d50dda0c62a35c55720151b7e14e86df05e151a62ab8124a81f106417053f598c6503c9fa93e6a81f327ca078c62a8cf30441108c9e8afb181c2be5465845e0ef2a14d4291261518e410888b08dd51762f6852ca8b707cca2a54578aae3fe2a10c42b22dd0a8e3cc82a2842710ec109873707051ede3db82ec90032004093541b8d8e0a5415b536588ce506a9a1c551096e1502960d17b0f4143a61a1919aa1ab041c86a4f7982de0af27a2c073021123be07992369037075c05d94188f8701dc121468b83ae0304a0c467b82d605bc014461fa7160752062c68b018a51622f3c51328310b5e47780731ef103162f380c5029318dc9a140c58d16206ca2785e728ba1f0c3e287bf0db210ac3ca82d7066a474c960944308ea222c47a80c50d461ac438189250d8e308c61e946117a10316215944308ea221c8bd867b0f2a17142e5945b234e3d140a4828f014a027c27e85030c3e149c062851300520d0c9b24149829223bc85bc07703b13d164928f45087a50da7a2c345068615dc26591a70d72194c7a286970d8e43a4004910121f2436485b80670cb2242aa07c295281d4b0619a84cb071a0d041df83bd03de1a6403b824304921ac4a10900120063fec385868125824e82a10c42b0e5a19ec491888f1e76281c32986bb26c90b5e3e287bf28c610ac36c944308ea2214437888722f6519444588f508760b5c19b820527fe03c417086bf28412f660c081b685af2f6410282d697b310ec9ff80f105b10b5ea21843b0db21e547f98bd928ce0b1416b94570845519e2158475110a216ca0e8293281d2f665ec83cf18f1519638c87390f3e17542e885f9192603dc2ab8544a8c70d041df83bd0d32) (q (ReplayFast.packedGroup 6 0x11641fb8488a7ab110c9ea549d840e5272acdc443084556663c48ff28f830f243e0558d8a5a563429555979b5a21eaacac3ef1fe5564e00f8019021156463ad922cab1f14442f95569a46e55a41e0558d8952159aac5c3cd073d562617881e310ba177c3f455878be6146c2ca55858daa1c329c8c15b06bd4a4e9c89292a8530d241de4361867a0d828e6c31b045e11748e64717889a50a22bac5750e2d4a26228943d0e8e0604944439b867a0e6aac1c5672079560623186470c9a1bbca475357a6ae0a1a1cdc3c9073555fe323864d0ddd55f628585f2aaf705540ea457b8e4217e40b1857aa87b1814a1e55798e6246e2abbc42722dd55a60799568aaeb07b40f78288aae71b94ab8c6f5220d121e3f083ed090d55be37186e71941551e3f09546aadb06042b6556b868e0efaab4c21f05dd559e37b800aaacb1afc38255638aae14faab0c449089a33ba411c82308ed557e3a0955d87de0ef2aadcd0b07ae2f12aaac3ef2aaa4a7aaacc247060a46b2aabd16f19695556996841128f71d74344517388ae45ca3d5c6cf0e5e1eaa3d6c46128f51a268f687ad0d961b3c34455538d22194aaa8c55701ee1b9c2a2554d8fa6505285ac45f2169552e9b28124aa93042c1fb8332aa8f0fdc243547f90c251faaa1c4390ea5548e358828ea8af11843ad87db0f994fee1f79016a7230f341eb8cd491930c1419a45a78f2a119c30891ad048e0c5c0ea94dd033a055421183098612169a44ac21f05d91cae363909a8adb11443a3928906f90bd61a4872b0ad90bce17a800685df0bcc20282ee8f834e4446447358e6a1caca1242e380a20b8a3b1c76319560f5466a476387960f3c65a41678022006405440c5a7f60fa48b480c5087e22549fd845d06821e4c98d91bd0f8208bc0b383bd2a321ccc1c1820d0ec61d543ae93fd27ee298c9188ab28f8345a406293fb06821ccca2b47638f82469c3b141678642059aa35c43f1dba12229fdc0c523b22254231843f22d2042c39992fd27ea1ec435f95232a7a0fd49fd852328d554f666a953b1a15548e39993610f12551a97ec43f07e64bf2a7fc44d1135527e21482b6a7f7155c85693faa7874f0c1c454258dd65092a4dc195246d521632e8202a8bf10a415d5457887e54443d85435870a01341c15011887e1cf43d8436b807e4f4a062c895018a0dac5538aab202250d4308853086d70314085945720220daca425457818a0fcca1a517d8116049a808c3f301893d1e231954c818b03148b48c631e8e342444a842922de34bc308889115562a9ca254f47912a03142318469086612248f880c5112a10cc231848506422aac5539169021634bc3718f4708a233b41a0823b2636526ca04917c9e8f2254062843308c6121469785570642304444d892d1042478c5e180c9270d031644a834f02163d1c808945f0f6646b4a4f80c50ace515c23182fd2969527e808889508c6517c30881d5031e46b47a39169068208ec0858a6314be43547698339293d517e8b48f47112a40441a0823b08c6042c3f394ff1b9a0ce494f818f087a3b4c8de8423054a0be4014905125431b8c5595011912a118c95087950c2246b444881d5087a404417b830508463b0c1a1819ca677155c2b3900aa5433d1c3f390172542552467752a1a2d2517c218916f2a7a33523f7c60508a21b8c2ab86c70fdd40467a38ff3087a225423190111b5e46f495083d11486512a950c9a3289540465318a5f28953d1e44a84630866121480883411e8e1e5499d91ac9e8f45a444a843308c61214190901106824c6caa1823b09124a84aa594df077a063c3b4875d286e548c377863d0c7e43547a352a1912a118c1a0931b047645a408589ef13d6520463294090dc645f6a1b83850706472402680a91d694046219889508c612243ed8433112a118c2428321202245f46778bc518261b1c2ab83d32016403c29191e2a2fb40442188433112a118c242832102164a84a0686c72a9e45f404483d31d565536a6d81072a9945f68be8c0aaa9f45f4672554d80d60742a60c6bf21354a86a06843125422eda808c8950866118c242832122d22dbc61e8bd1290231941e98eab0dc636c4808830505f2075c0e884230c1e5302a4fc89522d2042c21e94db2636550c754949f1ff9552e90986c71b81527e3639480a90b0fd4a1a87b322d20d3c0858339290a527aa1ac89505ca45a41a7810b0fce53fc19c8267050209fc13982491fe2411475d8fdd112e19740189434aa93342c1e88bc4aa8f521c19c8ff2a90f521c66a8ba507a62feaaa2c07706313d1e7a380289daf094c76b5543a9ea5442aa0c9ef27163172a9fc5d30b4554f68b48c470d8e54ee228909aaa730a9406f921aaa6f11242375535855e1e72a99c50b0a5908ee0ca823aaa1b1f9c86d54f58cde1b5aa14d4290f75523e0f881ef062151ce33986d6a87b1d1c3de540986821cdc3969408a6371e6498d509b8dc6155c84d5427832a063c01452fb8f2e50f244ac89507d24beca4791d8a5f751cc8b4889502164beca3994f50f6622541a783f5284d54067588ea7049e3a92a47d4f502161844233881aa89f003408454278216521475494270162513ca3354858216526ca279485291e2d6aa7ac89529ea1e2476ecedd26c153d6085916928e654022d3c0c10b4d526ea868bc2a9032dbc0448bd0a8eb) (ReplayFast.packedGroup 6 0x46f4a38410f8102119c3088795021e53740ea82c10e07119ca0a831703390b062208155029e0b040e1410f821e020408587bc876b0ed438143f188921f02087c08127b2091c34a84670c22042c21b8753235a5374aac830907e2043ca6694bc86134f6421b875308ce18440ea83b129ba46b412387950e06108c18482c103860c5c9194f1b9e4a3b6a76ec00f289d21560b394ac90a3010c05447bdaab20cd238ad41501011c0e0aa870287c73c3c0fb83e28e071c541a643e3a57e3f22087d559066502061f193d507c602040878c65178a4764064931f02b6456c35f93610e3211140ed8d0b0ea60fac1e38edd18260d9c66643e3821e02041f18d0b03b62f121f1d169021e34bc63286c7086e01843a983e30642304c8f180c9038e056c1f683f319de452466643e3886e1d4caa48060821f1c0c8ad86bf021e113484d410f821e4f54381410f81021c0c7958c4726c211141f1931f02b6476406487bd19aa043c8ad8793174a3c6c23186e3081a1ccc28e88f1196a46ac949833d0c1e4a24681410f88a21c64087873319691ef63818f2b14be298c085845f23b24d842228793081a1ccc4788019031e0d1ca6a81d1084651ec18383c48bbf07dc5fd43e38d7e47b2087c42d067a1e44372829522ba043c42888550bbe45e442d88690f7a0bb41c98362821f0a5419e842d08da043c1f14f2b8e06206438195431e5610e422b848b1dba4c7c9b0879307da0dc4211840d05ee23c40a781d086cf07dc1b34f2b821601841f5833286cf10b41b34f298852412a791d49108e11cae46e837c8e071c0c040872b1a12076c5e1472ba2d21caa78dcc8503b62e02395c0810e063c6c623872b0d8e1b8c2ab84050e0a2014479810f23ca238a78dc1db22aa2dba395c72b188d1c0e8b487029d2346141774d6388b247ba381c4370ea61c0c1f68d6307e6332a6b1cd6307e630c26b1c6c72a7610c43638cab281a553a381c10b2b3a10dc03083330ea60f1c22c83ed0e062aac5538bc319da0cf437192891a52183c0ea81d7032246fc86a4703821610dc03083331e8e1d4c1e384590e0627ac5b79481187a0cf437191e3237e55b478380df2a820c140e847038d8e54ec1a78bef28ea07dc78192271d95187e1f8926e8577183c30f417b88824fca040d1690576020460980c5199a042c63281f70e060ce40bd8ccd182631940fb922f1a5d1c0e04080c505763334609870318c90aee8b482ba955b0fe4a4390da90d7110407693ea903321d4030448788a250f215dc2bb0102042c234942a857702040628487196a0aec0628be302162e3c044886b24322062435c0c5086e30c466586c7209a155ca1f448781020314085848717f60ce462381f724561afc363915b1a11121e24384370e060204a40810b200a3aec7a383328e07020406281f72a1e21aa243c43701022f44556936122b6103424386bf08ae48643814aad81022f4460886c7243254ec5f7486b9e364afc7ee48378192476240cc45726c21e4c21b8061263e3d1c1b886e308460be475a417ba6c205ec7e447038e321e4c216843717de2d6c605833d079a058c1b1886b10ae4c7c8ec837101925122243c0810577042c14ec33300c10a6e21c8455090d0a5e21c840c810309240404225884e0d8a065c29701960aea040c83708d20314aab8ccd2ab620dcaab822501024f5422293610e3203146668427155e2acc14d872f29f102069b08719018a3334213808105375584ad78cee8103042c062829b155e2acc040429b88d2568a112d005018a555c66693fb19de0cf441b956108d234bc23b888722f6109c43388852a0a042c11295b10636319436387a10f3a176438f871b10f60a4c14c883708ee222c47a882115622ab42318bc50aae1c24382867f0db2237c18c88e701e645f43544225867a2ac45568ca1066a0aac22080f127e6056c1af83630cc61c6c381887b05360a7440c8f2904fe099c1408e911e463cac0188225273e1f42381c44127e6056c1af80f1037e20646b146878d0a1a1c38155b185fe0bf4133826b04d244947b0911d1dde1bfc08686fb22363ca42919120aaaf20dcad89556ab6b109c2148c30ab670d1cad255b1889a53048ad5557906e11a406295b1199610acaab55b1aaee20daad7c33d08de221c433951706c556b644295aba2f253faad4c42b0f41206601a844105564fcc06a815b10320d8c4218663248d496e34d925aab4f22f42d045e78bd2179a3f4c295085a1fa2030c43700c11e8e21787a2ab4b0fbc94f55a390ea0cd2aaac00f003e05d2a58c6f50d4123c698f938d02e920de47893d511e20fac685955507d64d84222840d0dc6031465a8cd5067a33f4623842d0e322e94949816325120d8c681886d106e2e942e294b1037555561f58a5f22b64d843378445018a568c5318081a6c255548ec8081263d568e52f8a6302160cd4a7cc68907de1aac11b828f0512010c10e43eba2b64d84222879308b21d4c8ec931f09160fac1b88321064e53e2ad0c45507d61222acfd17b2a7b1e741aad1e50fd20d5415b541b8d8e10c48bd941b2a1b17643d0541b852a10c43c791e50fd20d44a0d48f1a2d256746848c470d8e031465a842f1a1654f4303909b0dc6155c1f78405100a1c1447888f322f247948bd87b511c60adc3ce8741021a1c641ac878d1dde0a0ca86559d886e))) (q (ReplayFast.packedGroup 6 0x351c741c6971cc757c46a74e5dabee098c351828f2ba251cc72e8df11c9e016432b86fb1ca21a5472a890b099647f42c7858d1b16235c7294e5daba219e424c87990be217ac0f6925b0d2e397474186fb00113976ae886971cba39cc6fc865700b2242c26591fd1cc616346c988d71d01397625086fb0dfe57cc72e84e323fa398c2c68d9111ae39d2afdc02d0236024a174c8e50dee0ba2afbc2632bf60a3c71395f70f261e54a398e290e0238c471286250fce0c8437a55fb84ee3802afcc6e3191d57de71586fb28e638a2afac4dd0d5157ce6f98def0a3e37daa39c7990f2651ca9e3c7990f2a4f1aaf8c7990f261bec6a69473859a51ca8fbc4dd23ed57be2d78766abd7135c26e8e34abcf39142688d54abaf12143f355cd9caa133c7214e638cf249c2131c2632bb51d763f3878c84c7575c265826304f316c4067426384ea098c13c95d72bce092426580430eba57348fe90a10b66163c73155cd8996578cae690a08ebb132c021841b083e1d741de93c92142398cae695e3abc6134c26c8e34abc739242678e38ab9b17ac20d95e89cc7573c26580430842105420f867923fa4bc42bc8385043a03ac16f86bf0a3e38142698e632bd65734af18df31b1a39841c9870b25360d6c481475d8eba1dcc72c475d899e134c3ae95d10ee639123aec75d0c6e010c2108415083e4f243b68385043a380c70395ed8a3e148416f55eb8cae1964ae48e610a3e39d2af4c13303ad579e13e82751c11575e13e82752bae3822aedc5eb08360752aebc24904c609d413c95db2bad579634d85b70ecd578e6f980671c9157862f5841b03ad577e34b86f8abb71bdc6f58e010986367caed8e19072641bc70292ef89e64bbaaeec6e91c25576e37b8e010986367c37b8795078616cc702800b20de0b941c685ad1c2614f429a8d6d1c0e04cc05a55d784ea098c13e824911ca3824aeb8deaabb31bfc70355d78d0a3d5c70b86a90cb64bc470155d58dfe381434b8e12aba71dcc73855d18f321e5c0f684990cf2194aae7c6830d0a37c2ae6ce290a3e3892ae5ce4d1c7613446a555c98cb6196472055c780da010c13180acab8b214ca0c436d8cb6133c95a416586da05923fbc35b0fed3ec67d88594ab87120c19855c1aa02096c12a8fc6ab7f1b941c555bd88621b1c8fc44ed887e13b2addc60b08b20752a5dc06b26d13b2ea5d825104963b2a654c57f19513e4e1ab83591f2556e6074852eab6f092c85c55b180d202aaa53c1350acd4ed601893b4812300b408c8090a4f71a3493d530f871a529a85fcfcb1fc20934755508588ce0752831c54b238d3bae2268605261e3f0a768c24b1da13b560fb83d920d13b1e8318ec71dd6092c76a5063a10a095c1289062a10b421412690beab5f17d42fe91a52b47490430b42bb88b20aea922c4270d8e4912acec7df26c155b619e956caab710e43f1848aaaaf10ac3638e772a5d4bd63f092f4a8931ccca24554f8aa61b8c8b295498e0a23d446a55438d7e319a825c44d209555063d7861caa0b0f2423842978fc20a5aa81c4650f9553e634892cea9d320d430e46bd8d961af239dc6cf0e761ec2440c791052a22049f8507d83061c8483e54df88a63a3aa5ac44329d1505e1f494b4a797096c9e5436b826e0daa9eec2a7282d15f6229857ca75310f49d453c580724f122bac43527b90d2e1a58574a98f00c400140b984aa02e2423c067108d02d603880b4909701c4425519f8d56467a8fcc5f723f152f621e867b28b60e22a48c45118e943de22490f6a90f17d42b7c6010ade1862263c5b1098d52061c19363070151ee218879ea58310ac96044c780f2131aa3ac69f0ca551c677184cf1dc9515688784d12229513e4438470a89310fc3d8456f8ade233aa20c417081e0e0aa1ec601089a3ce2a17c61d27f71ebc23b53f38e7216523e0c7c11276077c4ac47c183c21f029f5c509093212ac329528188664a029edc43d285d4f3604581b8a73f19ec0e34a938bee17d45494fc388563f0a970c6690cda0e0a915c66b26913c962fb85f519fd3c6e22691489d1f18049ed411da4563c6c792811d1d1d4a4e1a1841f068a531a937c43d28b60e141c181ed0cf548be0f681ef051920ae34e882b279941860f69060a17b50e4233908389820752830c1ef050d416e7e582b3201d3cd6230876128513b16037804301593b063ca83411e693af6762905b1d82093c12d8ebca0b73b1412e82531d793b06760825520b53b1676290610496095c75e5061a17a09347744ec5a10641841288ec4a4573fe4a208ea8a43301c403994dea3df092c7e451b5885210ac4f8519b887a46168de9455084545f68cb8476a29310aca81947ca20b03a40e450f787a246d284fc8b30c392bce214842b15e53cae045855b09c120064008476955b17f42cf48ed983610c46434853802e23b23e0c1dd13251ef68ae885327e10ed61da81d88ec707dc83d4309861201823a9d2bf025e070a38ac66723a51a2e01992e08b4f0fbc117800701a10ed61da8422821f1d8c5f78be307922fea040c08108ce50543ca8611021e018438a81d529ba042c3818155155a10f42d3842323361a2a38ac10f01021e5430891a70e2a042c84f84670c22075418b94dd033a053c01293d90ea2091c3ca94250d5e43f40e288650a3a145c882870121ed0b062338795088a) (q (ReplayFast.packedGroup 6 0x7248df80df0ea608640b5863d29ba00a21bbd2691a92135c72442b180d60762132ce4d1c76133472d426380f64e62116c7970f2a1a6caf74091a6a613a448a403b80760244116825f1c09098602b81a923ed08b60f6803b045a19cc34f825f04ca382470687990f2a1bec3778e12845b1e643cb849b28e9024613180910076097c69e420d8b660832048c03b04be0994704803b04be09243cc87970d06135c11684990cf249dc048930104c2383428f8e0684c31bfc709409184c200ec11687990f2e19e424c927709ae016c12f88eb25be384c29a8e070a4236bc6ae81b10121098601d826104be3802116c4d704920ac411642e991ce09ee8f59380845b00ec12f8e02841b1e5c3ca869d07721d9a01dc20d04e637ac131820d04e634f4116827b09ae00ec37b88e5041a09cc12487831026385a13dc22d041a09cc17495d106ee0fd413d4377abaa381a174c20d0f0600ec37b88e5045a1a1413995c9049257d4701403b845a0834139803b09be13741fa8e031c0e09ee7e88421082a57b204bc7990f2a577a01dc249041a09cc11680970d0a016470180330cb609ec70b86a90cb6239c47591eb25be4c8c01d91f70af23614026837502ea053c6cf81a51b5d09ee32d87970f260ddc33b873f0af212948ed8184812f08b4106827b04e609243cc85f10bd607b424c8679012e0ba492d8e192742385c3bf8e1c85d3025cae8889705ca38144098e170ede0ba204bd5d10d0a016494d838d11ca23ac96f85ad1c261a5c34a8e051c324bac6cf80971ada14dc9b784bf1c0d025e927927b0b2e01c405a9233021636bc6c281ab012d16b6aec88eb25be01642d685211aba04646d745ad812600b425fc5211ab90ba63ca94b0845b083413d82731c110836131841b083e576cafb820d05d208b41478df52ba60ef473784bf1c9a18bc028866d0b6e16b46c7466d8f261e5419384e523fa16342e4875c8c5f574c2f8862f059a0b2c296462f80f239bc3cb87930b6e363c46b85ad1cda0044105820f0e7e16fc0ce45b7829e364a2d6c1af11ae2424736834f26a112fe12495f7041a08b46fa82e904c6574c7379283109a4b7c02c84b5097e38ecae580330b5912fe116820d05d257dc131828f1bea574c25a87952ba21a8425f831b0de912fe7378fd1069e12fc48445ad812a12fe0d88dbc845b1aac0f6866d045a09dc17495f70f321e5cae886531c0a106c20f84bf09a21ddc1de8e190d6228ec1c987851bfd12fe3c28e4485d308341318d4b04ee34f2116c7990f2e126caa9420dabee576c13186a3051e0ba41068d3b1a8608b46a385b100f2098c74191fa845b098c124836d0cb6133c033890b1aa61a143ca88e711ca47ac37b924f04564a6c25f82e5071a165c2d68d4f0a7a34cc0389325094634c2106c2e904c61a8c14795f72bb6092410684d7045a0ac6019865b1af20db2116c4d70d0637bc1168e430b6e135c02d86830f2a239447586f7249e4b7c115929b097e0b941c685970b5a38fc29e8d6f00e24c946af8db503620ac2116d28324d618ba106c2e904c61a8c14795f72bb609240f6820d1bde38d402c822d25061bdc472862f09be3d4471c462f8d0a16de98094731c7908b671a87970f2a390c6ab85b70d36130432a876709964292106d5f72bb6092432d84dd1ad6364410691eb11ce1aa40c295cf039e37f2106c2492bb657dc6b58d9109ba196c9918579045a4b7c47586a9030a18bc6fd820d0fee360a116c2492bb657dc6b58d9109ba39746ad822d1bf600ec6c1422d89ba196c3cb879500b208b48fb838d035e57946c54e5d8cb6137499185790492576cafb8d6b1b22053c1068059045a47dc1c681b11b72364e2d89520841b053c02687990be217ac0f68df11bfa126c92d820d02e9364626e865b0836107c3a08681077a1aa447388e523d61bdc9418df11bf601e401d8d830b6248ca6b5c4dd0cb600cc1248d6b0d024e0a6bccf4b11cd35ae33b84dd0cb61e642f887970bd61e4c0f68d6b0936194c92d867d0d52239c47591eb25be4c8c6ad857906fe1cfa6b5c76d1ca9356e6fe8d9700b206bc8fb4d578f3217c42f58e431c6a126c92d4903a6f24c8a174ce5d1206135c13186a3051e57dc12482e91aae356c6fd877d1bfd356eae886951bfa19f43ca86591eae1c2c47388ff1ab647f427b8df30a6e35ac18286f49ab715e42c7872706b6360a6abc4b52ba21a8c3508df90eda37ec32c85351be613dc29091fd1ab6163c01690991b050ba64818e5d2ba2098c351828f2bee576c17486950b661db4ae8867d0492105420f8d7927863f4416682cb0652355c6b3ce812486364a6abc4d70a7a36447ab88e511d602d496f8d671aae06bc1584d918df639d26bcc4d72ba219f40a7858f23fa13dc6bc8e5f1cc214f432c8d7300e2211a6bcc4d71af223947ab85351d0135e637b906f0a6e0e3429a819d00e235e2174ce5d1206135c02d84b52ba219f413186a3051e57dc12487950d4236447318e8905d23d5a731c77d1d19364626b805b0f2a242c32b865928e61bd473a831b1fa24e241a78d91035e2422481ce5d04c61a8c14795f71a76240c3be8d549207019cae882630492354432c95f123fa15e42c78d3506b6398c6a980990e16240aaf8c067099613dc4858d491aa614d434a8d4e9cc71a547314e5daba2098c351828f1cba) (ReplayFast.packedGroup 6 0x1e4c26d86f9093a126435f852d019235ac280d36b03ba26a43638980893f127424d864f09b6126424f8d6f0a5a393c724849b26a239442b385010df6393224fc5eb093a4d443c9864b0c7a127c71a92250dae35dc6bd87850df635d271ac49d0c9e12646b7852d1c6a392620a841b027612143c4848a9c6b00ec9a8853d1bc2193c20a841f09b6009c00a85671d0e140428187890efa39ac6a78e2b0706172c12d81751acd35be3c9864b0c7a1b5a327c7930c9618f424c849d0dae149a26dc7e51ade193a25fc4bf1c92351c26d8e348c9f193c9e1c60b0c4d193e2e4863d0c9e18842bf87832a261cfa762c5f90ad2058c83e457f8afe3b1286bd0b3049e435a9c1c131006d4de62e686f89af31cc46bc537588a20e2a9aac1f71e390b3e08182cea3bf127424c91dea6a3496ca725325893a12642965323843a0a2a2c8d3610b224c7a964d5490c394a861dc95caa507127424c80f10a5137f618e8dfc8c531f843145277886e1212934c1032359499e2158f32a4b30fbc9965243919e1872138c49904e240928e0c55d0ab22572740c49b09323a0477d84cf1de7135c77950858f0a1ddc9ec4e81893612648938d9f22752ace3819084955722b430a4a9f8f5e11ca547c1732381298e2338316948714242e74a2982c656ba50ec55512b127be8ad8445287d0a761f5829c934717d4aa7429da3024f5414e46f993461be492c8a629347268c4f786f914c610dc01380150fc2071c0ba85cb0df2298c8c085671d01268e4f78a2913461be453184370fba290c19e83cd143a1f843ed8aab156615ecab68a9e943b1be40308a6293df1be4531940d151e25b455585f907e610dc50e87db08b212148b489ef1d0210c4363854b2542497a50ec6f914c6273e21b8a1c92db1ccc3f093608df3273c4d181db12da1be451491db887a4412503c0e9232923760ba930c8df3268c92183d724b62acc22686f90bf6476c21388dc8df3496c559864b0c8a469c20d841503ae0724081812d140e1be4aee525b8f2a53ba921c9cf12da076c4d14e43a35a390c12350a5a14a515477451df81d214a26bcc1750385273e4e791df155610ac2178a63230235e28efd1df14c649643eb9242a4b302048c0896ca487477c53194e525421f8482851df939e192c322863d0c9e109c2148d7910764fda4e7d1df264e273a91ac3d72b5a11da8efc9cf0c9618f424e849901d214b40b486d6939f273c4b680810fc21f4c8ef8a62939f25b48b489ef1af20d3c00a863d043a0204325849d09321b5c555852d0d8e03247fe8dc11faa469c0fb85fb139e184455987e70f7a0c8450351dfa2de2aca8edd2a10f752a7e54f85bf151d42a68548ebca383126424f93f2a36711140e54ef788663bda8c6c733070b10fc1c250bf868211849f150a5a8e2135c26e910a9cf710ac73d5099885e46cc0c14f4b8f26469a77bc34107ca0e1253cc42b291128ee1a083e5144311541dd4a1d88b248d2138c49b206209c426790448aff469c24c8e450076105420f8027002a28742bc857f1dee36640ba83830076379c24d8e5909323914322801d07d21e2c1fa8e7126563d2c9684a1d89323914330803b1bce126c72c8795003a005424f8a210b2a172c2df90990eba12944cb8a8714f228748f5835911ce38c4ab6878b147639c41f792b504b602bc6aa475d8936396424c8e45082a007400a84cd2bce399c3ae80aaa13300ec6f38415083e0d3c1c1878b07ea4da47388d551ebf096c9684a218076379c20a841f0c8a007477b8a2107060fa43c583f51ce227149958f4b849e37fa77bc03b1bce009c00a834f06ba05d46cc4ec5893a127c74585f29d13154cad14e83a98a42fa740c64b0c7a127424c85270a520b4436b4e7591a245ec0c14e6387aa11da72fc461282d39763008fb29c87040c3794835906a185271fc6f12a6138e618e91de9adf1e4c6b74e1988b24dd2701c0f71ebd37f622b926687bb02641c991c107b937ee3b4824690ef4d3443b83dc9bdf49042c147a98f521b5a6b6c52323b135ae4b986c71285188ea5588d484fb173413e8d6d150e127424f860b0be6192c32286ef0dc6370a13ec27d0c46126c6dc84cf04e236f2311c6231bde35aa13ec4991b6a188c8124271893609c43c2903084e337ec26586450c7a13443c28ebb0eee1e043c5905720aa1acc80b824904fa09c47ee8ff129c600f4837918d269937ee24c8785204937be24d8499204a13348184d9f89ba3bda6c9cf3b14e535ae6b58dbb0c4640f26c8c46303a93616194820505b9188e31191a69af325b40628a289adf182c8d34d6d8f2a18248d34d6b8c4a18846e691a69abf15fc2534d5b89be196c019925124da35226abc3ab2591354e03693689a93015408a84df012534ee02b80310352095c04a4d3388621b1c2fb87a09a6310dc9f6490f8a6e3d0a484c14b24b11f1e3e386ee894b00f425248d78df639fa3f5ce4d0a6a39aa04bc305012d1b6e36d87ea89df13bc09e8ec4902752ec0ea42b180d20ac23fbc6e31ce51dbe3b48dfe8ebb04e40e4469d871a165c9e4469b8df61e8233bc05b005e06bc04a453b8a7621f2336c067121518be02693548b6f04f405845ad84ba00cc0d8890e89d3094494144bf897e13542688e38897f35242668d42877357ac6a384cf1a8500ee01d84150bd6106c0f681c722d2)))) (q (q (ReplayFast.packedGroup 6 0x39c432e89971d1a1a0435488e711ca487c37b8f9d1b3226c46ff866d25d639649778da4936301b41349368932f399c4cb8dff1f561bfc74349978076379c32e86850d52239c472921f0dee3e742618d991b4a053c03584c1108e39621ccc0911c6200ec6f38283073237fc1258dff1c62264e29c89798eee3a3229cc41b083e1d041de924a87330dac7b189588123399c2f883990506024472284cd1cb24c2c29340919cce02441cc82831c6200ec6f38dff049638c401d8de7082a106c20f931925e243143bb83811f2636941df8e8d072a2f721ccce7109a6136472c8e4507864bc43c640919cce106c20f8fab04d20e6473884d309b2396472290c501210e667438e67073214e46bd49738f1639c24b1ce670a6e35ea4aec5f10a5925662f8852a92a7054c8d5894d881e071a23cc55508f124ee20e841307011f060fb82b88ebb005407090a68df31be47cd8eab03423db237ccf691d32067c74f453b802a19cc9d14499802a3cd4a1242d38aaa3ce213ed5ab119d009e14f82d2804722e4865931e803b18143c885690bea18544679179117a1ee43da859f080e14ea00ac7c10df209f43e086f9004e007400a80230c16469c2e680ab09322572011c7c10df21d7430591a70b9a1f0437c80270046007400a80ab093229423aec7c10df2009c00e801503b6182c8d3893b0156265c24cc4990c4a1d7249dd3790f831f0449d49438aba50ba3e0c02700461f0249dc93b1286009c0118a1c928724ec92d8023128629ac2fb9165119e45e453986010c2656f49f887e713c227fc4a68dcd0c1e469a4a6c02314e6009c4ac899326a2007400a8a5d06fa28e48e680a9137e022471e8f069287008c0138959132611147a5802324b615743078a5d1c7a250c4a3c6bf2591250e01187b10e1a512438c8a571452286a49dc0271276250c3c9925b12f226c4222855d0c3a234446d91e5111e458423b8a4d078e0f5c1ed8a3313aa1ccca2483410d7e21044fb84292a5e111ca8a49439276008c92d89b1157217dc2159165119e236c45e888f1b2629e423b8475141e29341e383d707b6111c51989d5151e0d041178a992b4a526491e8177154a1d049f7493b804e2a0449d8e4f12e524ee013893b0f26113430089630c3a233c46d9179111e4fc48b084772a5e251c4a983d7128612cc4a649639ca247044a185cb0852258c2fa8f329d9f54bc44688b30c953a06ad59242950311345404e518a964a0a727c44d0c022a4e2fb9266950318042ae8e4f0c3926168bc857c8c97157430e463d8c02113479944bf853e0c7c18a449b884e0f5c23942d388c60b4a138c75f24b1009e011849b0996009c37c925b097e173c31e932715261f9c13881df0b2226c44c286010ab235aa31ec0270df212fc24d84cb0b9e496c0118a5714e617d430085590c2a233c8bc93f113fe164630782ce897f192c31e8169097e164407486d7264912fe013925b00464c9c3f3449b893612fc13e86f88f9318243e444bf8936008c92d84bf14a215849a88e3d0aa640da25fc4bf1501393e7a088ce950f1f9ca704a81a4b6126c5438e490bee4c9c5404e49889a281e371856e8937009c37c849b097f15848ef449b804629440ef8996804f009c00a85c9140d126624d8499097d38f601186e314e5384e29a903a9adb447c4974d6b906a4fc2011d169004527263f088189377022409346458c024fc2280c4532b7d136e7f7904f05d63d0a24fc0e705b102ce2ff95bc8047008c05992f4893b0c8493b40b3816635b4011c01d2302005401189c9004e10dc0e3817507e64a0419080a90c7a086422b8489093a126432586d70a5a032424f91a709b61be492d80b30a9619143078e13265606744dd8ec726be35ac07985009c6b07749b54e13aa3a0bcc3b493fe804746044e4849f234e10dc3258027003a005401182a90212071c0ba860f26be54740ce4d75a91a093412d90c89adf0ea421149c98b9646046b749c5a102435c1258ece937735d44ea89c9137627141be85f5106935de7898fcf056640aa440c453110135d630085fd154935be05984db0acd353630088168f97116c3e54981901a34ca059c4db0df2192c31e849d093202cc8c0852724b61b5c4c081dd1a99260626d86f926a226044bc4d4d89b61be49a889b113031f84247429d81e64daa059c4db0df2154c6ba80b30c9618f424e84990a4e1b5c4c084390936007424c87e126c20a748b994d30f0214224c0cd7526a2126c81390370a7a3cf40968ff8816702cc6ba80c909b61be48c0895d2382353426d86f926a2126c81390370a7a4daa059c6450c7a26046bb8d6f01661aca6b7cd6f1d0135de4c084db0df2192c31e849d0932470421b8527273a3a024c0c01d13024d6497449819aea192c31e849d093204dc6bb852713021b5a059c785016535de6ba812b002a4b749af4d75893a12642944d6f89b6153437c47fb8ff61e824d4c4372515260621c84592a8d193e77e824d218d15fe22986e901ee14ca24fc5eb093e1e143c0857e893f1e4c325863d0dae127c7068e0926a21bec709449f893e193c09a89811352105426d86f90936007424c91e3038e148c9ac8dc1254225746a6c1dd132d26a64c0864f00761e4c325863d0936126428186d71a9a393c6ef8e3d1cd239fc33287891b8216b47144981893e193c09a80f30a96) (q (ReplayFast.packedGroup 6 0x37746a5803104ae1e4c3ca82810c4a1df46de87e71cda06c4234835924ba4d32336c03b082a107c345866d26c60e0c349c04f12b919b601d8ddd1c4e105420f83810cd91a2e01d8ddd1c4e1054a41814f0cdb4eb46c745b3802a352c726805b0076377412b85eb083638ec950868b1b1e053c2d98d61008e00a405d81d68b6700ec6ee82572bc216cc72d81351b7a06c408c8ac68b674d1c93695fa89f30b442f5841b09f216cc79081d68b6700ec6ee8e270bd6106c6fa824b0cd2004402080451b1e38ec97c883d0dee19b4a5685b31cde026403392ef1c9919b6713803b1bba37d4125841b083e0e341de906f09823932334c06b0156199609881d689f300ec6ee82d11c4e002c20a841f1b4613e41a7838307024d8c0208e3b0cd2199401e8df50496018c101883d0dee02643b48e6e89f300ec6ee82d11c4e17ac20d84f906b20d5c7368d8f008219b4055813103b119b602080191e3d19a6134930689f30b4427c82691f5616dc97b81e889f3368c713841b083e0eec6fa8391170e069c6de44e980b24ed2252c2990d86543443d43c3826e4c521d6c7e9110d0dae01d865d0cb2378a175c89724d64e82168c78900150ac601d8de104b6353a132d5e304c90a061bb8e5b1a961354726426b9c12381c2698e04847335cc2698d70845b37d46f884d31be507a63f58e5a816b00f490f820323d612940f484910f261e54048871d0db6347204bc6e70dc63272049c6e72bf1002e005826b1ce1024601e91eb243e129439082028017002c3bc80970122396400585eb0bde3a341168d5509ae024c6d285b90b3a233460182811bfd024e0488e59045a355426b803b1bce3a3404b865d047237fc95a84d700b600ec6f380310d06239447586f7249e4b7c44b93a50126165c07b810b016a35ea11cc03b1bce19740488e5900161e541d682390503099c70e423989ae1a0c6048beb0e8e4bfc9d2422d9c3a002c0488e590fda0ac44b14097801600ec6f385eb0836096c70e8d550fda075a048c03b1bce025c1358e71049e024204bc00b12e6025c005822d0502399c26f8d5500de011411c80ae8503025c9e38e870a3e235a116c5eb0836075404b822d1d1a002c01d8de7098e18dc3c192711d1636649d092232789025e04b82811ea23692140c5eb0836525204bce1d1cce0dac1e18d65012e00ec6f38e45045a3a343cc85f10f26149c84782d1261647ac73888e7274253d4745409785d63554722800b050239c46ad8d7b0dfe025c74343c38be24cda175c00b0be201bc1758e1d113a14a2175c2eb00150dae722800b04d639c426e84d91aaa399c175ce1d056309fc2db41398272533a135c78b001508e613f8e1c845b17ac20d908281234bdc6ff400b9c6202446aa823904d639c4005822d0076379c32e82570062135c95a88e7243e0ac2005c03b1bce09ac738865d0472002c71880911aaa095c746868105d64bdc72c84d727964ad40d481af11ca36946cc924f029e1d3c9d242eb84d63a343c68e711c6200ec6f380911aaa095c6ff828d09d214e442484dd243e39147ce93631b3109ae4bc80150472002c718803b1bce02446aa825700621e6420f85ef0f023a2c9a6883d0dee13a46ff81ef0d26467c9954239847209ac72c89150d3e106c20f84c7275d09ae00a823903de1e643cb836b1ce21a4c32982eb04d63872158c2b104050dae01d8de70122355471893cb0362373211cc38d1c6200ec6f380911aaa095c018841b083e37fc1de83bb09820f0a005ce310076379c0488d5504ae00c420d841f00160e3411c836b1bfe0eec03c83c39cb241bc424921f269a3a2c3b582b1290a39c21b5c5eb083601cc85b42eb9c6200ec6f380911aaa095c20a841f0cd219ac9708e8b2bce0d645f042398836107c1de8077077d002e718803b1bce02446aa82570f321e5c2f585ef001601ec03b8e591b4a06a41758e8d0b720e542ce8bed19ba08e4af384d724fa19ac73842eb80f639646aa803b1bce1ddc9e58e7080170dac746800b045b08b472c400b9bfe1a341b58e8d1c6200ec6f380911aaa095c01887970f2a1db4745934d107a1bdc00592f31b4a01c42d98d7b0ece0bac34a8e8686d737fc0298e310076379c0488d5504ae00c43cc87950132212490f934d1d160dac03880791af639641e1853d0a723a1c9d3828c86d738c401d8de70122355412b80311bfe014c04c8849243e4d34745884d25be369469d83c306d639621e1d2e32bcd0dae2f5841b00ea0762048c0911c390ac601d8de706b21db4745409189f20ac41418e7106d637fc3368091027a38c401d8de70836107c9ac8d991f3a20f437b84c31b4a428400880451c8a133c72c83c30b620ef40ce44f985620a0c738836b1bfe13e43368e310076379c20a841f00320034037806b1cb2369426788cb1c8a2124971921f07063e746cc895d8b1e05d2158c5eb08360ac4048813d082a4edca6c80ac86d7024409e841506d653649e944f9812204f4718803b09f2379a336c091027a38c401d8de70cda13e612494cb049637fc1b5806d1ec613e44ae466d812204f4718803b1bce105420f866d1bfe09a49e980411b320e049a5466d812204f4718821f0cda39c414189928cdb38c401d8de70cba1a1435488e711ca487c37b8f9d098636646d2839980824282048ce310076379c04883992996) (ReplayFast.packedGroup 6 0x97c457409984ea13ba005c00b0efa08b410681e905a202d404c800b013608e408b83b8847317ac20d8813132d026e1b5809b0c4a1fac351803b08361e4c3ca841f051a0a2409e87730fce0ef4234823904d609946ea8e2d1b0e387c01c93c523c2357a135c6a300760a34144841b0bd6232c0ea42658076107c20a83830fd617bc2ca85b304ca36046c18d951b1200f41c9887684cb00ec0d692731b9e375c6f18393195108e601d8e2f1bca5734037935913fe365a116c03b083e105416883832bb6071c0ffc58f1ea9026e04d811784f2576a04dc6a30bd6106c20f822d06ee09940228773077a07fc334877306ee1a8c13280450be21e4c3ca826b013602ac09b832d0fce1724338852a813700ec20f841506ee1a8c13292f107060064034809b04721a4c42685b309a6045c7118e5507262c12135c41506ee02c409b81c883ff0ddc3518265007617ac20d8289218a075204cc00b0ee6026410682d103d202d43f586a3001600ec20a841b083e0ef40ff828904d636a414c806926d20e046bf8da71b624e6c6e542999a7a137c703426b8016189416880b503d2083404c81ff083610543c987952bad07fe0ff8625294d07fe6d4877d1b6237144df8dbb00ea137c69b813125de4d646ce88311afd026616881e9016a002c3be87730fd600ec04c84691b52369c6d88d691b961fa402f83dc81331df41b5803b083e10541c1841b0ee60ef43f587930f2a36a46d38db11ad2372c6e281eb0d0a1fa402f83930e1602646528a13195a32bc4248fc3243e237c443934d03fe0a648f2803511c5083605a81e905a2002c106826b007636a46d38db11ad2197402f890b056109ae16881e9016a1fac351803b04d60a34106800b1b5236c429c82b18ee6372a140c5f70c021fea135c2d103d202d43f586a3001600ec20a841f00d209ac14493690cd909ae034841502624d640e3420d816a07a435182d1007610542f5841b03ae083414682b10391083616881e9016a1fac005820d138217ac20d94dd03aa10541358c050d5a053c5aa81dd05022b62356c4150076107c336c38117c21df42d9426b8bd6106c0eb841516aa09ac3f28bf484d7076c56c812d0391083616881e9016a1fac4e085eb083653740ea8415090a2fd45aa81db15b2071c0e4814f0eb902d60f486a305a200ec20a841b25ee09ac05a820d29a20a44336848517ea27dc5aa81df180919b605a8dae841b02d4135800b05a207a42f5841b03aa4bdc01d820d049257841588d5d1ba6381401a865d256a239c90f82030efa19b2158c03f260508362f5841b25ba02c4862803f2bd217c429440b592e60b4420d841f016a01b413488e91e42578205ac2d1016a09ac4b9800b03d24bdc3be803b083e10541c085b318d61e5465e95db041a01dc35682491bb61ba415846ad80761ab47118dd91ca639546c588d727411ab61b5803b256a239c90f86ad1a7234fc7ce8d348d5b1ba43568d671c5502d600582d10076105420f89b1016a16b63be8382816b002c16881e912e609ac4c9877d25ee0dac01d85f10bd617bc50780b51baa375c90385ad1a7102d62f5841b141e5374415836b14361d3c3618683143a34fc7168e2f04b64e8447388e50d5a02d47154a1d86d60d642d68d5094372e2c50d8e231a7e3d7c70f4a1b84b206c46a392d11a85283e351803b258636e46d38db50fd24b424c9c41b083e013c2c793490c6e48ec00c814f24021dcc1df426b92e60b440f492f70d461054135899306ee4a8429081c893ff06b493949938836107c036826911d243142db826484d7002c0f492f70d46264c312826a93271054168841b090a264a356c7990f2a1ab24dfcdb909a636ea4b9c97305fa57824b9c00b05a207a497b86a3082a106c3c9879512e612144df94d10fce27de01d841f082a0b44005877d070607a43c986250b8617241bb8b55180630045f08ec5180d27862b489d58bf241f24dfc41b12e610842f589bf062a040c05849bf81a6075a4b9c2d103d208c44b9842108360c54351803b052210544cb9359025607224cbc415038d264e00587930f2a1f9a4b9c0150f2e1e640f7823312e6194a4bcc3210fcd25ce3ca91c891d323a41df823e92c71fa46d3495d829e01047d648d7a4463e723f5c03b11ae1fac6ea48d7807609641298dce919b0f24a9b48cb808219a2426ce611c4a36844188d8c8fd709641278dec8fd336c41ac8dc48e9f394c1ac8e228db71b1c53e46c39c3e0d6472041e980161e140f4468b808201ac0a7819d0b7605d2336c03b1c02374c1ac8e168b6700ec2d98dd51bc60d6c6c045b3a4ca0d641ae8d8689f3199c36b43918076374c6ae82b31c1907a60f48e0885031d740e441e9802a00ec6ee82d11c4e002c3cc879708361e5420f84f91a96095c01885b3051a37d402c81e905020e4473783bd072602644dc8bf31092487c9a68e6d0cda194c34b86e31cd519b63c98bf10076377401886550cde491c3638e68872337d401d8ddd0062389c12b84c11b4606a41c88769011e39b20f4c00b05a213e42d98df500760a347138ddd1a96095c20d841f0a7239bc0f484c11b460eec99a41e985a2389c00584f90b6637d401d8ddd1a96095c14685391cde1e5460490630f321e548e781e88b6717ac20d81d50b6616c448a45b380ee07bc71382811a9619b42d942818076))) (q (ReplayFast.packedGroup 6 0x7cc0f6810d050a0cbc22e83dd1b4e36a4126889d1a6d043608583ed021a191c31f865103e626d422e83dd067236ba086c3ed02160014172810d052a0f1c0f881f3065e0a146d58daf1b5a26f4214844b27ce221443d880f03da3f240e0843d1ed60d4c4db410d9ab23c3c69d832e800b042c326863f03da032400281cf021a351c8ec8437065e1b5c364410d821a073c0858227a35a006c0108108821b073c002810d0216006c010845f0212506495385eb0bf646f421280c923b2478c113822994de4ddc4fe4227844e2ad45058aaf089615542fb8f38844f07bc0f9844d08de22148bc955f0f71073e002810d021620dc0e7950f0c9a18fc0f686d706720fbc82d41cfab021174002863f03de07c40f681cf0d920c44aa691d2839f4d940868005039e1174326863f0dae1e54aac87a72379073e22e81ed20b6073c1829444839f3cdc1598f3e800b34c44d983ef08be00140f7810d1fc207b47e58db11a62042c326863f03e60e341de83bb237a073c41e86f720de40242608ff3066a10e436b89be839f00d492387d10cc640343b59012800b07b40868fcb006a07bc7f08db11a6226cc32686470c7e19440f9838d05ca117494f83dd077a0014424921f0402491c80786630f52404a002d06f0452089c8048685000a130480684f51d550436698864d0c7e07cc0f683c7021a26cc36d81cf08ba187c4ef86d71126276421f924891270f5c4be461f8c9a18fc19089130909073e36d8d31021a26cc1e3864d0c7e07bc0f9938508be27a41de83bb12fa05dc0e789df0c3e2764449891388721b5a449c1f303de0ef40f881ed2b42108c3b489628c3f07cc0f684330c3e1da41c141cf8e82275c0f783d713b2397c4f981cf13d613b477589f08db734c408689b3078e042c0f78013003607b41c6897d0db602ac4f1828d01163acc7528ea7040220f437b906f1d5e4e1448946db878e07bc0f99527021a34c44d986db112626fe4eb84cb1366193432381ef03da0e343ad86b113e61bc437290471fae3fb4820865f0d0a26fc3544893878e0c8435895748db71d044be83c7021607bc0f881f313be0f5c4ec8e5f0d621d7c4f9957513d20cd4775845d13e21e4c21f8422839f18043a0875f1cba27a449587fd2a7e537a086c3c71a6207bc0f9838d08be0ef41dd8d4f03da043406680c90216004c0f8801b03e6352c2118445039e02ac2608d7711260acc7528d5101161b6a6a8c6c71349224e1e381ef03da3f547f58eb320de212490f934d20921e04917903f09ae27020e7c1f11a9607cc0e784228d933ff4251c2b31f91073e26580c9021607bc00d81ed0042111421e84371aa212a40e78d771aba0acc7e38f371f9a3ea46af86c91126128a6afc9a514560f5c5334d5d83de006c0f680211faa3cfc7f5901f1f52224c8474d51802600948ca4d4f88be193431f8d4b0dae044622291bc821b0444086810b0c9a18fc0f881f31a96108c22286d70026006c0f68d5105663a946a780029aa3004c00d8eb3206a353e28180aa9a97193431f81ed0f26369c36b82b31b81351e06481c89a6b117419a4d319a6234d26a1c4551a7b10dc8de4d35821634d4a87810b1a7134ee22a847f237934e612483389a6b3fcc142c1ef1fbe07b47e481ef249a09341428ea89a63092408581ef0026006c0f680a9298932a60f781ed23de3f7a604c33d2b15300e24691ac86ef08bc91e4315862a0ddc1874bed818a2cc25f5c315291e12323f1c4590c165374add93cf0f2610e493f87e32ab612241618d6e97171b54a0e4ad98c16204a55cc463254d2a9625b85468d7b0a9c35e4a998d560a32547c4630206074253ec6ed2a0529ce231899294d7160c0ad906494bb115c1909174946710dc0e48a33038d295e0eb94dd072529462fe884a893b0fdc24e4a4d803e00643a74a39a95a00448504a33ab7623a49e747a386aa1e8a50ec42b1cee11d215ec44502e20af22c2d2410b09286e14f830f237614ec16c4a0f896e16824ffc6bf0e1927de3058890930b261444249bf91ce239490f86f7248e000494d49938c164a9c00a81d48f9b1afc97a42398c121f3411c87ce85ab00c4126805927724a6a162c2c505aa108a486c68f03da193448691ad0ddd25ce0408968921b0a0c034830501f20ccc19b8435251923a605d80470029237e0eb88d7881e0722465c433256122be22f875b1cbe184491680d323591ad63058445038e07249c692a703aa02ec00a42398d2a47b435a823891431d6c9f4487780ea4842426d03b1e86045475c484b8bea1862415c5690bfa168220fc41f0f26105401d83810e7d204e2b186268ff710e49d8407f8d320bfc6ab8240802b005403f47eb802a34c215dc01505751fa600a939e8e9f00549374735802a52f2361c01528b51ab600a91848d1300548cd467b802a19ea336c015284d19a600a86888ca70054a0445b3802a509229cc0150e6914c600a944a89df0054298448d802a43521eec0151e110ee600a9452872700549f64377802a4e8a1b5c01527f90b4600a938a856300548ff4299802a212a135c015233d099600a928484730054246422d802a194a014c0150051083634280590cba095c018820d253608b404a83cd211a0612116c65d11410836342865d04ae24320f4c059017213a208bc14f0b62548422f937103fe02d61f4923c8137) (q (ReplayFast.packedGroup 6 0x3fda111c1bf0ed606f42bc813308aa09240f78013003607b480290011f921dd43c3866320060a2c7fd870b01561c9426588ff27c906fe0de83911a6e4c9c0df8d5f13e228ac7f983ef148a0a1419e9537110a26fc50482951b56565a0dfc1bd0722073c3c781bf133e28941eb95950722073c512899f07ae27ac69b8a3f067a26fc50182852a6e36ac1d641bfa64e06f469b85f7037e088c4be84a52b52248c447952f08962a2a252c1ed01d2128e2518f0e850b112422589bf13f5088e1eb864d0c7e07bc0f686d7044655d414583ef014e0a1436480e91e1d0a164ee89e32a6e1564aa042239fe61e1c80241bfa64e06f44ec8913050a3ff20dec1330722073c69b81e7264e06fc0de898703be28920dfc9a503be2a9a0dec1e70f3606f40df41e79a86076c0ef8968837f193431f81ed0dae06fc4be8d5113f106fe326863f0dae077c1eb88dd21b106f63c781ef03ce07b41e383ef1266077c4f58935147e112419e89bf140611c414a8885110e21ec8bd81bd037e38546f48dd1094a1c7c38d822292671e3c0f781e703da262c4be8933133e112419e85f7137e260c14a92551cf62214443871f0e3621ec8bd81bd037e37a46e884a5044707e4111476b8722073c69e83c707de1e243b54a8b937e260a1a9c353080615ea3b5d005004a23c43b581df144a2a9c5458a3f1a8f0cf42bd476b8ed6350e49b81e1133d34f6012801302ea4c3422a459383de07cc230955c82670094099873111e104ce31f86510e7e1e0c22a81330b264c32099c64d0c7e1b5c22a9061220a03a4adc852d081e04cc95b4d3b8bee51f269cc1770b410e2621e81f303da05cc1c449bf83de07c423189be9a6f109c21489d89a6b18043dd47b78f220a5437287b68ef31de49ec4d318bee4522654c79508ce46f2559c8b308f128862258f3293f34404839835921b127a600980251af1271e0f781ed20f656dc86d448b8bee51ea1c8c4590721121690b8d32872334f420a848b090a0fb41fb83c713d21ea469e87930f2a193431f87870dae27e46d789b713a2274c4d989cb12f626e4217956d0722077430086c7138e032449e87bd0b2226d2242cd3d082a12124fcc1ef03da38246e9824f1bd527a669e841507e612124e0c6c7136526fe081830e933307b483d4963a0d23b6412690b2923f193431f86d71ff9244e326863f0dad237655386c713d5224e0f881f3086a108a42bc459087246f241bc3c9103b0cf42b6480f835a3a523d4c1cf0026009497485c902e90c460f7801b004a07cca93819c839f073c1888013004a1ea42e48175101e4c344b7480f802600942e48175038e11042e1880f13b2279476289e8901f1b1c986894912be49844b247b9923e248c42b888f28be101423847718fb21dc23d4c1cf126e17243b5c013004a23720e7c7a7039e042c0f78013003607b43c485cd0f0a02ac1468ebd12f6076c4de41cf8f4e042c0f78013003600940f687890b9217343c2817501561dac14689bd136e27044bd83d70116073a3d3c60b0b86004c01286510b92189c0ba91950aee071c20a85170be51dc600d80250c162aca3b5d5c12a023fa41268fd28db707bc0f991928c3f118c19a4507930a4952282c449089627ea22ac1ef0026006c0f693572ae90f160f781f314410ef63ec8a6286b707bc0f9845f03321d7c1e243538306465c24d43118b92009447841cf9d6e1e0c7554121811606ea086c3cb07aa28d2002c013003600840e783110e321d3c22f835308aa01f4002835b021a048440e91e513b227e414a88e3022228aa086c10d039e0d4c22f81f303de0ef422a810b0026006c05585570a0e55d42828ff88a0f27641908a17085245bc3ad8a2e86b707bc0f880f3235a03dc4fc957f06310d4e0e781ef03e6117c1de8773021600140e7831108aa04341a9861f1ac6141caba845f022205dc03e81ef03e20cd4aac957f0b960c640798121103e09bc1ad89990e4226921adc1b506b606e2088c7930221187e0e786da86a70d4c22ac1cf021a042c0f681ef050e0a340f98455066a117430f445583de07cc22a861f8eee0ef2188c45f062207bc0e781f30eda0ef21a9c10b0026006c0554311a002042c6e28d430622111469a91bc8623008400981cf0036042c0028f170e9e37146a19013066a07b47ec8dc50c9a18fc0f881f308ba108c36b81c120923dc41ab89d9050b1b1c51541cf87de04360858005021a073c4d983ed1a720a120e7c9b3039e0c446d88ff31a860ce2188c9b303de006c0f694d329890436002831106a635640868d4313790436002810d06a63c44188810b08d23c3c197845d1ab2004c0f8801b00421daa1a9c311021a042c323863f03de004c0f8801b0ca207cc0f6802106a636c47e58ff31a860cbc22e83dd077a1a240e089b71eda0d748098769202d0d4e0858311021a0d4c4de861f1b5e004c0f8801b0042117c3b5c68912f60f5c4db46db83de07cc9eb461f86720d4e0f7801303e607b422a843709120ef41dd91bd2146369c6d4800b1a6e132c10687711b790c46086810b03de004c0f981ed06220ce422a8437077646f485194c51b610c466548ff2839f07bc0f68f0b1e1a092c788410d800a043408583ed06723c3a086c10d038210f40e789b703da1e0c3c48f74839f042c1f683390509043608583ed0c8e18fc0f7801b0ca2) (ReplayFast.packedGroup 6 0x57ea480c1e92086093c32e89011ee524266bb8fdb03d2410c12785ab0cba3dcc4849053120324049e2490983d2410c33a858d26921484272903b205e02b448743c39ee600e4801804509fa4bc413f87ed218a02bc1e189c320a63d0c7d080531e324f1405b89088b5735dc7ed900303d2410c26d8eb9008a09fc6bd44db899607a4821824f043e400c02c84d709be40bc81d85ab001e003402593991e32356441e86f704560b948fa84da9ab3080428f80088b57147c00485ab0566148478c45ab8a3e00240f49043049e3dcc01c8dcb0fa220f437b822b05ca359c34b86f3259e18e42d58d589af7132c05785b71af301bc81d84d3205d35de80180510cf209cc10c94cd04352576342867f1fde413c03d82671bb52366487903a905b0964416469da5ee3fba335c701207513fe2c691fc898b3d0c262902f0cd613fc46c868d8a7a413a0f4c78520ad046e0348131050641fa056c0ad1e3214946b240ad81e6371c6e480ad1d72137c08d86ff03d102b68018069026213f40229003015a09fc80a92f121424d648298fa110623dca033c68d00ce2574424889f25361a7493d4d7384ba3ae26b7cd6f202935c627985031c2640ba6b7c2591fb64f440048d699f56359e37d904e9acb1c040044d6184b23f6a6afc8e91ee51d563aa8349077d130626093d89abb11143d84d59a69214542c385f2920700cc4814d53802200340ce4d4f80864c1a6a5c43122fa1e82545c45d083a0d2418a406380c62a2a329c3e90ca5107e3cb841e858b00ec162449d88ae127204dc03b01351f1e34a87c684c309741304d4389b2367a69ec3cd2ad9276621f89d88b271d6c2c946b58082428a088c1110d6929360088a4c88330fa485f426d84da354a1dcc419077122863ec88a0981b00ec6ef4bd38076378256fc03b1ba92a7e01d8dd2952b00ec6f34355885a0d52432d4dd10c902e602c80b89517094c9e0465388ba194a529c44b27651fa621e87e887e3109c1f8439b884e0e6a50fc603268528462299186860300ec18044218c2242f21dcc4210771280e22291b90daa03c40bd9279280127ee3e9840c862f116c3ed8316915f17dc2fa8c0d13a222bc56f80e923024f6c5fe8b5d261a44145f281df02e2103c14c923518290a669888299235922be2fa85f7181a27442ae88af17fa10dc22c92e923c62d7452b80c901be077430786110562303c60a861d26d6233c079917926e60df45f848af8bee2d742fb85f5181a042c0f089fb182a280446d888f08ee45841eb8bf1115e2f92500c55d03c218724fdc9fb17a65014abb8be493f7184c23487b30fce0aaca1548b5889617442ea854503c622d41fe94128fab2a7c30c42398faa08e24c7c1e712aa263c52f49f983e207cc3ca845b084527c63c9959a93d34b0444349d788ca108a24fc441093d20760bb881c92e71b9c82847c58606119c23189d686070c0c828845912e6103c23385ad8fce1ea43c481ed03e616b2181c3030f8a55fa4f1c3f50f510c0e802864d0c8e0c0c37949d983e607b492449d78dc6282a4b9c40f12e526660f789992172093c87e498ba64e175a449c8930721261e32686471c8525ce88285d7908e215c08689550222119c4ba845f129e118c4a2931f02b64764064844512d2191449488670bae1afc3d887190e6608944a445d78c8a24a48f2935b075b45a449f41bd8aba50ea086c11108be211c1d68111037a285c086892908c6119c4fe857d14dd06f63998972821b219c42b8847075a297c4b98719146a0cf41a7931f02b604448b489df085a0d8c08689bd037a175c8ad41bd908e042c8b489730222187c0de4973875a211c088885714be11143d885d78d7e1574231846713150eb642b810b03ce0eb2112c3c9067a08921d6c3ad0216215c4b98111108e175a3b5d1b71fdd0eb68ec80c90222211c42b810b130e10a423183ad200a53c419a43ad8222119c2318857075a1dac4eb4987888e11d44458821110a45e4231846729fe261a4cfc555089217fc79c498b94de35344fe4987955e282c4c1c5551d99175e23385d6926b51244f4410d821a285c1e78a10926711342258a0a922718243e748ff946a113c4fe485789da1ea2423c79310ad175e3ef8a5f155e0314abb8a24875b044422c84470bae0eb4537883b8aba56fa2ebc11108b211142e885f50bae1c3435f83ad0aba205c53745d78222116452983ad888a112c2ae883b0ba2175c2ec85f5075a191440b89310d7e223c386944908ea109c50f43ad8222117c085844b08d229244238a95145e1cc4213833d237211d41d689f290771574088845f089656fc52485ff1075211e23181ef0026006c0f6873328820fd43c38337015223044e9483b8aba186c46d888f22c226b23b5c4690fce20ec22f8463081e280c50589fb128a1dac300855d0c36236c447916113051dae2fa958514011c960f781ed1fda3f5c12790408d931c7c38d86348cc707c40f98dc30845139ea1c8305246d1296010941886ef0f9c1bb44558c160752142d3ab08ed088e2fb8478839f05dc98941bf839e1f9a0dec77b0efe55d2099c6c909463c52048c0130036008404883f52aea1e043a74091849207bc009801b004a07b409981bd037e115411190051fbe40047e487750f0e198c801828b1ff602ac26593a111ce239404886f71fea4bac2738f99108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400c0f49043007200243358503007900e601e803927a23f6c021904f1f563fbc01a9023002e00f40319053277e3dcc279902f0a6e019c7a183050dea18448164063806a408c00b866f20ae1e948e982ab2779010e0f49043007a1bfc01cc5032075005e00b8009008600e475c404380863fbc12481e92086372c12e825b2006405405c8fda8073005c004803d007235c4827404383d2410c12a824f1d72018c7ed403983d2410c80180391fde09541278eb927a23f6a01cd003049207a48218dcb00f602e47d58fdb04b63ae200bd003007a07a482180171fde095412782531d723f6c80a804309e6140c4178038802f07a482180171fb6096c6b48eb8802f09240f49043002e376c6b3407b83d2410c80a8d6f1ae5005e12481e92086372c00b800d00e601b403d8f431d7240bc12e9015265e02b415f807e815b4cbc10a821906d218dc31c921304820aa46ab403d807a3ae40568dcb049207a4821900304ba405412a8fef04b63f6c05c80090df6415c827811705fe249400695c3074e0eac9979190817319cc166929d042e003c006837306d2091490986410552355c11f40ad815a07a48218035204600f475c803305d102b601a902303d2410c32d92b50d5240bc04dc1e920861a1434e405183d202e4821403da00607a4821803d1fde026c81780511fb609a4341806d26d23dcc056882d202902b601e8fef04d2026c81787ed0b6e2362028d5c700862384028409b807a1a72028c13d11b100f601e8fdb00a20024031d3d12005014601e8fdb03d2410c3809003207609d42db403d83d2410c127803d11ce014201ec035204600f40f4827b2085014601a90230cb6061201cd03b121e40ba01ac035208600e475c90030236131201ac035007213f475c40398072014498c904280a3018c0288fee80c700d427b80350956018c01c80ad01363f6a056d03b0312201c37b889705ca202490f806304aa01f401887d1015a400c155870120ae0024241852502820cd20c4c035099601f40c48fdb09d213dc81d80ad109906266bb8062813707ac317406384aa00d42658039202a08348018fdb03da062404d8f1905964e24829865900c63e8447485211e8640ec29b84e5205d06263428035099600e496f88eb1eae414c8b493888137016426595fb09ee40ea028d003006a026c82784f700a240ea04dc09b205e00d427b8e12813700d4271903b0136062208bc2491bb6400a04dc03509c640ec8018051a776359201ac039009e4d8c829865900a2026c01a81171d7208047ed8031269a487c47382670ce2002437d904f04c64ad4817807b0fe1098e26b84df205e098c81d42678b1e00e2100c0390b1e47f208bc035007226c4801403580724d8c829809b0cb23fbc2c791fd1fb600d4031820d1f42099c75c40358072163c8fe8fdb1fde026c028936320a600d475c84d7006240bc9a68117107a3e8437b84c2806b3fbc01c858f23fa3f6c801804f0ce2002404d805104ce3e842618849243e080401a8f19026e02c2133c04f269218fc0a7806b257600a201ac0390b1e47f47ed9003009e19c4004809b00a24d8c8298201006a3c6405585211af100d613a81371fb63c6401a934c83d709cc801409ba02a01963c4905680a300e4124809b202a01447ed825b049e3ae41368fee80a319e4317403983d2410c028901500ca00e404dc24904ba09641298eb91fb6353c7f74039807240bc032809b1f42099c0289015200607a48218f7303d6414c96688311d723fbc0228fab27a6413c09e8e1283d7019401c902f00a240540f490431ee64bc42c68eb923fa135c33b883f1fb5019601c902f00ca014480a81e920863dcc26584fd1d72097433b92df11d63d5c829877d20ad026e028901503d2410c133809b1ac207aa133c1e92086197432c8fdb09fe414a0f5c039205e014480a81e920863dcc04d8fdb1f3a210c96f81eb20a64bc475c84d70ced07ae028901503d2410c7b9809b1fb63e7490f88e7007240bc0329003259a3d5c75c84d3008a428409e903a813700e48178051202a400c0f490431ee64b3475c8275218900e60289015200607a48218f7309ca00e47ed809b23fa3fbc2c690531062052e13c8fa0807313940289015200607a48218f73007209640a58eb9008a4bc482981eb1f4220c40d18fef011e1a7c134930e83d74284263813d0d2e40ec0c4c6ff209d052e0328051202a07a4821814b1fde136c106414b89ca4bda032c051202a400c0f490431ee61a0c342867f205e3fbc82784e501364dc448a8fab05fe3f6c7d085971d7201947ce80570342052c1c6818880a3400c0f4904300a202e6341895d205d01468018dcb01723fbc13381eb1fb6014433c932f01360c0410c902f00e60afc7a1807f80fe1a320f5d00301723fbc13383c31d7207a4821825b03d50f0e02284fd260d07ae0f5878320a507ae80180b91fde099c0f490431ee64f1441e933f03d60f0c75c80451af50f0e265826709ae40bc8f49353122a4ce47d041eb9ee64f1490f88e703d2422482140b983d2410c7b981eb1aee3f6c12785ab07863ae402c80b9001e00340258f190f06414c9e2883d10861bdc96f822b09d24dbc172810b02123d0a05cc1eb1aee3f6c0f49043049e16ac1e18eb900b2371c6e489091e32240482986750b1a4d2427284f7205e40ec29a85370172) (q (ReplayFast.packedGroup 6 0x7cc0f681bf087a0fd41c181ef03da1dfca59418988fa45a4198414b9d96430c845824d1ddd046e0f781ed219a42bc1268f02822f07bc0f690d12162093478340b99aea52348338255215502b6363925e8133114c41d4095888246f203dc55d2b79018e2fb880d0305016621d8ec0807b175c031805914ce01ec3ca809508ca00f400981f10036008434491bd145610942208099154e15740f08005148a11241e4954108e1026603d8795012a11940f880210036004c34487a8812b089c03dd16900c6175c02c8a67007a46d45338ab522de076c4d2405980c6175c326864703de01ec4e880ad156a026419984570dde1b8c21b8059012902662eb8063015a2ad403d89d1086a0c74504845900b2026203dc07b015b10dc4fc407b8bae00f40318083154e0c84056843700f502b60ee89a481071f944e787a880f72ad4326864714121bc437283030cc50196079880080c745a4031803d0bae0cd4032807b015a277c3638082815b0b9400981f10036008404186c70f4e25f40ed87c51b9a1a22041c63f0c9a1b5c73f80830f4d02a623289128107004c0f8801b0042118c344407b80ca018c19a85d70c7e193436b803d010217dc2ae808308560784002904d0d8e01ea041c9df08621b1c92f95590dc629ba032c06306720cd42eb863f0c9a1b5c01e806512f21e5423291bd084a020c4ef8a5f0d8e17dc2ae8d3324be248436c88b31d86296404dc5fd0c29020e3ca8465237a10942c9803d00f61b1c0418449147e15740f085ff23f1020e363879508ca46f40f880210036004c34481e7084a1e3c0f68fd51b7e11d450e88870bee45ec512879d06aa0d741568f6f03823c5203dc9eb13ba17dc0f0899e80cf24744918869111e44da032c0630672004c00d80210f520fd43be874e80c710dc22c91bd0bd6018c252405989060162031c5d70c7e193418e86d708b207bc4fc91bd0bd6018c03280670d8e27cca7d83050dc601fa033cc0d1bee092c71440658bd60c7419089d3136653ec36383050fed018e2eb863f0c9a0c7436b83210906018c4e08e7e80a31b1c8ac403d807a01444aa847b08fe120c03380591279018e0f78013003637fc54a824d0152355202cc1ef002646f42f58dff152a075412690a31aa9014601e83c70bae0144224844b089a253c4a28975235a4c4c30883050762020a028c96f085611c4443917b12de45a449f86c71a6656a44b485f912be50343d4403d8bae25bc031895500ca24f403d803d00b2026c02886c70759026e2268ca912e901660f981ed07020e0c38c817312be17e402c8f1b088e4a1c4ba403d92de25540f981ed015a0e041c1817302b61c644af898f126e17e43b8947d12ea247422688bb1cf646941e8803c80f7018c4aa801303e2006c010840f082a1a2404d807a815b255404dc7a903cd01ee0f884150042103c00d80130bae018c2208689129225bc49f86c70c7e193436b8955201e0f5c49b406580c6092419c844100c6092419b895500ca118c8de8adf07b624da032c06304920cdc4aa833900ca01ec12680130036118c8de80a91a7d01ee323863f03de19440f98ded08c60f72032c1ef03e607b41ea83cf049625244a783830db61dbc25940638bae018c240847d00ca2524033893d00f60c744a280990fb625d204cc64d0c8e07bc3d986f10dca02568de807f97a638ac1258df880f725bc326863f0dae24fc36381f7181a46f2033c5d712de1934323863f06420c9c4a286d7127e1b1c4fc91bd1c7e25d2032c47d0902175c4b7864d0c8e18fc0f7801303e2006c01080650dae24fc36389f90d5a25d46068e291bee092c49e83211c7e2512032c47d09021934323801303e2006c0108327063a25143ed89750de21b940328e2b0d5901964a2893d03e607b41c0864d0c8e1ecc37286f100ca08841258251129e3b2435a83c480cb07bc00981f1003600846fc86ac80c7544c2eb896f0f1e193431f81ed129210bc031893d06420c9c4a286d7127e0a5436387a912d234cc8908e7d215e245c1a8917910f6191422789752a12253a031c94903de07b403190c32116093c12681f7223a3bbc49f890d0eee0c7489287cb128a1b944ba4063849207bc009801b03da02a47654059885611d4443917b03e607b42fc81832292252438c83f5087a0e0a02bc44105c101463d489690bee2872021c46313e100f64a7835b12c900e60838105005219b4ad940359eae488c9a6401783da00a4152826525da090a004c035204607a482180090996133c26c84dd205e40ec75c801720064bdc04c876a802f07a482180352046002426e8eb909b240ec267902f002e3f6c04c9002802f019480a8009099600d481181e92086136481d84cf205e026c26e8eb900de400c97b813d1fde4d647b98f9d107a1bdc979814a801300d481181e92086002475c8033002e09ec404401783d200d4004803d0086142481d90231d7200cc00b90431a923d0c03a805100b23fbc34f803880a307a401e80350012010c2848eb900a24054811904304c23e842d88033002e40ec6a48f43012a57ec0d78f190622357a028c1e9006a0024021903b20463ae401990431e9e07a401a900300a2408c00b90972085010e01a9023002e07a4821865b008640bc34191dd00123ae401a9023006607a49c09042808713ac01e403980ae47ec2d88fa08013) (ReplayFast.packedGroup 6 0xebc4d7838915090ebe23391ad2626091ca6e8853019e424c87743ad8892182c23485cd092611c41e883c9135e26248b487d92626025419a84c121dd0eae07980f7157228321d3c6070607124c24a8302872f125c24984950712229c43788bd0a824a8c2d0439391fa1c9a1c8c44122ce03740e380ed04950e3e248849703061c8493143898922124c04584e0870b182c2e4879323b24c7c9c687df09da05d48ad851d04d10dce0458491092604a427088a9103d0dae86581c686d306041f8435b8882459c1a8c24f038d0cae0ad816320ca28b2193c34129310c96226889b11620c42156c2ad117e1682189c8bf1172160a188c607092612543719562860753fc371859a860328c49d48a4a85e74c9c4ab42e9852e25820ddc08907b206ea168c22f07de11742d382f306310b3607b844b0aaa07842ff88b51e7211e41fe91d1119d0b2e04881d8857f1874412938684a3447477f825121910aee1a08384856314541d7923a855f02642ea857e855b125424b88268553060c4ea89210bb622cc4254299a00e40342679008850708a479780c684f70c6c06842738c1607b40ea426d861602ec7a2426b885211c2134c9530be5099e782912304a2433a132cbed1975098e081831284c352846ae412b9136155c8e240398256534a002c0050071096e0028298849f0014474424b800a29ca122c005132508e60028238848700146014241800a295a116c005146508a6002875c844f001424c4015800a005210ac0050fd5083600282ba840300143f441f3800a1cd20f8c00527d507be002867a83db001433641eb800a19a20dfc0050ca504de00285b28237001429c410d800a14c204ac00509dd0246002848c81070014a364057800a0e4a028c00506d500f600282d0805300141584025800a09aa00dc0050459004e014800580261e2401e81ef000a07b44e287850027001401e89990f16271a002c03d03e207b4009849f012a262c0028057003600f4326863f0122299c4ef86d72805006e30980570fce00f44df864d0c8e006c01293130b26067437980218eb250e2009c01301060012009c005131602548b4805713be04344fe829514ce10c43c7803d0c9a18fc00981f10036008408d879508ce164c3448051146a285c36b833d0d8e34cc70592568237015c4aa810d0451045e229918a821b015c5338955007a07bc00981f1004a118c1878beb01e61b649554095800a025401e81ef03e607b43d489e3087a0e0c3c08288812b015c52f8083807a45a40484057807a45a41c840518a0a23fa002c03d00a2045c4de8083127a36bc00284470892025402b4005800a45a44d94005822e26f4041893d00a204344e8842b08ea221401e8dad03da3f246d582ab000a21ec157891e800b020c49e8051000a26e401e81ef1fbe40141cb838f00121dd47f94083822e26f4028803d03e207b44df8083136a112c24f89b3052a54bc6d58dad110e45ec4c589d1220a03a421e84a32a7a26da08bc03d08b2224c0288dae810700f40f881ed0852127c4d94057800a26e2028c057137a01443d4843d12f6076c882893c80af020c028c9cb00ae01444de40579396015c49e81dd12f5015e01e805701d60e4202bc03d03e207b49a7839080a3077c4bd403d807a1934323863f03de07b402b8325065a0cac37981eb026e01440df80b9022e1b5c359811b0dfa1584327800280a307ac3268647007a015c19286f306560cb431f89b3136a1b9c42386d700a2274209bc05708b200f409e80570656211c09b863f0c9a1b5c29585e90cc907ae3268647007a015c19286f306560cb431f8483090211f442386d7040207ac09e8137237a18fc32686d712b108064e889b3136a1b1c3738e73237907ae0f781ed0f0a3af20dfc84700ad01fe363818880af015c0df80571952110402b864d0c7e1b5c01e8013004a01fc8d641bf807a1f4c4c341898aa617dc92f407f826a04b40e291950b1e56e202bc03d00fe06fc226916900ae25f40f5818918ce4c9c6a841eb83d600f202bc1bf00ae00f40ef81eb0311015e03f86e3037e01fcabf805710ae1ea421e85ad20a1015e226803d29fe45bc4978931085210ac21388b3111e11dc1e3820118ce459435f85f500ae27948da8d370e620e22100caa713b228920dfc07f2afe00f437181bf125a23d40f58a5f0aa61c1435f805713be1b1c53384451aba03a449a41eba3b61ea20dfc57d03d627f20c4c03d22d201fcabf86e3264e193431f86d70fce23748ac407f80fe29bcabf803d135a07ac50586e7037e0624100842913e506fe01e957f14de07ac50586e703be2abc3d48169087a0cc40e48137037d080601e957f14de07ac50586e7126611d444688b320a2080442b87a9087a16b2100caaf03d3154c30e4189aafe00f4194872513a501feabf803d00fe07ac505407f94de55fc01e86470c7e0b9437381e90662274c359807f040204f409884f50312452c8a885371ec90626abf89d314de0cc403f8787031238ac04a420183de07b408b8787210e3bb412690c080ff07bc0f883c7079e0f5403f8a49145e10eca8e41e98dce29bc22586a32afe00f419482830d6227cc541854f22c623ec447952f037e2abc0ef89ac837f215c0df8ab50c9a18fc0f489f283d707bc0f88103282107a636b805083cf0a5498b405783e207b40738056837f))) (q (ReplayFast.packedGroup 6 0x456c1f5881905860ccc211815101210ba608f81a10926125c2fe85a10ffa234c45f917b062207740ef839705e6460417443978bfa0e5c52a8a6912ae50342fb8a190c2a10bc2a587a10d7e441407481cf081e3c040eb43978bfa440c2fb83dc86d715544b04313839e46b2188c1a10bfa124c24b85a10ffa234c0f44301aa5e11dc8b0844d07ae0c020d0c11f04722a340d08ab1047246b4308819f14c20c440ed81cf12d50c4611c861108ce09042228aa9088227b4a068a27033e29841eb931302ee125c24986c708ee352c44285d12b4d0c0e01481c4855b1f9c04041a1847250345138d3d1482117c0d0896b261a05c40b681cf03a2075c9b981ed0bd20a0a0e7c0ff0605068611c940d144e06845308d3d1482117c1eb844d22d227b43028497092612540ed93e7110a21bc45e85a102ee07440798a1f0b9629ea0d0c23923c64ba48c080df12d600a40d088c30ffe0c420d0c6050472125c24985a10b3e05dc0c0874126be290403983ed0781067e21b84590481047e0e7836b023e08e40cf8aa9034225ac882843d1d8a289a0d0c239033e2aa42fc86050af2165c24884970926068418981db14c24ba40ad8583116e0f1423d85ce834315e42cb82390922125c12380c5078a289c45b81630b05067e22291d90a4a47b43be87b0823f0dac0e7811f0b2e15e40d086050f2208e42488497033e10d41568aa90bf20e5a156c5970af210d424884931de2111498f938d26da3b8c0d38ea100f2053c0868174833f165c11c85790b9e0684248849309e6067c2fc8aa9055a3edc222931f257646fc23fc1ed27910ab62cb8239088a12442e7849309e605dc0c08a4108be072421a81d1034e01a4885889d21b9067e30287910922125c24983c5055a22dc2c1819f2031068611c8491092638cc0d08d40886b08e4248849320323ab40d0c4f30b9d047e11c836b039e06842fc8aa90472124c24a932712d6020421a81a5023e044c9be4435847212440628789144e1f8480383d714c1068630285790b2e068412383138922125c24981a503560c4c2d041a18c0a1e442488497078a0ab445b81a086d7073c2bc859704721244249843506d638cc2e784f308fe35021b5c5790b2e08e41b585ce88ff1204123436b839e10d41b585f509ca11fa0d0c1a10b0512062fa8491092e124c0d281ab062620aa23fc49308f6101c27d8e4b0dfe395c2b787890362388223dc4e509fa351221ac5f50c0a1e442488497092a0f1415688b70b06067c7ac436b8bea073c30287910922125c1b58435072f0f1415688b7072d10d62bc85970472124424984351c6e38cc27585ce886b15e42cb8239092610d423f8e46886b13dc2bc85970472173a1b5c1cf0bea18142bc85970c2e233c1e28247847212442498db708fe36ca0e7c1cf04720dac1238ab103ba077c21a4309939e0c221b5c23906d62ac48d6931300e208e42108aa90bf20e3c0868a2686d7073c0ee81df06d610d64bb918114e10e5e0cf858286d717d40ef85fd0922125c249931302ee20ac45f87fd1172234c2c1861502b61f6c23d41cf86d6073c1cb8239156217f42fc849709260e3c21a8a5114621d0446788bd0b4205dc0c08a4b08be0fa49a2447f89ca173a23ec8ad0a810e5e1cb824688f715549868956848f091c36c93d90e82125c24984950c06167c46187ff26ca152221ac49709262ab48f38a50872f1f6c2fc838f0922125c1cb858311722344528823908f6289a1cbc5f9071e1e3c11c84970926125421a8a19144e10ac2fe884b1eb2233c46d8407117a223c1cb443588f617f421a884a88f710f411c80c5220a25aa21ac4970926125446788db117a21f444785a1080e0ffc0bb8181034611cc20c8a36839f08e424b849315522adc2fe884b119e22f40e785a0874308841d0436b8922125c22284350bfa17d4744836a886b08e45588421a6260fc68ec931f049e46b211cc22d04710e261798a68847308e41c48990878b125c24a87910c0a21f21c4c421047217345278491092e10d41f888bf118622e445585830bf229a417983c507110fc62e1823914b611ec5388605092e124c2d081770302182c1f8447b886a10842e1823914b6124424b849308ce4c4c088817714d217e42c188b7117a180c2d04435884208e40ad816320ca2862210c239045a172452a43f1a42a28da1eed18112e10f1611c85cd0aa2293a1e1c51100350ab624b849305590eb61d68ab6876346b40c58420860703ec014930c84730c0c11c43ad94fe153c1d34303892e0c0c9869327220a056c4d3843d131217244ea899a860717241d585c30b9a0eb453a8a89152e18142a78302875b158c2e193c3070a1e241d68aa10bf20ebe882838f087a288a1d6c60b0b9a1244249859701d24c3488292bb11be103c12280ff009e0104908910b1de206c480c43ab8c121f6440943978b42068c23942398b9a08e44ad89390a9e0e9c4bb88a112a2182c24b8493092a119c1de87d90f9e0b9c4b386d90e82180c0c0853f26f61692192c7df27a908e619285cd0aae124c3058239072e22844c681db0fb20ef41d7903c872f26bc5258a85270a117c5518603072d08e630585570756119ca6e838d0762222c1d684250856109c11c810d14590ec62ab88ab0fb20ec21d5c5cd135e2a140ed808b07a20eac40043b18c16173424986270b86) (q (ReplayFast.packedGroup 6 0x1e4424b8495048e0a6c7ac91810bee186446a88ab08f6056c11c8491092636cc6db858f09ca25847958a74853707748c0860f08b253740cf8961042a04344a54247848e085414d81df03ba28648ed89568537091c10a85f702e6180424884930c3223544558e4f143210f488289571e5617145274247853629540ef8246853716fc0b942478bee125c24a87910c023d641ff861911a245ec3cf88db111e101c74786330c6218b41888a79120a1c9a0b9c6010f2217dc2488497092612544ce817312ce07747ac861911aa22ac7958a770536288ca068246853708542e58a8882e746048828a5b087a077c1888a22825b047c0b9899d15420704011829b12ce0774300812d1512545c11c429b823e05cc9938aa0825b0a5c0968a5a82e705cc20081730382008c2498e19270a03cc523845111ed05ce01181c102e629a44d386010f660a6c54885bd07590a6e0ef832b047105ce01181c10c02111498f815b053611f42518239220a0dac23e81732b5a155424044a388fa3a02240c44d1296126c49c447d83c2077c99389388713013c9b186711ab90dce35f849e853747644c8931f004607041c481dd0192056c300855d04720dcc52a85bd149d08e624884970bea37bc42541c18046047c11c8a9d0382268411c829b14c211ce21b838f8c1e386422c81d5038e093c8f1429b84720e3c55481db053625ac30782cf140a10ac283438f8472100453081db264e25aa14dc23907a24e1452041c184722a740e0838f134208e41e3829b144e25b453083d1064e290214dc23907ae0f341ec8a61148227343f0829b01020cb44b5438f84722a744d08239155212040e083c7047203142df857112d62a342fc918114c211341e883db2aae29044e689ed0ebe0d0419480e72362361410986b7000e08dc00d41738ad61cf4808817327b614942ca41c18472183c1c7815b0382298420084591552067c4d081d5151a05dc24c8833036d07060e091d9089a0e3c0ad823908e50706226838f02b608e40e08473955210ac2398887117211f424cc491092e17e42c141c1871e070424c8525093f456c3be8d5c893312449b69006891b14946ae438f847216fc546931f155217e41c79065144d11ee30784910926386422c934101760754106804b0b6240620c5c5b90b7a062a200c60f1c3211648ec931f049e07521eec0d700790f162338765292d0ebe9c78302832f206c8f14023823e08e401183dd032e0f141d78a9d062e29821d7c3af14b60c263ed8308875f1d642fb83ae878b2a8418b8a68832f08e40cb8aa915421d641e2855d1402233c4378400878b1d644b88239155250e418991ad0db22a4407985ff0bea0f121d7d439235a1b6407985ff0789065e11c847b032e2a744b58759085608e49899439033216448d686d913422904a218a0501e60f4492a888510b60bc414a916913d9065e2fb83af0eb250e436c819722d24e144a0893912a21b1c0ef90f6832f10ac989831302d2065c086848d042a01fc4f3448d885601fc4ed43af92ce0c4c1d78a8888f712342fb847b08561e3c24b84951402236c4478475080e17fc7ac448d88f608e454e80c50903289c11c821508fb16fc546447b847207840ed89a0880350e436c8493092a17fc29f43dd823e2a8c0118ab70b7e08e455885f70922125c54b84010e4228c41ee891d117629aa21ac573032205ac972440d9166088a200ca9704722ac42fb8491092e160445d891d07bb08e45588d3322d227d2011c40d0fa60f7455185bf152e08e455885f50922125c0118400881b111411c8491092e4d84206871905822ac45518a970bea160445c88d1080229c495d938d0419100611c8ab114024c9c4bb43dd8fc21f4c53843c5892612542a4855315550e9e07f80fb00250c06231809103a108562fc838e8047008c468411f8472047c4d082150bea17dc4cd89a7088a27ec3988297135e46e44c8897f089a4c9c49c81e11d9d085611c89a10926125c10a8741155a1ff446985fd0c2a08e42a989a0842b08544d7931302ee119c11c89a10bfa125c24984950b42230c3ff86112872075c36c80f30a910bce174845f03a2075c0c785e904520a0c18142e981fe4dca10ac239134217f411c89a1092612543718553155614fa0d0c497092a186410a88cf08020ffc43e412d8aa60e9a08fc597034217f4174811f030204b41e283dd02ee124c1798a3d2626117c54b81d1089a03cc47b42f383be060421a81770602074417981cf072e25c2180c1df0302103c22f8a47264e0c042064435a81a05dc5168a1305e64b9a1eec1df0922125c24a878f0bee10ac7ac8215048e36cc0d1858f1af90f160bb8a55146e4c4c22f8a7103a21e441798a690bee0f140ee81cf12ad0f162488497092612547ac8db31b6e139443b42f3888a4c7c02b807500d20bca1cbc3d712850c06222870d0fa60c044bb940d2aee252a180c6d5128606a41eb855d0c3a235446d8821111e04a418080c927b6276a188c42707ae085624b84950faa101c2048f58825b4ba40bb83c5072e10dc0c0935f062208548f18a3d025a1f721e2c437008e07221cbc177030217f49af8493092a03cc188821512c207742aa847d0c390c460bb801900ea01cc03482f302ea28ec51e42f38922124c18881a505e50c4624884930b1e3bc2179c58f20310b0e0308459086e) (ReplayFast.packedGroup 6 0x17fc1118f3911a2236c224917b111e30ec69d84770e320f5c06a8c2e87d702a48b482cd18410f7e111837787ae4fea093c44b193900b618880b30059020e2278c08805b02a40ee85ff0aaa00b42318377188a110414f8223119e23448bc886707be341c3ca842306760164659842f23f21afca0e80f102f60c6c170815b17f207d4093405988c61e54874829f08824bec02c84230c2203c40bd94051ef20594949809105c2144c28892370da61ab403b808287bf0a7c22085ff1136480c1fd840319a647e435f80f102f65074170815b063607d401d8bf9096632cc093c3d906bd03567bc843d06820fa4796823b149a07bc0489538805b02a42aa85ff03ba320c07b8223119e2354437882106ee260c093802d01161b9c1f585450a8e49ec287889f102a03521bbc1dd05890c460548bbf016634141888d2d08ce1e542ae81db0bfe0b3464d83df0c360ddc46d84270852223c6638c5f22c212cc67443df815202cc6828bbf03b617d469083df111a12664598a0087bf34145df847707ae503466343778c363ce446d8449111e33a423b875b07b60f5c6078377198d0b3637382cc8623076c724916f0bea109c2148d21198e501462f42c18aba0b0216cce4919910266683809919050b062ff83dc816702a40598311016634a40548d2b05b20b0421b86c7255e426c0798451237e4d7ca9c81ed19cd0b6605980a919324ddc160d16918b902ce18482c101662f0437182d900ff10c403f40b3816612641ef87890fe5128e0838056893302cc05482c1093a07742fb84990c02128c04485550c36478c46a80c929e5128e03d8bce89330b146304495a3c646fc94880df03da0c02059c30901650fae11180f7119e216c17743678fb6273a059c2c1015202cc5bf8bc10c02157440b86c705b345a45b640b3816602a2162c5ff00f502ce2aa81dd0bee02cc8b482c48167077405942c598c2140461042c1861202a45df81dd1a5a0abc64d855d093a303c5df81dd0c3a235441082c0855f155415742c1aa1e4e1a0cfc0f11c7106268dd82d914360d2416240a9831202a4160819f0fbe21d2160c0a903121f8c0cf861f022102a68b48aef167e06240548acb03be2c943f0818923b2032498f815b08b211141f5936122b61224a358adb0e321afc1e38367161906268b48b41033e2bbc0c48b25066a0b0459f849509321f645a1449996822bbc0c48b2505822cfc8a7854f0b9a2cba24ac2c1167e182c0cf95591686453c2a5862683132d040c4822d167d062657784310d8e06241848b4283131b8c0c4423fa5ae08fc03b935e88b71ba408f419f88b62c9424c8b0d084e12540cf8acb07ae044498f844708be056c58c8471110e219c11287192b39126624a84ed033d12565a0845b164a067c565860b092a1e542339313235a53741ad8aef09322c644328d5310a611241e885ed048a08040e28b0d248a426438c9587166d12660cf88a10929125e0e481c7008e121224ac45b164a2d0c0cf8acb092a2c341eb849715de11048b381c7008e121458c833d0af6172459b449788b62c941eb844d1e51125622d8b25033e10ac8b4843d039203243058aef012a2bf430386c70f79121622f827301764a9a22dc22d033f2cfc0cf82c116490ffe98f824f23b10b0616080a8833f067c22d84371015067e59f80a907fe2d0c59f916915de067c5a084370fba121458c449188a2319a0cfc19f15fa115c3fd448d8d8e1b8c2a9925e833f2cfc054819f07ff2c94160c1df1595067e5a18b3f0c8a24a48bd819f168234cc1ff419f833e2724577419f967e2d0c8ec80c90c0225b4586842d0f9a1ef2054c49508ce0b040888b41092a124459282c11596119c05485d10bf6123498991ad29ba04141ad820115de067c58644958152181c5a14491845a0b0605485ff167d02a61608b3f015212445a1849388ce0442248c2c1167e02a43f18b250222117c2318b1915fa4fc4498888f22c22b2a23ec44d22da4fc2054c2c1167e182c5a0822d164a11f42339313235a5374565835b15de1b1c246810504022c341eb835308ee2cdc44588f5015112361169313235a0d6c19a84818fb2401223ec2c1167e08b45928b4328422d02200c6d90a962012160c2c1080211f45778481164a184c3d98e490bea2cdc9ea862b23710ece1d983ad82aa0eb223ec40108fa12062108b4288fb0b049188b2485831004160847d16850b063eb82c088fb11f42fa8297166d11f63e6954e88f71134214949288032d041cf83ffa2d22bba1eec44b1e710eb603b819c81531f6405486d90e0a153c2e38b2e874b17dcaab439f8d8e10c42a991f8872b0a7c501831b1715094e1cf825307490e26230876124590dae3e98a6286571b443d8418ba87215ac308818b246d0c463ed808084b707b40e842478c1e00f40ec423993d2126a10ad1a904490706222838926ce12348d941a181be03bc009419f87ae05ce3638d4a825b119c12d40bf8c1e15ac0e981d711be00f420d80be823f0a5408b4023823e008c0e0812d02e608e412389390bee183c9c2898d0342264422c819f29ba266c10a810d1311068622886010f22125c249849503c23d6474781a11b6e0e542d88d9a853711044144247a61a18040ad8247133605b40b8860f074e074c1ee88de848f17dc24c88b911a218542e2854d132908e60b985f70c02)))) (q (q (ReplayFast.packedGroup 6 0x752326c42924a9191e02081408387183c05f80e111bd035e30784350386038406b83a7007a074a0e1c60f086a05bc1d388de82df10f40b781c28c7f233c2b7c85b09fd012610e804d009246ca01fc03f0add18d635b8d5c831706643b2818a8c671b8c9ba45738ae61e321adc911218d095e85a819906160f0212ac60d0f59093600182551dce093485d425584ae3b42128c25106b63bbc12a90c28c6303dc50841a983523a5a317c63b0c861aca2d6c5ad05c10e5e0b183970c2d18b60b1861706be200c46d45b98b72411230fc82111aa11e22f1c553213d176e30985532b05175e224844b15f1174601e93128b8f15746a645bda40632922dcc4cf2061010e14f80428657110c397832a83371e5414f89d681f303e414641938336064c00945b787ae11da193c3e9064d16ce2a5861a8b631074a0345ad8da61b3400d45ab8bee17d459d435b86b609422d2c6230c39168601d94be8b3f3bec6a18ef3224d166e2268453292115c606e85708b2716345ce83c917250b2e23182ca8b1b0f441eb8cae8553058c154457f8c3a209409445738c6e1cfa2b8c0ed0079152614f831b0a9115be02091b287770d1c1dd454d840e0b722a4c4412939150621388cc83f703740fd4539868e27c229bc3c9173514ce0798e348a63183c23181d703aa0644048451d8bb62752287c45318cd141e2ab881689df013417044e38db20082237c3cd1a8d0fae3fc83ea87e31ba4748857c87c3025c3f08098876f00640068174803f007c0a883e0872f0edc0dd42d9812e0264161d38d25d21e4c3f0829712da0b0c478814f26bd09863718532813302641c280968223118c08841fb81da004a0fcc1f903f612920f5c6a30ef6098206ac4450fa64d843d581eb0e5204dc3ab9502813313bc0548555015245a404c83f109c603545e0923116d90356054809722d202641f884e30a0e10a428780d522de50341cb8cc881ab11bc2fa943d05b21ccc4a183d707a2332406a8cea8a1f02a404b8507024e3b3a283c44518c2392485685f513fe315a282c751026d0fc6054916909c6025c22280a90fa64c740f585551ff21d5c53e833486cb48dc15dd53903d90266054809709c60fc48b48c450aba341c04c82bb19661874222842d0922334c2ae8ba3119e234446a88d322f2219c41088f504de1b8c44d87050e0e100c35f86a322b6357438687190efe33ec0b181bb06ca2fe40fa82b3045e4fe414644918aba124430e450182c606da248d205119d0aee04b84450f261ccca2486bf09220fa4a8e8341057608ec15281ee8923124466940999a0e157464180991a9a17d435f8cfb22b618ac6ae44ff8dce4aca27dc71302ae15da27ac7d3200913be68180a909c60314662842707e245bc69542d988f2236c447847707ae0b62274c08907b206e2271c4e3177a076c68144e383c207745d142a187ce08141a082a12a3913861e88942854324ec11a94b7054205ac00943f18c22119c04b83f103a9136ea54892a898f1b8c03f4127889a049a256c4ad0a5d130695c88e2896706848f144a5873a008a236c5e308d90d6e12e8ed6812f025c2528d05015200b45df84c109660d6c0798ab886b71304263916f1a5a17344508d1519d20d6c1e8844928c5131e214916918bd13060ed822d1a0912ce26084b308d245a4a1944c1812e326c05484b301ee1b9c2608d2d0c0e45bc1fe811689831f6401644b3812e3414252c22d0059025e0168097015245a45b684a517824ddc5bf8ab901e64aba252d16916da46b407984a516fe155c2638804894b45a4a7e8b6c812f00b4260809700ca02a425984db0c1602544488ab901e604140ed84a511162084443917b28d20324181842b0d8e11bc2fc95a889b731842268fe703b63f0a263c6d9265113163ec8480894b11dc7e184a489871e5c91f421b88ca1e5414f941d063605ec078844109860b8431d92fb009a086a261c44101e205ec211816505c113060168391012d12ce05487d903b61206aac9004812f45a40328469066a02a40ed802d09021bd404b8ffe890302a4234833503b61202237d16f1a45008e011887e87d7008c31a439d80461fd21adc08b29150d56285852a830b10c4a184065805a0194054822d0aae2ae4305846303aa0d6c62280f3100a4abc36c93291a0d02ce21e849680cb00b41168c83015208b48b494fd188900b605480b3005a2ef40c2802305ca340c0ed80c5198a0f5c694842b15360ab43d9835308ee347c4428887111621c4433917b11ea155c1aa8c5d0d8e494c38487050e361c7c36c86dd0dc250e448386c90eb6213c6738449067a30241ce8177112e019491b43558c221e542318441053e21ac078817b0846056c0b6833b06be02440fa83b505c250e435f941e830b00b40598bbd0152061464c4059a2f61e3cad4805924a506160118d291a0610ac0ed844b018a33141eb846f111623d4442885b1536155c37380f722c61c1445a880105de1b7c32b91490116022434281850e3645c2188c42b089611bc443878f2aae1b1c14a924500b317641aa402d816602a4188802d174610ac0f0855d1c9e2f041668b7f0bfe088c1cf91f911b62db435f888f053e016423b941d171a0f5418d8b58805b02a42aa8311005a02a41f584999a66126449043eb86220fac01644a587ae33221f5c0a903ba0fac21585f722d2) (q (ReplayFast.packedGroup 6 0x184c5798475111a22cc2d3802d27be1c942ac846b0b55169e2df85ab22c915ee2df809884fb09f430882cd087a250c1e883db18f62f6c7608e5f08c214ae35d82370de509f6166855d194609f49ef446b8b962cca1b0c5f508f10bc62fe8449085617dc1e887d485db261432641e583be0784560413d97322f143a38bbc821f0cf42168887021e219c1b0410f8f1e2214443887b22f654d202cd18100b102e6990863723a501668b48059196a311c05c80f30206321414a86e7021e342c3038116821f4c9c6848313174a33f4762846f2a3e340a05cc059196a311c99391ad1a161f9c68486c70dc6181c05c8bfb0646321437a829508a64fc474281e5125102e69938059196a311c8d687e71a121b1c12481f701d20cc416785910bd2043c3e0813d216242bc17f871501710796217878f2b3d043e3e2814080bf10bc3c7917b0f4501668b4932700b2332c215805f06462f8c5c792690f9a412c666405f80b24c9c6658c310d8e10ac1988c6f08961b9c02f8ccd0c0e453c2d3854f014e32ea02fd32719961b1c18991ad197e03cc2fc84ff12321e8202cd32700b2017c1eb8bc280bf45a402c805f264e109c93487d680bf4c9c02c8c63084e327c2259255110a45e442d889b09fe4d946974059a2d20164191805f07ae1ee4087405fa4d2109c3f286c7261a056c0f2847108061134ab0805f0af614aa0f2c885110e45e48f288670da253fc609405f889a2f1202cc7c302160cc4124805907920f5c2358b6f0d8e07945c0883928360a5437386f710ba23cc17682f100be1a1c94d4059884e1e94225925521322214443917900b21fa23d2cb810f4a100ca21857b00ae324a3d2c427213211c48b587a48f871f0c1ea83d70fd60c8c5ad47eb87ae2e045b7844b1e76506c44347c3884e4c9c23b888722f6060c3f5832324d21f9c80b83f900ae1f0a3f5c477110e45ec0c1888522f21e9418887e998b20c4ca7f8c648f4b324c18987a480b31b1c14a80588fcb412c63247e3839e070a295c0571a4d0f0e297852b095e0f0a3edc059110d1f5e8258d2e8fa304d48d647cf826246b2018ceb31faa40fc82480310d0200d23a5c6810e161d2c9d0409d8146027400947cd87b20f6c65a42f385e60634243474b918e1d2a3e5c0f303da48da179c60505e51f1e0f7931e8f8b46749c147bd8f7a06c40d38ea28f7b3bb40d28fb48b4f0a5408b80f3102e1ef42a5933c8443328467782211825096e22f825a854f1dac00d426382060c8c11780d10b4e098c15391ce8f8745bc69347c19fa2489c29647b982060b3c5c783d516b60c8c11780d10b4e098c15387c68f5b153c55247ab8d7e527a3d4c0f309fd0e260fe83888f4f0f443954049888a460c02447a5a9fe328218ac41d068a0c523cfc1f717dd1e7621583c900b2513a395c44d0e551e0e3d29510879f0f3c825400785262254003446188c256422d0c461247a4d142d0922c8ef3182c989846711420ef4ae247758c064cc23b8c85b235a03cc959464f8c1e193a3b7cb770e8e2dfa3b5c45d045e0fbc02894288e4f1c9c1e7921c8e4f2d441ea8b8682d710f4832816b0e4d1d9618f91ba81a30c8c0684539853e117429c42e9888209020cdc441033505be98982e9235a063c114816f074d1b362fb95a8897b1b1c69992b90f8112ee2f1888c894b12ec25e84a48ba7180422887470d9a174c74747618d7e1ade2ae86b70c391d7638687578d7e553a3a8c0570d322a3a39ec55313011ce62fb8d6c8d9b0df40c086cc8e6b24ac3fe91a286f70dec15280128e5312dc668472784520722179c1810e8e468a02bc2e905e603ec02b830300521044070822903da056220cc1ed059509663ca875b04b2106472f85a128711c962fe86188e3f112c24d40838302020a38dc6d928b11c4e06483028e13060428046fb9d8a2c8a378c7890ef11b7e2c684768db745842db46d7854a539a369c091062916de61f85d118f90a0e08182cf05d22a3c2f4818f050608021f3c3e70b6e31ca1f3c44b0ba2126c61a438186820f9c10283812a562102368c42703ee527c205835e8cf319e49e685cb19f115261a083e71da607b494f441f8db24b22109c549000a09ea108d2992ad605d200bc45f07d20d04109843b054601449a2818f032a05dc91e8249011206d40ad8f2d07021ce420f8211002e547233fc1810cfd1b363a38f5c8c53191457c44bf8e66544221cc4390c510ade21683d903ee1f0415b80c9081612fa364d19925d11ade3719548827f4f2409f469d88be1a740e8469f8e8e007234ec2e905e6063c11491951ef604fa34cd38d25324c7a34bc553229d1a362a98d330bfe203233fc08907a606e233dc8c51a6519e666c8d01197214061e685008cef2af40f08b668ceb10a42138ae48ce70664138466fa40630da336c22f051919ae226952e897f4e448d9418982e205b407e81010025039e22e8441053e039c18f8189097d19a6053952280ff1b9c03f46658c0220d43da466387da0efa1d0c3d30741197607b936a8b431a643e1432d865a45d2150c6e30dce2e1212cc441054100d612c803486a70f5c1a9437b86f616822d8c43b0b610e7e2ff839e80cb1e6c032427388be09ca01cc069007109ee14f827a85a70784169465988521ee2329c6e5290d194607981168ba3112ca9740d981c603642e8464f807a) (ReplayFast.packedGroup 6 0x56f48b48c16802f0b0c00b41878612005a042c017005a061c0428b85157e10cc1c783e505b21dbc23d4085810a14ac4b68b01160634cc48b917908660e3c1f282d906fa2be2042c1dd07e610cca06896d22d20e3c16c89a90cea0ccc974855523c617f42fa8a510ad209240ad80c9119e234446a95af1c6a15fc45e88b911ea03cc04580850b064d7c330925102ee47ac8d1882b11ce4e8429e8706830f0d9c00b407d96020e7c5714017805a09f46348b79002e061c57d855d03ba1874469826f119e22f45bc80990bfa2bec2ae81dd0842321c03d8c1b02f603c4a02825902b6320463a95af030219fc38c81b717ae0f1c420820500fa16c20c3cafb0aba45a401085bf06d6306c47686d9190e3c94056401796f2322457d855d03ba0c9c04c861d11a609bc468917b1172174c63a843d275232042fa8017030e1d5ca244017802e0e045eb43278c022bec2ae9169064e306c2cd95bd190e122ea60944887cb0f94086447ba81a2df42aa801c830f0fa41a0845f190e17dc60d88ed09160a0438c86bf087a4ea45268f2d08f632040ad85690b06128429685f1034100b60c387a9005a09f48b48c2900fe108465b47a98f52061e8c081868f5300b413e8cb90c8a24a48bd87a9196e34cc3d7d16918511ea6993818689c715542fe8d6a830f45a40c3802d04fa0c242108b07171230a49638cb703ba17dc2ae807b0d8e17f492f84e319651c4625b8f2a855f4a641db94d4830f45a40c3423f9dba56c20c3c02d04fa1ea43098437071e478c8df871101be4ba423f818707da0fdc11f833300c21e1c46082ae830f09f401687a9086e0e3c8f191bf01be4ba423f86130e221ebc6b189a90f0a0a340c3935f00ee053c0f6819c88ff11fc3dcd4c926bd1c467e8803b086e11648f191bf10361c44974821d261218e42b3801f28591ebe13e802d0f520ccc4d442af95a62d3c1578be68f5332e458382af17111e962a986e725911e8e2aa80f70a89188e0608012836b03cc123402daa5a00b207cc46729ba043203ec38d05ae06049f781b50e8201f407c94388b570fa43ad85a08a1f22cc44191770c2900b68ed827d005906f62aa80f70c4611e2016c1bd12da00b20dec02d037a2b145d494490d7e171a0dec02d0a1e2cac0ee843f29d6512419a81bc8a1f00b4a2486bf0a1d00b601685ab17522b148b4937716cd16ae01685ab055e2ca4322892922f645a46998ae88b5700b459581dd1a1a0b168b482c5189500b621985ab005a0e3c3d18acf0c8a24a48bd91691a662af23d1c097281a04348b483e50aa64ddc5b5869f16c900b6219861315a22f1c2fb855d0f46026c01647a391a245ec6998715a2d22dca2d5c7150c0250342be82af125e16ac88f4715a2d2478c064871516921dd603f8af48e2b077432ec5550cb900b61c7802c87cb11641f285f1a4324dca157c1dd055d13d62ff910288f717c4a23446b86fa2e521e2c08b0ab604a213ec27d09ea11ac5ba81df22d210841e2427d88d613d4639844d04fa2dd40ef932722d231c41d28c1688d711ec210847b0c2213d413e846b172245a407488df16c603cc3738553100911ae0ef846b08d245a418985530bfe4b1c66085f507b911ee27a827d264e11ec0ef8b9122d201fc5b1447b88961e8c23d8cc9199e17f4549447b8c0211ec2be892f126222cc447877508d2212c38a916900ae4b1ca448c268f47112c30787a303be2e4c8b480e90afa1ba45b188df125a0a54a3f47a388961e8c66785f7085617fc9c285930fa91e8e30085bf08f615f449788b310961c523bad16916c51c568b48c2c8db703fca4d46bb8bea3922343cb83073e2d8233acc95073e307a335c6bf0501194e3d793e0895b158407f83a7045212b22ebc4292a15169e3f386f512e513d68ed827c89c315dcabe877488fb17fc51043e78b3a40c20c6c74706fa06349f743c598e20e7c60b42a38546014213ec27d03be07840f28abf08960f1421094492a862b421e2c1df03c211a456783c522d219da1e2c44b1a66245c8bc885b0c8a2b443d491ac84fb09f41e283e722d211a419a8b6109ea10a48b78b8487cf0f1413e83e7059a53ac56043e7878a11a413e833509ea0b345688abd0c0210a423e43c584fa0f1455f846b159d0f1613e82cd17062dd41e2916916c10f162348e4f170a17dcaab807b02e611242fe83c716ee0f1404c427d84fa0f9c2708af729d64fd45719231160513861f3827d089613842d384430daa4f5438687d31616194c58945a7889611a419a867508ea22148bc864509ea2c4a270c44b08d253ac9fa94490d7e169c04c85fd09c22bd42148a531e6603242fa93db167913862fe85d308fa138421493a915cd169e9fa94eb064e16fc2708b1f22c2223484f85590b8a2cd2270c60127e211f449784291166212c57643e7a2d20b342ae827d09c2305c9ef88db111e108433583e689c315743c9843f0e664fd4a2486bf27be250c46888db078e479444784e1184a1b6c214952489c35124178c6bf089a319a13ec27d05e211ac57b84e10a5745a457144e18bee184caab8d330bae248419388b30e4a00b2235c5f727563cea178d169059a09f42fb842b0aba50f424c8613184a305c308843d08d600b41788c1907d2397c3ad84611d8214ac2d0446b864e138460c427d84fa2c441668c7084fb09f458091690896))) (q (ReplayFast.packedGroup 6 0x3e4204fc09f005d026e3a3809a84fb17d413e451d8bfe1e8a28cc6030f591396141875089b717e4493432787de0c9a255c63b0ed510ee0ed940a886b07844a14433802e31ba20ec34f002d10362fa862c872f17d41cb42bf83ba0afa095c6e30255019e2138066878317dc30a436f884e0dba1dcc5fd04b10d6603d8cc086af0d641ab95ae875b154c1c7c5ff00c50e0e28e806286ff1b1c763437b881a248210ac21506df1124a824367806a4b1461985f705a50d1673a8a5086870e7c5a4432788ca1d6ca32431f8822072a18ec1831566248218ac71906b21eac6ae42ff99fe0e7c62142db873e33da08dc2db023650e216dc11b1bf50a962f69586851f2ba41cf8b2884ff109c11e4277806a4b140f08a2084a3143c49742478ade221211ec3c90e5508ce2a986e30cc908c62ae898084531b8c056420b8eaa4cb41e083bf01a608f420886bd00361cbca3742099a1a278468341f39a1a01fc625418d8d7e03241934035a81a00bc01a85f50bee476c04f896d1772077459d4035805e00d48ed809fa81a0d3c00b8095013e091c7bc85fb0c220064083937301320c040bb818d03e607745958b152a362c8a0f9cac517522e540f98ba0831b077c0f08ac9031a2b42072c0e50ac2028c0a041bf9a66341201dc66f189500d61a78017007600d204dc4db06f900d61b3802f069e005c219838f0bfe0b644b68035013607740df9103040b233c468917922f60df421a41bf95ea1cf45a4403587e6115c2198341263606fc52680348137154c04d85ff0c2a080646788d122f245ec2ad837d1a662e6a04dcbc716e619ec04d4101818e04020f9c5550d3d07c62a980ad886202b20ecc5870a3106a62fa8a510ad24a3a0b3ce5f05fe1182094c5f70bea2ee207ec55d0c65036e22885f5140d031e15280fd0a26036c06341018ac202740a28147020208a2075c5611f2d027e95d820080ab163c1c3403b87e6232a017d40d005d00d62198463068208ec77b8383286a0dea018d20d26fd00be1a78017006a476c8b48031005e0fd44e7942a805f00c46e6834f002e0b9401d824900aa476c08685db020e08c404f84cb0d623fc475d9523005e4114342889720aa1bdc4728f5680ab118c14f843b06360814a4e820921d24bec36982da807700c44e7803b23b645a419c403b80624012017d5390e5a1cdc7bc8247087a5464309876d0b9e00ec119802e807710f423183b900361e6498d868906de5142017c6130b9e118c32094f5005e09fc28184fd03b100be33e84cb0492118c172828d0076482c1bf842305f21a8427284eb005e0152018c34f002e00c401ac34107d208ec0864031869e005c0188611012900c6309834f002e00c452e87e728921b3c3658733087e0fd401a812901d61aac13b94b9003504a613a820b07060e1c298834327920c02075c031006a184c1a7801714ba1f9c21f879307ea118c07581d1020a041c17e82f722fe1ab2075c0310c260d3c00b8a5d0fce512439983f5048e476452695210a4a148c52140358c260d3c00b8a5d0fce512436580350d561bbca26810c806b184c1a7801714ba1f9ca2486cf29d61ccc1fa8463006a082c29880eb03e60742075d4ad27920d0c8c64035887e1e4c1fa846301d60a3c0e88077021900c68ed834f002e184c128803506720fcc0184035a9d60c743f340318f0a0d3c00b84630062059c01a81d10602041c3be81a8806b02c42e2885480630d3c00b846300620744083810c8063094418a834f002e118c19c92fd086600c43be9511083a0d0c6a983ad0122475418c403184a20ce41a780170efa0c541f08035021a041c03c8030806b184c2e74031869e005c23181d70bd20b9426580310caa18ec31b8639239212ac0f887670a5a152c00480c90c3a0434467805300ee45e4a61831f26d604a434086a9006a239480495671fc104a6814853d208100d64858fed0a7a3f92018c34f002e118c0eb85fd10a6354c0bb92fd086650dc10c841d068a1b0c1d692c3070e0c6402988af02b61b64a3b86190012233c46a88d322f2208447a826f063e155401887450e922fca018d1e3019204a4265803109ee402ca639033207200d40014031a5864c242a58129006240348048fcb036e4f2a018c0310e0e4c0432b88e7121647ac7e3908f1fc50c561a78247002d09463c48613069e005c94087e708c65124a75843f0f061b3c18a8107083a1e4c082825083532144a5141a3834606a22adcb6506fa2dca235c46b175115663718d008417082ca5141f3820a041c3a781f307ea086221acb1d1a662b9a0ecd30903b10d6e2cc8f5884a33de4344414b84a24b540a5427f84ea09fca5740559dfe3c0c3808efc805f00bc88d8f61223a356c888402f805e3cc402a84351f2900be01781af0aa60d6a21acf851efa4b647c7431f95aa0df457040eb820e04142318291051e0c1c10586ac804f040c231831f053e10ec01380eb25f6286a123c463086a3de40489539048d06360c68ac28a5718ec31b876689830fd4334447b8d620a421d2cbb9074a2daa1f2d18105b10e0698290b886d70a542608d32866717dc2fa8d20864f1284296427d8ab6185a12cc5f71a661564406418780f63062042cb03184a01ec651402dab26188a00bc27d005a005c8ed918118d1005e016808515ee15745ba81dd030e31cc300801718e2) (q (ReplayFast.packedGroup 6 0xf742248b61026e2d9213bd16902e6090c18482230132008436c82770bee1574056427796d60dec0c142238bfa0d1403d8b6a82e7090c8b48063061209dc1eb81730af6018c8b48243044609da0b9c5f702e606f213bc39f1579090e031828f01ea0a3c031842104ee15741588b83026e2e6c1e48434826f046c309875b0b0e3d3436c8137095e251c12142b1851e0b3403142778842018c184812904ee02643ac8021059a2e0c14283c70792095c5cd4277884204a45dc806322d2157430884270f2a165c2fe8a510ad209dc79c88cf086a2e0c203840908920f5443e8b9b16ba142c19385f306920d1c2bb428f8842018c0a58ace844717dc1eb93fb0e4906f655e82a915d903d61eb843480c70d3c184806301ea18342df8421059e4c4c8d68a63004245a49868191074e0e8c05c815b2476010402695b90aa61e243e88287210a27145fe838317ed03d603186130c22119c2108313059e4c4c8d694dd22d24c340a7819d0b0e02e425685ce80c70c2407a80630c1a45a42338421262646b4a6e8021270a04840c881a1037a15ac1d741bd8db203cc0de81dd0aaa201433b41bd958a2c8c2378b1480c703d418480990c22119c210812100c6090422081b503ba19dc1dc85cb173d06d62fb868d15d1018e04c85fd036a07742aa8062836b1bec5624121965207745d3406380c62e8207ac0f50b7e108407a916906120a3c79282ff037a0c74184855500421b643ac85970842119c3d98ba71892058c2ff8479085a4b241cb88d111aa234c5fe8867104223d41378673036a1c1c66b833d079a1404206812106c605dc159874b09ce3c9a0dec30922d20bfc792828f0aaa008436c81bd015a0aa45b341bd86123c945d38c87037a171467b421b8826486a0a6cb29158a0aa459140f581ea0c2404c85fd069e184c0a682b10aba086c15a842f00f6088c8fc8b6711aa1afc4558243094212a43888c408487046c2b780ef05b605b412142db8b2a172c2f685670a4d0ad6210830901320d3c07a814d0562157410d8ba71892187446a88ab056a1284254871105b50ad607a82b10aba187446a8821056a23d4309856f0d7e1c6c38242b58192552a10dc4670c221e54220817b053e21ac0b6809106ca0ed410d94390d7e107a158c14d0612108404c85fd01ea2ca4147842f02f621ac2a991f902da024435f8365043505361848421013217f407a86110f2a05341478555056a56f42fb822316ce306c0de88cf11aa3104437882111ea0ac20a6c309084202642fe80f50c220d3c309817b01e205b40a6855d056a10bc8fc86bf0d2615ba15ac55d0bfa0c243ca8ba7190e03dc373861d0b4a143c46788d5011623e4437882119ee0ac6254851c829b17f43098b2915f617dc21786e70aa645948fc88cf0d7e21bcac6850b0a7e15bc25b85da81eb0c2404c842106123c942fe861911a609bc46a88f5119e21bc46882b50c221574158916905fe0d142b48a65174e3124514839702c61c743918bfd062a142c28983570aba17f4308875b0b0e0c9c92c84190db20cec0bb802b0e0a151429f814d0d8203d425242b186120ac417f8345174e058c20242b1861217f42ae8f250c32235447a8821119e21bc1a7879502f603c40ad8405085e0d148fc8c810d7e03dc28e86e70a8a0ac41aa44058aba0c2479285fd0c32235447a882111a222e4467886f0f2a33fc64385690b06128428e4315861210842fe8f250c32234c13788d511ea208446888b919fe2e9c0b1858309420c541abc70919ad0c562ae85870db21c1435f852d01de179215acb29068a2c8a0c6c5f50aba109c2fe8a510ad20b4c21a88d1080a101c204835723ca22e418a8827293e0ad42c0850b0319179606480df0f9604922edc4a9164106d606480ef01be06d40924189853606240734225804e2dfc986938502b608945bb45b1806a2e441cf8b628b37154c57285ff2b7a2c4220cc3470831147637389830a3a1c14064850b0d7e51742f945998b1e173a1f1c02f15810f16155834f06720f8c5ff427d84fa20941e241bd811606f22b9c61f130515be2e5912e8ab703dc14a846d88da562227ad16915d10dde96785e50c8615ca097d2bf025e0712067d211019e01d40e8414b86ee4f82013c14b002e040c0139181264e45a45c491ad17222d8c34b8b92804f009c01a414b89ea0504308916906260b3c986815b13c216620a0c4f5230245a4986815b13c205045d08b6700fe052c5bc414189ea4c340ad89e122d205040a58bbb0d2e2daa0a5c597230213d49868a8f02ee0b3c2f480c7220a184c3cd87e722d203a41a78057060603ac0b8856f2792228c03b83b907f2052c5aa414189ea4c340ad89e1220a103c8b491810bfa165c0a0859b0a9615840e881770ab62dac02b856e8ab717dc1dc8093015913d62ad861123024c9c8b48313059e2e9c8d68b7102522e0c07984f5089618fa2add181264e2e9c5e394ff125e09fc4598b9b00ae04a427a4141a20a104c207930d02b645a407485fd0b2e156c4f0859b243607440a093c9008207b22cdc0f3039e2dac5be845b1775156e9939169261a03a45e38b711706156c22d805701e64aec323825a84532d845c28229170516665be807f16d5161e30884608ab7156c5e3456f96e62db45b3883716c9156e5b88b9b174e10a411e448f8dea123c6444525884e) (ReplayFast.packedGroup 6 0x2e9c03d8b66819b014c03e810b01ea0354066844d005e12eca97819708e9033603e810b01aa157406682c3172a11440c382d90b7e2e842fa86e30715061e03194e908d5033603e802f021603341618b88819b10e4029807d0aba00bc08580f5009203342fa8186819b042c07a8b67088a1e6c5d082bd0e761cc438686cb00a206345a9833903ee000c83b90790a46147c385935520d603343308899094d06361f7800505764cb20c3c44501aa1d7403e855d01aa180430d88d51042014c22e802f23b21a6406494ed03a1035603180d5178e45a41cf8b7281ab018c03e810b01aa00bc5c9818705b206345ce8541111a22cc2df83611775063603e810b030e0b6403180d500a6118c85a81990b7e1d7c5dd820b0bea0f1c142418780fa018c06a802f030e164c21a4187888a018c03e855d00a6042c07a8b7301aa00bc5c9818d17761c3436586bf0e760af40288a0100c600bc5c9805311aa236c47a888f0e0a398c36c8b5f000a0b4206ac06300fa042c06a40f581e20e5436a8e3881cf018c6808209197101f60c380f5089a070c300807d005e014c0f285d50bee2e44213855304c248c437180f316e21c5c073853683cb03d4724818681eb03d403e918100a616445d141c3a64e01f20cbc42716c5061e03e805300c603d42c88bc081eb009c03e408588e602a203ec07d086e0f8c017805322d22af424e875315760e7c0fb8acf0fc23f7203ecac500c62b4403e8e4f159d01f60318ad1158a01f49188abc80fb0e54029c23903ca460423982d9002e014c0428d3d069e070c21b929123c606840648459032e17ec8b480f500fa155430e88d5104207c40c3807d0aaa07948c08017069e070c21b929123c60684064829d26e507c60f88c7a80fb08e40f29169230203d403e408583ca46040318459032e17ec8b480f5010a08e60f29181002e0d3c14b81c283e353b49b941e580c61bd430981e503e24c9c54341f1a2d2079403186f501ea184c19a81f10aaa187446a88f50dc61c1488386bf093e1f9a0f8cafb24622b8a0f2c05300c603d400b8c8907ae4f8421a88db1606223c99391690a8216dc02b81e480a703d40298b7f08e608e2029c239086e009c2cb80f5002e0d3c03186130dea07c43718553206e159c0e1916923c646fc26584a925d215e49488b610d0e012406f847f0342148c8108fd71d6a014c823865f03ee240a11cc0f5002e07c4abb8b7883e303d40318b8483cb03d400b806319460aa464b41738796207207ac0f508a61ba469a85e3125d05062df82d881eb050407a817323c603242fb857282e7050400b80f5085e17dc3cd806322d20b040f9414181ea1e6c0318141230205ca0e7c06302e70d0c8b48af481eb05cc07a91e3019219720e1c459086e478c97491bf055d04de0b181f081eb05cc09b801700c6070c07a8d0c8387042c09b8017069e018c37a916900920cd4031855d0c3a235446d8821111e1c7c62586e70f4a260c159907482e70504031918105862d220a0c0630c26050499385a68283018c5958017026e194c38f4137802e018c09b85f7085e05cc0f282390282073c0e18bc0847317dc03182c115a107960318ba92302478c56880c90ae505ce00b813700c62eec1a281831782248c239888f1752174438a413780c62f1c9938ad1059a018c99380d585862ea2031c0d500c645a401a406380c604dc9348016826f018c0f2806306122c1c0ee8b8881ab00bc0b9926901aa08e40b98063061245a496385b1026e02643ac8ec30b3609dc2fb84990bfe0b4c21a8449078e095c613427782e63b0c3ac80d50472018c21a83c707a2095c6564137a2d20354031823902e616c42a993df11b6223ca058309258e5224468917b119e17f42cb86110f2a11d4203840904ee17dc36695bd0d7e309c5e493dd026e0c9c2558c2d068e138213bc23900c603541849169258e05cc2a985b127be236c44784750812101c2fe82772816522446785970c221e546198cad17ca04dc1938359068e0d242fa84e084ef2c44ade8ae48473018c18480d503c732dc1cf87ae81ab03540b9c01700c70d3c031817301d208e40ef930d264e44148b4815b081e184418982cf2626009c8d694dd025a053c0798041009a013c38181e3048600849c283a3017212b429783b10a961f443c48287210a1c9c1c190a51755090e5b6807f16fd078e2a98b8316e22efc2ff844b052a1b9c01081e3017254ca11cc17301d2018c1a782430f3617dc13b82a90c220c4c167931322d219d498692990896013c24d8239111a1afc2ff88b30b6614ba13bc2430f3605cc031861106260b3c8b4868708960e943908d30848705cc189806304860f5c0b9834f0c22119c2109313261a537494c814f00820134027870304ee0a3c1998284851f4c34989814f0c22119ca6e91ad22d20b3c2108021074602e4adc84ad0fa21fc43c48287210a0a647418c0684ef4c340ad9313029e05dc308846729ba45a416784210b2e06740db858704de02e446995b90a964f7a121c173062605cc03184270c221084167812908fa2e0a0f8c5f514a215a42c2417380c60c243088467084205cc0f081df159e17dc1218ac90482110433b8d331246223c1b78ac30b0e1b640f84243875a2b3a0b9c063048605cc1ef830904ee15ec2fe827722d2018c0b982430bee109c2ae807b05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x5849c081cb019209f209bc063197210dc974855d039246fc06492990a660742067c03b005e2c1c8b482c30b35033607480c700ae441498690170606228c9c940b7820a54e201dc03b029601f2042c07d00a6357404286cb0d9e014492c4085805e018c36f4065886e4ba44d491bf2522056c1e394f7060100ee01d80b7019e014c03e803b019a10bc03282810d7e067c30085f70c32234c13780851a7a4ba403d815b037612745e540cd819a021401d855d019e0a5c05b861d11a609bc01d806500fa014c69e92e9093a056c0dd8bf0819f033401d81e500a50336042803b25d200bc21b91bf25324d7c07991e3019215749b540b788e60f92042c03b230201943008053010a02dc3cd85f7085e186414086bf033e11cc0f2820505b102de042803b2302019403e805308e6079416c8d3d05862c72042c03b230201940298085085e0a0435f86c7033e06f2042c03b086e4604029845700ca01f4017847325d2478c8df82d9076e4a640d08d3d26be07540a885eb08460bdc16187dd163900ee05b8613010a1e6c21780650bee180401780530c320a0446886bf22f60334067813700ca1804042879b016e042c309805300c600bc21782810d7e17dc30c80cd019e233c8bc87e70f22155401d814d2b1a15bc28585110a2612bc258851500a207b47328fc106b6454a01dc06300f600ea0a6c0c90c0217dc03d86010c322354410807d00a608cc3a08179270e2f3207eccd1077230da067c10b08820a7c07882e105be0c6c171856e819b01943008085016e01f4154807b22d2310a05bc065010a10bc2fb879b0c02018c02986190502233c46886bf22f245ec06680fd01d2172c2a980cf029a02dcade803a829b062409bc5bf037e3112067c61300c602143cd87e700ca01f402985971a7a118c02b8729019e40c207ec085085e019414086c709e9033635f807d010a0aa43cd8053029a1b1c0748c43016f11043b2408580ca033404280b7026e124466b40b7810a033403280b719ae3c9407e40b780ca0dcc35b4085819a042c0428141010a0334032860100fa014c09b8a650aba187446788d511a645e4437882111ea09bc37191c30e821d143a1817917fa02240dd84e9137615fc0af815d02fe167405b92c90e0e14fc1ce86570a1a008a0bcc45d045e0634aae80ef02e20c7a09bc065088a1d843864085819a042c032860100fa014c042916905b242d40cc855501e6036c7928cff18920e5c21686e304662ff471a954f07161d0499682b308060f1c20640dba16a066422e84450ebe05e2042c0cd00ca1804031807d0c2602143f38f2519fe157430d8137072e233c46a871917fa45e447a83ef0dc6470c38387410d461e32042c07d00c61554042936122b61c6435f81370ab24b22042c07d00ca014c0f488d304de00bc08580f50092036c0ad81bb02fa357435f86cf0d96014404289a317ed05f6029845d00fa00bc38c87690efe1dec09b821117ee00fc33640db80a6042c07a844508ba46cc07780df03da1df46ae86cf0d96014492c833926da082c54583be819b014c06680db030e050206dc17d019a019402980db030f4c9c0c340db962a036c591417d819a014c0be84e5030f1644682417d88ba2ca405484450ebe42d40cc8179a6da082a06ac3d925b50336032807d1a7a033466b93271629033603e802f00a6033402b8b29072a2ba42228049057a1cec38686cb00a2063456b833926da3b52066c07d005e014c0668b23026e294438c88d123ca219c06540cd8b2e014c30980c70206096c07285ce81972ca41ca80491aba2ba435f86cf0d960adc0288ad7010b08bc0c683ef054e00fc54c4065810a032c8c080d5019a019421785f70bfa1c94468917b0f421afc03d805300c601f40cf872511a609bc61f867f093a2f52066c0cb2302033404240d58196460404280d502f20196239806482f301f415480530bfa45a40f285f700c608c462d40d5a30203363cd81ce8197021403180cd0aa6014c03180cb0b22341a065c0630bfa56f406540cd858a2caa065d1691895021604280cb0aaa018c03e8053019a478c24e80c9057e3052066c7e113dd032e042810b00c601f40298d0d072a29b4625855d085a033466c83cd067a035416c85bf1a02058c30e88d111a64794433826f06c60d7c28087190e3a05f40bc8d5d0d7e4b2406586dd0dc207e206ac06319b201f401781810c3a234c1378678819b042c06682d900c6014c1ca8c4b23b24e3406480df078a064c13840cd888a018c2ae807d00a6042c1ca8c4b0c3a23448f28867019a340415e873b0e1a1afc36582b700a206345ff40cd8aba01f430e88d511ea17f4031805302160e540178049026e0e5c38c8bff1aba4d8411783ef0d9e1b2c0f5828d00a200fc0c640858aa6018c06a80cd00fa018c5958b1f079a021403e81810c3a234c13786c8819b033403180d5a30203a48ec8d0c819b018c5958439169101f606680d503e20354066807d0aba18048b481870216070c06a8197019a45a403182010c39065e06680d5032e07c60f8957701a907c60178e4f1721065e06691690b62154c03e80d50c0203348b4818700a6065c0f2c4370929065e03e80d50c0203348b481870216065c0e1c473012d065e066807d01aa18048b4818707da10dc029845d005e088c5dc92e9237e00743a08210830f) (q (ReplayFast.packedGroup 6 0x109c0f08abf083a018c568860108d2476422280c922d219dc11e82951586117c2be845b125203cc8f281d128be27fc34c401d803a00ec01a805080a701dc6fe4035a302008c031805303ba45a401a805f1626131c572405f8046478c064916923021e6c239809703ba17fc24e8ec500be34f403e85f70e7901f657681e515cd017e0318af5097a2b82029c06322d200d40298b63098e2e4a029d1e3019245a48c085530f3611cc04b849d071e014c02f807d03ca34cc25e891729ae2d4203ec4bd16ad017e21b91bf22d22dac5a581e525222d940b9830080a7018c5b984bd16bd01460319169007600742fb8053220a164421280511a0e12346224051a2d200d400e85f700a21a346144051803a01448b4805301d200ec2c882cf0bd24c340ad805f151e053c0818ec51a7a01f402b80eb01f901f601a801d188605d41dc80e519e1017e01a879b00c6039c62583b901d633e2029c02300a245a40ee81b5003901460318ba90dc6154c00e85f722d202b45b3403b803a00ec21b91810f36008c0318473002e025c2fe805103ba45a48f191bf01be4ba437a847f00a634f439c862903da1b8c1f687bc80a7018c3ba8b0280a311cc8c085f70f36018c8b491e30192154c02882290aa61e6c04b85fd0bee35aa028c063170a0dac5b9403b80a2018c01d85ff22d2107400e879b0c261f9c029848f1836158412c8c7e80a74414207930d01d2005c21785f708a61ba469a892922f61e8435f80530a9656e478081ff03a9014e22986e91a6a24bc45985ff078101468b4801d0f36018c0f98c888077014402984530c02007400b85f70f36008c03186130fce45a419a803b1c36077457493f10d8e0a5402f892880a7008c0318b2b03ba2ea2028c02316f2077457d403b80462b149bb8676803b014401d801d004607740858613024210dc239855d05b2014c5c19169006a2dc45c8849d16ba1d4c0fb80030ace45a421b92e9237e1b8c22c85cb006a1804031812902ea4a6430a866502a208043a0866280a7008c0ee916926ee2dc200ec01d00a6014200ec0510076008c0ee810b0c0247649c6801d05b245a4307853101be19dc5bc803d0dca0a5432881d2803b008c0ee855d23b211149c6931f0f2601f45bc80df010a2e5422887472136007435f870d1741021623181ed060207449488347108a2e841839095003901f601181dd00c6184c2e384e30d7e17d48ad8d5d0c562e8203dc3712969014601d860100a201ec8c08437159e45a48f191bf01be00d4974820d08b22c4416c85531a7a1b8c58e81ed26be03cc287892f0afa1ed4580874103ca0fb4108407b80a2180403186130fce2ca488291db174e45a42128cb71892154c371807b19ae34f419e8d050b22321c37a8e85110101ee986815b22d231248ed8cb7220a104c2128ba70c02015c79286151ad6233c4688c8722f2219c08180d11a6a2ff420180d480a34c9c161938d23b24c9c300916901be2ba402880a90c1e14c401e81d315f60196079845a80a34c9c562809f160e45a4574804923b2037c9c686011a7a2c540f6845f03a203cc2a986e30a1e24bc43688590c8a470c57d8741031a032c1058ad706721dfc3b1403b804600ec0ee8063178e00ec028805382160b0a028c02303ba018c5d4403b80c6014401d932700a3018c5a482c3165500ee8c08d0c805f16445c6402380f60194031807d004603a48c08053018e00ec017861300a2015c3f391050606033445183d107b62f7203dc023230200bc01d805122d24b1c03d80650c7a45a4028803b005e018c61a839f199d01ee2fa85f7198101960119181007600bc0f18051a64e008e011814100fa019403d808522d2033c01d802f0ba601449188c26819f1134300803b1d9e0d9a028d169010a019403d844d004600ec03e802f00a6111439d85550c3a236c386888f0d9610eca97805102f22f22042c03b005e033c0428ae4819f01ec9188064810b00ec017807b00ca11a402983951c9e2c4203dc03b00fa00bc0318b1300ca008c02980b7140210d446d858d07b6223c5f38213186a126466782bd0e6207b404240658046050401180cf01ea00ec03e802f00a6174c03d81e50aaa478c30e80c911a60afc1378bdd0642019203dc07d019e174c01180f50c0200ec0178ca50aba187446a88f5026e30a403d8cb7088a1c343719564826f008c06780f5005e00ec2ae861d119e45e402980b70c260e54078817b10d632dc0b681ed0596226c2f483fb0cd6563207ac03b00fa00bc0298b0708e6079416c85d31609033e01d802f00c632e48b48c35073e0b0c667402381ea008c54080ce81eb033c011805300c601f405b803b005e184c6618a01086a17d446788db078e16341ed888f17ce084c3398c3505b21264a9785fd0ad2333c2038409009221f428580db197a07042b3933704f9036e11786b1051a514405281ed2b66004a067c023007600bc0318b130d762c2a011c02f00a6118c0678023086e4ba42aa91e3237e032494c829d03a1008e067807d005e00ec0298463026e18042ae8023196e56f43d7402380fa00bc01d80cf00a6118c09b864b119e45e401180db0b79008e067807d005e00ec02980f51852111465885f50aba285423181370c02192c46a88f505b21b8c119954f0e0e1d143a186bf0d821b140118d5d24421c64ad781a902b6) (ReplayFast.packedGroup 6 0xdf4219892b281a1ff48d1822280cb014c116806280c308840c380891d39014e9898060804f10dc013829f039203b406e82af060207ec0488052804f009c21b91be804f009c21b809b019e01842ab918106423d1c023822d022e4d7c8f192e9029e031ca90807702460be409280650dc608f40c383d301123a4c29e8ee480cb155c023822d00ca08f40c383d301123bb2032d1e3086e1164244804723020b64116806501a2470c8e3892d0d4623d475e87e10e0a0664363818881a31d1c3f08197023e148c1264065a5d2011c8c082d9045a4a7410c812f24f23574295940d056a03443a3824300ca08a2092c1dd002e06a415886e304ce1a8c29590a88247009c08b935f29f64ba40a7918105b2011c21b80c700ee05dc2f584590136122406780610aae0c847a3822d08460c6419d86d9239647241a68165281a1f848e9811f024615b4243874708a2049449591c7035221cc129412585e60f4c0c141238296061c1bf815c823f090c0cb837f037d045e08282f7055e0242067c047235a4c4c038810505ee354c157819c80c3011c1169181050e0b640bc80cf02a2503437180608137011c8c082d9045a0f1c24180632ab205e414381510dc60bcc9448233067a50340f94027a30210dc4d481c9004e0fdc7a3402793520fcc013406185e608ca013c06113520f1c023918105b208b43f0830907ee1e1c95f80cf004e077c0ee828f0fde073a013c027029607840c3808903ee3afa013c02704b2067c0c0809b043e2302013cd3d032e009c8eb40cf82f20a1c0f98d3d02a1011e22c82b303aa4c4c1168047055245a42fd935f01e6460406781510382047c14240cf845a4604159931326be03cc22c81d50bf645a402382a9056e478c05d810900e628ec06492e902b60e3415d81f902960a04067855708a6045c1f88929125a205c09583fd0816219c41086570d0a049409181b105aa0d7a15dc22d23020acc989804705760af60a694fd0586057215dc2b326be11640ea9181008e4c4c11682a90bf603cc08f92ad058609da15bc27d03ba047c147404785664d7c8f180bb25d2011c21b8091055e0bdc3ee42b580123c140d891228567063c0ca84b28563471c0ee42af88b20abca7d81d5002a4ba2157c459086e17ac42292e881831e541a08ed3087a4c4c8d681ed01825472156cd5d088a0b1c8ec413d8c164f0c13485170389005e00b813c8553005cab74221802e088202cc01700b1099600b8264818b005c062429d802e519a14cc01728850a5e00b91f0851f005c5b74287802e2c6a142c01715fd0a0600b8c2284fb005c5c04277802e327a138c017164d096e00b8c7884b3005c6554257802e337a128c01719a9090e00b8cec847b005c6774239802e343a119c017167108c600b8bb68453005c6724225802e33f2111c0171925086e00b8d24842b005c689420d802e340a105c0171a51082600b8ba4840b005c6844201802e33d20fcc017186107ce00b8b0e83e3005c5c741e9802e32fa0f2c0171969078e00b8cca83c3005c66641df802e2e620eec0171789073e00b8bc28387005c5d741c1802e2bc20dfc017187906f600b8c628377005c62341b5802e31620d4c01716b5067e00b8be28333005c5e84197802e2fba0c9c01717f5062600b8c10830f005c6094183802e302a0bfc01715b905f600b8c0482f3005c5664173802e2d120b6c0171909058600b8d1882bf005c685415d802e34ba0a8c017168d053600b8ca08297005c6324141802e346a09bc017166104a600b8cba8243005c646410f802e314207ec4b70a9e44f207ac54f0b3d03ae30592a7271e091200dc7970f32006a072c7d901ca039e23282e681cb141499440d58c0615a450740d1802e30f43a38c5c819f005c62e8c2328f23192066c0172ade55c202ec07500b9032e00b82ac818f0684009821b039102a697b8288813f005c6188c6321323162042c017188e177c65a4081802e56d203fc427042901f62fc955680cb17e40564063802e020202fc42f08e239ec2ec810e80a34b3c348837680770a543184035802e342c00b916926ee311a017c6f51c05009e00b879f1879008e14a8a10803b005c0408b26802f009c01a8023003a077c8ed803b005e005a01dc05f004600d48b4803b004e00740ef80510b221a5c5b6405180be008c01a9169004e00740ef806300a21f8c1214051806a008c8b480e900761804013801d03be2df45da8b6b0c1e0142031c03b006a008c00e81df03061c8448b891d22f221a42be822480bf00d4011916901d24c9c01d8601004e00740ef8bbf16e216443078b8300a3019446f403b804e00d4011801d03be018c5e0932723b64c343f19385178e2e4c0ad8bbb173a164c26d4027806a008c00e81df004d00d6011801d03be0784234803505b24e14307809f15862b041e4803b157e14c405b889101de4e340e28303159e056c26d8ac88077008c00e81df03c211a401a82d9013e2b049c28ac3079245a433b806305da2b4201ac01d08d2008c0ef91690cee078401d8ac1006a2b3c031869715a100ee00e8469013d00d600e8023088a077c0f0806315a200d456482f10e1900d61a7801d0046077c0f0803508c6018c56886010af21a640e880f30aa653fc3718250806b007401181e103be11a455f8035159e45a403f8676806b007401181df002e))) (q (ReplayFast.packedGroup 6 0x1bd4030409d83e20f540d44055813a49a4011932702ba1f9c04e80d100aa1b8c05191cb0b222a3c080818f01a9028e01193270fce0344883409d81a2008c9938277013a1f9cab9815c813b015406884670c22028c2c38389013a0fbc053847b2a4614ec0eb9313031e12b204ed32701461844011820504ee06242d581e30a4a221442d80a30c22119c99382770dce01540118205089603440eb931301e603ec0c792b303da02740de80e30ac2051a051d327039e0b5c993824300aa008c13b80d1040a0f44067815b01ae130401180d1264e09dc02a82d7048608141e880cf02b6035c2338189053a51841c083750f0e028c46040d7a64e090c10281e3084e0dbc19e888710ce0d7c0fa80d703120fe4a3040d78d624e5a067d3270486008c102861108ce09dc373844b03ae537407980fb019e221442d92b3053606f206ac2430f66082ca3b87472211034699380d104ee1b9c06a40d1a64e0344934815c81ab008c993820501aa090c2248169037a035c0b48023264e09dc10280d504861124068815d037a1dc444240d5a64e03440ae816f00b103469938023040a11340b481bd08520344191827701aa090c3db888501af09ac1e881ce81ab034402c83f5068208d40b540d180464c9c0b4805906620344141824281a305a40119327031208140de8429079d028e051812c819b13cc95240c78e4e4af45c440b5881e503a049c6e30dce322202ac093264e073c06386db019a08142c387f100aa4e1410540558eb650541c680530a9e1ecc2cb84b70efa1e143c485cf0af2015487390ed21d6434c35286a70e160f5c1c9874c80ab50543c487850efa1d6c233861100b21f3c3e880b502ce16842cf825f00a9033606395090125031e99381cf0126090c0668469052e031a066c093235a4c9c12182050892073c049805301e603fc07d810304ee1b9c067888510b60bbc066829c819f11241e8932704d60dbc0de81e303de0a6a066c6e70a9e119c99388851116216c43788f509fe146438281bd04161afc194864f01b21532063d3d90e82119c99392690aea46b49898277037a03cc0bb844f09fe217c43983a11812062419681e28127008c8ed8059264e1f9c0668091a3b6016408184630b221a740e8930d01d204fa03bd20304a101863f3910680a701841d5809b00c2014c372809300ee05dc1c28091172e170c2e48bad1756121c3a386050e6902460b4809101360184029844b235e3c8c0b48091235e026c030805301260f441eb8ca71872338436385c919b617e43d0891701ae45e4a3c8cdc813705a4030805318aa0a540498ce30122112c99391db1a3a32f4363879c81270184029809108960c3422f92a7012603cc04d816918aa4acc430888b176619341eb80b31979026e030845f254e03cc029860708b64e140b48057264e02cc6268c53189e2da47628c2a8123008c67c809100c2117c95380f30046014c229889b125a21840f38169188102460308053004633e43728cd1173e024467982f30b9233c203bc0610c1601dc0ea40918b860182044c6f501263ffa030c06102d2043a030c06100460802030c061024249a40a0844d00c20484044825703863ca41ed826302f902260e1802304021124993816108620f4404184710bf2221411c91790626480c0a040838d8e10c4224808280c34c9c0b0806104ae113c011820102d2043c14a86c70f3a476c094408387a239e2030c16123b604a49c28057042a08e476281c280a7008c1d58053061a172464b85c31922181464086e329fe24ac49687fd0ffe01842e68c8a80c3153c25b85190a7e03cc2f08d3925a5014e03080530756170c1868c9d16fe049c0b48c211e520f441eb8c77016631b2029c3ab0ac6182c03b805303a901de207910480a70184186817700a62e14a7f892b0b9a1ff406a8b7a80a705dc18686f50b2e018403b8ad90b9a1f7c3c28279191e328c02980fd0a9e12dc2fc842b122e1a6c89d407780c20c34a7f892b0ffa03542e6844d22d2476c60e8c6b00e70f5c7944061861a182c030845f270a075464188a119121bd437185630b9a31fc13c80fc80c32b643ec830d18ea2de464485c32a52320a029d179117a53fc06a8c9c808f182407c403b83c606140f440278df2009c4078e9a804f06bc7b48f66804711cc22c822d2302011c01391690046214ca0c861100a609f40bc81dd002e00ec1474053804e011c8c082d9045a014c0308287050a1d1c374848705e624ac1198873281a020c0f9406180a61164013918105b2011c0118853283217ec0bb822d00c201dc12d406180a645a4023918105b208b43749377037e34f417981f9281a0242029c22d08b2009c8c080470046214ca0c861122d2052c15e8150804745a4013804723020b64116935f2626478c94b87b900e6014c01189a900ca022411e818107ee0182044c22d004e45a4989805300ca011c044809a80cb09f40ee9377051d008e9af80f3262645a40138047045a031c032827d03ba005c011828e818f014c8b49313004e011c116823d0137096c9bb81be80cb009c8c091e30f724c4c16c822d0302019424186f505521ef47cf40898112460416c818100a611640ea85fb22d208b43a38d3d06fa24ac3fe91a3012250349bb81f881234ddc0da4089a3020b640c0845903aa17ec9898027045a053403bc7471a7a) (q (ReplayFast.packedGroup 6 0x53ac029407192da014a033d3f500a745a40e0802304e2014c0a8844d03e601cc0bc4061a71a14c2029c06100e205fc02981c103e6019c38c8721046618442328795235a037412081050b7e10440148303064e0a9443240678d8e008c13881f302f20f5c92980670cb2056c06481c480e307cc0e0802304920ce40bc812f0de23b52029c1c1050a008c13881f302f20f5c326888522f215f40a8805300c310840b940538d8e0182023c023008e014c085812280a7011c029804700e233e4590820126ee31fc03f811119ed01fe0238b2100e233e410092af0d8e03cc84d8447254d01c602382010c12119c9ae9365008e08042498cf716421b649568053a2d23102023c053008e022404d8c8f00e2347459a94fd22d23152038c08901362cd40238c8f00e201fc07b81250896091c2e8409b80fe011c3bc407d8bce2192023c047011201c403f81030136043c68e85bb270a3444080807c821f044403f404780fe0c34023839115d5040e03f80710989011e03f808900e204441c88b6918aa314c4fb8ab9008e03cc0828c2b0aae0f5c1a988230e263132076c33707220ce2044c0ed00a601fc8b487b300e211a4088808881db45a40764089866a0222076d1af22de01c6029807f0b8601fc076809b00e21f7c08181db176245a48aa8b68820711a403f80710fbe03b404d844d01322ccc563842b0f4e040c24b80b308822c240398aea80e301fc2e48469013203b404d8605089a1b8c3dd892b0ffa01c496992a902ee125c08187470b4615a45d581db165901c6076809b089a01fc234800b2786152c30585c901e601c408782610a1645a413485f3066a0ce42bb84630c9212ac432410f81da4a5404d407180fe11a41c2860b0b9203b404d844d2396472481686f522d202547d7873f039a01c4182830b0d721bbc34786950f1a0f1c1d4810f2aba02c410b88c1024d043e51c8d5326460fe2076c07f0f2a4c4c06e809191421f64919813d0e0501fe029812900a60994095813f00a604dc09081030fa605841328469018a070c1a98239084e5224444826f111623d4048810f0b7e02642ab818106d20e6c3a0943902961b6403f80ed03660bac383410f827e014c09b8121020611243e9816104ca11a406281c3084e522444588f5110e219c3c7833d01220c44087844102f603c40ad855706be03dc373846d0e0a07d41498f5a827f014c0318136824304fc2348053026e03140488477110a222c43788f50eb6048417a814c824304fc0a0816108d2014c09b875b02960994062809108ee221c43391e501e203bc08783110d8e0484368818d02f905362348053026e159c2ab858703161b6404c87050c061afc1e1958d0dda142caa881208297014c09b826508d203140488477110e45ec8f2815b02f6043c36392530e320d742b385570572000c0648fd11f610506029812d026d04fe02981370386099411c806306a61f4c0b0412d8fa6018a095d577028104a60e181db026d049e6008bf5180e42645f0409b828217245d98d171a22049c68e809b1d8a32f204dcd171766026c0118cf9028202cc21e81271a3a10ac081818107a2071c0ad81b704de2224a9b4127870a050204dcbb30136008c67c409b83b6026c59a4125864a3152091c0531641009e37c8027034e068a08fc3d31949046e08d83db07b2079208dc19307ae067a08bc28b07f1040e029810300463342081c257022e040c670811b0fb212043bc411ba842338a08bcb1703b62e5a081c38504ad0406224844d19c503f6186805481db076ca8340dda62601c48d640bfa71a183c05f869903a5030e061858880f71aac103828c808707b41dd8012803b03f400e81bb01da110c021829f08c6459c0e3938d07fe15c406e83b303da01ec18740ff9a7a094207ec0fd01da4e3418040fd803a06ec076879308c614e4874825103ca03f4308860f02be083469e820881fb118c00e81bb01da55ec02140ed803a06ec02a82710196066c30893131122459c0aa81fa81c73b1410240db803a06ea06cd20d241d035606a81f881af43e437e90fa81ab1b1c0f140d183b62002067c3d107ae0962051c1e5040a089423782508123070c09483d7040101661f780da803b0074128805504e20244065815f04124e3404281e51a7a02642988058810b015413880cb02be0944228848a803b0154138809101961e4c0af82ab088a4ddc0b6801d28921b5c1a083e90a9212fa00ec271019611149c6801d009202143b9818c810b08241388f470326021419c91d68123015400e82710c2246b404880f3052e118404fc6d925590246233861129ba082402a801d04a20a5c048822508de04340f240918c22119c3ca80910bce48a4432409188ce1844a6e9313235a041418180290c221e5408d81a102ae561a02cd37702d901568ed8023012205a4993805900aa0a3c14081bb03f2112c1eb87e3013d015601180cf03ca028c02c8055270a094423787e30449033e05180550d8e01640489385019e096404185f90fc607a2067d38505320f5c03090990fc6088a051c0550d8e008c02c8091041209f40f8938508960a543ce81de80c3112c14a87db0c99016602a80a300c2016498680e9262646b409680f30082354c0a384010b0d028e0308023012205a49938281037607e42258313051e0f5c04f406180b2024401193270552) (ReplayFast.packedGroup 6 0x17243c285cd23b64c3488283b7081e4aa490881d5026207fc032406f80de029480e81212051029609b8127203101869938060813f022c0dc4095a2324434091911281231c3c3c6407380e60174104408da676014a043d0e321de0494770406fa04e406c091903280db0154029405f805e00f68b4805f007a0a3a02fc03d00aa014c02f812d039d017e01e805500a651648d680f3013d00f6233861129ba07540108795012100be0ee802f070a2f1a017c05f172600f422f802f00da2b440ee860b22d22dcc0ea938529ba53f40c78bc1170a068408281c50606056c4f08bba80bf0774059803d805e00f4231802317522e7422481dd0c1607541ff9169012a2f1c5b98b930b26017c39085c9177500f65ce806f00da2b44080802317522e14224802f01e626ac8b4823f05421bd45b983352566384476f84291c1e3ffc42e88630ab60464043808d09e24794441833f22ba175c01e86c50d82080c08e83ea80df07742af802300da2b4415086f50aae43d48b48334805f1c54011806d15a20aac0ee8ab9170a0cd4150802e80db01b407e82a101e605a45b981dd15b21f7c2e6814b178d01b60ee92a9220901760398251079a079202dc05304a209640ed810280731e249e14037815a00dc5f483cd17bd00de95e811e806700cc7568eb102463aba019c033203a049481440338256011c80c4013817614c40844001923641c403680010a063afc27b906b09d641b402d801300661a0c01b80bc806700cc32d91f7027e202201bc06d0002140c75f8fc90232044c0d581a51e3a05147a4401380da00042818ebf123641c412e80a8800301b42e680af20d601b4000906d09e63afc019891b20e2000c7a78037000241b448d90710006004c83c85af00ba3d4a009c91b20e202bc835865b002601b434094a4806f01b4000906d09e63afc01b8002802701b4000906d09e63afc001891b20e209244608013006f3d2408a80fe8027000c0698f52800302bc8358003123612d40328161006e004c000803901a6057201cc91b00de2712009c003015e41ac48d907100263e9478e401382c2000c057906b123612d4032803700720006034891b20e21a0c0368249014e02940b288e711ca47ac37b8b4d1e3a02ec00980010a6a41d4ac9826d05ca08ac82c4001800248e20b2c24912360db483841618b8a01b2057c06d123641c427e8ebf00de41a4148825d02c206a2036c91b20e201b475f812b20da02bc036891b02ca0a2c46090711d7e045c001804720d6148478e8167034a3f220b3c1a90ac63f2408c8aba82cb246c838806d1d7e04ac0b3406d80da02a6834806f8f1241ea036c91b20e20f1c036806f000501b605483c7123641c4036906b024641b40b592f702e101b605483c71236011428f852120e60b740b78fa720ba0a3c0b8806d01564c9c0b24171938a0a240d4416f8a2a148454f85a90b3207120b5d05d015f09e47d340a9878e246c05480af0005059e97b906c815f41c42b180b1051201b497b80ab20da0114091906a8153246c838806f826e049c835906d008a01bc05480ae82cb1b1c0e7416183623f2209fd1eb027d057629a907482a300349a441459eee093c7d3413ba54a21dc0a2413580aa182c09d813511bd05362e6813c829704f44024141824e048c898413f89964942023c4dd008d02360468046810f021c023413d8a9e011a09bc4d9008d04ae26b804682531354023412789a6011a092c4d1008d048e267804682431334023411d8972011a08bc4df008d0276906809c82230064086404388be010a075c17101d503e632484aa81bb16d427d40cf89da00b2063c3db07ae0f445ee40ad8e4e031c5a940a3838a01048ca4021877a16fc010403d8a8e17742a1402181460154531802101f20c5c8d6931301ba06449c280730746014c95d9169034200f446481c50082013408e8567015a3fcca91896303b606a2056c787022d028e02a8053025a03e418b8205041216fc051822504aa17e436c91690376155c0564073819e01ca07cc60d01f1043e03180528207031402940f78b9218848d040938126076c07b408b8116011a080c551008d03fe0a2805281af43cc06b90f30dfe1c0487f40f78dc61b9c58140f5a12252b2016d3270059032602385b9204902f6019865b09ba4e5204ec4c926fe0c3a04dc4b7008d02260eb81d510ca093c4cb4083a3e6520203fc11b013a0822039c1df079207c2038c1e5041a03fc0af40658a1203d40234035841200b40f88427006a01848b781dc80c304b4029403580a6018401a91690842019201ac05300c201c421081db006901c60b681db04f90186029806103b60072030c06105b210849c68445005a014c0f881dd041245a4226828f00c63ca413f909b07aa077c35f81a9031a1da43d8402d80a60314016896d0842512435f807300e200740ed81dd2a76077a038c0c502da076c0384073818a25b421082e500e2076c0424071884253ac032402d868210fc3c9802d0dae0fa411d87c6805b117c1a08793005a4c7c1bc82ac805b4e343c9843f2a3a117c01681d103da02f40e4402da43200b2033c44b1439014e029806707d2019c029810d08be17c2033c0530046019ca06823280cf05e403381730bf20a1c138808322d20702033c28700ce01c40a8817900fe01cc0e0407f84e20f442288f2880e7)))) (q (q (ReplayFast.packedGroup 6 0x43c01187e7000a00a4062800d07c2086c114836900621d0401094390d8e508a009c013263d00be01480c50046005401480c50216043c00683e1004611dc4429179000a00bc02d8181006207e4444826f013e221c8bd80610b9600ea018c01302f50056002805c802700549898029018a008c002807302b6042c087800d07c201c423b8885111245e41378bd9000a004c11e401580520314011800500e600340bb8d53253200540388477111209bc2e5809e805f016c1be81e0802b00340028d5310a600548d6402d800a090a014c02303b6003406d80050882034c0428070802753fc03b400d8046042c006802d017e4c7c8ec938d002616fc1db4021837a07e423781b4803f472406b40178096051a007c1b1035a069c77c8f8b07323ef2003d0ef0246438a002c0070c22515c0078005000e015c000810f0b0e1efc37686eb064e007c153400f800e46b400380050c22117c1748005000e015c76e8053021e503400086110f66117c06d83350fa6118402f83ef029202e40ed821d103604cc7f983d703f1001e0118055021e001c0818005001e007401087891fe601fc00b84250102128c13d402180420fbc0004021800a001c02a800f003a040c000831b0102008400bc055020645bc00b802e8043172c046400f80a6032c15486f51ffe55e419a4007800a117c02b802300a6032c0298023088a00d4386824103b61afc2fd815f003a141c0b6400588be015408780230002001c3f380cf0d324c7c8ec938d03a20edc00294d4800f000402a8053000e0fbc087938507c2008c3d9842100be076c0608038800f000402a800f0c22001c11783ef0eb611841938227003f10441a3800107de4cb40ca86af031a02dc0d0820f039601649ac866c800f007c018844100aa008c00781030002117c01e8021012e161c1f7875b0db200e401483d703d2078c2198f3b0bf2112c4428a1d10b6001a014c02300aa040c007803d0042025c01c85870db21d6c00083ef0062110422f8477110a216c01481e903c610cc2fc844b143a001e003817b01e21afc2778210805301540118103001e00f40108097007211dc444826f110a216c2c386d90eb600041f7803108be00a410d827702c606dc0bb95688053221442d83ef08823b14111817b01e2112c1088007009a010401484c30b5900e611280e303c900c602a8103003e008c06d800f007a00c41eb83352b2a0002018c1e903c6035421985f900cd007e030800f80aa040c0008023021e117c3f38035006200e4007801f01b5003e02a810f00461f9c222800107de117c195938d001d00a61f7823700f5003e0ba800f0421007e029810f0fce11143c983ef0206012419a80810052222c47a8043007e05d41088845003e1da431a4043852211ec08081ea807301540818031076e5554011810f0fce00d4000805307de0074109822f01020124021802900b200fc44581010cda23d40f5403180460154087931f0fcd00a623a8477089a005e1eb81e0801f0d1c151400d8042032a000c00f001a00048ed81028003003c02a8023001e00348b480010236043c19c9598800345a4011800f006a082400081ce801f02a48b4860b0052003c8df81c9038e037c12280a3082e005c086940d022200c49e1803900f2020c999851b23e617042bb870f288101e603c92d300ea038203cc07901c100c68b480a9002e0434011800f038e46fc0e480df04960cbc014855f0a42189401892d300f2021a018d169015200a400791bf0392037c0e38017021a157c29086250046092c1978075010d005e00780a9038e46fc0e480df0496005c96981090b920eda00bc5c92531003e05480290c16103c2098415255253740ea800f03420224ac9819104d24f0c28d80c7013a0382007c60b081e075405481c5029e031c00b800f0185005e0548029081e104c954843d038a182c0ea814f01d200c42af94dd0212005c30594dd01b2189475480b31fe900c621e81c5081e182c0ea814f01d211149548413015200a48b480230b8600c2063c02301d900de06380368147106c20a8245038d022630580ef0342145c242814f032225340444017802e45a401180a301d60ce400685cd038a053c0e4840f01d2005c0148f51010d030e0e48415081e182c46f81c5048a030c8ca40eb8c4a0032074d23b0b1603aa051c00d038a053c0e48413081e182c46f91d9002e00a48b480230d26028c9c2803081c31e1403240318a5e14a428884f90bce019419c80308147170c0ce4029805201ac35a94d3038900a630592d303aa01a420794da802f4414006840f08aa005c95480fb081e1154052938500ae09cc0c780e1014607140a3923b0aca21dc3128086802f02942b180e9261a1a2c0a3400d80aa03fc011805303b600d401e80ca8003008c01e802f089a0a3c21481a9025e07c41ea81f7213211c40008231110a0cbc8bc8463016e181c3dd8fb30db2003412081c70946183c0149373002d003605b841108260034014830301de06842988159031e005a006c4630032003408395450601034e06981c881ff008c8b480da81a746b41a89312815f1a3c35982c923121ddc05740bd8ac6015205dd1392296049478340b3824a43ba057c7c901ce0522054c0a50ac64414074930d081e051c0a1804101f60912053cebb204a049481840a5826a01549e1860b0b86) (q (ReplayFast.packedGroup 5 0xf401a802d005e01fa009c063035a01ba006c3e71f45002e00580832139002e010802f23fa00b401d800d003e004c0059313007200049ec945914720a344528290801700b4009803b001a002c6a981d303aa118c76e400b805e00b40108037002600ec00f800d001602048fe80232692463c3388637070e01048e4801529ba224405a833501ad00560558089002a0a34148920105fa0162020c63b0076146c99988651f5e15dc231959303a500de01d800b009e4d24338863b006e455c9994037a596235c02640138076007c0068021005e004a00fc785006d004e009804508be01048fe80010cda3b72009c67100a6015c965400d814a0084017800d0ce2004c01d80490072007c0434081805a00bc0108080811302240459113022e4452045c12b0252446203fc5f3102203743c6406380fe018a044cee71dca049c7744085807600da039c085012901c605e80a500e201cc090813721cd02160428121026e4452043c0bd001a4d22042d10f024e442a041c03d0b1e148428a8079009e054c8ca4081a4224b3c31b815080ff01fc09381371efd01fe7c481211f0501f634786672642016c9044071817a029403890f080ef01dc8a3912d008e3be202cd05f0081015602a805903f901de03b812302563bd203dc02f005a17bc02e8faf004d01e600e85f280ef3bfc092913480eb0e9c030406d80da01d409b8121228901d68958127226501ce86f90e1024e4372031c0631f1901c6872812321bd01b68a68141227d019e01f81d500ea21dc231887905f5018e7c381231f010016057800480c303d4002405d81ee001202dc0e500090166073800480af121400240558f920012029c273000901361228004809727dc002404990260012021cab9000901069538004807f4b4c002403d8c42001201dc60b000900e63ec8004806f189c00240358c4a0012014c0050b9a00142e1802880631b8c02f4029800a158c052813b006a00a476d90e5025600c201ac0050b9a001401680290ac6029400592a500621a8c872812321be182c07e800d006a035c01e86f4806b07643384031800a00a42b180a521e21e1456c402f8b920012016c5c3000900a60a6800480431734002401d800a173400540179f723eec0918fbe802b00dc0564005800a01b2009d22b001b02940228016800b008c006800504110036002806308d2003401e87e6801b11a4002810b00690016085800d0046004c0028029018a01c430884670f2a007403e4013804600a4062810b021e00341f0801508ee222c44488f504de00bc00987e7005a00842e58477111209bc0458101013e23bc068402d86a61c2401640218216) (ReplayFast.packedGroup 4 0x40168021000653e43bb8023017a026401a800b0012029c0068011816208fc00b806080031ddc016802100061e0401e8001069618bc07c8d9100960672000c0030052004400d85110001006604d937c800300040e4841100490046002802d0042000ca7c801d006a02f4005802f0bda3ebc2bb805d002200640558026805300140168021000653e400e8035017a002c017851700363ebc2bb805d0032533c013c02700be1b8c05d401b807a01e2002c003007a1a3c00286ef0a2201e40018005239600f40178faf20590016010800300fa0014357868f0eee00f401a800b005a00bc3d9805b00aa017c37985110d7214b403d8577003204e2001c0030f0a021200bc6ab0d5e006c01d815702aa563c0124013876e4d62001c00b0042000c0328279004200b4005800300ca21dc01f4003800600dc0058021005a033400b8073005200b4010800b019a01cc01b8017000600040508013029e01d2014c3990025000e01680cd004600b400180290131000e010809b027a008401b800b002e0004124806b00e600b48a0807121ca1df40558a3904ea01b4015838d011e000a01bc03700d205dc01f4037806e008401c8029299d00e601b802100524d640e240378016008401680cd00e6069c037401f80ba054c93a8090802f04f400b4015803a))) (q (ReplayFast.packedGroup 3 0x1600180bd004600b404c802101360024001800500be1ecc37a8001004600b405e8099007a152c010802f000e2e84816804302ee0054079850b0031001e001800500be1ecc37a86070db2008400680350a96002c22687bb125a23d43838007060a010a002c023005a000c05e80990042026c01680210006003400080350016001401880098042000c05e8035001a003c88b400580120012006c01d007a02f413c80668013450c0239128800b452c0668f06800300043bb8005287200b4010800329f2008c05e8099006a002c0048011229602ec0068fc50b3a457a008c093006100360008003017a008401680108013) (q (ReplayFast.packedGroup 2 0x16002909d00021e243c5802100ed001600087890f160084041807680070004010802d01620fbc51c40018012000c01a931d000a000405e800b004200b401780070a2e072421e8051002600ca004c003006a4c74002800100160084016802f20ca01440644007800600f403c8001003a00d4016802f003d) (ReplayFast.packedGroup 1 0x600043c480848007000c010800c800702f40108005000600f46c8823f007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39950 : (runProg 6 (evenMask 217) (s39950,get4 s39950 0) p39950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h64 h76 h78 h79 h80 h102 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R (R Z7431 u24 24) u80 80),(R u1 Z3 1)⟩,⟨Z906,Z4394,Z906,Z906⟩,⟨(R u29 Z1472 29),Z5375,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z6452 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z147,Z3596,Z7514,Z147⟩,⟨Z1033,Z4584,Z1033,Z1033⟩,⟨Z1647,Z5535,Z1647,Z1647⟩,⟨(R u49 Z2577 49),Z6692,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z3848,(R Z7679 u24 24),Z332⟩,⟨Z1182,Z4824,Z1182,Z1182⟩,⟨(R u108 Z1861 108),Z5737,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2852 56),Z6876,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z522,(R Z4064 u76 76),Z522,Z522⟩,⟨Z1354,(R Z4974 u76 76),Z1354,Z1354⟩,⟨(R Z2157 u44 44),Z6180,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7249,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,(R Z7449 u80 80),(R u65 Z29 65)⟩,⟨Z941,Z4444,Z941,Z941⟩,⟨(R u93 Z1497 93),Z5425,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2466 108),Z6497,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z179,Z3647,Z7542,Z179⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨Z2626,Z6769,Z2626,Z2626⟩⟩,⟨⟨(R Z374 u24 24),Z3878,(R Z7726 u64 64),(R Z374 u24 24)⟩,⟨Z1232,Z4849,Z1232,Z1232⟩,⟨(R u102 Z1963 102),Z5841,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2965,Z6951,Z2965,Z2965⟩⟩,⟨⟨Z567,(R Z4103 u76 76),Z567,Z567⟩,⟨Z1384,(R Z5005 u76 76),Z1384,Z1384⟩,⟨(R Z2211 u44 44),Z6264,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3182 u64 64),(R Z7305 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7475 u80 80),(R u65 Z63 65)⟩,⟨Z984,Z4495,Z984,Z984⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5454,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7584,(R u65 Z232 65)⟩,⟨Z1124,(R Z4738 u76 76),Z1124,Z1124⟩,⟨(R Z1812 u103 103),Z5636,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2738 56),Z6795,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z401 u80 80),Z3991,(R Z7775 u64 64),(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),Z4892,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1999 39),Z5989,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2999,(R Z7078 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z714 78),Z4274,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1410,(R Z5046 u76 76),Z1410,Z1410⟩,⟨(R u108 Z2273 108),(R Z6332 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3243,(R Z7376 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z7495,(R u1 Z101 1)⟩,⟨Z1017,Z4535,Z1017,Z1017⟩,⟨(R u93 Z1592 93),Z5498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3773,(R Z7646 u24 24),(R u78 Z284 78)⟩,⟨Z1146,Z4798,Z1146,Z1146⟩,⟨(R Z1840 u44 44),Z5670,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6828 u24 24) u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,⟨Z1329,(R Z4952 u76 76),Z1329,Z1329⟩,⟨(R u102 Z2069 102),Z6080,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3038,(R Z7127 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z797,Z4328,Z797,Z797⟩,⟨(R Z1438 u60 60),Z5342,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2306 45),Z6388,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3303 124),(R Z7412 u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7435 u80 80),(R u1 Z12 1)⟩,⟨Z922,Z4414,Z922,Z922⟩,⟨(R u29 Z1476 29),Z5381,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),(R Z6472 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z158,Z3616,Z7520,Z158⟩,⟨Z1037,Z4651,Z1037,Z1037⟩,⟨(R Z1655 u80 80),Z5541,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3854,(R (R Z7687 u24 24) u64 64),(R Z349 u103 103)⟩,⟨Z1190,Z4828,Z1190,Z1190⟩,⟨Z1867,Z5745,Z1867,Z1867⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6887,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z536,(R Z4071 u76 76),Z536,Z536⟩,⟨Z1358,(R Z4980 u76 76),Z1358,Z1358⟩,⟨(R u108 Z2166 108),Z6196,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7259,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R Z7455 u80 80),(R u65 Z34 65)⟩,⟨Z958,Z4452,Z958,Z958⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3654,Z7553,(R Z188 u76 76)⟩,⟨Z1091,Z4703,Z1091,Z1091⟩,⟨(R u102 Z1749 102),Z5591,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2652 u60 60),(R (R Z6781 u24 24) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z379 u24 24),Z3882,Z7737,(R Z379 u24 24)⟩,⟨Z1239,Z4857,Z1239,Z1239⟩,⟨(R (R u102 Z1972 102) u110 110),Z5855,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u124 Z2973 124),(R Z6991 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z573,(R Z4116 u76 76),Z573,Z573⟩,⟨Z1389,(R Z5011 u76 76),Z1389,Z1389⟩,⟨(R u108 Z2219 108),(R Z6300 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3202,Z7309,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R Z7480 u80 80),(R u65 Z67 65)⟩,⟨Z989,Z4510,Z989,Z989⟩,⟨(R u29 Z1554 29),Z5462,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3735,(R Z7622 u64 64),Z247⟩,⟨Z1132,(R Z4744 u76 76),Z1132,Z1132⟩,⟨(R Z1817 u103 103),Z5642,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2752,Z6802,Z2752,Z2752⟩⟩,⟨⟨Z406,Z3998,Z7789,Z406⟩,⟨(R u93 Z1293 93),Z4903,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2003 39),Z6000,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3019,(R Z7083 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4292,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1414,Z5314,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6343 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3258,(R (R Z7399 u24 24) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R Z7501 u24 24),(R u65 Z115 65)⟩,⟨Z1021,Z4547,Z1021,Z1021⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6656,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3797,(R Z7655 u24 24),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1165,Z4802,Z1165,Z1165⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R u39 Z2807 39),Z6833,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z485 u14 14),Z4030,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1335,(R Z4956 u76 76),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z6112 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3079 124),Z7177,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4346,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1443 124),Z5352,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R Z6401 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z7417 u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7440 u80 80),(R u65 Z21 65)⟩,⟨Z926,Z4422,Z926,Z926⟩,⟨(R u93 Z1485 93),Z5410,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6479 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z163,Z3620,Z7525,Z163⟩,⟨Z1041,Z4667,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6730 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3861,(R Z7696 u64 64),Z357⟩,⟨Z1196,Z4836,Z1196,Z1196⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5773,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2928 113),(R Z6935 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4079 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1368,(R Z4989 u76 76),Z1368,Z1368⟩,⟨(R u108 Z2178 108),Z6216,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7285,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,(R (R Z7460 u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z968,Z4467,Z968,Z968⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z6532 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3684,(R Z7563 u64 64),(R Z192 u76 76)⟩,⟨Z1112,Z4707,Z1112,Z1112⟩,⟨(R u102 Z1756 102),Z5601,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 Z2674 124),(R Z6787 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z385,Z3886,Z7745,Z385⟩,⟨(R Z1249 u120 120),Z4863,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u39 Z1978 39),Z5956,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2984 124),(R Z7052 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z582,(R Z4120 u76 76),Z582,Z582⟩,⟨Z1396,(R Z5019 u76 76),Z1396,Z1396⟩,⟨(R u108 Z2224 108),(R Z6308 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3209 u110 110),Z7314,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R (R Z7485 u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z997,Z4516,Z997,Z997⟩,⟨(R u29 Z1566 29),Z5468,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6588,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3759,(R Z7629 u64 64),(R (R Z269 u14 14) u38 38)⟩,⟨Z1137,(R Z4750 u76 76),Z1137,Z1137⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨Z2778,Z6810,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4003,(R Z7814 u64 64),(R u65 Z440 65)⟩,⟨Z1309,(R Z4940 u76 76),Z1309,Z1309⟩,⟨(R u39 Z2037 39),Z6020,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3026 124),Z7087,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4306,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1419,Z5322,Z1419,Z1419⟩,⟨(R u45 Z2297 45),(R Z6353 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3263,(R Z7403 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R Z7506 u24 24),(R u65 Z125 65)⟩,⟨Z1025,Z4551,Z1025,Z1025⟩,⟨(R (R Z1628 u24 24) u64 64),Z5519,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6672 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3826,(R Z7661 u24 24),(R u102 (R u78 Z293 78) 102)⟩,⟨(R Z1172 u24 24),Z4808,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1852 108),Z5710,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2835 u120 120),Z6839,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4043,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1343,(R Z4964 u76 76),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6136,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),(R Z7199 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1450,Z5361,Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7422 u64 64) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R Z7444 u80 80),(R u65 Z25 65)⟩,⟨Z932,Z4427,Z932,Z932⟩,⟨(R u93 Z1490 93),Z5419,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6488 u24 24),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z167,Z3639,Z7535,Z167⟩,⟨(R u29 Z1051 29),Z4672,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),Z6753,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z364,Z3874,Z7706,Z364⟩,⟨Z1200,Z4843,Z1200,Z1200⟩,⟨(R u102 Z1956 102),Z5781,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2946,(R Z6944 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z557 79),(R Z4094 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1380,(R Z4997 u76 76),Z1380,Z1380⟩,⟨Z2205,(R Z6232 u64 64),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7295 u24 24) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,(R Z7465 u80 80),(R u1 Z43 1)⟩,⟨Z972,Z4472,Z972,Z972⟩,⟨(R u93 Z1530 93),Z5444,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6540,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3708,(R (R Z7577 u24 24) u64 64),Z218⟩,⟨(R Z1118 u24 24),Z4732,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1771 39),Z5607,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2719 113),(R Z6791 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,(R Z3975 u76 76),(R Z7765 u64 64),Z392⟩,⟨(R Z1253 u120 120),Z4884,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u39 Z1987 39),Z5976,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2988 124),(R Z7069 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z590 u44 44),Z4266,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1406,(R Z5040 u76 76),Z1406,Z1406⟩,⟨Z2241,(R Z6316 u80 80),Z2241,Z2241⟩,⟨(R Z3234 u64 64),Z7354,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z7489 u24 24),(R u1 Z91 1)⟩,⟨Z1004,Z4530,Z1004,Z1004⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5489,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2524 49),(R Z6600 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z3763,(R Z7638 u24 24),Z276⟩,⟨Z1142,Z4789,Z1142,Z1142⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨Z2787,(R Z6818 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R Z455 u77 77),Z4008,(R Z7845 u64 64),(R Z455 u77 77)⟩,⟨Z1322,(R Z4946 u76 76),Z1322,Z1322⟩,⟨(R u56 Z2047 56),(R Z6044 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3031 124),Z7092,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4318,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1427,Z5335,Z1427,Z1427⟩,⟨(R u45 Z2301 45),Z6368,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3296 124),(R Z7408 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R Z7510 u24 24),(R u65 Z129 65)⟩,⟨Z1029,Z4568,Z1029,Z1029⟩,⟨(R (R Z1632 u24 24) u64 64),Z5527,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z6683,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3831,(R Z7673 u24 24),(R u39 Z316 39)⟩,⟨Z1178,Z4814,Z1178,Z1178⟩,⟨Z1857,Z5716,Z1857,Z1857⟩,⟨(R Z2839 u103 103),(R Z6855 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z515,Z4048,Z515,Z515⟩,⟨Z1349,(R Z4968 u76 76),Z1349,Z1349⟩,⟨Z2136,Z6156,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7206,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z900,Z4370,Z900,Z900⟩,⟨(R Z1460 u76 76),Z5367,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2335 45),Z6436,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R (R Z7426 u24 24) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z7432 u24 24) u80 80),(R u1 Z5 1)⟩,⟨Z907,Z4402,Z907,Z907⟩,⟨(R u29 Z1473 29),Z5376,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6456 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z148,Z3613,Z7516,Z148⟩,⟨Z1034,Z4586,Z1034,Z1034⟩,⟨Z1650,Z5536,Z1650,Z1650⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,(R Z7680 u24 24),(R u79 Z334 79)⟩,⟨Z1183,Z4825,Z1183,Z1183⟩,⟨(R u108 Z1862 108),Z5738,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6877 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z528,(R Z4066 u76 76),Z528,Z528⟩,⟨Z1355,(R Z4977 u76 76),Z1355,Z1355⟩,⟨(R Z2158 u44 44),Z6184,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7251,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3397,(R Z7451 u80 80),(R u65 Z30 65)⟩,⟨Z953,Z4447,Z953,Z953⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5426,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u108 Z2467 108),Z6500,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z180,Z3649,Z7543,Z180⟩,⟨(R u93 Z1077 93),Z4691,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1735 u38 38),Z5586,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2628,Z6775,Z2628,Z2628⟩⟩,⟨⟨(R Z376 u24 24),Z3879,Z7728,(R Z376 u24 24)⟩,⟨Z1233,Z4852,Z1233,Z1233⟩,⟨(R u102 Z1966 102),Z5842,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2966,(R Z6970 u64 64),Z2966,Z2966⟩⟩,⟨⟨Z568,(R Z4104 u76 76),Z568,Z568⟩,⟨Z1385,(R Z5006 u76 76),Z1385,Z1385⟩,⟨(R Z2212 u44 44),Z6272,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,(R (R Z7306 u64 64) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7477 u80 80),(R u65 Z64 65)⟩,⟨Z985,Z4496,Z985,Z985⟩,⟨(R u93 Z1535 93),Z5457,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R Z7587 u64 64),(R u65 Z233 65)⟩,⟨Z1125,(R Z4739 u76 76),Z1125,Z1125⟩,⟨(R Z1813 u103 103),Z5637,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2743,Z6798,Z2743,Z2743⟩⟩,⟨⟨(R Z403 u80 80),Z3992,Z7783,(R Z403 u80 80)⟩,⟨(R u93 Z1286 93),Z4893,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2000 39),Z5992,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z3011,(R Z7080 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4275,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1411,(R Z5049 u76 76),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6336 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3245,Z7390,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,Z7496,(R u1 Z102 1)⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5501,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2531 49),Z6624,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3774,(R (R Z7651 u24 24) u64 64),Z285⟩,⟨Z1147,Z4799,Z1147,Z1147⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6829,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z475,Z4024,Z475,Z475⟩,⟨Z1330,(R Z4953 u76 76),Z1330,Z1330⟩,⟨(R u102 Z2071 102),(R Z6097 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3043,Z7165,Z3043,Z3043⟩⟩,⟨⟨(R (R Z798 u14 14) u15 15),Z4330,(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R Z1439 u60 60),Z5347,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2310 45),Z6392,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3306,(R Z7413 u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7436 u80 80),(R u1 Z18 1)⟩,⟨Z923,Z4418,Z923,Z923⟩,⟨(R u29 Z1477 29),Z5398,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6473 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z159,Z3617,(R Z7521 u64 64),Z159⟩,⟨Z1038,Z4654,Z1038,Z1038⟩,⟨(R Z1656 u80 80),Z5544,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2590 49),(R Z6708 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3855,Z7688,Z353⟩,⟨Z1193,Z4831,Z1193,Z1193⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨(R u49 Z2895 49),(R Z6932 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4074 u76 76),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1359,(R Z4981 u76 76),Z1359,Z1359⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7264 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3422,(R Z7456 u80 80),Z35⟩,⟨Z959,Z4462,Z959,Z959⟩,⟨(R u29 Z1504 29),Z5433,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3656,(R Z7556 u64 64),(R Z189 u76 76)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨(R u102 Z1750 102),Z5593,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2663 124),(R Z6782 u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z380,Z3883,Z7738,Z380⟩,⟨Z1241,Z4858,Z1241,Z1241⟩,⟨(R (R u102 Z1974 102) u110 110),Z5856,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u124 Z2975 124),(R Z7026 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z576,(R Z4117 u76 76),Z576,Z576⟩,⟨Z1391,(R Z5014 u76 76),Z1391,Z1391⟩,⟨(R u108 Z2220 108),(R (R Z6301 u24 24) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3205 u110 110),Z7310,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7481 u80 80),(R u65 Z68 65)⟩,⟨Z991,Z4511,Z991,Z991⟩,⟨(R u29 Z1555 29),Z5463,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6577,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z250,Z3741,Z7625,Z250⟩,⟨Z1133,(R Z4745 u76 76),Z1133,Z1133⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u102 Z2768 102),(R Z6805 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3999,(R Z7793 u64 64),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R Z4937 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,Z6008,Z2030,Z2030⟩,⟨(R Z3020 u60 60),Z7084,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4294,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1415,Z5315,Z1415,Z1415⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6344 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3259,(R Z7400 u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R Z7502 u24 24),(R u65 Z116 65)⟩,⟨Z1022,Z4548,Z1022,Z1022⟩,⟨Z1612,Z5511,Z1612,Z1612⟩,⟨(R u113 Z2551 113),Z6660,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3799,(R Z7657 u24 24),(R u102 Z289 102)⟩,⟨Z1167,Z4803,Z1167,Z1167⟩,⟨(R u108 Z1849 108),Z5697,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2828,Z6834,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z491 78),Z4031,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1336,(R Z4959 u76 76),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6120,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3080 124),(R (R Z7190 u24 24) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1444,Z5353,Z1444,Z1444⟩,⟨(R u109 Z2320 109),(R Z6404 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z7418 u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3363,(R Z7441 u80 80),(R u65 Z22 65)⟩,⟨Z927,Z4423,Z927,Z927⟩,⟨(R u93 Z1486 93),Z5411,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z6480 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3632,Z7531,Z164⟩,⟨Z1042,Z4668,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),Z6737,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z358,Z3866,Z7697,Z358⟩,⟨Z1197,Z4837,Z1197,Z1197⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5774,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2933 113),(R Z6937 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R Z4080 u76 76),Z554,Z554⟩,⟨Z1369,(R Z4990 u76 76),Z1369,Z1369⟩,⟨Z2182,Z6220,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7291 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,(R Z7462 u80 80),(R u1 Z39 1)⟩,⟨Z969,Z4468,Z969,Z969⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),Z6533,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3686,(R Z7567 u24 24),(R Z193 u76 76)⟩,⟨Z1114,Z4708,Z1114,Z1114⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R Z2677 u120 120),(R Z6788 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z386,(R Z3899 u76 76),Z7756,Z386⟩,⟨(R Z1250 u120 120),Z4866,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u39 Z1982 39),Z5960,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u124 Z2985 124),(R Z7053 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z586,Z4254,Z586,Z586⟩,⟨Z1400,(R Z5020 u76 76),Z1400,Z1400⟩,⟨(R u108 Z2225 108),(R Z6309 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3211,Z7318,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z7486 u80 80),Z88⟩,⟨Z998,Z4526,Z998,Z998⟩,⟨(R u29 Z1568 29),Z5471,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,(R Z7634 u24 24),(R Z270 u38 38)⟩,⟨Z1138,Z4786,Z1138,Z1138⟩,⟨Z1824,Z5657,Z1824,Z1824⟩,⟨(R u102 Z2779 102),Z6812,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,(R Z7817 u64 64),(R u65 Z441 65)⟩,⟨Z1315,(R Z4941 u76 76),Z1315,Z1315⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6024,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3028 124),Z7089,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4310,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1421,Z5325,Z1421,Z1421⟩,⟨(R u45 Z2298 45),(R Z6356 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3291 124),(R Z7405 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7507 u24 24),(R u65 Z126 65)⟩,⟨Z1026,Z4552,Z1026,Z1026⟩,⟨(R Z1629 u64 64),Z5520,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3827,(R Z7662 u24 24),Z300⟩,⟨(R Z1173 u24 24),Z4811,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z1853 108),Z5711,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6840,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u78 Z504 78),Z4044,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1344,(R Z4965 u76 76),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6140,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7200 u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1452 124),Z5362,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6420,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3324,(R (R Z7423 u24 24) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R Z7445 u80 80),(R u65 Z26 65)⟩,⟨Z933,Z4428,Z933,Z933⟩,⟨(R u93 Z1492 93),Z5420,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2459 u64 64),(R (R Z6489 u24 24) u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨Z173,Z3641,(R Z7538 u64 64),Z173⟩,⟨(R u29 Z1056 29),Z4673,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6764 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3875,(R Z7711 u64 64),Z366⟩,⟨Z1228,Z4844,Z1228,Z1228⟩,⟨(R u102 Z1957 102),Z5782,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2953,(R (R Z6945 u64 64) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z558,(R Z4095 u76 76),Z558,Z558⟩,⟨Z1381,(R Z5000 u76 76),Z1381,Z1381⟩,⟨Z2207,(R Z6233 u80 80),Z2207,Z2207⟩,⟨Z3158,(R Z7296 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,(R Z7466 u80 80),(R u1 Z44 1)⟩,⟨Z979,Z4476,Z979,Z979⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,Z7580,(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R Z4735 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1782 39),Z5612,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2720 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,(R Z3976 u76 76),Z7770,Z395⟩,⟨Z1254,Z4887,Z1254,Z1254⟩,⟨(R u39 Z1989 39),Z5980,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2989,(R Z7073 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z591 u44 44),Z4268,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1407,(R Z5041 u76 76),Z1407,Z1407⟩,⟨(R u108 Z2269 108),(R Z6320 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3235 u64 64),Z7362,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,Z7490,(R u1 Z92 1)⟩,⟨Z1005,Z4531,Z1005,Z1005⟩,⟨(R u93 Z1583 93),Z5493,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3764,(R (R Z7642 u24 24) u64 64),(R u102 Z277 102)⟩,⟨Z1143,Z4793,Z1143,Z1143⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨(R u56 Z2789 56),(R Z6821 u24 24),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z459,Z4011,Z7846,Z459⟩,⟨Z1323,(R Z4947 u76 76),Z1323,Z1323⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨(R u124 Z3032 124),Z7093,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z794,Z4319,Z794,Z794⟩,⟨Z1430,Z5338,Z1430,Z1430⟩,⟨(R u45 Z2302 45),Z6372,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3297 124),(R Z7409 u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R (R Z7511 u24 24) u64 64),(R u65 Z130 65)⟩,⟨Z1030,Z4571,Z1030,Z1030⟩,⟨Z1637,Z5530,Z1637,Z1637⟩,⟨Z2574,Z6684,Z2574,Z2574⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R Z7674 u24 24),(R u79 Z328 79)⟩,⟨Z1179,Z4815,Z1179,Z1179⟩,⟨(R u108 Z1858 108),Z5732,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2841 56),Z6857,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z516,(R Z4058 u76 76),Z516,Z516⟩,⟨Z1350,(R Z4969 u76 76),Z1350,Z1350⟩,⟨Z2146,(R Z6168 u64 64),Z2146,Z2146⟩,⟨(R u124 Z3089 124),Z7207,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z901,Z4374,Z901,Z901⟩,⟨(R u29 Z1468 29),Z5368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6440,Z2382,Z2382⟩,⟨Z3331,(R (R Z7428 u24 24) u80 80),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3341,(R (R (R Z7433 u24 24) u64 64) u80 80),(R u1 Z10 1)⟩,⟨Z920,Z4403,Z920,Z920⟩,⟨(R u29 Z1474 29),Z5377,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z6460 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z152,Z3614,Z7517,Z152⟩,⟨Z1035,Z4587,Z1035,Z1035⟩,⟨(R Z1653 u80 80),Z5537,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2579 49),(R Z6697 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3850,(R (R Z7681 u24 24) u64 64),(R u79 Z340 79)⟩,⟨Z1184,Z4826,Z1184,Z1184⟩,⟨Z1863,Z5741,Z1863,Z1863⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6879,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4068 u76 76),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1356,(R Z4978 u76 76),Z1356,Z1356⟩,⟨(R Z2159 u44 44),(R Z6188 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7256 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3399,(R (R Z7452 u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z954,Z4450,Z954,Z954⟩,⟨Z1500,Z5430,Z1500,Z1500⟩,⟨(R u108 Z2478 108),Z6504,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z183,Z3651,Z7544,Z183⟩,⟨(R u93 Z1082 93),Z4692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z5587,Z1736,Z1736⟩,⟨(R u56 Z2634 56),(R Z6779 u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z377 u24 24),Z3880,(R Z7729 u64 64),(R Z377 u24 24)⟩,⟨Z1235,Z4853,Z1235,Z1235⟩,⟨(R u102 Z1969 102),Z5845,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2967 u60 60),(R Z6974 u24 24),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z570,(R Z4114 u76 76),Z570,Z570⟩,⟨Z1386,(R Z5007 u76 76),Z1386,Z1386⟩,⟨Z2215,(R Z6292 u64 64),Z2215,Z2215⟩,⟨Z3195,Z7307,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R (R Z7478 u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z986,Z4506,Z986,Z986⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5458,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2513 113),(R Z6568 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,Z7597,(R u65 Z239 65)⟩,⟨Z1128,(R Z4740 u76 76),Z1128,Z1128⟩,⟨(R Z1814 u103 103),Z5638,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2747 56),Z6800,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z404 u80 80),Z3994,Z7784,(R Z404 u80 80)⟩,⟨(R u93 Z1287 93),Z4896,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2001 39),Z5993,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3016,(R (R Z7081 u64 64) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4288,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1412,(R Z5050 u76 76),Z1412,Z1412⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6340 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3246,(R Z7394 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,Z7497,(R u1 Z103 1)⟩,⟨Z1019,Z4545,Z1019,Z1019⟩,⟨(R u93 Z1594 93),Z5502,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z6625 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3793,(R Z7652 u24 24),(R u102 Z286 102)⟩,⟨Z1148,Z4800,Z1148,Z1148⟩,⟨(R u108 Z1846 108),Z5688,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2796 56),Z6830,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z480 u14 14),Z4026,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1332,(R Z4954 u76 76),Z1332,Z1332⟩,⟨Z2074,(R Z6100 u64 64),Z2074,Z2074⟩,⟨Z3044,(R Z7169 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R (R Z799 u14 14) u15 15),Z4342,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1440,Z5350,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6396,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3309 124),(R Z7414 u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7438 u80 80),(R u65 Z19 65)⟩,⟨Z924,Z4419,Z924,Z924⟩,⟨(R u29 Z1483 29),Z5401,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),(R Z6476 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z160,Z3618,Z7522,Z160⟩,⟨Z1039,Z4655,Z1039,Z1039⟩,⟨(R Z1657 u80 80),Z5546,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2591 49),(R Z6712 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3856,Z7689,Z354⟩,⟨Z1194,Z4832,Z1194,Z1194⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5752,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2921 113),(R Z6933 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4075 u76 76),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1360,(R Z4985 u76 76),Z1360,Z1360⟩,⟨(R u108 Z2176 108),Z6204,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3100 124),Z7266,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3424,(R Z7457 u80 80),(R u1 Z36 1)⟩,⟨Z960,Z4463,Z960,Z960⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z6524,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z190,Z3680,Z7559,Z190⟩,⟨Z1101,Z4705,Z1101,Z1101⟩,⟨(R u102 Z1751 102),Z5596,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u124 Z2668 124),(R Z6783 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z382,Z3884,(R Z7740 u64 64),Z382⟩,⟨Z1244,Z4861,Z1244,Z1244⟩,⟨(R (R u102 Z1975 102) u110 110),Z5862,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u124 Z2976 124),Z7029,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z577,(R Z4118 u76 76),Z577,Z577⟩,⟨Z1394,(R Z5015 u76 76),Z1394,Z1394⟩,⟨(R u108 Z2222 108),(R (R Z6303 u24 24) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3207 u110 110),Z7311,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R Z7482 u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z992,Z4512,Z992,Z992⟩,⟨(R u29 Z1557 29),Z5466,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),Z6580,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z259,Z3756,(R Z7626 u64 64),Z259⟩,⟨Z1134,(R Z4746 u76 76),Z1134,Z1134⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨(R u102 Z2770 102),(R Z6806 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z429,Z4000,Z7805,Z429⟩,⟨Z1304,(R Z4938 u76 76),Z1304,Z1304⟩,⟨(R u39 Z2035 39),Z6012,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3021 u60 60),Z7085,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4295,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1416,Z5316,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6348 u64 64) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3260,(R Z7401 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R Z7503 u24 24),(R u65 Z117 65)⟩,⟨Z1023,Z4549,Z1023,Z1023⟩,⟨Z1618,Z5515,Z1618,Z1618⟩,⟨(R u113 Z2552 113),Z6664,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3800,(R Z7658 u24 24),(R u78 Z290 78)⟩,⟨(R Z1170 u24 24),Z4806,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨Z2831,Z6835,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z492 78),Z4032,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1341,(R Z4960 u76 76),Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R Z6124 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7191 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1446 124),Z5357,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,(R Z7419 u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7442 u80 80),(R u65 Z23 65)⟩,⟨Z930,Z4425,Z930,Z930⟩,⟨(R u93 Z1488 93),Z5417,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6481 u24 24),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3633,Z7533,Z165⟩,⟨(R u29 Z1044 29),Z4670,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5570,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z6748,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3868,Z7699,Z360⟩,⟨Z1198,Z4838,Z1198,Z1198⟩,⟨(R u102 Z1951 102),Z5777,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2934 113),(R Z6941 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4083 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1370,(R Z4991 u76 76),Z1370,Z1370⟩,⟨(R Z2187 u110 110),Z6224,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7292 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R Z7463 u80 80),(R u1 Z41 1)⟩,⟨Z970,Z4470,Z970,Z970⟩,⟨(R u93 Z1528 93),Z5442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3688,(R Z7572 u24 24),Z194⟩,⟨(R Z1116 u24 24),Z4730,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R Z6789 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z389,Z3955,(R Z7758 u64 64),Z389⟩,⟨(R Z1251 u120 120),Z4867,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u39 Z1983 39),Z5964,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2986 124),Z7054,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z587 u44 44),Z4258,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1402,(R Z5036 u76 76),Z1402,Z1402⟩,⟨Z2231,(R Z6312 u80 80),Z2231,Z2231⟩,⟨(R Z3232 u64 64),Z7349,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R (R Z7487 u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z999,Z4527,Z999,Z999⟩,⟨(R u93 Z1580 93),Z5472,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6596,Z2522,Z2522⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3761,(R Z7635 u24 24),(R (R Z272 u14 14) u38 38)⟩,⟨Z1139,Z4787,Z1139,Z1139⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u102 Z2780 102),Z6813,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,Z7835,(R u65 Z446 65)⟩,⟨Z1316,(R Z4942 u76 76),Z1316,Z1316⟩,⟨(R u39 Z2039 39),(R Z6028 u64 64),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3029 124),Z7090,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4312,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1424,Z5326,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6360,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3293,(R Z7406 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R Z7508 u24 24),(R u65 Z127 65)⟩,⟨Z1027,Z4563,Z1027,Z1027⟩,⟨(R (R Z1630 u24 24) u64 64),Z5521,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3829,(R Z7663 u24 24),(R u39 Z304 39)⟩,⟨Z1175,Z4812,Z1175,Z1175⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6847 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4046,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1347,(R Z4966 u76 76),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6148,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3085 124),(R (R Z7201 u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z883,Z4367,Z883,Z883⟩,⟨(R u124 Z1454 124),Z5363,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R (R Z7424 u24 24) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R Z7447 u80 80),(R u65 Z27 65)⟩,⟨Z934,Z4432,Z934,Z934⟩,⟨(R u93 Z1493 93),Z5421,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6492 u24 24) u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z174,Z3642,Z7540,Z174⟩,⟨(R u29 Z1057 29),Z4675,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z368,Z3876,(R Z7722 u64 64),Z368⟩,⟨Z1229,Z4847,Z1229,Z1229⟩,⟨(R u102 Z1960 102),Z5788,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2956,(R Z6947 u24 24),Z2956,Z2956⟩⟩,⟨⟨(R Z562 u76 76),(R Z4099 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1382,(R Z5001 u76 76),Z1382,Z1382⟩,⟨Z2209,(R Z6236 u80 80),Z2209,Z2209⟩,⟨(R Z3180 u64 64),(R Z7298 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7467 u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z980,Z4487,Z980,Z980⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5449,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,Z7582,(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),(R Z4736 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u39 Z1783 39),Z5616,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2731,Z6793,Z2731,Z2731⟩⟩,⟨⟨Z398,Z3986,Z7772,Z398⟩,⟨(R u29 Z1255 29),Z4888,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1996 39),(R Z5984 u24 24),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2991,(R Z7074 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4270,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,(R Z5042 u76 76),Z1408,Z1408⟩,⟨(R u108 Z2270 108),(R Z6328 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3237,(R Z7369 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,Z7492,(R u1 Z99 1)⟩,⟨Z1009,Z4532,Z1009,Z1009⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z6612,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R Z7643 u24 24),(R u78 Z281 78)⟩,⟨Z1144,Z4794,Z1144,Z1144⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6823 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z462,Z4012,(R Z7848 u64 64),Z462⟩,⟨Z1327,(R Z4950 u76 76),Z1327,Z1327⟩,⟨(R u56 Z2050 56),(R Z6056 u24 24),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3034 124),(R Z7094 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z795,Z4322,Z795,Z795⟩,⟨(R Z1435 u60 60),Z5340,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2303 45),Z6380,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3300,(R (R Z7410 u64 64) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7512,Z141⟩,⟨Z1031,Z4582,Z1031,Z1031⟩,⟨Z1641,Z5531,Z1641,Z1641⟩,⟨Z2575,(R Z6685 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z329,Z3842,(R (R Z7677 u24 24) u64 64),Z329⟩,⟨Z1180,Z4820,Z1180,Z1180⟩,⟨(R u108 Z1859 108),Z5733,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2843 56),(R Z6862 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z520,(R Z4062 u76 76),Z520,Z520⟩,⟨Z1351,(R Z4972 u76 76),Z1351,Z1351⟩,⟨Z2155,(R Z6173 u80 80),Z2155,Z2155⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7226 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z904,Z4378,Z904,Z904⟩,⟨(R u29 Z1470 29),Z5371,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6444,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R Z7429 u24 24) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7434 u80 80),(R u1 Z11 1)⟩,⟨Z921,Z4404,Z921,Z921⟩,⟨(R u29 Z1475 29),Z5380,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6464 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z154,Z3615,Z7518,Z154⟩,⟨Z1036,Z4588,Z1036,Z1036⟩,⟨Z1654,Z5540,Z1654,Z1654⟩,⟨(R u49 Z2588 49),(R Z6700 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3852,(R (R Z7684 u24 24) u64 64),(R u79 Z343 79)⟩,⟨Z1186,Z4827,Z1186,Z1186⟩,⟨(R u108 Z1864 108),Z5742,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6880 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4070 u76 76),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1357,(R Z4979 u76 76),Z1357,Z1357⟩,⟨(R u108 Z2164 108),Z6192,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3096 124),Z7257,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3403,(R Z7453 u80 80),(R u65 Z32 65)⟩,⟨Z957,Z4451,Z957,Z957⟩,⟨(R u29 Z1501 29),Z5431,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6512,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z186,Z3652,(R Z7545 u64 64),Z186⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1737 u38 38),Z5588,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2640 56),(R Z6780 u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R Z378 u24 24),Z3881,Z7733,(R Z378 u24 24)⟩,⟨Z1238,Z4854,Z1238,Z1238⟩,⟨(R (R u102 Z1971 102) u110 110),Z5846,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2970 u60 60),(R Z6980 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z571,(R Z4115 u76 76),Z571,Z571⟩,⟨Z1388,(R Z5010 u76 76),Z1388,Z1388⟩,⟨(R u108 Z2217 108),(R Z6296 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3199,(R Z7308 u24 24),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R Z7479 u80 80),(R u65 Z66 65)⟩,⟨Z988,Z4507,Z988,Z988⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6569,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3733,(R Z7611 u64 64),(R Z244 u77 77)⟩,⟨Z1131,(R Z4741 u76 76),Z1131,Z1131⟩,⟨Z1815,Z5641,Z1815,Z1815⟩,⟨(R u56 Z2749 56),Z6801,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z405 u80 80),Z3996,(R Z7786 u64 64),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z4897,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2002 39),Z5996,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4290,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1413,(R Z5056 u76 76),Z1413,Z1413⟩,⟨(R u108 Z2279 108),(R Z6341 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3254,(R Z7398 u80 80),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7500 u64 64),(R u1 Z104 1)⟩,⟨Z1020,Z4546,Z1020,Z1020⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5508,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2549 113),(R Z6628 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3794,(R Z7654 u24 24),(R u78 Z287 78)⟩,⟨Z1160,Z4801,Z1160,Z1160⟩,⟨Z1847,Z5693,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6831,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z483,Z4027,Z483,Z483⟩,⟨Z1333,(R Z4955 u76 76),Z1333,Z1333⟩,⟨(R (R Z2081 u103 103) u120 120),Z6104,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3051,(R Z7173 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z830,Z4343,Z830,Z830⟩,⟨Z1441,Z5351,Z1441,Z1441⟩,⟨(R u109 Z2318 109),(R Z6400 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3314 u120 120),(R Z7415 u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7439 u80 80),(R u65 Z20 65)⟩,⟨Z925,Z4420,Z925,Z925⟩,⟨(R u93 Z1484 93),Z5406,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6477 u24 24),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z162,Z3619,Z7523,Z162⟩,⟨Z1040,Z4656,Z1040,Z1040⟩,⟨(R Z1658 u80 80),Z5550,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2602 113),(R Z6719 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z355,Z3857,Z7691,Z355⟩,⟨Z1195,Z4833,Z1195,Z1195⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5769,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2927 113),(R (R Z6934 u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4078 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1362,(R Z4986 u76 76),Z1362,Z1362⟩,⟨(R u108 Z2177 108),Z6212,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7282 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R Z7459 u80 80),(R u1 Z37 1)⟩,⟨Z967,Z4466,Z967,Z967⟩,⟨(R u29 Z1507 29),Z5437,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3682,(R Z7560 u64 64),(R Z191 u76 76)⟩,⟨Z1102,Z4706,Z1102,Z1102⟩,⟨(R u102 Z1755 102),Z5597,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2669 124),(R Z6784 u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z383,Z3885,Z7742,Z383⟩,⟨Z1248,Z4862,Z1248,Z1248⟩,⟨(R (R u102 Z1976 102) u110 110),Z5868,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u124 Z2983 124),Z7039,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z579,(R Z4119 u76 76),Z579,Z579⟩,⟨Z1395,(R Z5016 u76 76),Z1395,Z1395⟩,⟨(R u108 Z2223 108),(R (R Z6304 u24 24) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3208 u110 110),Z7312,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7484 u80 80),(R u65 Z70 65)⟩,⟨Z993,Z4515,Z993,Z993⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3758,Z7628,(R Z268 u14 14)⟩,⟨Z1135,(R Z4749 u76 76),Z1135,Z1135⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u102 Z2777 102),Z6807,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z434 65),Z4002,Z7810,(R u65 Z434 65)⟩,⟨Z1307,(R Z4939 u76 76),Z1307,Z1307⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6016,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3023 u60 60),Z7086,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u79 Z768 79),Z4296,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1418,Z5321,Z1418,Z1418⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6352,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3261,(R Z7402 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R Z7504 u24 24),(R u65 Z118 65)⟩,⟨Z1024,Z4550,Z1024,Z1024⟩,⟨(R Z1627 u24 24),Z5516,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2553 113),Z6668,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3823,(R (R Z7659 u24 24) u64 64),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1171 u24 24),Z4807,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1851,Z5701,Z1851,Z1851⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6838 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u78 Z502 78),Z4042,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1342,(R Z4961 u76 76),Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6132,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),(R Z7197 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1448 124),Z5358,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,(R Z7421 u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R (R Z7443 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z931,Z4426,Z931,Z931⟩,⟨(R u93 Z1489 93),Z5418,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2457 u44 44),(R Z6484 u24 24),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z166,Z3635,Z7534,Z166⟩,⟨(R u29 Z1050 29),Z4671,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5571,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6749 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z362,Z3873,(R Z7704 u64 64),Z362⟩,⟨Z1199,Z4839,Z1199,Z1199⟩,⟨(R u102 Z1954 102),Z5778,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2942,(R Z6943 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u79 Z556 79),(R Z4084 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R Z4992 u76 76),Z1375,Z1375⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7294 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R Z7464 u80 80),(R u1 Z42 1)⟩,⟨Z971,Z4471,Z971,Z971⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5443,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2506 113),Z6537,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R Z7573 u24 24),(R u1 Z195 1)⟩,⟨(R Z1117 u24 24),Z4731,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1770 39),Z5606,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2714 113),(R Z6790 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,(R Z3974 u76 76),Z7761,Z391⟩,⟨(R Z1252 u120 120),Z4883,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z1984 39),(R Z5972 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2987 124),(R Z7068 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4262,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1403,(R Z5037 u76 76),Z1403,Z1403⟩,⟨Z2235,(R Z6313 u80 80),Z2235,Z2235⟩,⟨(R Z3233 u64 64),Z7353,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R (R Z7488 u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z1003,Z4528,Z1003,Z1003⟩,⟨(R u93 Z1581 93),Z5488,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z6597 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3762,(R Z7637 u24 24),(R u78 Z275 78)⟩,⟨Z1140,Z4788,Z1140,Z1140⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R Z2782 u120 120),(R Z6817 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4007,Z7844,(R u65 Z447 65)⟩,⟨Z1321,(R Z4945 u76 76),Z1321,Z1321⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6032,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3030 124),Z7091,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4314,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1425,Z5329,Z1425,Z1425⟩,⟨(R u45 Z2300 45),Z6364,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3294,(R Z7407 u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R Z7509 u24 24),(R u65 Z128 65)⟩,⟨Z1028,Z4567,Z1028,Z1028⟩,⟨(R (R Z1631 u24 24) u64 64),Z5526,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6681,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3830,(R (R Z7666 u24 24) u64 64),(R u39 Z310 39)⟩,⟨Z1177,Z4813,Z1177,Z1177⟩,⟨(R u108 Z1855 108),Z5715,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6848,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,⟨Z1348,(R Z4967 u76 76),Z1348,Z1348⟩,⟨Z2133,Z6152,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7203 u24 24),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z894,Z4368,Z894,Z894⟩,⟨(R u124 Z1457 124),Z5366,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2332 45),Z6432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,(R (R Z7425 u24 24) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3394,(R Z7448 u80 80),(R u65 Z28 65)⟩,⟨Z936,Z4442,Z936,Z936⟩,⟨(R u93 Z1495 93),Z5424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6496,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z177,Z3644,Z7541,Z177⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z6768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z371,Z3877,Z7725,Z371⟩,⟨Z1230,Z4848,Z1230,Z1230⟩,⟨(R u102 Z1962 102),Z5838,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2964,Z6950,Z2964,Z2964⟩⟩,⟨⟨Z566,(R Z4102 u76 76),Z566,Z566⟩,⟨Z1383,(R Z5002 u76 76),Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R Z6248 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3181 u64 64),(R Z7303 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R Z7474 u80 80),(R u65 Z62 65)⟩,⟨Z983,Z4494,Z983,Z983⟩,⟨(R u93 Z1533 93),Z5453,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7583,(R u65 Z227 65)⟩,⟨Z1122,(R Z4737 u76 76),Z1122,Z1122⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨Z2734,(R Z6794 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z3990,Z7773,(R Z400 u80 80)⟩,⟨(R u29 Z1267 29),Z4889,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1998 39),Z5988,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2997,(R Z7077 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4272,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1409,(R Z5045 u76 76),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6329 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3242,Z7371,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,Z7493,(R u1 Z100 1)⟩,⟨Z1016,Z4534,Z1016,Z1016⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5497,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z3767,(R Z7644 u24 24),(R u102 (R u78 Z282 78) 102)⟩,⟨Z1145,Z4797,Z1145,Z1145⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u56 Z2791 56),(R Z6825 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z473,Z4022,(R Z7851 u64 64),Z473⟩,⟨Z1328,(R Z4951 u76 76),Z1328,Z1328⟩,⟨(R u102 Z2067 102),Z6064,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3035 124),(R Z7114 u24 24),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z796,Z4326,Z796,Z796⟩,⟨(R Z1437 u60 60),Z5341,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2305 45),Z6384,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3302 124),(R (R Z7411 u24 24) u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z146,Z3594,Z7513,Z146⟩,⟨Z1032,Z4583,Z1032,Z1032⟩,⟨Z1643,Z5532,Z1643,Z1643⟩,⟨(R u49 Z2576 49),(R Z6688 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3843,(R Z7678 u24 24),(R u79 Z331 79)⟩,⟨Z1181,Z4821,Z1181,Z1181⟩,⟨Z1860,Z5736,Z1860,Z1860⟩,⟨(R u56 Z2846 56),(R Z6873 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z521,(R Z4063 u76 76),Z521,Z521⟩,⟨Z1353,(R Z4973 u76 76),Z1353,Z1353⟩,⟨Z2156,(R Z6176 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3091 124),Z7248,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z905,Z4380,Z905,Z905⟩,⟨(R u29 Z1471 29),Z5372,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6448 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3335,(R (R Z7430 u24 24) u80 80),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39950 ok39950)
