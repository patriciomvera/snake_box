import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s31239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720439936224313406) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 1008913530458210348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 9298239969427482083368) (lf 516151) (lf 516151)) (node (lf 137453853360330) (lf 1130517868027969592) (lf 137453853360330) (lf 137453853360330))) (node (node (lf 9740061028098481635332) (lf 3440941) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 1080976073842098252) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 9298077843139431333934) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477))) (node (node (lf 1712269) (lf 3408225) (lf 1712269) (lf 1712269)) (node (lf 64324987412517) (lf 9297969744653746339864) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062963875027697804) (lf 8855446067257749012544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127639757) (lf 101166076067876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48929945346069) (lf 878307490654584856) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 8264961087021922041886) (lf 4362543157) (lf 4362543157)) (node (lf 134154915823812) (lf 1130494775867523092) (lf 134154915823812) (lf 134154915823812)) (node (lf 16577880275) (lf 7305739405685070168100) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3260675) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 864790095440904244) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575609) (lf 7084369473998944649260) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 140754334285892) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585063) (lf 1135030264486920288) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614661) (lf 9298023803242437673012) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 1153022668803866632) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 8855337958876459368472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074081079438) (lf 9298167931624653324364) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584211051) (lf 108863999754296) (lf 7584211051) (lf 7584211051))) (node (node (lf 119309428007049) (lf 783713201077731358) (lf 119309428007049) (lf 119309428007049)) (node (lf 7084382990303170461848) (lf 8265105202209998159902) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441748119) (lf 1130512368188047382) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1153035864956862502) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 15637749927) (lf 1135007169977540662) (lf 15637749927) (lf 15637749927)) (node (lf 42336097181701) (lf 9298059827641410191404) (lf 42336097181701) (lf 42336097181701)) (node (lf 140752589619408) (lf 1130531064315183192) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 11610988677) (lf 3342661) (lf 11610988677) (lf 11610988677)) (node (lf 1433773) (lf 6715371531134182948888) (lf 1433773) (lf 1433773)) (node (lf 128107668971721) (lf 7379562420672666271798) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258185) (lf 1153049057083326472) (lf 7047258185) (lf 7047258185))) (node (node (lf 17044108140563) (lf 3252619) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 7527028273677414498334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206733) (lf 1130517864806744072) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 118760544075846) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 1134993975838007326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 53332287348761) (lf 16846094424) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913385) (lf 8560181070686570725444) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 8264961095818015064110) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 1130538762373087342) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 3244369) (lf 10671480967) (lf 10671480967)) (node (lf 1974441) (lf 6641611576436974796824) (lf 1974441) (lf 1974441)) (node (lf 59928820162629) (lf 9298122883533751631926) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 135249460641806) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879239) (lf 3359103) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 7084333437505344225310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7718232147) (lf 1130522263121756172) (lf 7718232147) (lf 7718232147)) (node (lf 132507057856721) (lf 129757942218856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29140078370853) (lf 1008898681950724136) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 8855301938875533361192) (lf 12953559221) (lf 12953559221)) (node (lf 14564270233) (lf 1130537657895387172) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 8560262142076933308496) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 1135001672419401772) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 7895990184446622285868) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911))) (node (node (lf 9740205152083657170950) (lf 3408175) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218155) (lf 1135019269370642508) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852101) (lf 8855446057362144362542) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 7896026202248525037592) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 8265060189303468556360) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091597) (lf 129753378816036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945329673) (lf 918841536568459288) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953443865) (lf 7896071241543333707806) (lf 35737953443865) (lf 35737953443865)) (node (lf 134154915709076) (lf 1130517865612050452) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852679221) (lf 1153029267752779812) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 963869282075697204) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559293) (lf 8855256905078282829868) (lf 17248559293) (lf 17248559293)) (node (lf 12986944728738600517712) (lf 1130533262130511942) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3375425) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 6346391613663047041048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311039013063) (lf 8855337974269622157364) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147925139) (lf 3162479) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 8855355973274968883224) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 129754720993336) (lf 7449927727) (lf 7449927727))) (node (node (lf 972878684850667656) (lf 878307491057238046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 9298167906335885885470) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 119311441649815) (lf 1130538756467507222) (lf 119311441649815) (lf 119311441649815)) (node (lf 974903) (lf 1153049059096592422) (lf 974903) (lf 974903)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 918839888039215168) (lf 12416524453) (lf 12416524453)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 1130538760896692312) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13758734477) (lf 3260743) (lf 13758734477) (lf 13758734477)) (node (lf 16174669993) (lf 8264898033328603856920) (lf 16174669993) (lf 16174669993)) (node (lf 8560262142083443769540) (lf 8855301946572114755638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 135249326424076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 9297915704756752678942) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712329) (lf 1130534357481406472) (lf 1712329) (lf 1712329)) (node (lf 1657386792662138960) (lf 17181491270) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 122058542669974) (lf 819747502097350696) (lf 122058542669974) (lf 122058542669974)) (node (lf 2056383) (lf 7896017203845363302440) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 16846274670) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986815033) (lf 8707800059272789360708) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 1008916274136809539) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 78074452492296) (lf 7315726437) (lf 7315726437))) (node (node (lf 1433743) (lf 3408215) (lf 1433743) (lf 1433743)) (node (lf 3691421747) (lf 7527055291976643887128) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 7527172407557188288576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 8560117990604973473806) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990867) (lf 1130538755796418572) (lf 1990867) (lf 1990867)) (node (lf 16175177937) (lf 130857722298476) (lf 16175177937) (lf 16175177937))) (node (node (lf 88253503491431971867082756) (lf 1134999476013858856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 8265042157312772997160) (lf 1548469) (lf 1548469)) (node (lf 761939) (lf 1130504672680280102) (lf 761939) (lf 761939)) (node (lf 1711436585126035516) (lf 1153051260938453072) (lf 1711436585126035516) (lf 1711436585126035516))))) (node (node (node (node (lf 1335429) (lf 1157563658807279808) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 864786790463569966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 6715425585324827770924) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 1130512371275055172) (lf 778327) (lf 778327))) (node (node (lf 13490004103) (lf 3391797) (lf 13490004103) (lf 13490004103)) (node (lf 12684992653) (lf 1080981565829988419) (lf 12684992653) (lf 12684992653)) (node (lf 48933166948361) (lf 7379517383576880857140) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3228003) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 7379562404179991855128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040845521) (lf 8855401035659521736776) (lf 16040845521) (lf 16040845521)) (node (lf 139104127393965) (lf 101166210285606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560971784) (lf 1008889885857701912) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94298575369917379513745432) (lf 7896107270340352737310) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 65426915254295) (lf 1130534358286712852) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300533) (lf 1153049058962374692) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 864791194952532022) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 581699) (lf 7896071249239915102252) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 140754334302278) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11745419407) (lf 7379409281792660979736) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 8855355988668131672116) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 8560181037701221892104) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147957909) (lf 3342703) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 9298122867041077215256) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 1130484879457419272) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 108864805060676) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684796045) (lf 918841536971112478) (lf 12684796045) (lf 12684796045)) (node (lf 499755) (lf 7527046293573482151976) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 12348489755) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 1153040264211398712) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3326231) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 1008911876090232867) (lf 128105521160357) (lf 128105521160357)) (node (lf 15369609413) (lf 9298167914032467279916) (lf 15369609413) (lf 15369609413)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3539273) (lf 1171471) (lf 1171471)) (node (lf 12953428137) (lf 6715389545532692463640) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443753096) (lf 8265042165009354391606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 1153040261258608652) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 1130481581190922252) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 130855843250256) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 303139) (lf 900827139132686376) (lf 303139) (lf 303139)) (node (lf 1126004373065187498) (lf 7527091329569755938856) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101272279) (lf 2097403) (lf 15101272279) (lf 15101272279)) (node (lf 7852466233) (lf 1153049061109858372) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 1135017070347386952) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 7527172397661583638574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852630117) (lf 6124994647185017716744) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222791) (lf 3277145) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 9297942723055982067736) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 9298059838636526469184) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 135249863294996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 711652308504789016) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558569) (lf 7379508364282998194206) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564352197) (lf 1130504671069667342) (lf 14564352197) (lf 14564352197)) (node (lf 17248952529) (lf 134156391448686) (lf 17248952529) (lf 17248952529))) (node (node (lf 125906229469349) (lf 864785697394393132) (lf 125906229469349) (lf 125906229469349)) (node (lf 2072765) (lf 8265060171711282511912) (lf 2072765) (lf 2072765)) (node (lf 680011) (lf 1130531060959739942) (lf 680011) (lf 680011)) (lf 1153060609606975724)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1080959579020197934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 7896017206044386557996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 1130533261996294212) (lf 1843423) (lf 1843423))) (node (node (lf 13490266249) (lf 3424567) (lf 13490266249) (lf 13490266249)) (node (lf 8707709974640019669132) (lf 1080987066810892384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 8707610875103090622472) (lf 7986864231) (lf 7986864231))) (node (node (lf 945853788350218387) (lf 3178857) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447589) (lf 8855301930079440338968) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907023) (lf 8265105227498765598796) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368015970476) (lf 130853024677926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 119309428007063) (lf 1134990677303123992) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 7896125284738862252062) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151126) (lf 16845553686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 8707691956389057855526) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 963870381587324982) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 1130534362313244752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758472331) (lf 3195205) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 8855148807692109463576) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 9298122882434240004148) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147925125) (lf 3482023) (lf 12147925125) (lf 12147925125)) (node (lf 65424633258007) (lf 6346436652957855711262) (lf 65424633258007) (lf 65424633258007)) (node (lf 1513271053890756684) (lf 1130494775062216712) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1974385) (lf 130855037943876) (lf 1974385) (lf 1974385))) (node (node (lf 1540236) (lf 1008913529518686238) (lf 1540236) (lf 1540236)) (node (lf 516123) (lf 7084333443002902364200) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 13288128539) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 1153055657374416952) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 1080969471201927232) (lf 15637749897) (lf 15637749897)) (node (lf 12027736550504451858498) (lf 8264952088618760306734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515))) (node (node (lf 1215997189164187654) (lf 3490125) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16174817453) (lf 7895981166252251250712) (lf 16174817453) (lf 16174817453)) (node (lf 13758980235) (lf 8855355989767643299894) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 114358739402766) (lf 1925227) (lf 1925227))) (node (node (lf 87421443301511) (lf 3441021) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353737) (lf 1130504670935449612) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 129756868477016) (lf 16175194345) (lf 16175194345))) (node (node (lf 1351843) (lf 963862690173468712) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 7379562412976084877352) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 1130512369127571492) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338057388088) (lf 8707800060372300988486) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 101164197019656) (lf 7852564517) (lf 7852564517))) (node (node (lf 14026924169) (lf 3490139) (lf 14026924169) (lf 14026924169)) (node (lf 1482805) (lf 7527082313574408159256) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 9298077853035035983936) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 135249997512726) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551489900678) (lf 810731500307120152) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 8855247890182446678046) (lf 3825655849) (lf 3825655849)) (node (lf 16443449541) (lf 140754333843470) (lf 16443449541) (lf 16443449541)) (node (lf 7852679219) (lf 17181884534) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412526037914533249156) (lf 918841537910636588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 8855401018067335692328) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (lf 210014640652382))))) (node (node (node (node (node (lf 90117) (lf 141304224686305) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1080958479508570156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 6641611587432091074604) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1130522266074546232) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143286557491204) (lf 3457325) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 1135019264605519907) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745223) (lf 8265105211006091182126) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445))) (node (node (lf 1712265) (lf 3440993) (lf 1712265) (lf 1712265)) (node (lf 31339638464533) (lf 7084369463003828371480) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062962225558880396) (lf 9298167925027583557696) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 114360215797796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301641) (lf 900803493190197272) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 8855256897381701435422) (lf 31339638497305) (lf 31339638497305)) (node (lf 118761350267028) (lf 1130504671472320532) (lf 118761350267028) (lf 118761350267028)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 864790088998453300) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744825) (lf 7527091331768779194412) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 7527172400960118521908) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836929063844724740) (lf 3178861) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 9298059816646293913624) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065159822) (lf 9298239989218691383372) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584211047) (lf 114361557975096) (lf 7584211047) (lf 7584211047))) (node (node (lf 828746454143238280) (lf 878297595452440606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992488) (lf 8855401012569777553438) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881991) (lf 1130517865746268182) (lf 122610110881991) (lf 122610110881991)) (node (lf 974963) (lf 9002983976757023670310) (lf 974963) (lf 974963)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335497) (lf 900825483422752832) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512800755778) (lf 7896125292435443646508) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 843877) (lf 1130533263338471512) (lf 843877) (lf 843877))) (node (node (lf 13758472325) (lf 3162439) (lf 13758472325) (lf 13758472325)) (node (lf 16174669997) (lf 7084306412609045069848) (lf 16174669997) (lf 16174669997)) (node (lf 119311039013001) (lf 7527136373262611120182) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584161865) (lf 1153051256106614792) (lf 7584161865) (lf 7584161865))) (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104703966975552176150) (lf 7895963155152276619294) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948557) (lf 1130522262853320712) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 127556637229126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399822) (lf 774711505823563816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 6715425583125804515368) (lf 1548467) (lf 1548467)) (node (lf 5973401673) (lf 16846225512) (lf 5973401673) (lf 5973401673)) (node (lf 7986913369) (lf 1153030369411907652) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 4764917767) (lf 4764917767)) (node (lf 3020251147) (lf 918844288233209928) (lf 3020251147) (lf 3020251147)) (node (lf 15503794375) (lf 8855256906177794457646) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1130538762775740532) (lf 1990819) (lf 1990819))) (node (node (lf 1171591) (lf 3342673) (lf 1171591) (lf 1171591)) (node (lf 1974465) (lf 6715398552731947221016) (lf 1974465) (lf 1974465)) (node (lf 44535388872717) (lf 8855446061760190873654) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 17181032462) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 7379481342685233922078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151123) (lf 1130531059214909452) (lf 5839151123) (lf 5839151123)) (node (lf 16175177961) (lf 130857453863016) (lf 16175177961) (lf 16175177961))) (node (node (lf 55528357437477) (lf 1008913530189774888) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581245) (lf 9298023796645367906344) (lf 1581245) (lf 1581245)) (node (lf 123709622395033) (lf 1130538757407031332) (lf 123709622395033) (lf 123709622395033)) (node (lf 2072701) (lf 1153040265822011472) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304157569248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1135014320024813612) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205152083657170948) (lf 3457327) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12684992677) (lf 1008923970718318659) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874309) (lf 9298167915131978907694) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 6789140484234552836104) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570224147) (lf 3539297) (lf 5570224147) (lf 5570224147)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966988999) (lf 8855355999663247949896) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846089) (lf 963853888912646168) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543145) (lf 8265006123018195828766) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 1130522263658627092) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 1153030367264423972) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 1008905279020490804) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 9297978762848117375020) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348696) (lf 1130534361642156102) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 909820592747806859) (lf 3408193) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745452199) (lf 6420178589958019465240) (lf 11745452199) (lf 11745452199)) (node (lf 128107132035271) (lf 9298059832039456702516) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1153029265873731592) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220755) (lf 3211631) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759972) (lf 9298077831044803428376) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 9298240000213807661152) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143666995246) (lf 130854232637496) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972878684850651272) (lf 900806791725080606) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845361676440) (lf 9298239963929923944478) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804250415255) (lf 11006148635) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1153051258119880742) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3162391) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 918839882200670272) (lf 11342749833) (lf 11342749833)) (node (lf 11953940561512599404548) (lf 8855401020266358947884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 140754334449752) (lf 1892581) (lf 1892581))) (node (node (lf 11610988677) (lf 3293511) (lf 11610988677) (lf 11610988677)) (node (lf 1581231) (lf 9297915701458217795608) (lf 1581231) (lf 1581231)) (node (lf 7969930299079227113608) (lf 9298023804341949300790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 17181016076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 6420241643651337650206) (lf 105015777091751) (lf 105015777091751)) (node (lf 16175079633) (lf 1130537656016338952) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792527921232) (lf 118761215164496) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 122058542669966) (lf 864783498371137576) (lf 122058542669966) (lf 122058542669966)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 6510288921) (lf 16846323828) (lf 6510288921) (lf 6510288921)) (node (lf 7986683961) (lf 1153035866970128452) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 1080973869248479299) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 8265006131814288850990) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 6051171642093026263048) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 3557187603) (lf 7895990173451506008088) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 7896107289032050409536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712109) (lf 1153035863346249742) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 100615985488007) (lf 3506559) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813353) (lf 8855220868584682405918) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728659) (lf 140754333827084) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 134156257230956) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 8855337967672552390696) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 1130511269750145062) (lf 761931) (lf 761931)) (node (lf 14020088509751603462204) (lf 1153051262549065832) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1597573) (lf 141303352131776) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 918829992434565166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778629) (lf 3424565) (lf 10268778629) (lf 10268778629)) (node (lf 15906218125) (lf 1080981571400237142) (lf 15906218125) (lf 15906218125)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3260771) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 7527136356769936703512) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966988943) (lf 9298122893429356281928) (lf 14966988943) (lf 14966988943)) (node (lf 9298240007368016167116) (lf 107763280150566) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 8265042151815214858270) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798452) (lf 1153051257985663012) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 864791188510081078) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 614467) (lf 8265006130714777223212) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 1130522267685158992) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797121270128132100) (lf 3522881) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040452263) (lf 7526983234382605828120) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 9298077846437966217268) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1153030365385375752) (lf 16577781959) (lf 16577781959))) (node (node (lf 1253525) (lf 3375473) (lf 1253525) (lf 1253525)) (node (lf 31339772698647) (lf 8855446045267516456984) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078755400) (lf 1130485978969063432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 114362363281476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12617678988) (lf 963857187447791646) (lf 12617678988) (lf 12617678988)) (node (lf 499739) (lf 8264916056523206393896) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 16845832248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 8707908139066776682552) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1008911876090257472) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758931077) (lf 7084360467899201519662) (lf 13758931077) (lf 13758931077)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351))) (node (node (lf 25840603750411) (lf 3375437) (lf 25840603750411) (lf 25840603750411)) (node (lf 1417385) (lf 7084324427007554584600) (lf 1417385) (lf 1417385)) (node (lf 1663051) (lf 8855337975369133785142) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 90169483231246) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 3375485) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 7379472335485979164702) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353741) (lf 1130484879725854732) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194349) (lf 135253889826896) (lf 16175194349) (lf 16175194349))) (node (node (lf 319523) (lf 918826688060915747) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1130494776941264932) (lf 14564384969) (lf 14564384969)) (node (lf 7047159865) (lf 1153055658179723332) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 963882476215304259) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7305586267904576503816) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745353871) (lf 3359067) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 6715425574329711493144) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 7896125303430559924288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1153051256911921172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7895918115861830975622) (lf 878288798956634136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 7527082316872943042590) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564352149) (lf 1130511268139532302) (lf 14564352149) (lf 14564352149)) (node (lf 9445818464107210014928) (lf 135255903092846) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6641602578041397330052) (lf 864785690951942188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 8855355982071061905448) (lf 1564735) (lf 1564735)) (node (lf 12765570287955020955674) (lf 1130533259983028262) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1153060609606975676)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1135002771931029550) (lf 1384489) (lf 1384489)) (node (lf 175926223028284) (lf 8264952087519248678956) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321375) (lf 1130534361507938372) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 1153012773199069192) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 9298023787849274884120) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040648847) (lf 8855401037858544992332) (lf 16040648847) (lf 16040648847)) (node (lf 9298226494919463764140) (lf 135251071254566) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715094446217) (lf 756694358199435294) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 8265060166213724373022) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215052822) (lf 1130494776001740822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1153022670817132582) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1008906378532118582) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7896107278036934131756) (lf 1663171) (lf 1663171)) (node (lf 123709958062288) (lf 1130537660848177232) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11610988683) (lf 3227973) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 9297870665461944008728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 8855446060660679245876) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 1220741) (lf 3506545) (lf 1220741) (lf 1220741)) (node (lf 65424633159703) (lf 6420223629252828135454) (lf 65424633159703) (lf 65424633159703)) (node (lf 1513271053890756680) (lf 1130504670667014152) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856946281) (lf 135253084520516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12617678988) (lf 1080953531370700830) (lf 12617678988) (lf 12617678988)) (node (lf 417835) (lf 7379481348182792060968) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 16845946950) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 1153056756886061112) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 1080971125838446656) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027664485213765386246) (lf 9297969756748374245422) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 140753326931995) (lf 1990891) (lf 1990891))) (node (node (lf 10671480971) (lf 3539277) (lf 10671480971) (lf 10671480971)) (node (lf 1974445) (lf 8264916047727113371672) (lf 1974445) (lf 1974445)) (node (lf 1925323) (lf 9298077847537477845046) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206729) (lf 1130511268005314572) (lf 15101206729) (lf 15101206729)) (node (lf 17248952559) (lf 130856380121176) (lf 17248952559) (lf 17248952559))) (node (node (lf 1368227) (lf 963862685005930536) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7527136365566029725736) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 1130522264732368932) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693417238545760312) (lf 1153035867104346182) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 1008918479804039244) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 7896125293534955274286) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549))) (node (node (lf 1712271) (lf 3539291) (lf 1712271) (lf 1712271)) (node (lf 31339638579237) (lf 7896017195049270280216) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 8265105220901695832128) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 7305658333195195957270) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 9297969747952281223198) (lf 3825655833) (lf 3825655833)) (node (lf 14564237461) (lf 9932333076) (lf 14564237461) (lf 14564237461)) (node (lf 7986896979) (lf 6789149506826970382372) (lf 7986896979) (lf 7986896979))) (node (node (lf 8412526040113556504708) (lf 963864884029186092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 9298122875837170237480) (lf 532543) (lf 532543)) (node (lf 1728715) (lf 140754334040102) (lf 1728715) (lf 1728715)) (lf 210014640652350))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1080971124496269356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516143) (lf 7084333445201925619756) (lf 516143) (lf 516143)) (node (lf 8389402717) (lf 1130531062167699512) (lf 8389402717) (lf 8389402717))) (node (node (lf 9740205152082650513412) (lf 3522861) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11611234469) (lf 1135019267223158860) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964745) (lf 8855401021365870575662) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 135249057988616) (lf 16443613413) (lf 16443613413))) (node (node (lf 114358739894408) (lf 3473761) (lf 114358739894408) (lf 114358739894408)) (node (lf 64325255864357) (lf 7379517368183718068248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062963875027648652) (lf 9298239982621621616704) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057823949) (lf 118758262374436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 48929945346057) (lf 900827138058944536) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639465) (lf 7379562407478526738462) (lf 3825639465) (lf 3825639465)) (node (lf 134154915823764) (lf 1130511268542185492) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 878307492533633076) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 7896026213243641315372) (lf 17248559295) (lf 17248559295)) (node (lf 53332555800657) (lf 1130522267014070342) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13624254603) (lf 3522875) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 1135039055815114819) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268876947) (lf 3244397) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460773) (lf 7896125281440327368728) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071978771065127054) (lf 8855446079352376918102) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584210991) (lf 118759604551736) (lf 7584210991) (lf 7584210991))) (node (node (lf 972861642219094152) (lf 810734798842003486) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845495992472) (lf 9298122870339612098590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881943) (lf 1130531059885998102) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 1153040263003439142) (lf 974951) (lf 974951)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160359) (lf 900827140743299136) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953832472922519257092) (lf 8265060173910305767468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827427) (lf 1130534362850115672) (lf 827427) (lf 827427))) (node (node (lf 1417357) (lf 3211591) (lf 1417357) (lf 1417357)) (node (lf 12953444521) (lf 7379454317788934766616) (lf 12953444521) (lf 12953444521)) (node (lf 128107132035209) (lf 7896071254737473241142) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161833) (lf 101164465455116) (lf 7584161833) (lf 7584161833))) (node (node (lf 17044108140551) (lf 3408249) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104730989123407757334) (lf 8264898036627138740254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712333) (lf 1130531058946473992) (lf 1712333) (lf 1712333)) (node (lf 1657386792662171752) (lf 130855172161606) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 104464276177038) (lf 783718705078321192) (lf 104464276177038) (lf 104464276177038)) (node (lf 2056381) (lf 7084360464600666636328) (lf 2056381) (lf 2056381)) (node (lf 5973401625) (lf 16846258284) (lf 5973401625) (lf 5973401625)) (node (lf 7986913337) (lf 7969930296323065118788) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 4765048839) (lf 4765048839)) (node (lf 7181017131) (lf 963880277192015939) (lf 7181017131) (lf 7181017131)) (node (lf 13490512007) (lf 7379562416274619760686) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 140754334679156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745353871) (lf 3342675) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475363537064) (lf 7084333434206809341976) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6789140487533087719438) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7527055295275178770462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12470512451469747699730) (lf 1130533258238197772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303419347153) (lf 135255500439656) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 29140078338053) (lf 1080956280485314600) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 7527172394363048755240) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627905540248) (lf 140754334023716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436585663037500) (lf 8707908152260916215888) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 1106053) (lf 141304157569216) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 819750800632234030) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 8855220876281263800364) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 1130538758749208632) (lf 794719) (lf 794719))) (node (node (lf 10268778631) (lf 3195187) (lf 10268778631) (lf 10268778631)) (node (lf 11611185293) (lf 1008923977362178134) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 9298239972726016966702) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 3162467) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337380) (lf 8855256894083166552088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730823) (lf 9298077857433082495048) (lf 16040730823) (lf 16040730823)) (node (lf 132507057627309) (lf 135250937036836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560988180) (lf 963853888912908312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543129) (lf 8855301933377975222302) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254343) (lf 1130531059751780372) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 1153040262869221412) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 1008913530995081268) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 7379562415175108132908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 1130537660177088582) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 6641539518842936737816) (lf 11745452175) (lf 11745452175)) (node (lf 114912455614601) (lf 7896125296833490157620) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 7674737322161552801800) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925139) (lf 3244399) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8265105198911463276568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 1130480481410842632) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 135252279214136) (lf 16175194347) (lf 16175194347))) (node (node (lf 253979) (lf 900827138461597726) (lf 253979) (lf 253979)) (node (lf 516157) (lf 6420241649148895789096) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 16845668388) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 7969876246530466807864) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221666949) (lf 3211543) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 918841539252813888) (lf 15637749925) (lf 15637749925)) (node (lf 13758963909) (lf 9298122878036193493036) (lf 13758963909) (lf 13758963909)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349))) (node (node (lf 13758472325) (lf 3342663) (lf 13758472325) (lf 13758472325)) (node (lf 16174817455) (lf 6420241640352802766872) (lf 16174817455) (lf 16174817455)) (node (lf 8560226109437932765320) (lf 7527172402059630149686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 6789140486433576091660) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 6641602572536254922782) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843409) (lf 1130538755527983112) (lf 1843409) (lf 1843409)) (node (lf 132507192107241) (lf 127557308317776) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552427150) (lf 900812295390167080) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 2056371) (lf 7084369471799921393704) (lf 2056371) (lf 2056371)) (node (lf 5973286937) (lf 16509747227) (lf 5973286937) (lf 5973286937)) (node (lf 7852597337) (lf 8560262135479863541828) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 1080973874818842696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 8855301942174068244526) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 6789041405042750504968) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3490135) (lf 11745222795) (lf 11745222795)) (node (lf 7717953587) (lf 8264925054926368129048) (lf 7717953587) (lf 7717953587)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722662957) (lf 1153040261392826382) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118208171532423) (lf 3539327) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 9297942726354516951070) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430134419) (lf 1130493675953225742) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 135255768875116) (lf 17248952553) (lf 17248952553))) (node (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 9298059825442386935848) (lf 1548461) (lf 1548461)) (node (lf 761883) (lf 1130512369261789222) (lf 761883) (lf 761883)) (lf 141304224719085)))) (node (node (node (node (lf 1138823) (lf 1157563658807279808) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 963865983540641827) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 7379508371979579588652) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 1130522266879852612) (lf 778271) (lf 778271))) (node (node (lf 13490004101) (lf 3359031) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 1135024762163740707) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 8855256909476329340980) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 7305658325498614562824) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 3309923) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 7896071238244798824472) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681671) (lf 9298167929425630068808) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 114360350015526) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 1080947480969371672) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 8855337962174994251806) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 1130538756333289492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549875) (lf 1153052357497307172) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 900819991971561526) (lf 11342766245) (lf 11342766245)) (node (lf 680003) (lf 8855301941074556616748) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 1130531063778312272) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155211) (lf 3547567) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 7895918115857467949080) (lf 16040583343) (lf 16040583343)) (node (lf 119311039013061) (lf 8265105214304626065460) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 7969930263337716285448) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268876933) (lf 3408241) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508519) (lf 9298167903037351002136) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513262256791060552) (lf 16845438984) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194287) (lf 118760409858116) (lf 16175194287) (lf 16175194287))) (node (node (lf 1212556) (lf 963877533244899358) (lf 1212556) (lf 1212556)) (node (lf 516147) (lf 8855211866882985787432) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 13153894427) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 1153049060304551992) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 1008913531800387648) (lf 12416524425) (lf 12416524425)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 140754334580840) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750407) (lf 3391821) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174653609) (lf 7379472332187444281368) (lf 16174653609) (lf 16174653609)) (node (lf 5167996939) (lf 7896125297933001785398) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110232232) (lf 91268994875406) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206733) (lf 16845471756) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363561) (lf 17181573200) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 352291) (lf 918826693899681832) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 8264961092519480180776) (lf 4362575925) (lf 4362575925)) (node (lf 14564384921) (lf 1130504672546062372) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338862825560) (lf 7969930297422576746566) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 963882483530252364) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171597) (lf 3391835) (lf 1171597) (lf 1171597)) (node (lf 12282388627) (lf 7084360455804573614104) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 8265060184905422045248) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429613) (lf 108861718052886) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7896026205551489900690) (lf 756694357796782104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 7896017198347805163550) (lf 4362543159) (lf 4362543159)) (node (lf 16443400389) (lf 1130533258372415502) (lf 16443400389) (lf 16443400389)) (node (lf 1990771) (lf 17181818990) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 9298077839840896450600) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (lf 1153060609606910140)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 819754099167117364) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028280) (lf 8855247897879028072492) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827031) (lf 1130537660042870852) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485877828) (lf 8265006135112823734324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719))) (node (node (lf 29138736029715) (lf 3309929) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 7527172385566955733016) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 9298122895628379537484) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007367613317292) (lf 17181229094) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119307280490633) (lf 756691603313459230) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 8855355976573503766558) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038389123694614) (lf 1130504671606538262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 1153029267886997542) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 12416524455) (lf 1008913531129298998) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 140752589668568) (lf 1130538760359821392) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 13758472331) (lf 3260741) (lf 13758472331) (lf 13758472331)) (node (lf 11745468585) (lf 6346436649659320827928) (lf 11745468585) (lf 11745468585)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 1153040260990173192) (lf 7584161895) (lf 7584161895))) (node (node (lf 1482901) (lf 3195253) (lf 1482901) (lf 1482901)) (node (lf 93694038668630720082395158) (lf 7084306415907579953182) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396716473473078755400) (lf 1130511267736879112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 17181474884) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302559) (lf 1080950779504255006) (lf 1302559) (lf 1302559)) (node (lf 417819) (lf 7527055300772736909352) (lf 417819) (lf 417819)) (node (lf 53332287348809) (lf 16846028880) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805122822326) (lf 7674737355146901635140) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 1135012667535679552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 7084369475098456277038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 140754334613612) (lf 1925315) (lf 1925315))) (node (node (lf 11745222795) (lf 3178833) (lf 11745222795) (lf 11745222795)) (node (lf 1581225) (lf 8855211858086892765208) (lf 1581225) (lf 1581225)) (node (lf 1663115) (lf 8265105215404137693238) (lf 1663115) (lf 1663115)) (node (lf 13355938164705535279146) (lf 129751902421006) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925158) (lf 9297933719155262193694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 1130512367516958732) (lf 16174948553) (lf 16174948553)) (node (lf 16175194321) (lf 135254426697816) (lf 16175194321) (lf 16175194321))) (node (node (lf 1400995) (lf 963877533915988008) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 7896071247040891846696) (lf 8389107765) (lf 8389107765)) (node (lf 15101272265) (lf 1130533259848810532) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 8560262136579375169606) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1122313) (lf 3375405) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059428) (lf 1080976071694614604) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 8265060175009817395246) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 108860778528776) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155209) (lf 3318163) (lf 1155209) (lf 1155209)) (node (lf 64325255864371) (lf 8264952076524132401176) (lf 64325255864371) (lf 64325255864371)) (node (lf 1062963875027697860) (lf 8855401031261475225664) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873101) (lf 1153051257046138902) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13745439023113) (lf 864774695634100248) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 7084369466302363254814) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443449493) (lf 16845537300) (lf 16443449493) (lf 16443449493)) (node (lf 7986896947) (lf 8560036937906308562980) (lf 7986896947) (lf 7986896947))) (node (node (lf 1368103) (lf 1008900885470511148) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 8855446054063609479208) (lf 4228309039) (lf 4228309039)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (lf 210014640521278))))) (node (node (node (node (node (lf 548871) (lf 141304224555201) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 1135001675037114412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516127) (lf 7527055302971760164908) (lf 516127) (lf 516127)) (node (lf 8389369933) (lf 1130533261190987832) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760605869319544422404) (lf 3359023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 1135019264605519939) (lf 11611234445) (lf 11611234445)) (node (lf 57729259986953) (lf 9298122879135705120814) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 17180983304) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 7527091320773662916632) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027415751) (lf 7896125307828606435400) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823917) (lf 127554355527716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 918817891968114712) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 7527136360068471586846) (lf 3825639449) (lf 3825639449)) (node (lf 134154513055892) (lf 1130512368053829652) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389566579) (lf 1153022670682914852) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 918833285130903604) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197728441) (lf 8264961094718503436332) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1130531063107223622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 1135039060579942512) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 7969876220142187741192) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876947) (lf 3309933) (lf 10268876947) (lf 10268876947)) (node (lf 134702322458773) (lf 8265060162915189489688) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 9298167937122211463254) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449960495) (lf 127555697705016) (lf 7449960495) (lf 7449960495))) (node (node (lf 972878684850667668) (lf 864777994370547742) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 833265998702641304) (lf 8855446048566051340318) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415303) (lf 1130537656955863062) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 8707908129171172032550) (lf 974935) (lf 974935)))) (node (node (node (lf 11074117765) (lf 3195157) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 918839882200645667) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 9298077842039919706156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1130537661385048152) (lf 843843) (lf 843843))) (node (node (lf 1679501) (lf 3227975) (lf 1679501) (lf 1679501)) (node (lf 1433769) (lf 7527028270378879615000) (lf 1433769) (lf 1433769)) (node (lf 128107668906121) (lf 8265006136212335362102) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 130851279847436) (lf 7047028777) (lf 7047028777))) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 8855193846986918133790) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 1130533257969762312) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792662171728) (lf 135253218738246) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 122056462221454) (lf 810740302842593320) (lf 122056462221454) (lf 122056462221454)) (node (lf 1564851) (lf 7527082322370501181480) (lf 1564851) (lf 1564851)) (node (lf 6510288969) (lf 15972810779) (lf 6510288969) (lf 6510288969)) (node (lf 7986815065) (lf 8560226106682844512324) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 963880284506996808) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 7527136368864564609070) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 140754334695542) (lf 1876069) (lf 1876069))) (node (node (lf 1302671) (lf 3359063) (lf 1302671) (lf 1302671)) (node (lf 1466419) (lf 7379481339386699038744) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 9298239977124063477814) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 1761491) (lf 1130537656284774412) (lf 1761491) (lf 1761491)) (node (lf 17248952557) (lf 17181769832) (lf 17248952557) (lf 17248952557))) (node (node (lf 55528894341157) (lf 1080971124227833896) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 828753594659684379) (lf 778333) (lf 778333)) (node (lf 1711436585662906428) (lf 1153049061915164752) (lf 1711436585662906428) (lf 1711436585662906428))))) (node (node (node (node (lf 1138821) (lf 141304157438144) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 864786796906020910) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079))) (node (node (lf 11342520455) (lf 3277107) (lf 11342520455) (lf 11342520455)) (node (lf 15906218149) (lf 1080981565829988387) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745221) (lf 7084369478396991160372) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 9297978751853001097240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 8265105225299742343240) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590605) (lf 17181212708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252196339615170568) (lf 963877532842246168) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 9298023791147809767454) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 1130533258775068692) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 8707908128071660404772) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1135006070465912884) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 1130538759688732742) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217674757) (lf 3473729) (lf 42334217674757) (lf 42334217674757)) (node (lf 12819226791) (lf 7084261376612771282968) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 8265060178308352278580) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3285391) (lf 10268876933) (lf 10268876933)) (node (lf 9002857884217955877012) (lf 8855401009271242670104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 1130481580922486792) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 17181376568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 221203) (lf 918821190502998046) (lf 221203) (lf 221203)) (node (lf 499763) (lf 7379472340983537303592) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 16845684774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1153030368606601272) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 963875879145463872) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495621) (lf 8855446056262632734764) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163))) (node (node (lf 13758734477) (lf 3490121) (lf 13758734477) (lf 13758734477)) (node (lf 1974447) (lf 6641602569237720039448) (lf 1974447) (lf 1974447)) (node (lf 8560262142083443769480) (lf 7896107283534492270646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461608) (lf 1153012773467504652) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 6715389548831227346974) (lf 101717107859607) (lf 101717107859607)) (node (lf 1974481) (lf 140754333794312) (lf 1974481) (lf 1974481)) (node (lf 141303419363565) (lf 129756331606096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1335331) (lf 900812289283219496) (lf 1335331) (lf 1335331)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 12691792317210438467608) (lf 16846340214) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7852597305) (lf 1153040265016705092) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 1135017065582231619) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 9298023799943902789678) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 8559928836122088685576) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480967) (lf 3539287) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 8855220865286147522584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947084) (lf 8855337980866691924032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 129752305074196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 92369916026920) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 7084360459103108497438) (lf 3825655861) (lf 3825655861)) (node (lf 16309182611) (lf 1130494775464869902) (lf 16309182611) (lf 16309182611)) (node (lf 16175145169) (lf 17181802604) (lf 16175145169) (lf 16175145169))) (node (node (lf 99517413531813) (lf 810742501865848876) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 7896125290236420390952) (lf 16980091053) (lf 16980091053)) (node (lf 778267) (lf 1130522264866586662) (lf 778267) (lf 778267)) (lf 141304224653501)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1008913530592428078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 7527082324569524437036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1130531062973005892) (lf 15101321431) (lf 15101321431))) (node (node (lf 13490135177) (lf 3408183) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 1135024762163740739) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 7379562419573154644020) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 3342691) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 8265006119719660945432) (lf 134702322573477) (lf 134702322573477)) (node (lf 13624729743) (lf 9298239987019668127816) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 127554489745446) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507017) (lf 1080971123154092056) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 9298059819944828796958) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 140754333892628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 8560118003799113007142) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 918834384642531382) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 1130533262801600592) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11610988683) (lf 3178821) (lf 11610988683) (lf 11610988683)) (node (lf 16040452239) (lf 8264852997332330070040) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035269) (lf 8855401024664405458996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147957909) (lf 3457393) (lf 12147957909) (lf 12147957909)) (node (lf 65424633258023) (lf 9298239960631389061144) (lf 65424633258023) (lf 65424633258023)) (node (lf 1513271052884082760) (lf 1130493675550572552) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1080995317913796782) (lf 127556503011396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1540244) (lf 1008893184392585246) (lf 1540244) (lf 1540244)) (node (lf 516139) (lf 9297933724652820332584) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 16845930564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 1153051259327840312) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 2617319431) (lf 2617319431)) (node (lf 15637881001) (lf 1080969474624847936) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547))) (node (node (lf 1215988393071165446) (lf 3457357) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1581229) (lf 7527046284777389129752) (lf 1581229) (lf 1581229)) (node (lf 1679563) (lf 8265060179407863906358) (lf 1679563) (lf 1679563)) (node (lf 1080992018976014504) (lf 107761669537806) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 7895981169550786134046) (lf 135802505322663) (lf 135802505322663)) (node (lf 16174948557) (lf 1130494775330652172) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 127557845188696) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 918841537642201128) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 8855256902879259574312) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 1130511269615927332) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862694456) (lf 8560226107782356140102) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355901063) (lf 3309863) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723173) (lf 1008918477656555596) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964805) (lf 8855337970971087274030) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 91268592222216) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171593) (lf 3440987) (lf 1171593) (lf 1171593)) (node (lf 16308953267) (lf 7379508360984463310872) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 8855355995265201438784) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 130851950936086) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 774702703288090648) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 8264952079822667284510) (lf 31339772715033) (lf 31339772715033)) (node (lf 14161584277) (lf 1130537656418992142) (lf 14161584277) (lf 14161584277)) (node (lf 7986913395) (lf 135256305746036) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 918828892922937388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 8265105207707556298792) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (lf 1139548161054703804)))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 864790088797028387) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223011896) (lf 9297969755648862617644) (lf 175926223011896) (lf 175926223011896)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 1135030259721961539) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527523827993837576) (lf 8855301945472603127860) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798663) (lf 8707691939896383438856) (lf 7986798663) (lf 7986798663))) (node (node (lf 29138736029701) (lf 3342697) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702591025317) (lf 8265042148516679974936) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 8855446073854818779212) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007061) (lf 774706001822973982) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 9298077834343338311710) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 1130511268676403222) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 8707800042780114944038) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 1080963977066709046) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 8855337969871575646252) (lf 1613893) (lf 1613893)) (node (lf 140752589668560) (lf 140754334384208) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1155205) (lf 3293509) (lf 1155205) (lf 1155205)) (node (lf 12953444525) (lf 6641584554839210524696) (lf 12953444525) (lf 12953444525)) (node (lf 128106595131529) (lf 9298239976024551850036) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274537) (lf 8707908112678497615880) (lf 7047274537) (lf 7047274537))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7379454321087469649950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 1130512367248523272) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913489) (lf 114362497499206) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11584834534455200006170) (lf 8264925063722461151272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288983) (lf 14496235547) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 7969885260326791331908) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 1135014321366990912) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1130537662861443182) (lf 1925283) (lf 1925283))) (node (node (lf 1171595) (lf 3211601) (lf 1171595) (lf 1171595)) (node (lf 16174817449) (lf 9297933715856727310360) (lf 16174817449) (lf 16174817449)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 130851414065166) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 3539325) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 6641611579735509680158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16175079633) (lf 1130517865075179532) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347177) (lf 17181638744) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1466531) (lf 1008898686447255592) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 8265006128515753967656) (lf 8389107757) (lf 8389107757)) (node (lf 15101272217) (lf 1130534359360454692) (lf 15101272217) (lf 15101272217)) (node (lf 2056435) (lf 1153040265150922822) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 1080976068271767619) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 8855355985369596788782) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 114358336749576) (lf 16443580645) (lf 16443580645))) (node (node (lf 14026907785) (lf 3375457) (lf 14026907785) (lf 14026907785)) (node (lf 29140480991253) (lf 8855247886883911794712) (lf 29140480991253) (lf 29140480991253)) (node (lf 936861435992506508) (lf 9298122889031309770816) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057873069) (lf 91270471270436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 31337759301653) (lf 864774695835664408) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 7527091324072197799966) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443285653) (lf 1130493676355878932) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 1153012775078117412) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 1008900880973979692) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 9298167911833444024360) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 1130512370469748792) (lf 2056395) (lf 2056395)) (lf 210014103650366))))))
set_option maxRecDepth 524288 in
private def p31239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c88a90baa28b016488dd11b010d450e26b8522a177074c85d51418db61bea89fc58b0f7144f60838150a20f1aa421c84af220d44ee1589056a27310c419d8593223a445688a88caa25313ec22a42ad8d0244a2144c69b2169029e1568289014e09b289bc0590d3d0d5e12087630d9d0d561aa835707a144d625286d0921f25444878648a1231fb4848513383b6085a898c6a9094a1a04369512f918a42da896d11b010544ae0e9805721771a8485d408b8dbe1c5a044c0890002022a894c4a50d99449e351909ea24b10bc88f512384d60f42852d0a51171448601885b6a23f00c4224511d83a61a8c102505d8d56417288dc8372233229c46690b68d3f10c434f858d08bd0a461599056850f0a4414383d0a22f40ec462511591fa21da32dc6ad12c2169632d87368b4316942d08600a227422448c45b7885e19dc22445b58b6a17d42db51118baa4162002c05502a20014043510f867644122c9c69f0b26117a886c087106b23f441a43c7832e01a404d43638d6601b4238436186c20f1c1b1510b8cfe1b4a83ac1d120e944160e99104802f039c00b510990e6210e4a08842a20f16a423851058d2e0184102510383a6041c0bf8333040a054443a884f925e213a880c54d20ed43fe0d6860d080e1ff47fd81c0a1fb187423085aea1f7185c31d503980f240e287cc15d0c3e16ca87bc1330b0943d62a586190c7d05e60ba8ca107be304a0bac3d907aa0f5c60f401782f2005c0ba50f3a1e643d478382291e4d43d6116822f1e0143ce7408e79045639d2878c1d9008e07ca877c3f90c1e17aa876c38f07162bd2875c4d70a3d1c762ee863a8e331c743268718a1d3200c31f50e792b6220e49c8882910b22d444250e58d1e07ea871c5770c0143863bf879ea1bf1dfc345879ea1bb0f0486dc61b039503ae0758026a1b310341ad50d7821e05ca86ac64b21a7193439b50d18bf2147a801d0030551247e453891ea19f1a1c49b4819903224620f5c1d1006a09e40f550cd827a0cb2865c61d0c011ef63ee880e8f731ee432a87bc822f045c30050c9825606da863c621039143164b688a5877e22d445250c38682259c44cc949113115be2b7812b0b0943062bf81b6a07f104481f50bf8f6e1ed41ac85b086a70d4c2d850bd8c3618ea49ec8c512a224f284fc059213d108e2118812a1770cd410248c3905e206640c88c3216942e600c8664a16f1a8c85ac43108b90ad615a8736a167066c1d550b18862019422f493f8f2621a4497893ea15f0bc41e850ad83b61ac433250aba01620ba854c6190a3d429e042886590ca42964a88830a147402c48c50a1a112237284fc43108ba4276042909b9186253c4175099893211fc69f50819c160c0c6c947818cca1f7c3c08600a0f31d3c3f690810af241e284bc6a50d9d42561bd838d1981424e0058863129e205a848c5dd1029423e1fb8416a11b25644a3c7d7105320a44a3508b87b21f92223c42f088d11662188458a113253c4615087866a2f3a842c1d103d5420e1ee87e4a1031d3c34287ed0e2a1c4c3f6874f10160a4c822507f885e19b42458446a0fb20ec433507b89ae13fa83cc80b20ef186431d5075860619bc01c81eca0e71e743f9500d881e40322f5c5eb0c5541c622684fea0df06b41ff81470381414e1fb9052a0db1e643ca8664a0d71e9c3fc506987be1bdc3f450678c5a17ae20d84f3920e242445844ed89da17ac27950658b322076819885c8feb1f743f987f50efe1a14332424f83b20104346831f049e07e240dc00b103a206a831c62d20c31ffc82fcff911fd21564a48854a0bb076c1a78245042d416e33781eaa0b3159c2d9505783b61aac12082148f770d643dd505585e20d72829c3d908352276497889c908f25444234929929e24a2828c68f009e115245fc8fd117d413e4a888648f771dfc3dd504d85f20e92436c5a70f75209e413886ca0970abc15583d091e324bc478504589ae150427f482d90c218b4416890a90b3411442c50498d6a085a823c3ed083d41164b188fea08704ec0958026826b049c09a8026a08340d4316503f8c4203cc0e5421983b61adc10c483b928220ea424c92f109124964a08924a07b1f743fa503b92a222e281cc6b7042d40de49289411175239e4b188e690ff255c43f503592aa2402476c90911d940ce41488ea913723b4484889aa0630f8c0dc502f917e23f4435502d9172254448d502b87e206e2814c3fb080a3192813c78d07ba1f9a49bc6df0e291b5e49b87468dab1b5432586d6a04b078478049618d5a1eda49bc96112c624ca415c82b126d0f2e7fc895286cb0d941e582baa04703340dc502183ba077c1e8501f82c60692437c86f129e22da80ec7dd07de1c443fb501ba022105a08bc11703914066455889192ae224280bc43b087a180280ac2f104cf099c1f383d0a0270e043c684170fca40464aa88aaa01f0e341c08af682630fa409881b6a01b056c0e4500b929e21ba804cff50839401e4b69005882e22ce41688b2921b20644868648a0071ffc4b4888b9272222a443c963110d4006087802692ab255c4aa4fff91523ff64b188589ff725ac42fc90910bd3fe64b189609fef106c7fac96112c622a27f9c0cf1fe30fb40dc4fef87e2107e09981b6883b107c1d6841c8c6306b430783f9038118be31885e70c5d3fb61b983f50839) (ReplayFast.packedGroup 6 0xa2484d8082a41b01ac04d520b888e40b4364520980760c0c0f65207898e010412983c6a40b01841998204a4071a340fc520185e210341af51ff8d0612cc8fec6a90da547ee0348195013547e6129804100d647ba8fbc68303ed477633b803b23b9432e2b390caa3eb230441381eca3e700f433d917aa38346fc4314869a3821b22424c56b0231048e4348849024547c633d9085205e11228f7c6ab0d0647b6899821503f240540fb51eb8d1e07e28f4c61f20b1479e3b786d0a3cb1a3c0fb51e3851a07da8f0d17b1189477e02081f2a3bb22e422451db87d206da8ecc86303d9475e01e8448a3ab1a5c113820285ff20c4417904f201607b48428203040a0f6c17f826107fa211444b8340a3a7015c1139172a3a300ec2224951821e03ac86b42b9857225428c9d1932299053e083817f029d45be031916e8f771ad43dd46e38dc6028a8e7c03709c6237a8aac62b111a240246fc53711be237481d908922a9473635a8214a39717d42fd8522884f445c144431b8636109c1d540a3814609b28e4c5cb0b7e2cba3a6c6a50cfa1d3436751c789c241fa8e2d1a70a6d470e3ac909686930d240bb514b80c2452a889d0b50e7e444a8e0c919237f422485b51bd8cd21d04364412d825a04628a6c037229946ee3bf9182a37340b4221481f903e03628dbc0430d0211528dac6a70da546ce1f181b6a363102c0e251af807616da8d6c40f03894576353915c903f210c40f51aba22e117a8d4c23f00d6255a8d3c8e11175469630d81c6a3471a1c8c251a18eda1b528cfc06d1281467635285209223244429044d989b202aa8cdcdd90c010d962068364a33318840e35197a07611128cac4e3088d45568aa8446a32740b48b25189a2ca19b401d891b22f740ec22451658cda1b228a8d0a10a75445688a911ca29b138c83f513989c6111285fc68708a9253e087894ea0f317d42fd851ea0e71d6c172506b816a009a82dc3e90371258e06c91090405255e15989518d6208524a7c17302ee103c31081ca92931adc23849418d5211c249cc0d3103524be0c0914c92431ad485f4217847a085a48bc6ad22f5245636f907892271f8430044f9886e13e2488c6a522c91916030864486af19f41ab490980ca44e22c9c4310b25241e032915091fb1d6c15a48fb83a2416a47cc7dd20e523d6308906a838706b40e141e983a207a20f6c1d103d9110e2178442888b10bc222444b885e112a0e0c1ad038106fe0d681be840f074c103420183a6080222fc43108bd080e0e98202916b123c8c44861916a2182447c909111d23664848906919f242446c48a79212233a42bc90910ad20964538824906f229c41b482391fa208a465c8fd119520f647e883c91af24e446b487b927221ea449c94911251b764ab86dc911b255c446484592ae2112086c957021923564ab88d49143258c450489592c62252410c92f104123864a088e085df25441774817929e205a36ec9210db9192648b864891e7245432448e592261922451c9110c9117ce47d85f2914323cc2f9488f91f217ca446c8f50be515964728564877f228c1df484591420efa177c88d05dd208644782ee821b2114086400b9042002a40fc81f0015205e40b800a9047208c0054825904a002a144c05f051146462e890faa23b019488e5137890a44da872c1d921c907ae33a81eaa16f019485b5075845641d23c1c7df0f0509b60ee826c842b076c10a421383b6084a0fdc1d903f507e60ec81f883eb07640fa41f783b207da108c1db04211fce3ee87f28fe31f743f84471887211c20f9c1d903e51fde3ee87f688ab10dc22a435980ea0d628b3c6b322cd417603a905c814f0774053513b80e244ea10cc0790431414621b905089f313e422a518f804e195c10a518d82a6009a81cc2432071462e03581db047e0ac410a48f7891e23da8c4c03b11ed0d8e25884390b4e0d8a894c68722514056206901490f3229c43c514b844a452a8c3c34707a1461626b8500a3071ab43da50a3a1461b22831c043097a0f1a40cc69510314126306906286b3076c1ac9048a227444c36451818bf616e28bfc1db06a21ad4109421783b6085c10a8347209545f611e9038a2df10c48b7517b8b4a1ed2224c42f0891447e217866d223d08160e98204a297074c34b914a814f1b8c053445d88620cc422e911ca2f308f41a783a8a2ef1a54461445d90f2229c466845ca2eb1a5485a503983b640e28b9c02d0312021a8b8c0ed004d45be2c7845e91ef10bc336844891d716542f988eb129223da81cc34f207102960528600923f20dc48f86c8a2db247c41b516ba14a021a8b4c107030205428b0c19b22c1441e03b91068ae715cc30045198a3218028b3c43900ee16b4238510380c2440a8b2c2590eb21b42292c4d70c01148629085f70a4920fe4a7883e925b25044965163833a458601f809aa2bf027406c489f92c6227c1df42ad8d520ab2143c287020945763bf87b4a2b7231c1445159a2a6020a428c8a710a1455e33e86df0e9a1c5a8aac6432169454e41b88a7119a116e218845aa2a30ccc88e514f83b640e28a3c193013544660329146a177019485d911910f1231e06c8843118d44be2fd85f70b5d22e645c895100ca44ba8a6c03b020e11240a888b71097253c42546458c8a190c8a5c333040944a621b80492251452614d872aa28f)) (q (ReplayFast.packedGroup 6 0x4e5602c822927294e5e11193958316021a9c9c6530e354e46042919710614e3e19a8bc2a71b1a342c3538b89ce124c2235389906a02229c3c447214a02129b2c60f26c944f62c5833100aa05f489e53858d5608529c1c5a706bd4e0649388bf08954dfe1fc841891f30fac47c51ed8d6e01e48f6537d827a04cc1d04705863e07d237ec6fd0e0a19929bdc605259d4de63f086e50c0102a605480a10c020f140dc5377a05601149a2416d82ce05b401353758ace174c2c1479b864e4d423cbc7970f3619929b9c60d25ba417c3155371881e187c0b781c8a6df103c0ad81c4a6db187c0ae81c8a6d7216431753698d96119c26453678bf617dc2d9536583860a0e42c862a84ff0a0c1d8827ea6c717549a453619ff23ff4203932103861c7c0688526a30318748c08526a1ff159c30e84610ba643f42d887a1027e43fa9afc54322851d467e38eb708f63f5a045c75101153f46246848b1d813f2e7e58eab09323f429aec0e308da14822cfc59f0a3d4d6e1f887f2a6b322ac20b535787ae4bca9aac0c7269d4d4e2a2907aa6a31a340fd534f826606d29a6c0ad02094d2e38484fca69304cc2c145f3916617ca9a3c0c720554d161f881b6a60f02b498353038f1a0f7c37887e512b2256c449888326054d0e20b93419fea1ff299fc0c703690a9644382a491034c6c440827aa67b1ad4109533b8c0a409a99cc56d02314cde17383d0a66b221c43e53338a8218ea998c3e520794cbe3628beca65b0f8c20f532b80e20842994c26103fe0a9a993c78d0fad4c962a69190a6471c94990c407263f18543ff531d85f6227a98dc3db03c20e14188531989ba02aa98bc52f0dad4c5634481f6a627201c81e45a58caa1692988c6070fd1497e130925ea61f201c953530d8fae4a2c3fe530ba3223442984c89f10fa09f2983c3db05d20dac0f0830b11020a0a982c68903e94c0e0f0827d26030eec18652ff8e4a1fea97ec26112a6256c443888310560a9c13e82210e89420e3c69082a5f71ab439b52f983ea4bde34686890fed4bd60639030a5e7098414047eb8dee181c3f552f187e240f2834c60720d14bbe26b84fc9103224c44052e990fe224497452ed876a0c3a975c6170c7d4ba614083bb061d4b5e40190f48e0f137496b41a98bbe06a237fc7070dfe1992962c61125894b9e3d392e587f61ff2971c5df0c814b864768598a5bf3fe496ec60d250d030607b80aa816f030405b52db86fa105a96cc7250ffd02de05b8026a5af037c05552d5a0361f9a969c7a1027e0d82968c615250d4b3e20b92cda0221fa2965c80d0c81226e44d8340919f233c27452c187ba4b02964c68b08a94b1e3588212a4fb0fb493e52c58f4e1ff2961c953204d4b06187889312b21f9a95fc6c50e954af637387e8a577159c2d852b9818a40aa95bc46b0cc94ad60ff833ea5670ba43d481ff067e22644b39286a5631ea466752af8bbe18ea956c5d920ed4aae2ef9100a5531c9436b52a78c32153431f46d78dae1ffa952c80921e94a8e30d900ca543439c13e529f91160a9a94ec405080e2d8a942c41125094a6e2df862ea533101c3fe92979ff6070a94ac14919bd4a4e4aa9026a52304f40db528f87961f9a946c7d7251720a44b352898f5e1ff2943c4010f521ff2941c61725054a1607290daa507174431e48ed91da25aa467c8cf12b94a0634681f4a4ff256441487daa4fb03140dc527b809607ca93cc13f0f420d7a77dc68303e93a560fa81f30c96003410a4e7388120e6c2164e719df639cc03280631ce139ce77d8e9500c239ca77dc05500ae016477d527780ae121435180872136117a86bc19321ad49d6341804103ed467e259919ea26b1a0489a5273830e48244328088a00301bc80051d58d46080a1dfc66f005e20c4417904f201623ec0f691d507b6098434b805723aa081417483fd0552222c1df48698e7221a23abc7570da149c6018818b22d745ac2db526f8d061b3a47bc02d22e6429447b526d8062487215cc071057149ae34191c2a4bf227c43e8280a40b00b492f4939808e07da323c8a90835053e417884b201620c40e992050666041c32382011272053a934c4af0da9499e43281eca493012c92452658cf6475a931c61f0395498600681f8a4bf124422451ed8d1e013c8f65015842a4054899525d80961a3419381f8923f1a54243802f0cde247a92dc26d07a149660188086a4af092418f81f8a4ab00ac34992538e7e247e48f80848a17142c30045a38a0e167e2d1859f0c01048e09181eca4a30a8c8ea524f82fa021a289c5710a12144c30051138d26444a926c681096e13e2925c04f23dd13e602484f8a3df08ec8f745198d02485a28bc5170a3149261288683248f0c740fc523f860a48fa922c67f0d99490e33d8446a44f1a740159226a47f19e40f651958cf6465234dc69b247d49063b784b70da148fe015909ea47b1dbc36a523b8d521b4291cc2f106bd48de23986d49187230c0435235821e0722919c69d040548c68df882ea45f1a0425d86d2a45b0ccc5e7522b80f2085a914c69d00ae489e1518085244b42ac101521da43a021a911c4c10da9488635484af0da5487e04f82a301b148768bd8830a437486410b864b03f207dc189828520960f441a58210a4330a2c18c81f2a42f129422a52158d6e0852909c28507a14846015920f80a6) (ReplayFast.packedGroup 6 0x52c61c68992a0cb184c83254af90264d6aa56c057040952ae1108f10a8a351445ef838f162d4bfe1fe92fea953102c21654a78d621cdaa32c7a1027e51927fdc4070c2a3fec99054a58f4e3372a51c4791d5952860e4806f0395527e7fc9288a8f7118430e851c9cdf203c7af4e6da8f63a6a735ce6b1cda08ac737549d8d6a01c410a549b8d4e1edaa4cd4990452088c77f54999cee087473a5497880a4b12a4ac31507a1524e7cd8e9b04523dfa0a9c6210392054c0e554918e6e3dd2a47c37b162d523644c8342a9171e84400513380d644caa44c61125b1521e0a38340a90b04fc0e454838c2a41ba8bfd17f258e0864108932b290301d48c0547f819e4612a3ed0790b6151ee74882211d8151e640a8f2ea8ef0f643f354758f7a3742a39c0eb03954bfe3d492fe853f0a7c3fd54718c3a25220a9c15301d5502e9d69356872f0e5c178940aa8df204c47c546d87d61e743fb546b80ce01bc0d2419983320722a34c4610a41519e4ad87eaa8cb50347fdcffb038149e6a06927903815186310873528c1518e1c5841ca8c303cc9af545f97fa4c445f8518d8c3a4d7a19bc337054d05660ac918ca1ef054c42440eb81de03aa19fc5d50ace43da14fc3bb053e0cfa8b8c9550fd103c60789170a6eb11349ba545d80ea0852152c2a51151516e81b86faa8b304a409c8026a8af0e341ba8b0aa8ab3ffc20d545387f20e349d793fca19b0fa4866545187160e34564544f87ee0fe45b4544d82da0722a25c14b03195126596814d156d511e5858cdd02922e02a22c32b065a012c0fb544393fa2804332485790ae22c2a20ca9915361992a1fc6f1188950f61798026a8774f0c19753b18bf614729d3c04723ed219e4928866a42710ec9d34f9fa7623e7a1f3c3e70626484aa1cc44d1e7950de0358210a86b0eec1535433889a13f2a18c13d037550be1c68f2ea85b0fd480d53498bc24d22a15c53f20e150a64419356a3c7011c8f15427889a4bba948c3e9252150960a686130381508e4599400a843033c0dd53118dde4c42a0fc389083950763788f6e8e5b1cb439886648e671874291472f8e5e1ccc332414f80c2053a90dc4052551473e23a91ce846f08dc90d434588f20d129ecc47f27b1258e02e8962a79b1d9c9e653b38d2e4eca9bdc3d926f54e5e02b9396a72b12149ca48f7891e23da915c6b72455456e02f915aa22711fc88951938916464a913c05d244d4b6620292d8a347135c8d153db8cf24f6a85ac05921694d8e2b39362a6070e1498151d38936474a920c6812481247e116891ea4a3015c9285195806a46528f8c03d23e10d2608a83488acb10d42b2410d835e0432410c1d710410bbe0eb82eea81b1854a06528988024a22a03c619280d490e01e9242a75309049d451d580ca4752382c68d0e0944d63549134a243124489050d780d2435a3f5c3df0fd51eee2d587baa433092490c459380c6164aa0dc40b21b5404e1ec9012839b18840e642978d120a5a8f2c04f23c94c4e1f29312a4eb094c93a51b7897e46da4a4c0791291439602790e4a82f101c7fe8ff9282d5066205936ca82f1854a0681c10f4204fc2d954158c0614bc3165301a60209eaa09c1b7037202848215411827606eaa07c95f1166414aa06c4070ff9502e1f581370f3a0cb286cc20921b14a263089288a81318441fd87a726825002a03c4d70a82148aa02c3d70829073620880f30399500e306862aa347468c27f5401871a10726b0cd610c014ffe0b791aca0cb41940e043379ff21ffc3fd85ef066e227a9fec613029207029fdc5c10c5d4fe631093f781ce072a9fac62b27e7417c3fe53f187f64aa29f7c5e90bce0fec3d392e10ff94fb626b85410a014fae388903c905b20b40e153e98a8646129f3c04104964c5214bc047052e07ea27ac4f50c010d16018866d243a1a54018866d0b8a46ac2244343868a0ed41a153e5a33e187425991b70ace149290bc681094a485c03c894127c7135c86553e1a09e07aa9efc7ed27bb18e440553db861207b29ecc06522254f5e124832ca2f700f48bd50a3a146080a8fac53f21d540be33d902e8b6f19ec01e85b6a05f00f481745b78b6e0c248fa539180624e429eac23b278542e600d90b8a05f111c8179084a73b12dc9ce510da412061c886886aa4e719ec93952098cf64822826c17b20994f4e3368446a7a3128427b5041a0821fa227bc4f720a14f3e232807aa787011c9e153cd8fda4f2e215880ca793012c98a53c7809e4c529e2c04502094ea63b186ab27514f0e344829703ed0d5e3558356a78303dc28f53bf8ec619f438b523b8ec619f491d5315851e4c528b9d0a522e5495e3469256824719e418481228da31a0c3b7824d0da142d623d90b4a77b1dbc12b9222a14f429c84253bb81a2147a9dcc21f01094ede92b81f9063a16124b1c2a30d3a258a9dac6150385469e8d38446a76719a411386c8a763088478153af9ffe106290ac0792429495624c866f045a49529d6c883115d4eae30a92d11ff641ba34dc4810d354ea633e86d0a4ef06142c79276a7331a1c02184b927314e9e21c851ca74b12cc36952998c2a4a629d1c6ab048a1b3a9d0c67d0e2e194c366507da0fa02ca3cdc04b0f351e0e3ca878281171a1c045491f80b2247a045c4f701154e7e02c845ea73b1a1c9cc539b8d0e12d49ccc4f708a9))) (q (q (ReplayFast.packedGroup 6 0x2ee62018bb89f2f192c9c94f7d8aea145a793cf271e013dee7ea8fe1090e3ad2746c09f0442258a42cc85903810a0e307828303813a267468f7d1ef608841168e889efb3a3411782251d113dee74582271ef53a367468f7d043a08a47444f7d9f2e087c74e4e8d9f063df41118e8caabb18143018b9eaab71814a3b4589863e1622aacc6050c0633e2a1ec3e9204250f41e8555791b218b2a3fc70d0a8651faa5ec3d9297a51daaaac0c70371554e4aa9068aa9f183c1fc882caa2b4ebc0e1551188064d92a7ac5bf15b153a62fd8526a96f2364317545f8b961f62a23c4d70192151428054358a5a52da99bc3fb200f401c96250d3a1a64bca99ac40f27f14c1e20193fca5d353d481346e385ba1b8c65d8bcb2a924bd45bb8caf0596316439282d70d8a306c99086f31ce753a44b446e385ae1b8c99b83e305ba552497a82cb2a02544473992e90c2a4c1caaa9334a60f31846058c7d03c21bcca1a9345260e40aaa1acc0b18fa1bccaac5335a86a309c66b81e107b61bcca8a52e996b22da45c08b9b03c20f6caab82610de64cd2739cb4517aa2ecc5df81ad0c2a0ba4a9795528dc70b5c204933707c60b74aa492f51ce60b2c2169501288e4ba4a2f87dd26b64bc49a2902b0d0a15fc371810101fa15f438b83d10ca61b7c1a386cf09a239b47ba872515da01fc63a545faab607845ac8c451816314430a954ea5d32d145d98bf1177e06b4203861507b61bcc13092d912ca2554a7b945f25d22ffa99bc2dd2a924bd45d382cb035a101c644933719c60ba416b953f189e0f6c13093090dce4bc4a1f533787c60b2c64492f508120b5ca9f8c4f2a020f6c130955b0fba4bc481586e70dc64cdc984555ba87e556638c8f92aaaf1c9499452b3880e18541b582cb25663222aaac36b2565554e4b292d8a66b4cd413e5551a0da1fcaa8ac27d21a7545443e5097a12e1a94869554f87ba553696c83cb262154b6200952caa970c043ed55498c424fde20593f691131c9430a81ad05d21004a97826112ca216c444880103820cec153550b87961fa2a82c2e92a5d5406878927b0365511ea828bcb070e2b22774cee9288d53c60998586a8931a343cf510d80624432a1ad50b184d3ba6a7894489dcf54045ea8bcb06d22f7a735ce6b045e3b9a772cee51dd208b473547f1a5024c143f852b583fe0de4a1a92b4a60f046c9835547a6da0f0420f55458d8a2d12066c12f0199550e8039288aa834044847528ba5161f62a42c6212909513630f944ca8430fb4a10541187da032ca0854e188025382a9fcbfd03c2313a452c3db04e20c1417d88a4aa7b02b48154ec59d8a43c478054c58de25312a9dc3d5061d4ba68159345015a046c974553996b254de3789012aa6b1a5c34e8744aa671874a0b40cd819a06d2a98c3d90fd10a7e7fc829f0bde4a1a3c0c6b30f0154b6a41885d113254b2a97c26107b62112a96c7a9290d53163c687e4a90f0ba41b69486a8cb101ca6292c4a1b3103410484070c2a4364a32835c873310241cc842ca9ef21fc422830104f950fea1f8d2118a21bcc695543fa9ee1bbca1f54f7a9ee313a811c6212042408c26b811728e54fae1f793eaaa571a24389552986da0d02a25c5c52895549e1b483f4aa4b046c18554eb87f653aaa91d36d0f71073609f81ccaa370f54a8d54e18c22538214fc2e9053d54862f39026aa3f4dc467d551d87ba4c42861c14b21850a7e3d4829eaa0f541c454551b87f654323bfc77f0f6d54662c781c08f1f1e243c78648aa2f1aa433255159ff24b62a89c0d127fd5446202840118c1543e1048364aa1b0e0420c550b84c231824a3c959070e251a861c4010f5e430c94448a5914a257c3f255098d0607e2a83cffd27693b9e1148ee6a223058c30e9110aa0b0e141c78afca84b0ffca1251eb809e47aaa81c67f0f3d5406a808c9306fa331aa80c36b06e23272a55c04724053c9ea558f26a88b1e74a2254a58f5252929ebc3d704f90cbe9eb832ea51b1ea494654ff87ae0a02a22c3eb288a1fdaa67c615080e07029dac4072769515ea2b94fea91f533c0208328a8af515ca4754ffa8ae331aa7ec61d202d53ee40894f98e323dba74dc2251d3553de37b8d1ea9eb17a42cc44d9817a13621fac3f5082953be05694eea9e71184a3ec61d28f953c60a58147174153be08d81baa9db11342c154eba00e1ffa98cc269263153a64158744a9cf136c86550e7a1ce1f92a18c3e9286204f449c54cf8652533c0fb54e5a756309aa71c6890e2953863d78800a2471f84891416b8e3e4c820b2c16b02ca009a19cc4010c2a503419c81c0a857135ca154e819d0239dc1108e74a9bf1c249f454dda58a2cb2a05d40b29a9536e2b385870b0a174c89454d991da1652a6bc56d0c0151ce310901728e553561eb841aa9a71e7486654d190ba21540c652b78a46148426d92b694ef29dc53d80269273533c49c8328a31b1c7c8c652798c2a101c7fe8ff924f1533e194868d065953363d085b8a99701dc0bb544586561a24a2254c9815a40c2a63c7090fed53164b5885f27f9530e3ee93e2866f10144438336a9830fec20d429f87fa3fe444a829f113d52fe130827aa97b404420d54bb89c2490a154c4050e4a0aa2a5cc40b039552de361874aa96b48542904e978d661eda749c62120193a267498e8904563a5aa59c5fd0b05) (ReplayFast.packedGroup 6 0x19a49c5487589ce111a002c24d043600146d38e711be2369402b912b030621dc41a911f1c2e00c40404391a25621d444e83350fba0e442098e550ee2203288fc24d0f8a1f2c72885791c8139c63e480048b631f843ee85b09b531abcaf595f69b4f093412587c91a89241e3f087dd0e721cec6a385b1851e538a002c24d079a0f241ad824b04361f7c00285b11d2e35322d8c4390fc217fc3ef85f903b216c46f88d9b1bf201540c186b30f0257ac3df868d1bd6169c6fb8d9f1bde241c41845b180ae16c43598e531b52452c0c18877106a367c70f8089093639246d0c5792c09367e24992588b63015c21c87e10fbe0764af586650d1a16c4b0287bf0b4e1f7c2fc85fd0f6e16ca2d8c5b10fbe36947298e171ca2060c3df8031010e169c4188e41120f40ec89045b18fbe16c47298e170f7e12442d38e408b631f7c24d84931c3e21b470a4005849a0f341e4835b0496086c3ef85b12bd60014b06960b2bb658243df95e70b16241c24384931c21241e12596131a7d001673887df000a1edc6a64005920e00146cf49078fbe1edc6d440058666060c00289072296389a002c7df10ea21dc4278835000a021c2c580310f7e387a6cfc7df2be516c61258e71049a0f341e4835b04361a442d88df11a72366c6f68df9090e367c4179089227e117a6cfc183090e02222d8c24b049a086c2d886ad1ca635346d48e2f090e452c0c1938910ed16c61258e71049a0f341e4835b0d7258541998d331b4a1ee46d084870d2217e42fe858b0b62117c462903b0f9e369c2bc911f1b3d5856348824d0496086c2fc85fd040a21d443b884f106a232c3dc858b0b6258547138da11a7e440c0c18d87000a124c2bd8e10ac2b092c10d845f2c26121c6d295db220615ec6c656138496086c6a28d3308f2440c69e857b1a6158463d38c5eac1f388423d8d4eac1b3534717847b1c3d582e69c8ded08f637aa484cde91b3a37fc4848e0cac13581c6a18e2508f63852b03d6071a7a1214708560788ee124469f549b8fbe526ab01d6031c2a122c71955e1abc23834b02c7cf1cc557863e495e0ac07123c24a8e12ac0338f4affc7c91c0157f63e48dfcabf72044afcce0f0f92399aaefd5e52bbd57de2868e12abeb57d423f848b1c2157d671184791c25577eaef8e02abd317f4af455f38f6e37e2af8c7c91c5d57be6ff80651bd118ee31d87bcabdb1f243e38e02802f16a40cb8016abd71f843ef81d9086e1a3c33255e98d1a1602af3c6950d2e37b2af2c7d30f8e3832af1c5792bc31f0470555df8f923922aeece2d0af238929ccce43273238caaedce271c2e11ec6a255d98cda19ac70e51a789c219cc8d3853cabaf0f8c0d955d58d06093414781f4aba71cf436d82790df541ce2159072aba30c7487850a38d2e428aae7ce81045a089c77f53c5807e4f121fad40309e60fd2ad6c3fb0c0a56b2ae6c7252091572e1fc860f20cd57261ef86f12081571e1ba83f4a957186c20581c8a28f051c837836d29a13f8e018867308913f0e18f94aa9d6701a401f91469d573aac7e18eb29fbf20ec4394fdb8662447275ecebd1fb63f7c2408fe29fb7121424b8fda9d7b3af475c847d1d65524ea498223043a3a427e1cfc309223f7a755ceab1d7a11ec7e74eab88ee121475549c79392272c1b489c6ab8b0cc4805911cab8709349d353b9805e4ee2ae0c28d23c94e9e14693a6a3cf13148f350b18d4642c2129c2532785479e12c91e690df112c4378206ab7f3c04788821f1cf14d061fd8611268255a2aabd55725c954fea9f8cbaab7b183c316905f28194fce30693f2ab773edc7c9821d1f5556e63798bb6ab6f172c317544d88165132adac14707fe0a0aad9c2e9218556c62a39076ab5f541c20e55ad87b2500c9fa89011216255445994770f8a1062846d08d28ed56a646c95a8ab5752dc20c55a98b8e18baa5bd4b71161569e1ea8381266d1c3e38787990fed562620392c4aa1b0f54a8650c584c2431496c549d8c1616fc315459b8f4e166a772d5890a410d66a4e83589cd739ac77255a5880a4fd2930c2130422192c93055a3916610729efc5870b0a128c89447658eca4f7a1a2c05906894e560179394a1ef049c87b53db80724f6a98cc67f274503b6076931885ff00e417f43bf844e0efa980c3db2601167e30e859ea6c318549b048df88ea237a4a8c06f12a124be217892ea083181482055a1863a476aacfc40118b9418630690610c5556762d4958eab373a9c2458ebaa9eb172ca7a517187b245c28c7c1db231d56662bc832cab2f1fa44ae88d9280556561fc93fcab27252429055918bf217fc29154e98c3a16c22fac5f529d1563e03b8470ab1b2164316558b8d6e1992ac4c73308e1561e3f4895507f64d62ab6cea72ada3aeaaabd55712d54fce9f9862ca35b1834972435986b246b499e55858c1a0fec1eb9066ab0718341fd9066ab0318bc279841caaff1784267557d87f64122abdc5f90bfe1472abcc6050c062fd2abbc7d31b8515ae2b5812caaeb124c7e255738ece51b2ab8c70b28d95166a2c81b6aad755ac7e6847b1fb955beab58ea72adb11e4757556b890e124c7df556987b25302ab3c6890e3555961eb94c0a7634ec42dc5563a06a1f9a9fac60d27e955862039364aabf100c14153938b8e33aa061c0c3004d0bce26b84fd22621472096c2f30259)) (q (ReplayFast.packedGroup 6 0x1cec37d4007a37a3514360843f1a7a17e421c81d90fc217fc34787811a9a46f46a28007120e3502003c931087e34f4af585f9087207643f085ff0d1e1e046a6911b1a7211cc34891bd1a8a11bc491900b0d8e001c3d482049263076421f8d3d0d1e446c69c81d32bd61abc6a485f908721f842ff87811a9a1a44239804f237a35144838d4127a211bc6a389250db6228c3bb8d4b24ae1f2469d4907892a350c2bc87c11a9511beaf586af1a92414426f800523ca09bc8de8d4527a2351c4839140887f10e43f087df03b210fc332846f03b21f7c3f08439087e199435786910bf217fc3c0911b243a122c24784930cda10bc23993831a8234e46a68d490a1e34bc151805d03a6241c22e8d470db61cac4958931121e21e43bb82031a9608944348d3aa707076421c8005079e0f342fe804103ee4e0c1e391630232009c05b8706a707040c7195259a2c60684196443fa43a122c2478493087e11cc002868d243e3504b018e3b008201b404d81a10f9e380290fc68d0d1219b4217850f243e014403b807900da34cc69c8d431a8e352c69786970a1a352436d82a3249e3a5c6a6524f83a61ddc19d864910f2081a90fc64b08e21a340818d431a96169c3e08d4ca43b370c8dec1d90d0607ba436c7df0d6621b28c1d14f270625228a5c0550306367a89fcdcb0f9e36ca892ce0b0f9a380a88fc031238d446e3f087df0872562a88ad153010d001611a8004a22716ac85d510f9062258681d8960a1771f7c35a87b49ce339c46f788691bee3a5c3e08df89d2f1f7c6d24e7188721f842ff85f903b21f1c6fc87810d1a1f346fb4da98fbe3a5a6d3c479235d001612480049b4b1acc2d387b492c319b44b04da18926384a4b0c493224921a63ef87dd10d124264179089227e42c2434c31f28910c9e3ef87b50f6e162c1988326800b00141268dc29033015c90f45b18ed638c2193d11521610b562d587b483df1f843ef84392a2d00166d9800504960b541938d391a7a092c2d88d3f0fa6350c2d489610fbe07ba2d8c6970496086c23c87c91a9a16c43e991650f9e350c4838d4b0b5646ec6a445b188f2019440c445d8ed216c2193c2d51b66001410d87df0fba07643e987c90f9e24243469449064e52cc434845d1b26124c89288b71182402c41b8da10b561ee43da83310d221acca568dec9b4337e46ca8057030e367a6c9c7e10bfe17e470f8e1108721e02434c66d0cd2388470c87670b61117624380590436001416a8db30fa61f243e789090fbe1f74a24832708ba36046f5802d030e487222ec48700b21a54a5987c9043611744348d9288bb1a54afc85ab08ba1ee26c9d4b304361f7440585d11b260cc43dc8dce9b274474438903b224a36da484c7df0fba57647238e631cca37dc2d5918300ae1ed472f86b31c5a444c71d84b58ee24f7216acdb31212369416a84b50fa636463e78e46896b15fc25a87d31bdd12d6197848700b2115caf586bb0496086c25a84cf2236121c0168da71b16362489491191b1e365433486ad27b2364225ac32f1b5204046d3432f8316061c6c542d59b660b543e785791bed0b566d289092bd636cc6d086ad0af2086c1e283cd0af60cbc87282d5051e0a346c98da71b5205ec0c384b50d36354a6d4c4872289369e015802d1aa5364e3e78e5e896b121c3e78e3b1b26396425a81870e762c826d0c9091b4a36cc6d08487043642ea6d2cdb31b4a15e412587cf1a95369612587d31a8524263478437049636cc3f085ff0bf207644848d3f0f0225863e48d4c921324244b08e290b621d9c7184961921236cc34784370fc217fc2fc81d90f0225842d887672bf125863e48f6c921336cc347804f086e1f842ff83c50bf21f741e681d90dce24243c089610af6128c22a8579065e439416a82d1051a4fb4afd49618bf21a3c0ec84370fc217fc3c087c92bca3922484c21b1b662424af58691000a37b402b87c91c5e258448c891d201620d410283311b4a389424d818b011136962d587b892c34ecc24d87cf2bb92426af587390b622424714873b1c561ab4af84909abd61a3c21b87e10bfe17e40ec87810d5e1f24730873b1ed922763e095ed0af2382a3dfc02b01091e6e3ee93dd2bd907be35987b4800b092c10d87df07920f341ad824d000a34ec6f48e051b3a015c34b889d1c1a24240f78dfd12c224743cd88351bfe367c35981850f7e169c70149618fbe459439c85b112c23694703479b8d2e015c48c891d2016422441a911d08be052c6cf41ef849634ec1268e051212015c3f085ff0bf2076421b868f0f0237fc40c95eb0d5a38242fc81d9086e1f842ff868f0f0237fc027824b1a760934702890904361f7c3ee8da71c161e6c0f794489b4f1a5c33587cd27b21b247018e010e764e6c703479b8bf2076421b87e10bfe1a3c3c08dff0f36360c01692770af2380a484c493090e37f46ff86b32bd5227612580051a7637a402b8d9d049a381410d83c5079a443c43b8835113a242424d84931c0637f42bd959921c924263e08e0b0f36360c016924e913b09340028e051bd2086c6ce910f2016246434b824b1a760a3c44e8e07093246f244ec24d000a38146f4821b1b3a443c438903b049634ec147828d1c0e356444e8dfd1212126caf18e02921319a46f48d9d221e402c48c87a10d2e24243648da91b4b1cec704489d8056) (ReplayFast.packedGroup 6 0x42ec3dc8fdb1be1241e6c480050f3649742fe858100021d8422b80071776365448384e117ca110c266903b1236356407e8d629ab31a543a09164920f00144839247063a1a2493d828d1ac9241e002925d1b2e2eec6cd93c3120e35626cdce070f9e39326cbc0051cb24f0c6b34d958cda19dc7284bbb80963634341800523c62eea6c6c683000e00143f087df0fba07642708be513ae174c2ee866517de1a9c36587a71016399a6c4c0011b7921d601b88749b0b1d7c71f4bbb800a4c546b249078f9e358a3cdc0011b122eec3b08007000a17f42c394b30d1a241c3cd8d8c9777001427084e31b1e4f0c6a9490797ca174c5f7915d0f4e36523cdc7e10fba1a543cd8d5323261ce43a087131b1d1e6e00291e28ecb1a9c19340658f9a0192000c0010b7624c400085bb0a4f17f42c040658fa6382a000c0650002369429387cf1c05149e6d2800100ca0e460cf8390874f1f7448343918f9e383a000c3910002370a0cfc77117750006000866d0cd2576470a8e190eca3882000c19f1236246448e903b106a44ac6e5908900ca1e6c003800503b21a3492e83a70002387c6fe8d850a4e130c69e8d3380b200b43ddc187010d149e84487e10fbe274433286b5216e37aa000c007089200048ba445f800a17fc2fc85fd08ba149a0cfd12b0d2a0194003819f074e1b2439c8bbb1ba10e9e002925d0d2a01943cd800706a638346fe8d830076112445b9089074e1eec85d8d9d0b16018c22f43a78d2a115c003800507920f34af78de908be089c2c58d3b0f724e241ad4353845e08946d7800524ba1a3400387e10fbe07640818d4d1a621eec35a90bb1a6619942e985d502fe26120cfc0071c16366c11783a680cb1e6c1c8800706a621a40cf8e511cc61a54aec83511bee019448c8d971b371b2439c8bbb1cc9365e11383a78206352a032c3511bee019434a87df2016422422f858b0f6a1ee435683311cbe447414482271aee03dc6a5419f8f36373c1a9819f074d0d463ef86b506a21eda0cfc77110d217f40cf8586874f0d4c1c880070fbe2eec0cf83a70d2a384c3da87b70b1616ac1a88d971bd636046cd91af00c646aa709c35317761ad46fd8353000e0e445dd819f074e365e1a988691776019400391750ccf231481d8d96874f385c6c691af116e42241d386b5216e37c21d3c7df0f6a1edc2c58351216237c20cfc391000e00143ef9247063a067c93d86670c961a241d387b506a2162c0818e131c2e35147268df1006242c4462903b051a111c2738d629c27353c6fd8227064d248670986c886a71e6c22b8007000a1f7c2fc85fd1c2a39244348e471242362c923864b0f6a0d4c3db492188ae1f7c2fe85f9124247746f753d18bfa161a293ce4323c6149a3cdc79b1b4b0e446e1479b8f360e443b88da4a7071f045dd9382a74f0d741119086a73737c43d083c9079a38141ae8223066a2f5a9ccc7e10566529a9c5c45d1a8d4e2602084c3078d384e6a78da7844e37ea6d2c7a11ac221a4afc479b9c2649643cd8da49b2f39947108da71b2d491e0259246a70721a472352598f8244ae4988e46a13315044054e13872239045dd8e548f3721a43d0879b2bf136961c88bbb1ac339543e08e6497771f749ee4391872213042fe89310b0124e6111912a9263001492e94b28a4f139c6b04391800a48f2179c6ef1b8902de5f587251775001e2398007016e0e4417990512c1224c449c85272c1d24e649c848108f6384a49ccd4108ea34f2498c0b708e60bcc82880070722582469f8e11091a388c386c5271c610bce1c88473000a17e449891e52bd61a9436a843f0e1a4934179493192620e42293c6390a4d1d5e352875692631d8400285ff08ba4e9c28145278fba149a3b0c0050bfe13fc9e184fc8a4f1dac405443f800a17fc21f91e509fe1d84281443f8bfe1c343b785008723370c00380b71b76121c69a40ffa13235042438e22816f02dc03385f9000e17fc081851e81f312d482840c98bf217fc29340b78082001c2398005013602dc21b864f0cae07e40818473078a0f341c895f524b2442c060ce271c2e11d471a40b788e60014020809b079e17fc1e283cd126203e405b80c9087e47aa05bc5ff079e00142398041126203e400e809b000e0f141e681d90722458c0d080c1016e24e40f940c18bfe0f3c060893081f303fc07c80aa926300140208473079a17f40ec8027124624c2064c473000a001c2ff839123ca414406482db0a021b543738da52706388c2418e34a707125423e8e269b4b3894720847f273124c600384730bfe4f9c08180fd0a0241441c8c3911262389423a8e329263122423b8e2287233844709847d1c29001e2398005079e17fc1e685fd03b210e41c88007008201b490e93e7020603f407b850101564144013960312470f1c8b18118887f15e492c4391887e46f423989231c2e41441c884b5800a17fc9e395c10a010e4649191bd087e385c2fc843903b21f842ff868f0f02394c88d8df1000a47ac25a8e4107221f0c728439185f2001492e831f1b1a38140c48223072112d649191bd0fba12d472a4923887e126424d889d8fba1bec49187c90f8222744348e3b1c8e12d473249238bf210e40ec87e10bfe1a3c3c087dd1c9238f425a8e66920f1dc440546fb8fbe38543608da51c3d1b063e487c11bfa21a470e446f8db6)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c1e685fd03b21a3429384b11246009c07e870686a3000445c835108ba117c0818d4488bf46f40818d3e88bb0d4445c845d0002001c002845f1c22389c21786730d0616c492488691b0e38b48d788b70e1a38c43b586ce8e1b1a4435286a70d5638ac7178ded0db61ddc0e9890c8b6300046ff870d1c4a16c435387cb1c5d16c6000889d1bfe1a0c22e80050fc21f7c3ee81d90cca274c4f585b113ce1bbc29f89d693a700140ec87df0fc21a0c332801323ee009401090b90002088c6f682c1231d227600380050da237fc1e483cd0d4e1aac71793a71bd9117e1a8921c87231f743b893ca86a30d4445c8d710a1a37221a9c22700ae428a1a8c8b906a235c4081869308ba1cec3348007000a1f741a989dd20760e4422f85bb095236cc1178bed17d61dc444e803110ea4f4c37b8baf051a35aa22fc45d0cd2000400381d91a6208bc3648919123a402c41a845f1c3a1a3488d8d93127237aa22fc669000e00c443a93d313a6391c346845e93a7001c018822f031622d49cb8d9f00a6274c6b380f51aed274e00281d90d1a49744e94d31800a37f47018e0b116a49746c14391917211746b883510e761a4c081835313ba40ec1c887cf1bfa4484701439191720d441c849dd8d261cec36d8669000e001448d892b0d924ecc1178d571bd10d4e22e8669000e34ec4ee891b0d921f3c3e487d31a960d4c6a149dd9a7a11743348007000a40ec43a8d2d23c61f4c6b743519ae2040c349845d0e761b6c3348007000a0d4448d89192076402c49488691af2277469e8d4b10ea46bc6968d611a6135e60028d57a29248524eec869207611743348007000a27749288deb1bee21d48d78d571b02358614695d093bb1a4c4ee822700ae0814198903b08ba001c6b08da91fc6387a1a8c8690872117400387e10bfe17e40ec8d611b121f346bc87811d2e0d446f793b31ade1bea6c4cd4b1cc64ecc1a88df69ac321a435d8d610f8e1dc49c14d799c92067c7334d71800236ea6b7cd430952487a4eec50f1add274e88d8d8088bb00044e9845d1c51274e8de89d308ba39324e9c45d13ba274a6a8ce590f823a5c7b649dd88ba067c72e49d39c861f344988e589243386434486c18d82364a45cc0011c4646f471a86670002388c8de8e3508721f842ff85f903b21a343c088692c011eee3f087dd2acd199e71d87c10f9a38f474b8e32888b516c43a40019b1200144ee926b13ba36dc3dd84e109c622e422280010ec2115c00380050bfe17e43cd875b0b2639346b28df3051a478c07a822521e21a346ba8e07063a199c37448b980021d8422b85ff0bf2357c6bc8d648f7727746db80010ec224844e98d5f1c9a19cc00393991be21eec07a88b91ac5274e49080010ec2115c0038d511a16133407b89d29aa32774490939900021d846af844508ae17fc2fc87411be6089c9e08d46924324844ee84450002115c00285ff0bf2164c6ca8d971aa203d46ab822701ee34b26a8c0051ade3544112828d1ae256848784d9788ae17fc2fc93ba9b2b115c2ff85f91ac635e607a851e92431ce44ee8db70002115c00380050bfe17e46ca875b0b2624847268df10ce622e645c8874924317e42ff800508ae00044ee85931b6e36148a6903b123636dc3368695000e35e407b89209b2b00046c6c7610f35361602f91ce9abf1f843ee952a9ab31a945ddc737056f0adc28f49dd88ae0004abd49d380021eee22b85ff21a11eb627285368f371f843ee8689177511162228db68dd3017c8ba45938572147a224c6a52af5111600087610862001c00287e10fbe1f740ec844500761e6c33987ad0d0611242708be517ea275c4e984470cca22dc34886a50d4e1b2c5f9873d0dd239843d1890c88931eb4341879b0ce6111401d811b0002001c00289dd2966112443488b71182380484488370f76350402084c7078e46d46d185931c791eee02c87ba93bb046c9e847ad888a046c2fe938d0f59241e8e3902d1ab11eb63cd8673088a00ec00087610862001c00287e10fbe1f740ec890713ba38d42708bf513ae274c2238bf30dd2199445b873d0d22402c727890d215a1ab46f88e530f5a44724eec9070f3600043b0800513ba13843a08bf293bb1a543cd8673088a00ec00087610862001c00287e10fbe1f740ec91e313ba357c39d84e710ea38e45fa89d713a622dc3748665121a1ab43d18e3c920f11140038739120e1ce43cd8673088a00ec000876108ae001c00287df03b238d42708be513ae111c26688bb008224940fb826f22821cb472749dd8ce61a54364891b2076471c43a8d5e8f3711140008761000e1f843ee879b1c6e1a2438987391b0a38d4483c69523111e6e222811b2966111408d80010ec2001c2fe85870d1a21a43cd81d90bf21f7c2ff87e1000a001c22b868d120e174c2e889d117ca2fa4332852f17d61cc428e490790d21a3422b80050fc217fc3ef85f907920f3448387a10f4e27743d48bd306ba42b428e49078d1a1f843ee890717770a3c38d49079c9a45747b6479b8fc21f7434a91890e721cfc3898e5d1c0e395c40587c9232246ec7b6444580021d8422b8007000a17fc2fc85fd0f3649742c08d89120e00dc2718be513ae11142e988b720762fbc805891b0f4e2eec6c693c1099936363f087df0fba076434186650d4e1b2c3898f6c9777001c6ac8d8d1ca6) (ReplayFast.packedGroup 6 0x4de3e98e54816f02dc2a08136816f03e405b4137800a019492e80f91b1600048f5831f1c0657ac348800720a212e425b84a11a863904712832f005a08bc02c88c2816f0e9c7254065800a000407c80650d1e491c2fe858480cb03e400080b7096e01948928e0480cb000405b84b701f2019407c813680cb1f3c0328e46826f0f1c72840b7800a00048f583c5079a0cb409b80f920a202dc22282bf2bbe001408180f9000e118c6a787710891118e1178ac503163642224c0012bd61ad43568005000e34e49c58d49044a1cec5f542bf8fba383c3b89098816f001400091eb078a0f34196813723ca13dc08180f92bd61a4400391bd0d4a1a9c355876f016e34ec6ff8e071c0638247068de908621b6c89b81d3118a382c3388777121d02de1e683c90d4e1aac1ae845f08c611245e78ac5016e0dcc15f8bd888bf17e42fe85af1a72353469f8d43066a163466744498d561a9c1118def0f9637e2222ce511c0a0f1e3e88e4081f303e40cf8dd081f30014000833b23ca1f7407c85dd08be202c71f433b800a00049e3833b1b890d4e311880a86a320bcae28908867714a400095eb067646f4224433b800214a407c85f90e3a0004294833b01f2111429383c706a257ac3ee880b06a61ab425a45278fba12f44058d4e888b000429480f90676111425e8d34888b001400091e505b20d4429486e70bfe17e429385930889149e294800106a257ac29386ad2af514d62fc863a8a4f00041a895eb0d1e10dc3ef81d90e5a1ae225ad5f91ca90d46000852901f20cec34784370fc217fc2fc81d90f02128c2538d43078e57946a2433b8dce14a400095eb000a47942fc807d06a20cec07c82d90d96133c35784458c761dca19dc35100fa14a400095eb01f20f1c19d873d08c6133c357844488c71a943538e611c8a1f2c704433b86a2000429483c7000a03e419d95eb0d1e10dc0ec8463237a1a941a9446380fa1f842ff85f9099e446c3c0939b1ca50cee294833b0d760d4403e8529000257ac23184ce878f0004347804f000a17f49db43518a520004af580050fba0d4425d83c70d62149cae084b50bba202c34685351b4e3952346c7411ca914d65f984e51ad5149e00083c70d1e10dc3ef81d90e59117e16c9474888b1d0439e8e4e878f00041a884a306a714a4abd43518a520cee07c8001800a0d442948d710002485403c87ac80030cec6b891bd00020d4400383531c2e37c4018867309c2015c22388bb1182238441b8085044638143ee85350a6e188c39c8e55085620421a9c33b00020d4400380050fc21d0433483c71bd6089c9d9835312320a6c805844509ca356c8f180f50c9635cc9288e1b0e6e1d6c71044459ae246f4000807d06a214a43b08007000a2f9426885bb0df50f1e1a8833b0e8235c40008007223e40ec48d93b3078e08bc7388de8878f001c000833b06a21d0488f903b12364ecc27085290ec200145f991650d2637ec3ad8df4867735c48de843900020d4400380050fc21f7c0ec833b078e3864726803109c6359402384451cae1abc332868d1cb2117c6f9822700ae0a340f98085106240ec8d787cf1b1e0c74703445f878e35c42228e57000a01e44ab4445878e0d446b884451be6001490a871f0a521c32222c3c706a20cec70c84e31aca35c48de8e4d000200c40038227245203d46ba433b86a214a43b0833b0f36386219dcd71237a0d44294876108be0004018807d1ae246f41a885290676134483f88b720160f1c2228d710002149c6f9869700ae081419887a910da3db2293cd7103b2446c3468d50888b35c400083510a521d84117879b1c0e21a46a8433b9ae246f400083510a521d8400380050bfe2f943cd8e4d044e37cc90a86b700f2255c1588ee480030cec00091bd1a7e49d41378e110d060d442948761000e00143f085ff0bf207643cd91e31c52357433984e110ea22ec49284450e721cf46ac8e2a888b1f843ef91411c561a943ac8a810cc90cee0008dbb06a214a43b084450a4e0cec3cd8d46878f0d442948d8c867700040ec8921067610e41a885290ec21f7c0ec8931078e1f343e38e591cc6357c3dd86b30dfd0f1e21c87e10bfe17e40ec8e431c8e1a243e087811c910cee02083510a521d84003800507920f3425883630e0e1b041e3914f09c636646668daf0676373a360c0051b8a4f0c6aa4527888a0d44294876108bf1e6c7264445888a1b046e18db7008200141e483cd08be453c38385268f5b255c386c2b12b211c1e03684b106c6026c1e381a106bd149e0ec845f2bd2446a22fcdc906a213846d781d90fbe1f8421c86af0cca1a341a885290ec2001c00285fd0a4e089422f8be48a4f07643ef87e108721abc332868d00da010400285270962026c0d08db28d83111421c87e10fbe07646a28d490d5e199434685b19a961f043e68d4d1d2e350a222c351000e11146a28d3d0b6234b48a688bb11c21cf43d645b186a21c7c29480f52b2111161a8871f0a52111432585b100da17fc23880f70e6516c6222868d0bfa117e2588580888b1114020800503ee0a3400081d90d82010400281f704de17e421c81d90fc217fc3c0866900da0d44270846f124e22fc8a691c71ad200ec3e392591aa611762589162888b01041a8873d0db6001c0028e170ce6138422e81f723c609bc2228d6288bb01b40208439000a)) (q (ReplayFast.packedGroup 6 0x27ae2be8f5e93c713cc20c49d78c0a180c52f86411499274e949890093271c24978498f8c0a180c54449218b9616fc4c747ada5221e7a346d555257224822c9d35b0ece1fda2c3c9d71326164c346858713a64bc49ad870b0f0a28044f58a2d07b61eb452a837f05c20b3c4f18a1703c20fdc1889019082927ae2c988f913a7164c44e868d100a29544f589d3115127ae2c9868d100a29544eb94b10839274e1fd8ff9258a274a4ebcfef0b2519062ab86408b271eb452a8aa10d1a161c012801b002600844eb8a770c0e164c1dac3810f1a0f6481392c112be0ed480249d7887610dc2ab89b9818e13fa3d6c2e30d1b1eb43468aa107ba164a346c9b914aa4cb444e862113261a3430e889c93731eb41ea85928f5b26e44eb92f50cba193c38987ad13cf202c7b749d780260094010801b13724bd453b8a9b113a4ae48158609140202b437990d30596285a4dcca551536275c51689b91542279c4af88b3083a04c4a5849e7a62229ec4eec0c720b526e62c3889d0262264ca58841d115a215430e8a8d28a6512c4dc93351479275e52a8a9b0cba195c327866107021074455895513ae510c06289dd25722a824eec43b086e1e3498887e514f61b9c28149d7953629541c0841d1156255432e864f04de5314550881325e24d1c38b49d38c3a2a32498d01126fd248e1f8879e9213031c0dd4587823610f421b85870c9e1984948890892431c5c9784909a68a1e7a461c3f103750f86062905a865b0f8419648b987b24b5244ec7dd202d0cb61788393065921d6178839308120d6a3cdc4391e921e6c23c8f6690d3298c2978a6c8f8f1b14a2f47b59d0e087c78e4755a93256fa37dd05f0c4d1b0621c84370aba1b02320c43b086e4d2a2acc7550f8e15643da86fb0c811d563e384b510d21904401875490d3152c3e3c7b50cae193cad886cc8f77150483b47b58f6a1b2e3ee86ca8f6b12d43aa8439086e151c26447818f022a0437b8a048f031bbc37889f88eab0bcc53846b98816498a25ac4b50f7611f43da87550f361ae23aac4b50f76120c3da875508e6195c32784370f023cda3ddc4370f6a10e479847b5896a11dc247848908721e6c7a14755896a10e421b8f4908ee3cf235cc439086e1ae47e084951f791ae6241847d1f8d12d635c84b504b21d547ab477790223d7a3aac75508f210dc79a475588723d0235cc4391e8211cc32b864f0da610dc7ab84791e6912d621b84390d721d5423986570c9e1b3421b84390d7212d43aa876b1d551d56ab58485093612447e046b9896a1d543bb876b0d721ed23bbc43708723aaa35cc439086e1ddc23b84831d5112d625a86b88f6b10e421b956c8f5b197432b864f0cc2510453d86ef15411d56327865708e61d5421b84392ade1b3475d47558c9e195c23984390f5a11dc3aa47ad886e10e423986570c9e3a8c75384830d9a3aa23bbcea3091e3ac23aac48f0d9a3ac235cc439086e1ae47538eaf08ea3ad235cc439086e1ae4240848d1f7d1ae621c84371f8a11ec7ea46b5a51a4a1a31bc60f07fe563227bc41103950bce17984f70cba195c21c843b087a18643008bbb2af513de87a84f705e6202435a86370d711ad617984f70d6a10e421b84c90df71d5431a46b98d6a001421c843b087a291485e83fb0c0226b430486172642299c35c896b0f4e217c7ae95191e8d18de38f86358c32484a27bc2f3087210ec2fc8dd10eb61472179c54b087610f417986190c010bce2a3800514da1f8c32e864f0a82298c38982f2800b13dc00284391b7611e423a879b1b85001637d84f7087610f431b80050c6a1802002c4390eee1e6c0024637887610f431b86008df713dc21c8f490dfe11dc37d8f5e89ef13dc21c84371b6e3cf4798847d0d6a3cd23cdc4730cae193c21c879b1e7e1e047a4479b8f3611ec3d68f551d0e193c32b91e68f5b11cc32b864f0eda1b323cdc4730cae193c21b8f3d1e661e063b586cc8eef122423a8f408ec310e421b87611e6211fc79b476188ea122c7a146ff887210dc79e84751e9112d625a8439086e1bfa383c49329451bfe37f8ea308fa3a9237fc48908ee3ab225ac49109691bee2938dbd0d6a3d52365c619202d1b0604b84ca89ef1b0427b84370c6e36dc80b46c1886e3cca35cc6570cc21ed235ac635202d1a365469465137118ee21c843b0c42039c28f463387f610622c9d291145916362978a930b82025c4cb45278c7218cc6e8901689ef10dc79e44b5887210dc24b84851f79118e262923c88930d2c8c344458c96194c38b443f80d645821e3c05309320212197c055065d0e9e3a08bea86a3016401790a6867719bc364432f805e060c1148086857f0f7c37886050fd104de1f1941281f34a8ca9140b78ce621d2002c0051eae3d2c23f8f4080cb019477a85911e8d01962c7858d1df1001e0839092800b00147a684831e7d001624a847d1e85000607c833b000e38cc00095eb000a47ac05b8e01063e38ec3e687c300c902de3e587d300cb38f43538e34800f001400091eb0d1e019418f80b706a2001c82884f9074e0afc21f86d4800f000403280b7000a47ac18f925d2bd6001c25c84b709420cbc00084b706a202dc1d3813686a30014003800123d6019492e831f016e150482884a1096e12e4af59577065f360c7028d3b1bfe579435a8de923a6089c1a842bf9c1e) (ReplayFast.packedGroup 6 0x36ba44ec693040a402c48c87dd06761bfe39c93ca8c6b22742d885351ba21c342c380011a8234e46a48d370d2e1cfc33782210676246c82786ff1a5e03d40008d370fc217fc3ee8d2d006a07ac47d8d4704de1d9c31a8714913b37442c3889c8dff0a8c02e90a28b631bfc6e145358dfe370c6e885b1085614d22d8c587113a16c42bc86678cce12642458d3c8ccf36846a045b181fe16c424c8666913b17fc2fc80f70a45161e215875b0b0d1e6e000866f0cd63782386cdd10e1a1d6c9cc40c1abea0302386c23d2af61c3490a475fa3721b2238dd16522f6246a37fcdd104ae468216ac7df07920f341ae835b0d4e0b52366c0010fbe0f143ee83cd1512540a343c6b72b3919861e483cd0f420d7484341178226045c1e081b68cbb0dfc5164657a1c641ea327c46b2301190604f915a8c6b1c6434384fe8b0f1f7440640c383c209fa05cc0050172030a2aec005017e41aa25ac005278a41aa21ec43d15860e0455f443d870e0e345e244378b7e4fd2179c3d525b5001694880050c9e198420f8923150103961ea837f0831004e30f80e4800b00141798586800b12d431180050026204c31a4005896a10dc30689850b9610f45368013148a188c32b864f0d9a001440a8a711eea3d9c1ec873f0e76410221ec65d0c9e40ac1f893452572031c21e8717113a3d6225ac437002615742c384b5148a26142e5838d2b5a0fec538864114c6180ca01890b116610641eb92b913e912d625a86358dfe1e6a25ac4370aba12d42f280130f7a53f22aec0050abe18d221bc9890026157421b88128abb10dc3af4439a0561c6a21bc4370aba001421c80f70a411d7e00984370132001432b864f0d9e3dd47b3875f132e296c1c689211e5d1d7e39f81031ea910de47a8989086e4a444bd4437802610e421b8f1f1e4239e4797803100b2204c39c855d099a3c8c3af8f2909c2237a4bdc97b00260e341c38a2492f7004c4c0838112f52626002855b0c6925ce114910c91eb004c47a8921a5220eaa47ac2571479004e16b801290d323fca4e4199833252a23dac40727fa17049b5478191fe18ba3b0c5cb2b491476204851c8ebb183496c46fb880a5732365cf1b1ee60a8c7704637828e18da360c60d003518ee2e593728ab31bec96e452791b256da28ec3932471004e0098101206113de20393fc88f339b410f822d1f5110ee3da8f0e86930d241e842b79d8e3c2c13c8f68804b1014862402185e20e4c8664013856e004a00dc5cb0c55004e17985870876004c1718a7710d1004e27b8f4f0cba4efc32e864f00260b8c38b401389ee10ec7f284391fb210dc7e484790c9e009400d801300420b2c16e918f03ee3e7c4e844f789ee10ec00286e70a3a149c3b0843c8a4f20143b9451d85c61e0227bc43b0cae193c366843b0cae193c16f86d2887b27d453186f314d910ee21d8437087210f426680fd205510ee171843b05e6202a21dc65d0c9e0b8c38b843b135219743278717266110f617186570c9e282a21dc2f30b0e001421c843b0a3a188421e82e30a4d10f621c80050a42034421e85bb05e6161c209855909ee55822acc5bb05e6161c526898f2ac1149e4d8852f137d10f600284390a4210dc07b84ca879711fc24c8ea285e7156429380050c6903ce1e59068800b001407982f30b0d001607985870ab2001421e80f30d96161a002c0f3000a161a21ec5dd14e103ce21e875d01e61d6c7aa44f785c6275a21ec75d0c7613dc38f843d0d82298c4d884b52642101c2dd896b20c2217c47a898f0c3a0fc453a93fd083e2622360c0f3087a1cd4306875d0e3e10e4301852b135a4a74990906112d616ec42f88d903860704068813f28fa5274533443d89ee03cc38f8735087a26c44d18603080a41842dd86c10b9625ca21ec60d0eba13dc079871f087210ec21b843d2642101c4b5885f0386034428f861d1242418430189b4924316ec3608920951315f4194475d8eba03ca540c437087a53c227bc0f3087610dc27b875309f913de2a180f281cb039427b4a55aa164c82505c2dd0d9d26e61fc94d493533fa43c0c781154e282c3798a888c134d6c2c6c57d268914461fb841a81e703cc28882b7887610dc4dc40f38cae197439b8511087210ec0798619056d03ce52a85110cae197439b858d0e3e03cc21c843b01d2147c30485bb059626a253dc40720c126a62c3898f135129de298852b1501297e7e88fca935318ac47f8ff920c24c844d44a558b1a293632e864f07e24ae49a28717113b15f43fb45118a2214a438f854d0b0e15242a288f5149a2274408879b14a926a61fd89a894ab55f45224a4d8cba195c165873691eb405c3ee898e81e710e421d862101e6147a2c6c71f0cba195c39b8a4d207e15642c38439087610dc52a860d11ea25ac42f88d914be180c315862d0a52132c074858d0c3a147a52fc5590b0e183421c8437087a26c420381c1027e53a44daca7527fa4d244c448f58ab2161c21e860d0ff24c843d090fd11ea26d252ac43b086e14fc4dc4a4da07e15642c384b5087210f453689ad0c1a101c990896b12da217c46c88b30382505409f8a6329d23fcc53389f527fa53544c2932d148928f621c84370a921332516d5951ffe4dfa3b0c761087210dc7998f3f08f23d3250bc605140b0f64ae5479b886e1e6c79e4a01890e3a924fcd35b268a))) (q (q (ReplayFast.packedGroup 6 0x52841e64907883e2c32279c4f30c5523eea558765283515d61ec92cd083513f638787dd0c4214942b484d70a4643ac27e86fd0aea1fda27ec4d70a4643ac37e84fc91eb102c81148df88c253a244ec3fb01c918a630181490b82101c31448578322215c20c486d901a18fa002c61b21b600140e44865a07e318a42cc3f929a207023fcc3fb27e91fd63c6838121191efe24685b08f7b0d3ca1b479fa0f243f23cdc47f0a6642848ba47978062123402b93868ecb028402280048e5f072c1e081b88e5b1e74a6d946c8e1b186c1f881b703724ddc86d81c901420012193c6ad207a1b7c19345fd82fa17f237fc67b0bfa42948eb46fd8dbe1abc16a46cd8c2a101c7fe8ff9276a1ffc068871f280d18a630788590c510a560238295064a4d42353c76b0da9199e35882b30892084a002c00520011996002944c8cc30014a2c4635800a50f22ffc0052aa10596002816482b300140ac45f9800a4ada22fc0050e59054e002815281e3001407840eb800a03aa1e6c00528250e46002872e82db00140b64135800a04d21b1c0050df90d7e0028796867700148214335800a2542194c00520d90c9e00287f485ab00143324027800a009a0f7c48d2975067e23f91510dd1065e26b905081ff010c03684a708e24f8c22a40f9809647ba064c23523d903068b9920480d301a473e84771cf501a624884851e61005e6e8833b03de117c06480f9033e0b5435d80010bfe0f142fc83c9079a01a406091672b3a16a41ae86af0a46005c12e86670af60ca42bc86ff17860cd45e484990f5e38f2060c06907920f341ad886d018215e407f8e3d0916387a07fc0ff091657fa07fc5792bf9030603483c9079a0d6c43695e080d30f3407f86bb018215e402183c90fba01a41ad95e10fba0c9c3de82e3101501a60cb8068864f46443dc42c98c0a18349fa862b075a558a07cc0c908be07bc35d833b1ba2000407c825d05921f7440582df0f790b2616a80010c7236f46d78dad1b6619bc3e48dcf06c636ec9ec8391064d03e607c833b03de032416a85f907920f346d78db303960b2459f896b080e185442f81c1027e18d2164c33b03de032416a80f90bf20f246d78db303961984a068b3e81f30cec0f780c905aa117c2dd86bb00021f7407b825d17da03e45f486050c1a18ac47f8ff91b5e34d46d68db300ae19bc33093f52b4a1fe41d690a30e760b1207cc33b03de032416a86bb000203dc12e80d108be0f246d78d351b66198494c8dcf167e03e456287cf030e372c2be8d7c858b1814acb4137800a04da064cdd10676117c16282c9235203dc06442c986760d7c1648dd103de117c35386ff0d9a444caf046cd80020f341e283290346366457b8d3502fa35f2353c001079a0f1419482c50d761f7c3ee819f0f3e15e434290f3000236ec6d68d351b6e36f46e2802f120d1a7e035823f22c50d7e19d81ef08be15f489f42c98592374419d81ef08be0b1435d835f033e03fa1afc3c9079a01ac11f869f20c6040c06042c99ba20cec22f82c505660ac406442c5879a25242d383c90d6e56741af821923061f7416282c910191a7e8e6835f042117f60178055010d0b5600085fd05aa37522fec001045608946e9445f83de0cec6e087d31b650f3e209880c85ab08ac1108de883df37446e1876d03de096436a41ef9b8637443b6833b03de0b5436a43359a9a000469b8d3b07920f3469c835d043a4e3a16ac2d51a8634ec3b680010fbe0f141e487dd079a090419a8d4b2a06491419486a70d5215fc1ae960708bd0cd66a187d11a750b5669d91a10d9a09046a582d529361f146a641ef9b86374419d91a1048207bc16a86cd2936372c6e787c51b6507be6e18dd106764684120821b00021a7c6ed81ef0f3617f46f041ef8002374c6ea83cf07920f3424b8491090a3c0c6eb8dd90a1e1434340886503de35b415d8ddf06ba378c1518335141917f60008dd300ae37542ff85f90bfa49c46eb86810e1a466c88c87651bc51c360008dd31baa0f241e6886503de0d746f1833514691a7e6e18dd106764684120821b005e1c343cd869f10ca227446f8e491c1a1efc6fc48df805e1a7c432889d079a0f241ae8001078a0cac46f8e031bde0c1419a8c9091bf1f2c6d9489d9c16391c6fb8e63272e42ac49c486587920f348b3835b29351a7e6e08db3005e1a7c7168ded0f7f48fc43293968d3f00bc02c9395106220bc8279089247e1a7c6fb87651cc51e6e6e18dd10eda0cec92286a71b6637043e58dce8e1b1c346e084851b751c366e18dd10eda0ab46e084911b6d1bfe00086ff1baa37841838d7e8dff420418283091b05091e035824722c518d61ad922c8b63465485287be80d301a404d82e105ba20322c3c23f241914d602b93b887231ab46e4433b9ba20e446e880010b620cec33786690f364f346ee433b8c6a374438685350b62161c19d8daf00ae0cc4000889d0dfe246c48c891d209e422441a842b11ea237c6f148f580ae00046d487b90b1642c46ec88df805e07b482680868dff1a5c3ee86ff0d91227638685b10c6a161c3d4833a8b0f0004113822d1ba50cee31a85b10a6a3744386858700021f7444e8ddf1bea10ac34b8057040a402c40689190e720cea44ec6350b6214d46e880010fba1a4c46f8057040a22748058f03123210ac39f93b3101a1d9c6ee48df8e1a) (ReplayFast.packedGroup 6 0x3d441df87171ed24d143fb857f1e7213843cb43bf82023d44017821f053a137c1df87970fee3da479c86ed1ec629b424c83c722da4eca376d245055a11cc8938f44853b19d433c86ed1ed109c6138829d13860b1c4f6493383d607b47b483010ddb1fb47b843bf89be03f427d8e831e72087c3cb42779eea05dc0ec8f0b147e07741f983c10cb221f44548933141e09dc20d8a5713e20efc37386ed0de60adc524810101fa3d445368e830fee087c3cb9245089a3ce21dfcdc703b23c2c7ba8f690e8a0a043a387ed044202b401a85291ee2272c4f78f2b04aa3a0c0828057093203441df808493df077c0ec8367060a0cac510427783b23c2c0ee865f0ca227bc4f88277141a3da24f7c65f0ca2077c0ec841d07ae27bc81593452aaa0d9c19581010afe1c5c4fb8f511e7213847b44a0f926622a41d8841b14ae27c41308273141e1d141638221139528fe32f865903b63c7447e8f1887a319ec3cb41dd87ca1f740ee81df07a210941f287dd03ba077c1e881db03b228fc78e8f0f043a10847974a3f947e0b2c32f86590e6e3dd439282dd138928fe1658409143228fc53b81ff05ba279253bc1db1e391a3632f86510d1929d632f86590e4a524250ed0092645164e1b482e92a7514562fd85150b5d0dc61f8859286d70dac510837114391e7e230879e94e30c841d24a6786ea272214ccff5280105de32f865911fa0f040ee81d905a60b04533829901fa040432c865103b60764367817714da25444f24a6d9ed23d443a08f6282ef196432886cf03b607644a889e50e4a27120aec1db03b23c6478582211ec5008e8cc86590032008c082852102ba05dc04b847082bb004400c815d08c2026a533c65f0ca24ae47f9871294c739cc9904a5b87164cda27ad0450c321eec2b884f48c931e443c58648949b4b7c4544209872a0822522c7a121f928f60ed81d912a128d6302893187b20e044989026946340d4a4e4a258a6252da506d5550e2d282e2e287ab0fad281e09f859693fb183c2e589f58c0a18aa3d6c5c50f5927be1ea83d713dd275e1308725066d274630294bc8aa31544a1949a39346281c50186ef13ed26fe2ad871c936b1ffc39e862c9363086c4d6c6590ca21b3a4d1c9a315461bcc54249a38dee1bc453e49978916482a4c7ca9d0de227f24a8d5cf1d023c5c10f8f0690b3404407247ad8c26052442c436b86d60df45184663908a4d6200fc1db003d18d63ee895080d301a4242847d09f239fa00fc1df06ba1944331801f0fba1eb200fc6510022077400c81df003e18d41e883f121c113ce279841c92a30fc4810442d85d254a2104c20920a90d2630e846123e9029e205861b294252aca0d87dd07ca4c4c403842d014e0d22490d3af038118a600a800d12410a5614a898f052a268c3148295037118a63148cc9132e318c1fb895119c60394455895506fe0a541f883ed19ce30a49bd90690dce33644d4c5452309265e1638295132e268e9a78b0c932f2544671903f1706183c3148cc907f22f5c4cb8c9506fa0f549bf88a91ffa070409f88b111b203a432e95b719be14a44d185bb0b9251f42308cd293472544671903f1706183c31586050c06339ca618cd8932f0a5482d498fa0b63252432c1490b820a0a265c0e723310a5614a8b8310ca254467180c719b2180c3148cc907ee0a545c180ad018a02d461483d70c1a5354a05906711521bdc294852b1ff2339c66987ff268a265c07383078e3e148214ac6291992254467180c51852031c66c83071312339c9a2860307ae0a5405a83f9015a572c877940b0a5214ac2dd86e719a61fdc4cb90c101fa132a4c4c60307f2241e37b8574860f241c0d8933f052b0fa464a83ed18520fc467381b10c5233244a88ce307f2336438c86f71dde4dec18383031ed60a54784490798c649f4614895119c6031c66c8603016a06dc30789890a5214ac66980e9131e18ac2dd89971302337c2e08906932f28fc232833a931f18a466483f9121622cca6a498992a2338c0638cd90c0618a466483d72b9526162088004930351f4290813f0e3e3fea4bdd3b52642034438f85f892a34404955862912a24cfcaaa83f107d22c346648c9506fe339c40683a50f1a15f47dc49518c5233249558b0d24fa30a466c895119ce1c6437b9291192a0e94406837f1f6d25469558b0d205602d49bb910112a22e0ca3285d119bd25469558b0d0c5233241c6927d18520f5c51f80e712a24cdc66f495182da4692490c61b02b203840e34629a65a2c344908b8307c628fc81881b70c52338c97a80b519b2180c1658c630806172c9b2828301a204fc9fa90610f421c7c94a918108da0cea491c5c10292101c1414629961a18a44908b83100e339ca328cdf0c2e464431c92910ace3254a0b8953204e181c3dd8cd88c5318a49968b0c8c5318a49538ce28c53248c4908b830c1e2544adb88ff1ffa4bd41658cd918c6180c314840319be070c82482a31e3a08f48bf49518a5224845c1860f25ea3364301852b19a625447fe88ff003525464908b8307c60b2c631840325ea3364301860f147e070c9fe81c101a2337c09f861d08c251f429090790b7649f42dc862b18520c9c480955319cd24e62e0862a92470f8c16e8bd7252232547978383120d150630c85410c7d23ee1f181b911f606da490c40b07c628fc48cc6210396)) (q (ReplayFast.packedGroup 6 0x3d1c82784a503da19d451f810481173c6c7708053249a3b240408831105e413c80581e903da07ac13786431eda080c04586ca8a033b8434085010ede493425b8757226a3b247b98f47090a4842280cee11ea6125c1488f47226a1db47bc429180a6020c4179089216e483c78d82911ee5048e7788f5d031200b40378ee100a6048c77c807700ea3d1c78d84852259048e7788f5d031200b40378ee100a601f409f81a50246086c12b82411e5a3c6c0a78080824701f47ae81231e1a0c9478d807b043e1aa42528ac52482125c7a943259dc2014c03c8f4700ca12148ac4123801a01f4ae1812300f61aac92081048247570c98a86a9094a146492081970a0101be778832500de019c03980711df23a147a38f1b02fa00b40918f0d0c6a3d742b484850a4e426c8584635849a12ec289d1a11ef10c961928f0d009e144c7ae84bb20a2093498a95c327d21b52289cdcf064a3c342898f470c6a3c6c77880f71d0a00b40c484852462149e02b80828a27013c252894127c61462192cef1064a44ec78d432581ee3a1410f85131e8e12944a0851b0a1e162c7b98f530d3a03d476485271eda48ec12b8f2d1512440c24b83251df1144e07b8e850072373c54d8f53153a2a8424285131eb92a8610f9144953b061c0c48f2d277a3d7254dc6a301ee3a1410f8a938902427a091c0f71d0a087c017806f00e63be47a392771eba15ec2bc8ef11eee05f40838122951b46fc7a34a8981ee3a14017821f00ae2a140438831209e48fc7bb882f2112373c2c590b11efa3d1a542c18b030e3d742bd8ef0950315e477893db1eed29f62bc8a778f9e3dda53ac9971ee529b628d8ee0947f44a47b649978a1a3d4a382c10702fe048a299d2651e7511662bf8f76864b16a47ae424b8d261cfc10d848b22ca246c81d866d132e490c0188f0d04963a1218bc21b08b214cc7bb870525020c9418b8f2d291e1e1e1178e848a671a4c336842f0f0e23cc0e98d571e35116692e927b1eee0c743e78f2c8887138439f8693091619b422186db116e22ec8448929124a238422c872b0df214cc2028605086d11be8d48f731e5a08fc1158f0d00824f9c7b68933097a130c79d8f5309c21f3c7bb925d24060c9418b8ef1291e00ec13791c7206e11ba499c7d31eb914ee0358041046d132679d866d1eba086c2398dcf0d8a1f4c3e68f791e5a3ddc1278f0d04423c6c07b8ee1099212b481c914f24563d4c77c83310636016c0cd8ef124ca24bc45d85bf11c214ea264c6bb02061322433c7d31e5915a6037807300c914962b4852490330e1c3c6927f13c51e661f887f68f0700c4248916a8e07124493845f980824832293c4e50cea07ac43395d285ef0a8c40c910923a90ade1fc84130c1e180c15b8a3f07e23fbc56382f70fee51b43c2843d07562f1c2e583d501ca248445688b1028a20a446c87db0c5e06dc08d857f0afa215c7d6849927210bde51f8603056e3fbc56383f905ee14a49a2813d178e039429388b085ef28fc30182b71fde2b1c2fc8bf30e161c0c3c182f711511e0e5d883d707f24dfc072836706e62f1ca1882f117a10bde51f8603056e3fbc56389d507f2183c7fe8ff920de4ff45e88bef0ace46b449987a105ee1e0a2fcca3f0c060adc7f78ac713aa1f741fc85f91762031482d88c3178e039432e88a917de3fe486584dd067605ac9ae45f98e7228fc30182b707f2183c311826f29aa22a47fe8ff90386034422289d507f229b43cc879506521b7c2fc92c517dd29b61f887f30826204a524c71f127d28fe9a382b68b3718442cd45158bee145232ec3d50cb9032600080c89443183497340f9800203e2225c03b089519a6117914a88df19a4237470789161c1a4e3c36b138d1c361b695b28c6b0004925443f8c6a1c32123c4c7048d090e121843e88c7096423146e988fe1ba20dfc615037d283e00091f8941b00046ee4a03800237924fbc3db29ed229613c88a493e30ff495a49ef8076465a2fcc61d0bf127b61fb940a8cc30fa433049e387b653121f3c00107cd26ee1149272846f000411b497b87fe521a49fc4d70a8a1cca499c61d12f5237e2b385d311bd1bb694d869b91fe3fe4ac442b78c0a179cabc82b716921a6c5fd84070dda2b2c099932d28422f8c5db83d7083622a47fc92e68ddb181415b8b490d3651945fd469b8c0a0adc5a49579077f43fc180c01727c50ade30289e92af24cfcaaa813b02560f041e29472856b278c31542ad87f22ee214ec3c127f109de8b888aa84eb076c78e81d91e1e0a8c77182db05c203dc07a80fb1d0e3b2c7aa821f00ae49544e18f6704f21d8c7b7415d83b63c740ec8f0f04ea05741518ee301ee03d407d8e871d963d5410f805724aa1efc34d8f671e7a0ab47a44275a7f209c44dd81db1e3a0a6c32f86590e6e3dd4151950720a509c639c829b14e905760ae8f75084a00d4406415d8cbe196415a40358cbe196415a8035043626b40ae40359eea05dc1df8e8301fa3b1c0818f5113da03dc76f809f03b23c2c01a8a3f053a09dc6e387e307e609c415b87ed1ee21bb413a889f12661de4180893e8ddb00d437642b783b20adc50189c304b229b24f6c65f0ca227ba1dfcf7503b23c2c14e8177147e0f0432f86590ca2087c4f6953d077d27be26f84e50e2e3da24f6cedf0f2f03d481546eda0fa42121dfcec70202) (q (ReplayFast.packedGroup 6 0x13e0038f3b091a0acc7b9804f00bf1384a5d873d238900b635580071e763cb40168e8500be44ec770808b1ea61234044806f059e4ea41598beb1eda1cf47b94089800e3cec246805300624854a2e80891e8d022e91e805f805a3a14796847300be3d1c2578079242a3d7407c806f1e1a44ec0038f3b0cf63a140c58ee100a649b202fc473000e3cec0168e8500623cb4355805900be5174044cef90306456202fcf2d005a3a14037847300bd01be6e782291e1a012c8fb9509055e0c54133405f9d0a01640038f3b0062454c042402d83b601ac01f9385053600b4759810f08e612cc01380dd1e8e0274770805f118e116a016c06b270a1aac8998a0f1e1a3be4900802d08e613142598f531e8e018c0374081a2763b82037c0071e76116c462903b2976013e1ab8f6c805b00fc03586ab22664e145078f0d048e3d740038f3b01360b040168f472222467a016c45708ee16d45f38ca503c230ea003c02d1eca001c74280f703d100e612c8e84800f001c0168f650af600e478692491eba3cb42bf80438fa23dda01cc007005a3d942bd8f5d1b9e010c01c8f47094a15dc0378ef9030a145c027406f8d524f8cac7404f9dc2001c026802d1eca373c01c8f47242e3c6c10f857f1eee1aa4017804f1ea649040458257060a3cb2027c007009a00b47b28dcf00723d1c90b8f1b00ae087c2bf8f77005e15ec7ae84972452021c7b988310eb2413c89a923f04ae3cb201cc02f000e00b47b2857b1eba121401c821f04523c6c796913b20ba3b8477c8185064a0a4201cc0070af63d74242805908ae00bc01c8ef900ca061488a4039809e3c6c003802d1eca15ec7ae905d1e5a00e422c404f800e00b47b2857b1eba1214026804f1ea649349ce8ec91eda19d413c8350809f00bc0274043805e001c0168f650d02013428c84551e8e12dc7a980431e36087c027c6a31525010e003802d1eca15ec7ae804d0a323d1c2bf8f7700723cb4017824520ba3be40c2913b064a140201cc679005e4e54182822924cd00b6003857f1eee00b4019c7cd1eb900b62bd800780de001c796803314fa3d92003c0331eca001c34a81951e8d001e03780331eca3bc46e780811e3608f401c8e85000e00b4786804f0d1e4864064823703ee3d1c0388075050a121c7708ef90cce05f417b400781023c6c11e806f00723a140198f65045a001a01cc043097a06849064007800e00e47bb400781023c6c11e806f00663d9477893db10c6212c00380891d0a010c090408988e608f42438f4722fa453c4a4913d1df1001e77893db10d620d40e880811e36001c74285fd01123de477c817b085645e2040c1d301023c340198f65044206040038e851de200e47bb93db10d620d429a40398af201ba003cef1007201bc02184bd0af2095407b81a120c6026c07e89cf1eee3b8477c80511d924f6c04f800683030204786806f00663d940c08e8500860954090418180663d9411081fd00ae121c24c8f471ea614340cb8863201606041014197950201ba0c0c50f0d95020603780331eca373c0278249010211cc2b881211d0a121c24c8f47032e142c7a9412188e6068404d810300da3d4c23f8f468103013c12493150d1e07dc03780331eca02041138e85097a511c8284081809e1a3c12481f703f20f9c21093151eda495c7bb806f00663d9477880811d0a12f408182db074e3d4a040c66b1ef202040448835123a1b2439c87411ea618e4211408182f605f41d4834d1df101be0198f651eba0604796808100663d940908f4703023cb40ca8f5d00de3a14778802d1b9a19bc11681eb1e36015c8e982ff106220bc09f904f201606940f6820505f20cc41d2842b1ef107ae0198f6500de3a14116866f02423d1c0c08f2d032a3bc47ae8189093600b48be8079047a3be40d28957158a01547b984a124a63d4a0cac6970d263c6c7b98079047a255a0c0c03312663d92090cef11eba01bc74280331eca126c02c81211e5a08bc8bb8d32824300cc7b28ef11eba01bc742812101033c340279257010104861b380590d2a115c0c4849b005a3734337822d010e20c44178f79209e422421581ed273e45bc17c806505fe3c6c11e834f074501be7ae80331eca3bc40f58f0d097601bc7a387d31e5a3de412a84b90856231446488cd108e213c43c81211df206548bc83a91e360cc4110911c824300e408380630302163c8b4833107460be409044b980663d9434a804322de3be48fd84b901ee129e7a986e91dc101be7ae81eb1e1a00cc7b28043094e373c3e68f770d16115407f80f701fa01bc3578ee11d923c6c7468f72897700cc7b284950607040c7a941eb80663d947ae8867049e0202091d0b71e3502063e68f7680df4f8c4a4403380de1a047788dcf024612ec01980811d0a4f9448840819de201bc09180331ea63b8404081eb233a48ba17bd20f1ee507ae3409220810300b4029821b04ae09341208f2d1e1a3c6c5428303010220c40a7904f1df207b4883864315263d1a019c4bb1dc249349de8ec91e5a00cc2318e85150a07ac10d824d04823c34181808a83d74934764876f0d0249043ab91350d563dcc7a38f1b04460bda091c06f02463a140f4c1031b9e4f9434084bf1221048e7ae806f1dc23bc403e8053005a062409185010436095c12682411e5a3c34181808b1ea6125c04182911062) (ReplayFast.packedGroup 6 0x231481d91d109c2138c7b682531d91010e796803924ba010a02fc03900763a140038f3b00be3d742448302807300ec01c405f88e6017c7868683010247f47a34081800e3cec23a8f530076118c742405f80be3cb4239803b1d0a001c79d80811e8e11d4044c4631ea502060038f3b007a00b478d821d00763a1403686a9220e458c8858ef91de21c147bb405f88e600ec742802d000e3cec12d86d500be3c34081875901fa03dc167876305b63d4c28286cb1d923db42718279180d017e01d8e8508e6096c36a82db24e900ee0038f3b00763cb402f8491091a3d749de8f5280bf00ec796802d1e36001c79d805f01020224778808b1e1a1a0c12891c28117015c33d821f01810226040805f00763cb40168f1b24923c3404482570cfe470a044c0071e763ddc89088c1106e14d2040c05f00763cb40168f1b00ae001c79d80811eda022404592490ca219fc7868f77043e44843c191f1116e061413c900b1df23b243b2806481173dcc0408f6d0db6001c79d8673005a3c6c34e805f00763cb402b803103a610bc6e6808924923c3410f808b1eee44843c191f1116e23040c2900b121a209c10182050ef207b4150952f112e10b2045c02d1e3600ec796808924923c3410f82571ee602047b686db000e3cec339869d00ae074c217808b0caa1dd4367890d0ede22dc0f78f5281170c8412b950324da05ec1d5842b266102260168f1b00be001c79d80811eda19cc778920500ae00c40c488c1106e020a040c05f0b7600ec796802d1e36001c040821f1e1a49242c495d48103017c01d8f2d005a3c6c02b80071e76020478692491de2030433b8f77063e5752040c02d1e363dcc0408f5302023b2491380fb1dc102060168f1b00ae001c79d80310b6248a40448ec880bf00ec796802d1e36015c0038f3b00623d7402f8f0d043e4ef47a985b11d9202047b99229011303d477040819eba00ec796802d1e36017c78693bd1ea6095c0038f3b0e9a1d647b686d503de12bc54688b680bf00ec7968f5d0d0609449108f4700763cb49248ef104a21a0c0168f1b00ae001c79d95c3277a3b247a991c31ee642dc8e788c50e721cf481d86d51eda3de48d7842b21223dda01dc02d1e36015c0038f3b0062088c01d805f10ee20d44659397010e3d740c18ef9220e01d201dc03b1e1a001c79d847308f612347a38f530d521b4202fc02d1e36088c02b80071e7600c402f88b7118220dc9cb80871eba060c77c91071519017e02f8f4700763c340168f1b0446015c0038f3b0062020477080650a1a3d4c04280891df219140a784471de2138412693c91ed902260168f1b00ae088c0038f3b0102017c7a3806500763c348838f5d22423ddc0448ef10182474433984df1eda0a3c8ab4089849a4972040c05f1e8e00ec78680071e76143c7a9824d2b863b2427180b723a23db49e48ef080bf00b478d822300ae001c79d8031213a00b4091403b8076017c418806fa07601ba03ad0b71e8d01be003853280cb3c6c7b986cb2465017e0168f1b00ae001c79d803b12e63bc41118031272e0cbc7ae8ef9220e3d1c0168f1b238248fc2be8f76807700b478d822300ae001c79d803108e611ec248848d1e8e3d747a986a9220e143c3b78ef9248a0ccc7bb923f10c6402c100850d0d9500b6120806f00ca017c74280071e7600b4778803b0d5644ec3b78ee100a601d4418903b209e022c796808124de3c32040c229241101d63b79237010501be0168ef1000e3cec02f8e851ea612340378f2d13763c34032803b2276570c7708ec900a6138c04189ef106101be02f8e8520ba3be402a80071e761234032802d1de200ec0418831207646bc7bb806f1d923f0c9328f0c80df001c89c8f3a80cb017c742802d1de2061c0be8f2d20ba3be202fc0071e7600b4778803b141e01ac7869385053603f4764913b1dc2027c2318f5309c646a47b9805f016609e47b693a908e612cc3208f4680bf138c33d883d1076249c45d95d3232a3db423993a8809f46a47b9402d8d56076c016858b0112013c742824700d644cc01f919f1eba4e142068065021e064c86b8027066a072c13485f7096a02aa027c0891ea6001c79d8031091a01bc77c8055009e3c34924925d1e5a3ddc0c18677010620c481d844709c2138c7b693d51d91013e0378ef9000e3cec0448f53091a01f43558dcf00ea3cb489d804f04260d2c1a383571eda017c7b98f79050e41ca03ac0071e7612340c182290dfd01be0448f530d56076c087905d00ea517479680f9053601bc786809d1e8e441c7ae818b0102001c79d848d0062014c3df80871d9220bc022883f22be009a04ec07501f23c3482e8f2d0d56517403780071e7602247a9848d0062016404291f31061022601686ab000e3cec0448e850a2613042558f5d1e8e019402c905d28ba3cb403787031eee19fc3b786ce811300b42c58247098a467c7ae8eb300c900b60168089013a3a142628242813b001c79d905d1df2027445e88f10ede488c7ae8491030a173c3118f790856204a04ec08b0ed63de2045c0071e76488c98c8f5d22423dda044c0071e7600b49248f0d1ea602249c2921500a201ac7a38e8508f6116c462903b03de3db433e8763274502260038f3b005a4924786867b007a417477c80891d0a090c23984b31e8e018c8f0845a811300b49248f0d1ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a032c7a7000d018e09f94cc80ab1bbc303804f87f615d2021c65f0ca21c4c7b786ef13aa09c415e8a12808328346f9821d1c0d00fe2f195b0807718142ba40399ffa3fe4a6792d3281900ce2b385d10b6500b64a8876d087500562eb90fa801f1e9c96285c5251500367d187ed1f49001e0168f65000e3cec00684931d0a122c181400d800e3cec0168f65001e3a1401880391ea600fc796800d106240ec9e9911f229a137c7b68ec91ef20a4c3b387190fda29da006c03f1e5a00b4003800f006600e42668f531e763a14018800d1eca19b41e386691dc23be401d80571e36076c35b82b128ba005411a8f731e1a1a4c125873f09c61b24764891b0eca413c83a8ef0807f003c742802d0066001c01c84cd00823cec7b2910f0077001c0078f3b1d0a00c400680848073003c74280071e7600b47b2910f001e3a140068033005a3d940038f3b007212a4287846108ca3d74770805311ee367c778817b030a253c77c4039800e3cec0078e85005a3d947a3805922ea2584462401580a629b2007c00d000e3cec0168f650cda003c7b681031ea61d04270875f005a3d9434b8693009e3c6a007d3e71e1a003c7b991a91e36010c0168f65006600547bb87cd1eba12c403a40158ea61b7c0038f3b001a1a147bc87ed126e1c4c13784df205d003e0038f3b27ce3c34006802d1eca19b4349871b005a3d940038f3b27ce3c34019873f1ea612b47a380f71dc200ec144400d806600b47b28007001a3db400a8f73001e3a1401f873f1ea6130c264400f80723c6c10d802d1eca373c117822d1e5a003c786403f801a3db401c8f1b0066086c0168f65000e3cec01f8f0d04563cb426484b109863d1c7a980fd1d9246546c288b71dc2422415891750f7a018c77c403f801a019201cc02d00723d9200ac02d1eca005478d8039844e088474293e71e19005610d802d1eca373c00a800f23523c341168e84801b086c01980071e7600b47b2866d001a3c6c1138221044a3a147868f2d099212c426180f71e8e3d4c770874109c21ba46c288c51d9240ec14690f108960c74778400d8066001c79d802d1eca0034786822d1d0a13248d484b109863dcc7a384431ea5003601980150436001c79d802d1eca19b400689571ee61a4c39d86db0a7608dc74280471d9202dc27388b7117622fc8448929124a450437c826f062e00fa00ac02d1eca3cb42378786801b086c0168f65000e3cec6e78015001a01c403580791dc23a147a3822f1e5a486401c828d050a3b24333808b016d00e690c81f303ee0c4c325864d2096084c1368448801f1a24147931503ea003c00683190626085c825865304da1124108403380663a140038f3b005a3d944b080331d0a00b47b280071e7623144958039043608bc113822d0d8a1afc7968f1b1e1a00fc6e7921524560a6c159828b06323dcc982872b0db63db201cc871106200cc74280071e7600b47b2866d00723d741a287cd0fa63d1c7bb8f2d1ef2065421580411b3e03040bd81851de23be4190917d074a3c6c19882048083015c02a8f1b22fa3be201cc831000e3cec0198e8500623de401c817b010e015c02a80591e363be43438f46807f42d47a34039923620c40038f3b005a3d9433680390d921a543498f47007e3dca01cc831005a3d946e786bd00723d1c01f8f730e7e3d4c31c85a30bc900fe0038f3b00663a14018802d1eca146c77083c7132d00e646280071e7600cc85a8e84806700e47a380331e3600b47b280071e7646a407e80f702063dcc7648ee11ea61cfc6c2403980663c6c4a4858b0d6e51c403581db000e3cec0168f650cda08fc07e918b229e4854770833101da00e47ae803f1de222d4460882700da010478690751e5a40e477c805b125d01b603581db0b0e009c0b1805f85ea4ce201fc03f1d66009c08985b2807303f411f921501da0abc14d914f06621adc8c58ee11292162c03581db005a3d9434f85a91de23be4083805b00723cb48c1817f05ea0544013884d0082413c83a8f0c807303f4764809f000e3cec01b842f0a763c340e8881e806700b47b280391e1a010402f821b044a3cb41278f7700de3d1c036809b034200ca037c0071e7600e4786802d1eca4f9c7b680fd1d9202dc45b908901ee040c253405f80723c3402f8065a7ce3db202fc02d1eca1a5c0038f3b0cda017c364891b207602dc07e8ec880bf00b47b28741060500e60168f650d2e001c79d822100723d1c037891b22ca017c7b687410e7629d202fc02d1eca088401c8f4700da01bc02f8f7710e207f407b81031dc2017403289151ef1017e0038f3b005a3d943e685b70f9e3d747788f2d04aa458a021c0071e7600ee8f988c480730c0c0038f3b005a3d9407e80f71d923b848a691170dd100b60168f1b00863c3402f803b1d0a001c79d9265116e422401c84b300e900e601c85128087017c01c803b1d0a001c79d8683008247fc7a380431eba131c0408ef101120684127809b0da63ddc03386a5235e3b84045c4271ee5022601d8e8500863d749038ef9098e49d402f8039005a3c6c796836106662f3c36a82d907163302040c03b1d0a010c7ae92071df2131c93a805f007200b478d9249033a3cb41b08333160a2f3c1c482d71981010e0408ef12492010a040c03b1d0a022401d8e85007247fc7a3805f005a3c6c0038f3b216e) (ReplayFast.packedGroup 6 0x4dfa10bc1ad086a10cc30985c5111a23a40f642138c0e1bbc2ba4203812e0692100c1ad086a10cc450888d12a62594a3b87c3281907e6230898083ef0f64a3b87c526fd07d62ee95b0839f073c81989672b1107ce9a38a4a83df1b3445441ed886a10c40a4859683d7187c95d41e98b9656020efd46d0f3a50ea0eec3fb04c20f5c33141db9f6a3b041118fa883b310cc21a888c839f17a42f387a70b2906761ba837b06de2bd20cbc3d9285a51da0cac12502b1048630d81210391056e1fd83d92b5a181420c87cb0fa24a3c8d640b782b64dbc0d180db01c202da08bc1170c01064e1f188f4831722c446c88a91ff20fec3068605136a00ea0c4c2390bf1061e34286e10111000e00189188303000c3b2417f800613f20bbc0030c5105b600186fc82cb000c193416380062612002c0030009057600188fa82b3000c2ae4153800612d205cc003017104de0018136829f000c332413580061982091c0030bfd048600181648227000c0ac41078006117a07fc00302a503e6001947281e3000c07840eb800603aa076c0030799032600183908183000c0b640b7800604d2059c00306c50276001835e8137000c19d408b80060ca2044c00305a9009e0018026810f0f54ac140858b8e56b2036c405200501063d58006806b186c2af90e8805b172c2f5402383c20c4200fd06f1ffe3fb200cc261055100467e58a5f1fce124c75c40038006007c0168003006a15042a280190022007c32f865103b6076402082d3058e1c5478e8f0f1eaa3dbc01180850e8214c47b382591d0e01b429a80f510624f84765406d8ca2197c38a8f6f1eaa076c78e86591dc601b4a4840859546295c0ae8a1880db1cf41518a188083000c008801f008101a606386210087039c397404193d2279432f865104e227141608715283a270a01ac0030022007c32f8651006a1c4c7b789a305a6279402189e8806b000c00f802d87e21a3200cc0030022007c32f865105ba0b5c0ee89e5138627a438a941c8007007c03681dd00da010426b854509be00b4008801f0cbe19640ed801903b2021c07a806911fa14847728473006a02240018e751cee39a434e805d0546080c4388873207623849218537011639ea001c47309be076c0ec80031dfe3b540178053010a20c4419903b11c2490c29b8f1301171cf439f84fb094a3d82001c47301163b4c914800312c5022e23984df005e14d41e8922910663b5c47084fb094a14dc76e87411db502260ed81d91e0639fc76c8f150a6a017434e82a3244901a6020808701ea01b43ee84d70a8a00b4008801f0cbe196432881db003207649fc90210fde509c77280890e3e4f8c7818e7f1e2a11c401790eb1e7e18643518737213e0b1c03489cb1336277c15b8a7a811301b43ee804109ae1514008801f0cbe196400c8ee527c611c487586190e6e0b1c4f289df0a622732043c06d008226a43ee801f09ea204a036c01f00da2032040c545018e4612036d2f50083004400f806d2a920b2c16e82d703ba27944ea89c313d2266c4e283df262201044a9406d803e203400f806d0f32204c2c6910080db197c32887130e2e1f740bb806c80833fe4991402d81fa40ac016801f101900b607b8103003e197c32c82cb0852109481087372b21004600f865f0ca2076c016808101fa004404381dd05ae10a421287151352268c0209020810f020407e902b003e20340164011805a10ac04080f70206086c00f865f0cb2004400c8813101a1f7488081a101360eac25883eb0a4223f48104081803e076c0ec89b112a101d6a498f9b1f0e087c750402d8436007c0ed81d9135a3c3c7b382211e39008e4c78a98803f076c0ec8023003e00b407e843a805b00b42a78105003e008c03a8081005a153c17182e1010e1d640ed81df037206d41e083e9011602241b5835b03260e14876408b83720fa485981b48113076c0ec8fb51f3608847c340878cb2194429093a50ee5020616d865f0ca210e203ac023005a153c32c865109ae031c9f484ff0ea601d4ac880ff0a41007e011802d0a9e0b8c170875b0eda56448e58521010203f432c865103b600640ec81b9036a03fc1e083e908ba02242c0831b003e021a044c1db03be07640c9819b06b6021e4e38f2681031db451e802385c60b6c17082cf138a270c4e583f707ae020401188a9082e4cd453340238102188417082cf138a0b6c4e1826105c6272c1eb802d0a9e3fe4011808713920cdc944871f13b214849af84612a8e275495389cd12ea277c2e483730c060fd2043d3350101008e040862105c20b8c4e582cf138a0b6c4e1802d0a9e1d6c9af89d5010e27a483486f712b6220c9ab9335015a008a043c80313be525c96e89d927fe2722040c087010222a2043c2e105c6272c16d89c307ae0b3c28889c4810302043b682e1133606b416789c505b6270c13082e313960f5c1fb8ffd1ff2227c30a83f70ffe1c9ca06877d0d3225bc0ed81cf03b2021ca67833901aa0a8c06981091dfe3c5c33788f311ca208c0f2882081030b844cd82e313960b3c4e283f705b6270c13a94d511523fe498f402d8102039c06882e305b60b84167802d1386266c1568087aa0e5352040c2e305c200b44e5407987be41a437b92a080eb076c0ec87670ec601be23c8e6d1efe089c7c8402d81ee076c0ec802c80db0fb4810406b8f52)) (q (ReplayFast.packedGroup 6 0x2b405f80b5018a091c08984ca848b10bc2198244848f10bc219899f048a26ba0c9c04303260a343058247049e06b421984350c0a4552127d32d049e2972123c247138203fe20f80cd078203fa123c28d0c0a091a146c005265a093c529423da8d607120c9cfef0087010c0028991048e180c4c3860513320a343ee858b047a064c4bf428d92e2091c21881ce84b310d421981ad22a904de21a84330c560a3447f83b31141010e12c814b0292010c09b824f027e269c519840f218d0a3e3028a31204d0a3621a8433056a0ee48aa413787c606dc0a492f5026e26bc3018246826f04fc8d8813700e610bc2188f310af63d02142c57f1e6909660218259086210d430585972066240c3158605051a0a144e0954914b90a1621884350c16165c81989030c56180c14783f10c1610c421a85972066240c315860311ce250c4b3828514964a44511829314b2531c3c282918f4e0a42149c75d207e2842142c3f105090a3e4d792f5134d0a36021860b086210d42cb903312064fbc3154259886210d4305859711de2184a674239813606d2021c611000a10c411c89b7035a05240e78042847300149488a2b047228ec12c8a9f05130fc4001c40f000508e630884010f5e052c11c836d05d2226a070c0e101750966002929114565524529870d1476103c1bf83fb04b23fcc4ff8611086a10c4a0288a911ce52142cb42858816000a12cc00514f2181c002929114560f74308927d13fe1bdc12c8a5307f60dfc12dd01b20d109662178435086210cc81891b3081602b405a84f10136234c07088e7140e0712126c1ff0685091e14283b9049907ce0f98a5c800b4c940fa842f000a0a241f1825b14ca4cb4948898d04b228a41c3828d152e1e3435a8a39048e276c1cc880915220b44361881913f5091e217843100fe1b1c24f82470fb50a368188807262618248948fce84b70014146828903ea4cb4948828f0526170c21a84310f4e096c2ca840711ce25c44d28943070e4c9a149c9ab28ca260a147d03103ea10bc1478807262644a479e428f94de2704203825a851b0574002d325000a07d421a84311486293c2e186110f4e16544738943051a269c9488a23051e0fcc200843f14662974951878d12fe0a461c387d6851f00149928a4f03ea096c521428da64a00145278611086a10c40fa8a430b861e9c2ca90330517259ca064289a64a184430a815d13650a1e36187d4850b10d421884330c221e9c47542678b56001a128c7a10065091e453894a81b710bc2198607119e41a2065c8070c79010e21a8431048d001600280cb00860fec12d932514e5032e06581f5002e1ce420986190f76150426b880d0ae64d12065c0cb04a20e341c0929112f1032e02180cb0fc600140fa83fb0bbe096c83b80db0aa629cc19f9363269e1a2c27c40db8826203406d4251808600141288987132a154c1fd919104b62632128c0cb0fc6099c9928251000a29cc142811b267d0a1612883fb008617341ec885700fe0b844ed42678826203412880dba5062a42065c0cb01b64d1c55240db8086154c06d880307f6099a06dc553008618fc30b8993050a2a5a065c00514fe4b5c54340bb81b6026c99f404383ea001453080431356186c99985bb049e02ea021c1f50086032c2ef8982808707d40028042850b170c12740338c2e00ca13ac5912819010e3dd8a60800b00140fa83fb0a9a010c535825b23222a42021c54b008509c62198435035a223c4ae83fb12d61ff445881f68087010c83b4267a3222a5c12dc5c3049909662e185cd1319095e3c683810c0e22e2125c6151141010e2dd804304b21744125823d04b6103c12b425b84a20fec21f9291152e28a43038859204d0106198804084b316ec2ec824b0c36403412bc7b9000e093c3d48a388497093c4d940438c2a16ec2ef85d1047a010c1c6825304962a5a129c1ad086a10cc30385f3043d092e021800525ae2a42002c1f5000a44042dd85d1049610bc218804314ca14b41c686c3093a568c468424b8b76177c2e8823d849e26320f6c6e70f0a1e620b1c3750839032e2dd81f5008602ee2e88a648087184c0f6881d2b290016002902b049610fc20783f326ee4d140fa842f08623fbc2a69101016a132c09f810f0182532c11e857b14ca14b47de400584a6092c00282570bce07d4537852d008649f45044043a07e286c37993f0800b094c125861b11a6236c7fc8885000a282437983d70086282405692f3207e286a002c3ed1fe202ec0db80cb02c6001450d840f25fe290212bc1f514de14b4217843309d213ac37980ad1fe22822129c24b0c3610bc21986ef0c0e0f64988895b11ae13c40568042849707d42178433135614b4129824b1381094e0fa89ab07e214b421784310d86094c24e88a70d8614b449d894b286a1d2437386f30e4a1e644cf89a10f0a1f6c1c582bd1339094e2e6841f12e109462e2824e847b184496288ed0479092e1ec86070495093e1fd824c80831ee4020424d886a10c43d392c50c225362125c6ef119e4c42124c3fb07b20e34803424783b223a42cb4245a0d21bdc4ad88d709e1090e2ad861b0e39090630d863e847f4d1c539423d886a10c43d3859c847310d421887af0b3905ae0fc80d103864a6442f87a112d605ac2a3823788c244bca3d4235948a503210bc4310b8a073c10b421f87b2) (ReplayFast.packedGroup 6 0x2a7c1f8841f132217345348567030226dc2dd82348303001405d80cd153e0fc402185bb083e26442e285cd1516065c53441138176001402185bb0f421ea48f4816f1475033605d800500861f8c407932d132217145458253000a1f8c407932d07c6019e00280bb008626442189291037206dc515806702260a3406692c28227001405d80431322173453485c506922a2a066c1ad086a10cc12540bd8236230a039c0cd017a02e4089823c80cf06c40c080ed00e6019c0c2cef5030a39f20e5c27701c9053e2b3834909ae53b40c09070826f4d9c39940bb8176010c2dd860d029e04dc2e385cb14de26640999375150e180c9968a5d067e4d8c2b3843508664a448238a2f21be05d41c090f9138206b42f9937e826f3fbc02185cb0b8e02ec0a785bb130604dc4b88197814a4d1209bc0430b8e172c4c185670c1a16ec0d684072986261c30181d912ca04da0a7c14f0b9616fc7f7898c829f16fc54b40bb808602ec0a74193853a107a0a7c5bf029d059e3e187fc829f172c4c681ed26aa29ca05dc0bb0c1a181421a8433083e411c9a7833f07820f4c1e280ad0f0a4db43f38953114206b49f1824681c30da40cb40db811a069205dc0430b9602ea054c7fd0ffe1e8438f8236814b187c2b3812b0276029405480c1004e11a40f540a58c3e159c0e381cb0e5e03041e480a4817702ec4c380e124fa25dc37b80da826f29143fe40e18176261c3068605086a10c4219852b130611846dc88a112a641a40a740bbaaaa4bd41e0897f01c225c430f94a10176072a070c60d0c0a09c2021c0430326038409b414fa4fa25da070c1670c0a18342178435086210cc12780e122aa18ac1d9890112aa1f9c97a8db51b7e36e4251929120a236ac2bd814f1af60c244d2423f8ace0aba070c605049e059c3068435086645541d982c52b5a269c30f823f1496031c070872e847f1bdc93e89f282cf1814306816683e7274c31541ed8c0a411c9a780ad048a27ea0b3c62b120225548138292826f064c021828b026e2a5c4c683f102ce26cc20381f314e64bd448480c7149e04f451480e511622364317852909ae537c8388a910a6229920b3c043032604dc54b823f0c064cd49b98a38826f0a2c0c9860d026e059c158825912e20adc4d28387298626bc0f6852f05c626f20f6d345023607b212cd4c303e60f8c4c393ab146e46cc8159377219202d416a802682cf04dc0c98167138209641df8a8684b3064c0f9c603049d04de14581930c1a07cc52e899904b22a1c301813684b30fec12c811b027a04ac09d8a2f01ca0dfc4568855031a04fc1df89c10c3e03ac0e34259a6ea0c020f9c28b03264d140f994c304b10b6606394de84b30fec08d87dd04b2261c2b382b7144e0dfc07288a9115a3fe442a91ad031a1e8409f861d219616e426e846d01350a86865935d09ba026a12cc60d0c060964150821f12e10a863068137871a04da0f9c19303e6292c301824f043e269a0f6c603085e10d4219862711fe2404450889111aa0ecc1de84e903da0c3a0f9c4df03e50a2e1458133268a46cc52e428b8826010c1458133268a00142ea8e6e85173fbc54b41938086064a129c167136d087e30f82a0839322641454193800a2a2c0e4821f0326094c4c841938392001499682b70326294a10fc00515162a7c10f82d91322001499685d50eed0b660e4800504a70e341c78a5305ba278210fc0051516072410f932d13220e3c16f89e0843f001454581c914a6087c4db861f04a64a445154253800a0dfc1b48991201a28ea10fc3d907f6087c06894552769087e0028a8b043e22a4ab4421f8c2a06b41fd843508663fe445087ff231a0a320e4c005039226dc30a82d914a60bdc54f821f07b2094c45494eb14f23ff438f93b501a224fa17bc00505b2294c0e489b7080e18543ee83f1056e28ac1ea82f712424dfca75813f11521c7c7fe8ff9276a4b9486580d10f42136c327881302450bde1b8842f268a0a162be828485b3001416c932d13210b668d98005023607244db8615027a28ac8a38a3b025640c40ac82d582e210bc218861d08da4aec2bd8f3081674f8c26b85430fbe005c2a880b30ba611349b441c9800a187c16c81c920560fec20982d50236187c0028a9f07b2106445488ab115a3fe44aa8855027a04cc5158991031a04fc17b90590f4254843fe42f7800a2a7c217857d0af6203c3c68fd28393001416a9371147610bc21881c91e823cd400293711476011430f87a9000e1acc2bf85ad0f6e071c2b780ea839315ec21784311e62169c035414f8c3e10bc21886b90816575c05081c9029e012479a85a91e610b5630f800505aa0b669fb8a5285ab104c0029345101e0b6416a899085b317547af42d5882605eca17937123b60e92168cfef13210af646194db0f310ade09e872d11850ace2e985148563187c35c840b20564d140c081c8855f174c2c242a181ce071c3979377016a0302149d2911451093e21a8433035a183c8aa41c5aa8241a20b3c61f27ed04b62b681670259064e1c08a2a8087064c02180051fde411c20f934f07860f0405f80b5038a093c1468a870c062a7a146c0050c0a181c53c424f815a001421784350866093c54f8a79136e27fc0d686130dee228446984f0849f182c12c824e82bf05540af8158849f093c4e041c5a1ee03ac08981c4849f))) (q (q (ReplayFast.packedGroup 6 0x19e08580eb02a20ccc1fb860f0c5a23fc7fe81c1027e242c45995651ff2553c06892dd063a0ef42168067159d0cce307862d121622cc19940678e160fbcabe833b0c3a153c38f87a10c9e472c033442d8c1e18b448588b32aca0bc4ab89463157a0e54a6943bd85b62b4218ec10b01d60544307862d121622cc1fb86231026543447c86fb15fd054655986030c1a1bec3168ab9121622ccab282db1551042e075858b0c1a2c4c557861d0c06101437d904927e606b4316832516321c7c47f890101a203542a78ffd23961ccc0e0941709a622343bd810b0b760ef40a888510ac9086630788a911623ff446c81c10c5e04fc2e388df1639085e6659069184107ee2a4946882c30dcc09640eb82c207ec10f834d01d505860ec81fa81d7085c07393ff161e1834316890b116605840758b0083f7087caac821901ce4ffc62e831d03f5109e5898b1b05622b4a207c6fb1a09086610f95590c46039c9ff880f080a41249f9871f0772103c2a78eeb0a4208641518fa088470f5c1fa442190260f26978935b0d0a0f22207c63b081d104637d8cf6881f1bec66443f58b960e34ad5433981d60ce21f9c6fb1869071e37d8c9e838b1bcc3a341b387ae423a096c3d9038903ae30f812d036602fc05a80eb0182071a0d9c61f025a06cc1f3c0eb0e5d0f4693e8b50879b1524a3d43c987521c5a0d9c3e9027206ca1e3cb7d0b960ef6306855887731ea458141fb8f524fca00ec4db0039012e0fd804b008e230a0b6d0d502d90ece38f94688687180c1a143a98fc2539a1d3d4690d620d2e230861d28d241e41a5436ba0f20dac29043598c3a0d6490a93b087331f74865439186f60e1c5e1436da17e15fc3fb436ba6f2529a1b1c61d0a4241e42dc835f8f660d2a1adc61d0a4241e432d85b886af05a402f429d8c3a148428f912f09b64bea0edc1db053a3a841138f9a86a33c8c73f82231e290d3630286031655084610c932b258e084499e948086974de439b434996761bec5a343478c0a180c64043458936123c75243438a5e1bea19fd29701510cee306955686734dc419ac3a5033a3cba033c06701161fda199c3f72a190cbe1fc950c8653022c15e4327874a067479243258c1e20b20cec325033a0e341c08af2864b06745818387191d0c869b192c9067d0a7614e81da80030004a4a431f8ea21c1c5008fbc863b1014acf431ba7c650ac00b4319863617d418c9078863753a42dc85bb0f421fe20b0c3d52a4d04460b0811086331c7c294957c862f174c0544315a6b61e64385881282af1ea44f8411182ae009a00ec01d0222496a14bd351052e1e6207cc621246a03e2189c3ab24f10c3e207843e861308341b24305882210fa181c6e10a4506be0d782eb03b90c0681f8c6885a307940f382d080170544427800a85ff4d1440985cb13d64d6a17bd2bf17b90b7e3018d1c85ab52344b3416787f60f6420d88a91ff2059c4e842d1848e094a158c6050c5a40d483442af8f52309214ec22f1d350a4e3d4961080d71ee40358cd481df1eec2ee80ee826f04dc58441ef8e5624b412c41198232009a08bc1ef083503be26b861b002e08f408b81b7036a02e407790dc800b0014324428d800a493a145c0050f1d002e002800a84ef00144124271800a205a12cc0051145094e00288f2849f0014487424b800a2432123c00510450916002881a847f034409f91a4847b186426b85730f7508de4068540846b2554a98908b0bda27da0b3c60d02ce56b210bc3d90c0a560a0f5c60d03d50806a8081e983c207a478741ed826e33820f5c3fb005907a62158f00824318144e989fc81433e6c9308f86808b06e40db8045081e048405090da83330fec7fb92d8814f186c20583e5100e029c0cc80ca83b30e340f441b1a806508c485418b8316414a0c3c8a911fe254c20c89f50fa2556a067c711203a135c06794210afe140a0c2c407035a3ff47fc8339113d0606178839521b105be1ec92871fea571a0b2c1e104621f0498d94ef260104de3dc806a8227062cab440cd82ca05b42d740bb8b7604da052c0ad0dce26a2039c5672a65019e26d891280871f0c3f340058176001402185bb0862033403389b700e61f741f8935b25e223e420f8795145626441c385c50b9a2a2c53485670c3e0ac4300818708ce07ac7d7816f074901ce05d8005153e019c4db80430b76029454587a70b8a18444c8841f265a04cc1e183c107da0fa49a78a5321ee27fc51592e500e61e344b28a7912aa1faa052c0bb000a019c4db80cd008616ec30f811327ee294caa389910b9a0e3453495470c3e4fdc2b39291014a4dc411f8583074a437c7dd406781760014021861500ce26440c08a9f265a294c10093550519060605d800505a2019e06680bb000a010c2dd85c51516159c0338a5303022a7c47c8a2b2a3654cc4544181817600140338a53008617345348615019a10bc10094390519019e00280bb02f60f8c0c08067153d060600280bb07c6010c2e68a690b8a2a2c066843111f228ac81590c902b254b42348091147605c40c240cd8176001406681b11515033600280bb030226dc0668a9f042e0b420d8c0050176033454f82b71456159c0c089b707e21f7402185bb26ee432420f89910b9a29a40d889671132432c30e846109ba43f495d80270f4205c44bd8a3a836302ec0028043019a) (ReplayFast.packedGroup 6 0x3d520ecc05f06a506c608081b8819b2b748348b3681171bbc3798ade80bf00a4171805e80e7019c031405f80be1f743018029019a16ec2b3808b02de10149f9861d00e61e842d78517297105be2e585c715cd022e295852f0b962c82039c5bb0c1a18b447f8073012a1bec5ca85c91571019e3ee90cb09ba0ea4235846d0116019a066c05f0c0600a4aa480cd0a5214ac2978c7705622e52066c6030c1a18ac48088d500521f748d990cb2056134c05684ef0dce1e642be81011e95017e0b4805e80c73fe47fe861d26c2533c031940c810f183431688ff1ffa18749b095bd299e018e2fd806280bf00a4aa48549010e017c29780cd0b7606c40b740878a9200a4aa48461010e14bc06685bb053a06c606881b1080a101c5b541b18b76172c18c40cd8a5e18342a495490c0618ac47f8ff903b22dac2028316810f021c01440958b962aaa043c60d0a92180c31688ff03b2552421582dd20560d2407a80fd074e0d42042c4051555017e2a48f5480530d2c00b82bd010e02541fd80cd00be14a404285cb0c1a0c740d88605068e432c54184dd071a4eac66d8329115222ac7fe8ff910fe22441468631235a1ffc06980d502821a643d1871f0e4e0a849ae835702b2009c82d8029282232cc138824704ee311c41c8253051602c40f3930086530394ab28328810b2cac0428b1c86970af40668087012a183487f831c857b033415e432387ae0f64623428d83860c720b4c54f02d10136026836c829f174c0a741978ba6065a0efc3eb03bd0186030828c812b137c04a416d8b4a05b214bc38f072100061918000808f011c14b40418b16010219fc7df0a490826206820886770fe4490428d8d420a32159c37b141503b6638853118fd0336159805f0c3a14a431183f10ace03b41d4881321aa16949ad92f10e2e03342be80c511850ce658e853116510cce39280ea86332ae4307833e82df51a41a586ad0f3d025604a80870b96180c0d84163871a183c279409580be14bc295861d010e14a404a816302de2b9c55883f70c1e05a459183d9030e159ca0b85bb2b5905be02f8529010e02540b783fb0c1a43fc55d83d92b5a061c2dd8ff9015105be02f852b0a5e02541598163964243fc55c40958c06017c29580870a52058c10f860d01ce02549ff8b2302de2c1204ac46107f6187407394690a3e0c6438f84dd0182418404a85bb0eb2133a0b1c05f0a5e039c9ff8b0d010e29340b142838c0a0a0a194ccb307c2311a18ecab316ca55745cf83f705050c5630283d9056900b61eb802c85070f6401641c78ece3ca2043c05f0a52021c0e38315063a319c5c38b1319d2172430781ad19f2100c523861d2ab2162c9b2862b0506034406a80d3120204fc0a089552676326407595a50e3e1e8c9ae852309a613748aa856b0aca009c0148276863b0c5402f81c7010e14ac18e8b848177183c4b2885b1202503499094cf276a18ac3d0871f027e034405d431d8a562c4467889fd12022554834933b185a0f8464b41c7810e556418a81c70ace174c87e87a121fe1d845b04315810e0af6311880f0671076620381d8810f021c159c05f0a5205a61f883a902d203b61f8935d01da0542158c40520c24d9438f80d102a1042e2e5810a83b3118430e8ffd1ff2070c0e080d1027e51a483c871f291616e20e3d0ff155d042e9b2906101a20eca075c5cb20c102761f5809d0fe5021e02f80eb010e2e1c67b853121fe33a2043c05f010e03ac295852f0c0633bc5c68c6d0806172c9d5828326ca332409f80d1017903ae30f852901d633dc2988ce901ce11841a594690a3e1ab415940eb8c3e14a4295852f0c0633bc073846127fe0d2ca34851f19921ab428a85bb26e5021e589852f1631017e02f810b010e03ac1a381c703b20fe4307862d121622cc07282b102b6316a158c60f0c5a242c45983f907c2056c2118c0e84331bbca9841d9868e2d945b683fb0c1a0f6431682b112162d2c459841907120b4c59d41c795e228145554087810e076408540878216017c5748603010e0adc570410b80be183463386030c5a24044aa810b18de0ac46028c6f26760f84629410b8fba017c0758b61080e183463386030c5a23fc7fe81c1027e4fcc3d090490e3e0c9406891810c9e11b486583a901161374033c09b0579017e03381d900ce03ac306805f0c0655645c384030b9618bc47f8ffd1ff24ed496c87ff01a233dc38f854f02a1017e30686230c5a23fc7fe805f08060c940e080d1027e042c407904927e61c7c15187a10c9e46040e3854f04323e820e3c461002e11b4311880f0c1a18b44808955081e1044158933b07e6071c78e82d32029042e02f84030c1a18b447f8ffd038204fc19280d1021641249f9871f05461e848c0854f1e2a0866170921482d31cc4091808b0e9e1e620a8c3a90fba1484150846b0651042e02f84030c1a18b447f8ffd038204fc311881327e61e841e4862307de0c5406281bb073215f49b340bd88c215241b1405f81d618340338b87080a1bec5c6805f171e0ac416d8b5080bf03ac30687dd20921c7c2e583c70c5a240c42a854f26ba0adc5b78387017a0e6415084dd1186017c05f8026817b04fc0b4818d02b202f2033c10b07ee03ac0a880670c060d3415b8af904325432033c0eb02160544307862d142e242c459956500ce2b7c37d82db166d)) (q (ReplayFast.packedGroup 6 0x533c618813f0de6543c17b40ed971a248c67e402581465524306801b004a03b4a0a88ff1ffa019429786030df6183400d82cb18be41bc5b340ed8c060a5420080ed0b821ebc9fa40ed8c062e8c8e495b4808f41a4625402580360094165804681571e9c3e3404785ba1834a0a8905105614bc30186fb05ae011c4918b4b02a20d22023c60d282a240446a88ff1ff23ff429786030df62d9c50a8c09276a5034a6786f32b92016c3d0813f0282321c28e902b008e315c05684ef09da135406c8841048a07942208f030a9231ca012c2d70596180c00d80ab205602b407685c1124600945b540ed8c1a2e8c5478c4b190a47240d6840704c25694aaf95110c5641843d0813f0282051406989010e4e1ca428e887f196e0f6ca97827b0efa0b42055c60d0c06188c38c80ab0b82248c3159035051902ae6258d290dee279a054d03f18b9028e167801b05c6172c054860301561834315890112aa23fc7fc928901460a2407640a38f72028a076d27d266a085a055d373266a3312054c60300360b8c30685cb0c56241443d890112aa224443f88ff1ff202a45c48c692a22503499080d10e3e0a8c2a7852123960b6c618906919fe0fc41708bdd071e059464d813d20b651b43ce93de8153248ca4b8b6080cb1ee403240a3a6e60194aa48cc4804b1e9cad2401b836202a400d80ed056e2be401280131566028c58986232a3622a47fc80ab25ba2c1a076c01b01522cac1a680a31626010e1ec83fb0c1a56b40ad818711563fe44aa8043235902a601280130146009431180a9036206ea054c0ed003606c430683fb03f60c8c0fc82831a462e7c29880a883f303b41fd83f481db009400980a300362e1c051801b03f630bc0d88cf701da09c467c41f7871a0f5c31940ed93fa40d415f40218f0a0082031c6f31a09006e012903f0035008e1c383db0045006e031801b004a028c0768ab90a5e2abc1fd860d0c0618b448588b329aa0b0455440ed81da183455786030c5a242c45983fb0586535455440ed8a5603b455841d9812201ea031c1b1003600940fb88ff1ff24c8438f80630a5614bc0858b2080c707ec00d81b103ee23fc0518623102607647aa80630a0e0e620ecc1f7121622cc3078603084e26e40ec41f78c1e180c012862d282a18ac294852b0b762c8407481f883b3101c30780250c5a4fcc480890b12aa22cc160842703ee2b7a078c40d215d00b61eb8b4c803700b4078801b0146172c30181b1171a14bc0b4c60d0c4d03c6078802d8036028c0128623005a05a40dd413baa4a230a016c603058218341fd802d05062d72078c9010036028c078873912aa0094311813b03762e3a09dd06907a103c600d80a3004a0b3c5c640c5827604ac078401b8c06183c00d81b103b2183c47f8ffd20de0a5448588b31202255430180c507f208644dc80e503f630ac15b8c10818b06c40ec860f11fe3ff483782950a5e241441580a3004a031461086f3257e0b1c5e640c58146076495c860f0c0603120ecc1b101460764138c0250c4606ee1608420813b4bc4222809c81573fe47fe83f10fba103416094cf276a4c84a068813058e04fc068871f0f424bc49ad83650d0a0834155904b0e2e0bd437081590156026c0dd41d98362028c0ec88ff0c4620540128ffd299e04fc7fc93210e3e50343d093b501a20d9410682c7081a06ec09e819083770d5c0ac81bb20b60f0c18940c591fe24041388ffd12aa416c83780c5042d09c647f89011ffa25548378ccb204e323a0fdc2c100490766307860300350706163819083630b3c012419187563cbc0b7c43d070643b20a8c6f3257d042e07481fa81db03a439a81fa81470b2c012408787fa4ca202fc377049900a6202950480434dcc99d8b7f00422dca012c05f00520a2caa4802516ca021c1a390ff00ce03b40b780630f01021e02f80292a9200945b2828b21fe03b404380a300ce3202051d54916ca43fc076860f18fe572416b8c06804b00a4aa4828b00be183408585ed01462e74aae8ab30b961d7415b83e524fa06e44b2896712d62dcc5aa80ad10fe20a446c838704c20f6c01292f32b6e09ec3a0954a81470a2c02f80a316521d7487f896b163a0ce4ad440a382161814145805f0052028c3ae872512d63fec42f88d9027e051c9da80d12b6e14a429880a90c3a159c87f806702a216e41af8ccc8147181430e8d230ace1f741f2927d037246cc948937700ce172c1d490c9016a046c65880632756028c013838710a633640718171032216e403e835500f5042e20280292a920a2c02f810b173a0ccc559410b8516017c0858b290eba1bec4b585290672217c46c81c082170a2c02f8029021610141998d230b960f940d882b0821700a4145805f080a0ccc20285cb26e627f49fa955f19b224043d0813f12aa147499d8cb0815343fc686405f853a0764297805f00520a2c0548c8d15de41a4aa4895d16d623644fe40a985160a740ec852f0a5614a402f860300521014aa4810b0c1a180c1ef90690dee254c4aa82c51ff202ec2dd80a91729070630784030386070431580d1027e09c214ec1d90a5e00a414e828b05ae303214ec28b03b214bc29585290c0600a4202954924fa0a72085cd17166e042c5d5429d987e2b740858b5a851b2eac8348b5a85170b8c01442718b7653ca0ecc02905c600a40ec83e30362) (ReplayFast.packedGroup 6 0x3fe49629325165d005606c801515a62b941f8902b011e2abc02283b9000e1ee40809190811f2c4c37986152436440429685dd1621005606c801515d20fdc56b83d72aca22a44438ff904c21c9419b92c5264600645838b252a262aca00ac0d9002a2b3481580b501da2aa450e808f07021b9ca368ace81db0fc4022821f15a2010456c408f8e4a287430a8ffb07160e041ba93f1027e2af45678ad10a5a04d456a808f0416038c9e7401581b20f5c379902b015a27b41fd854d083622a44578ff910564b14a1a8aeb002a2b9a06cc0d915a64a145578407205602d40568b130de603a42a680ed23222c54962896512d225ac43f882b10be50d4a678b11027e03c457a813508ca08340ec40f181860b1c56140ed8772503400389690f7220ac00a94351621036618280d915ae2acc1fd89b911523ff47fc94cf258a503409f82511649036618283f10fba40ac1fd80d915521bcca6a88a9115e15347fc882b258a50d455a8015156103661fd80d929aa546c20e9463159e0dd455e818115a103661fd80ad053622a44558ffd1ff221fca6793b5258a4c84a06813f00b6034438f87210e461e843d187a901da1bcca7f827f03aa097c13180d91082093c0f181e7058e2b040788abe81db2b4456c950f0a9a042c55e86d515aa1b142968f4c81d71fcc81e86850e2e1b7c18140cd9f8e3f842488eb6811718540cc4055880a03e200ec055003a202a02ac01d164e2cd459986ef29f20b5c02a401d80aa022c16b801d15ae2ca437883df206205740568ab30c2a434c1658ae8803b015416b801d019a254c7fe8ff902ba2ae4a679589281a04fc1288b2e803b022c16b87190dde371481891b307c6057405682cb01d60f7c834895312b63ff47fc888325e62aac9da958925a24c840688aeb15c61c7c2a691010b3e10249ae801d02a503ae5548acd0c2a55341ee80aba5222b3a045cb2b166e02ac16b871901162cdc1658af10e4a3da486a903105ba478c21591c301fa43cc56540ab85ae2cdc595871901163dba035c3f7120d01560358055165649f438c808b015501560358055162649f4377871901550156035805524fa2b5c38c86f1015720347b7406b96522c6459b83fb0c0e49f44838adc80432cb49428aea8007008403580030c460bfa010c021081603b4001402180d6008401280eb05ba052c4b3896b1052217c27b8b41071e02aa0a5c75d059651945b240eba8ca2e72010c00307ca009400d92b905ba310c5f7838f252208046564003804a183400d8021000617a43028d1d0b824cd40fb400380420094035801b01d6071447f8ff92512052c001829519b6044c6614003804a071448588b311fe3fe42e081510eba000c67c8c810ff2507c44e87a117ea08246594003804a0714480895502a20afc0898003185d054667b80431a45052eaa4802081d7347468d954919e6062c81f8c7a80430094035860d003600842f486052aba348c68e814909ee17047fd885d1ffa1c7c392903311fe32042cb862f08ae14a407485208043009403580eb12462e745cf802102262e1a010c923004a071448089550b820082075c01b004a01ac5cc840701d503e639292fc81d7346c0fd8cf301d60b2c3928c7a81530ffc3d5906480d705440548025003603e4035940925220b8c2e0802519321e9c1c382170f4e17a42f389431ff2239ca4b81cd0b3101ae99a806a8153054407c801b004a05942e080a9038607ac0b1946527de052c5bf41eba8ca569c5b941c3a8ca2e1a0b2c5e717324eac2038cd502c632b40fc889d06fe0f5445488ab115e53ac7fe8ff910f6070c3fe82cf18f6058c16d8c43112221fc65683f1054605941708bee82a3006c01280f90c0a34740a881eb19f107de66d80a3a512052c05141ebab4e4a44659415181f2181401285e902a255245cf41518036009468e85c10292101c3d3906481f307dc10c815103ee03e410c8025003607ac1eb9571188503e610c80250036054407c8cac8433009400d821903f2071447f8ff925120b8c0b18cc2839b07346334219804a006c0fc81c5120620a4012801b03f217041718c990f4e0e1c10bc7d70f0a0dc20fbc1f7004a006c0a881fb808634720fbd29103ed00865cf87a700420b220fcc2e319e507de00d802503ee071447f8ff903f23264a4b82cd18a907e6012801b03ee071447f8ff9051e525c67c82cd190107de3068d1d195a07962e581f283bf55cc47c40478432011a0e2c60b127106c629795ca82c70bc409e905b29a60e540ef4025804a180c0a8927d004a006c0b186030362180c0fb82af29ea1fe20b1c0250036180c0d886032aca4cd45ab94f502c506c645888d90d8105462e087a70ff103e61ea81ea80070fb400140ed8fba4ddc07c9344815320144fc40a38f5e4b82012c0a30c06006c306802502a203b40d8852f038a170431388ff1ff21d7494480a8838b0c04297875d0e4a25a441581c524fa30c20d8c29519fa1c349488c9e81db183430180ed0a5e06c42e089230c4e2df4a4f88fe83632e2431b8cc482a30094051801b266a183430180ed0a5e05442e089230c4e23fc4828ff910561d745b082c116a21bcc0d8413b87b60e0c0f080c304fa02b41dd813a83634afc0adc2c716790546297860d0c062e2420395bd282a1bec19290490f4223fc4828c6901a21c7c7fe882b0582)))) (q (q (q (ReplayFast.packedGroup 6 0xe1ca7293231ff631244b3896912d604fc414882b10be4ed406880bd187a1b0c2e687db0f0a07543fb8c450dce00d200ac1bb059601ec0108b6903760b743928b45017200545c040b985e20e4ca22407b837600845b48b7700f64bd45cd407b87b61c9413086f3205602b4140887f126a1d1416e9544804306ec16581bb00f604ec0b884070fba00849d5861518c25194130872501723372010c0212756185466b8c610de6519413087250dae01b466e8ffb0a520344236813f06b505c697a800a827706ec165807b0fba04ec0eb81710e4a3fec9f18ee883af2bf4585888915d905c6630952d18b104ee0dd81d70376002c03d82dd00964eac14b8c93204a2f5203dc1bb00f60bc41c982dd288901ee0dd82cb037640ac05a92f500164d1402582dd013604ec0b8807b18b22efc1c381e880f704ec30a840704c21c94991806d12d2034444582a703fa4d1481580b50136019c07e807a827704eca328c8282771c949918ffb12ca052443f8891196a346409d8bf683af10ac37141bb813a075c1f887dd084206ec48441d797162c5ca328cfa82534a7c4b4409d825202749a38d1e83ab4ff49f18c4882ff2ddc5168cb4814b4f5c052827a82db4fe40738545078205fa05cc06d01a2135c30e94d702d9009e06f80e3004e02e422984fe82db18742a2893f21d605b423681d482130e0408441d581724612094c09d07e204a4aaa8c4483830e343d6412987e2555409441bb8c3a0702094c3d7025202741fd81bb17364cd466b837302ca501468c88a90026275c63e41bb813a0fec1eb8129082618544dc8199115231f47fe93fd037634620e0c0c709ae151432b412987e2104caaa813882170984ab293ad27ad027620984df027205ec04e812928ae042c67181c1174d042e20984df027205ec0949457013a042c6138b590383204c3d4935b043e4d143dc8a711f75042e20988130de60f5c26f813902520274978935b088a1a143bf87170dbe4d6c209817b28ae042c10f93450afa29c47dd8fb10b8a0752085c3fb082e22bc415943511523fe45c08b9302ca4bfc5d0810b16d104a604e81c102524cd45d341c1813a4cd45ac41298826137c09c838d0de6027420e88af105650d4209881302724bc49ad86850e2e1b7c3709335172650241e68ba0803b0f5c00e409d8826137c09c809d29ca104c40984df027205ec04e945703820f5c51688f9084232d204ec41310260704094841309be04e40eb809d28ca06ec624409d83ae104c40981c107f2137c09c94d511523ff49fe81bb081a32d41f582f10139075e2098813038223e4045cc5918360f5c045409da24602720eac7a919b907060ea841309be04e417c881302f6104c0e0404b87e24bdc025413b8de604ea0eac41309be04e432e84df082607542108c8283ab0f5426f84130842022c69241cd8f72529400341c59d262dda0e1cf0309ca3e120d5c3d906d208d49ac416383c23e0a09cc16324fa04e20d1c3fb19162ffc65e93231fea0bca0c2c15f034506063928015802a4bfa0b2c3fb2a85058e7f7800a82af146c08241538bc206aa0a8c607259d052e0468026827350fca7d413587aa423c455895526223144a828ce481b3098406c412991f232ea084c38b179503e60ea81d7113d011630b87dd01f201140654085880e021207cc8070c7d03c607992c481d71bdc075906881db157c120861b27f2132c073933507821cbc0db80bf016a043c06094cb0eb61482075d42912b5036603c80d5a63a254a055c37525fe25b445989691116259c44c87a9211e0ec41d782a9047e0d0201ac52d0d861d0a00ed2f3275a06ca00ac9691116259c44c81568017005400e92a5002a0b6c00a82cf001500861f491db025205640dc400b803a00542af803500162c4c57483fb20a622a47fc92c523222c92005c015003a00d42af800b0c0e02ac5728acd07b21bdc1fd87e912a6257c7fc88b3258a571c010937115c502ae05580d523222b6206ac041266a2b42055c06b080a41a44a98ff9217a4b1458a937109960ee4133400b8c0e002c5728acd07f6241a005c60700162b4c55489310155002e1ef86f704c201ac4be8aaf035a100c834895312b63ff47fc8185113e220ca6793b5258a0a0408480d501a602bc0054035803a00542af80d9006a2c6c56f8af12aca22a499a84cb1ff242f458794970f52099c59840d9803a00542af80d925ae2c6c56f8af115762c041fc83d70c2a106c4548ff907d2525c3ff91db03722cc438f8139025202d49ae802681b3157c96b8b1b2b4e4644598401d803a0b8c00a406b8c0e01aa047d21501a20c1a00ecb27002a0b3c06c8b1715da0fdc047801d05122c2c020821f1659007655b801d01b30b6c56d4091a0320c4200ecb1715da0fdc00e808f966a01ce3038906803b2bb458b956511523fe40399497165900560479549002a2adc00a8b33011e007481580b5015a2c9c95c8adb01220b2c5764091880e1854379826126461c94869921b00da25a47fd83db0a5a0344445813f15fa2c7c153813503fa02449e7408f802a007404788132572007406c83f10c42039c075408f802a023c00e40d9820240aa047cab7162e023c56d8b33162e0b0457682d328a22872047c3f929aa22a47fc807329b9005600e930f0029011628485a0802b007493e801515ba2c641fd95651152) (ReplayFast.packedGroup 6 0x32bc62c8cbb07be0154834406b802a09bca1f871903c2202c7c940598436477c74a86e31df610ac0bf4029802a09bca1f8719043604e4408817b01123edc1d080291f26078465e8caf193a05e402bc6072b0d00a610d927b1df6477c7798feb1d8605f41138efd069e3eaa008c2db05c20b8c16780110052005409693351dcd00a616782e305b600540148c1b00d630ca014c011037a0b3c17082e305b6005401480f71dce02240e2800a8053004499a801505b60b8c167806f06fa0f6c31988ab12aa015c1fb88a9112a221c0f082e1002201640388cd703fe0ba40b28029010e0cf40508d191bce1c7c09f877106b101c61ed801500de0df431988ab12aa015c8348ce51b6200a202cc01506ce03dc037805900d7302c1fb807080b30d9c00a80f700de05d431988ab12aa21fc0f08057297e02b499a934f0741015e645906918f9004616782e105c60b6c00a80570eda1d8c77d801117fe2ecc5e58bf1168a2efc156812d07ba41a437b81ad04c2254c98e8f9280230b6c17080571df61d643b1876d0ede004416782e3002a0164044807d0016087403580fd236e023482b95bb1f423e7476784e104f23112035c075227652d202cc0f71f0e01bc0f083fb00e1015e16782e105c60b6c00a805717fe2ecc5e58bf1168a2efc156809d0259015e17182db00b2015c60d837d1865015e17182e100b2005416d82cf00ae054202cc05905c20b6c8ef8011059e0b8c00a80f700de01ac7804059859e0b8417182db002a01640418bff17662f2c5f88b45177e0ab404ec3dd20d206b406c408380fa08ac114880f1d8101f609d837d197a306c657812718b1016600882cf05c20b8c16d801501ee04b4037806b00b21dc40ed8e951f0d016600882db05c20b3c00a82e301ee04b4037806b00b23a5440781da80d70fec00a81e100e1016617082cf1d12485439c8f871f063a2c781809d1f021d9c735805901ea3b340e1879a80af07841ed837d19ea31ac6818b8b080a098437b81ad261209f417e888328cd00461b382cf05c20b8c16d801501ee04b403783fb00e20b6c17182e1059e0044081801506ce03dc096806f07f605d420b88af10f6477c03e81e11e0608cc40783ab012e068403584951f1900461b382cf05c20b8c16d8739002a004435d876f0eda1d8c3ac8efb01ee04b403783fb02ea105c45588af10fe21ec1d18331075605ec03881e11e063a4411881fd00ae12042468f8b22623e22038cc5104ae311202bc1e11f263a447ca8f7f0376015c34e88dd11c6402c41b8207010600aca5f4011859e0b8417182db00e200440618101269e0eaa061c01506ce03dc096806f07f605d420b88ab10fe22a47fc9215101e0eac3b982b92afe01ac75e85d5020a02b40cf80c3258a3122061c18d018501be61981e10275004603882cf05c20b8c16d806f21ca43c42a78010827730cc09d8cf480230054407801082a706240a9401180221dcc0ab806a80df005416d82e305c20b3c1b3880f00dd06ee00a81e11e0614f4272818c82af055c2664071859e0b8416d80150ea61da47cb81bb242a085403885208377005416d82e1260a1d9c1b382cf05c601ba061d2f301863162037c06f025b2ffc5d98bdf17e204b45df417f82fe06ec112822f1d3106ee7d382231d7d02e605c81bb045208ac75f41bb9d3e08b47d940b99f0a3e3c1178e8e816f02e405b418d87b6078437b8d03031a322a0cfcc4519ea0c8c63e81e1031b06cc9d694be831306241a280cc8313122424a84971d5105fe7d98e9f044e3e620b8ccbd0dde32ea0b6ceb71ef6120c7564153ab363ad205ccbff17e21bbc5fe4089817202245ef406b9a2a30f463a8d0900d633b20a8cc9d021203da04ec09d1e0504ee6358d03024f098403c40f7997a306c6578c59025a3272072ccbd07b205fa05ec2d305c21c6205cc3830712327205bcbff17be2f2c5f88bbf07ee0f641bf8150813b3e0c0cf8f8081231f0c0c6403187aa02440724015a57200540ef8fef006101b617a8127109100c600a82e3002a0b3c0188c33193a01b45ef81e118d609841ed801506e24d148158785023602b4440408986fe2f2a018c06d002a0fc41d594510e720dc49a2902b2aaa15fc08080fd00163c7c7918e79006212348d381c7285d01b61708015802a01b404e8d010172022405b82cb073e338c5fe8379191207fc0e682111e21022600a809d1a0202dc03680bd0112338c3d48bfd16660ddc0a381c9049901b604e80151a0202e41c980b700d902e600a8cbb016e2ff41c2953f013a340405c83e525f23c041cd8ce3039a50649598ba6817b0b2c64440b9802a2ccc65d8387016e005404e8d010dc654fc215804b1e0102de00a809d05ba3402044d549174d01ee04b815280db0bc4a22402184c201b4068921b21a614a49a640158042552400a4021a8de0054010807b283207349b7839b01ee02da03dc021002a05ec0b6813880430054aa48020806b0e3c362800e804300544099335066900567f7801516b2008404e8c3307ca2b6c3ee94e505961024178839324f2250c56d94651892302c39293231ff625ac09f885f0c3a147443a93b50f421ecc3d880d1017a30f436185cd050e1f643c2838f03060cb41958bb303e2062411d80891d76136c2b94021813a30cc56d82cb1836302c3928407013a30cc1f287dd28ca)) (q (ReplayFast.packedGroup 6 0x3ac0ce41a383420fec07841a196e61e9c2df87f4833f2e94ad38b7a833b0b3c5b3412d825a2e7a0cdcc1d0226307a091c3f125e21c04091418d87f60ad20aac6a71e0d009e2a2802680db0554036418596f21d74041413992ca216c48081390c5505f606986990e4e0b420b8c0d30e521c9c0b2c2ed05a1055e51a8c4082a304fc19d414fa81e1fa20a6c3d50331052ead38ba282773ff47fc813984ea533a09bc11909ca042a02cd46100b104d60f094be825b2eac09686f302023fa2096cbab0a5e2e7a093c2d525110466ab293ad010d042667f80a91995041e306862b121622cca604105895e148207fc3f9014903de297906681e714bcac2406580ca04da058cfdf0161037613480dd09b103a62408fdc80cb162c03240e78ce61b6c9c086f8815350940a68ffd11fe4a6ca4e85e90c4a02a2013c4d7004d0396298921a8127024c0a540df80062c9206cc72514c503560018b148107020c16b80d48107037c62980e50105035606f80d501b2035406f8c0300b22d7c0728c5b26aa262462a40e59fde0352071c69b2939037e09880d5a5222b8402c8b5f28ca315c9488ae100b22d7c1df8002814314c45b140758c06029202cc05900ea028409880d518a503669968c5281ab5064749808881430164050409d95fe00946584059aa9201649488075193e035404e927d18250276202809d01fe326206ad29100ea016464f875d12ca255457a800301aa328415f8ff318250356948807515ea4d1c001405983265524948807515ea016400140c3814a2bea05ec64d04d902de2df9392814b1e9c21b4017a7c6005c045c53f029e237a03ad291011602dc62a860300ea551c052407580ea315a05bc0ff014b022c050d29115c201a4001408b83264a4420980690036000c57c8afb0116525c050896d05124ae4459819d03662b3a050ccb3004a2c0204ec60d0e4a1bcc98b408b8c1a0f64aa68aff266a2bcc16d928901e62b3a044c7b90526001a043c3d7297d020e0b38c5a80eb01d4a4e407d82ce2c0203ac8ff1ff22882038c5bf2b59018629893fa80af1e343eb8943128a239c4aa92e880ab4d3c0998184809f0f8ca8040298126066c08c401180220b8c00a880b0dc50046030805700aa32746198011058e2f7c01480151a024c0c6814011802200a402a8c9d1716005468183dd186631ac68081ad0806013c17280c700e2038c06f823880e31514082825528f10156030807100aa0b4c084405580e201540088075058e02249aa8afc80eb01545bb8029011632ea038c07500ab0e040308015005201546958ba900e20b0416981a280e3005402a8c5107aa2ea4014801100e2322c1638bff03c2204450193e3266e349a038c015143a34aa02ac05500c301a400840558052004402a82d3058e0182027c2610de2013c17d88a524bd018603e807100c101f60638b5926aa2b6c18d865d189101c6a27953680c30f54a27841b1156313c644826100e1015602a80579fe6004202ac02905ca0fec1ea8011083622a4455889100aa018402b953880c33fe4a9f8ba70f1a4b449aa830d19c60eac173840d24f1015602a801080af004401482e5018e005402b840d0a8a03a4040907b2346433c38a91430a4209ac15d942b28e1015e008802905ca031c1fd83d5083622ac4aa88a91ff23ff414d801510221514074808120f6468c37390cf0e2a1f9429086d90f22453ca67940d00c23c7202ac08906fa0152014c057266a0b840148c9d021201d600a8011018e4d5418d80e515f9015e16d802918360b3c62c8261002a05e464e82e100223b9c64980570c66059406888a9196a292419b40598aae039c310833f26be1d4c083845125dd00a616780110aae0b8416d84df002a00a46198a5118d6340c5ef81e1010209841ed87390dce1d4c3b3930504fa3e5444187270e52256c02c4029859e004417082db002a05d41fd80291766042403a404fa6120bf40274075977e098400a8bff0c6622ac038c23500d71b9c0404029802a0b6c0ba82cf00220df431988ab10fe00a46288c8b03c20984052402987f60044014808080b31b9c98287e51e061e2c3c8853911c2096202bc261193a0fdc5e58ee7192606cc0ff82a480ab4d54564404fa1ce09f2014c6e72025004600a80110052013c16b82cb05ba2ecc5ff8bcb17e22efc5fe83db2a9a1854aa48b44809f004400a8055197a32bc64e860702e2013a02ac015002204e4014805505820b1ca1f8bb317fe2f7c5f8808907b6015a02ac0150022204409c8029016e0b4c05e943f1cb601541bf8c3319ea31ac681813b07b641a4130840501a9015600a943f00aa31146908cf5064631f41fd863304c208d44554055802a50fc02a80591a56340c64583fb266a04d202cc015287e01541ee860700d61fa44a9895f116618cc6198c6b1a02275c663405580aa0162014c011002a00a403882d70596314460d8c451816313c1ee954d0c2a55245ac40718436004400a8139011201c465e8caf193a0f6430381712b0d01c610d801102720224014801500e20b04a1f8c51188a30cc1ee805680e3004410d806fa4fa0b92035c3dd0c0e1fa44a9895f1ff222cc3198c6b1a025224a8f40599a56340c5d48a1d191501561ee86070fd2254c4af8ff9116618cc6358d0126462e2a014c011002a09bc38c943f00520b2c02c806b197a) (ReplayFast.packedGroup 6 0x1ed4636853118c901d600d8017080e020c43280a5018e31a4a1583d506fe31cc2e480da8077009c0148af1003600a405280c715ca0b64577801b0052135c067839928562b345758ae7137216f45124027804e4a4401d80750c0a248c3f1840300360294040807128fe005c3738179029e326a03ac02700764a4430289230c1e048400d80a5018e020400b942b0dce039c64d407187ba181400d80a5018e020400b942b0dce0b140e585c919d500ee948803b00b201d41ee807080eb00a494880a500e901c600d85450c0a00a405280810dce1fa44aa940f01762c5201dc7e30c1e00ec038801b0052029400b80d5162901c61ee8605003602fc4aa92bd010100ee014803b014a2bd2013d291004e006c06382d901be029402c80710806183c0d6947f1352005c62681750dce2a5465c810b06fe0ceca759515035e07740a2817081bf016400d80290166038a038c0b301c1009e013929101be01c400d80c70c1e26a400b942b0dce039c1ea80e50332033c69440e7996e329429893f081cb100c30781ad07aa22741bf819911560ceca759515151e312c0a281410e521c9c069810b02ca54ba038c0a52522006c32e930702923ff47fd88a90e4a559403880cf1839037e00d80c7014a183c014935301be188c461857f295d009e307801b004e005c00d80c7014a33f44d4942b0dce0394675402781ce006c06380a50c1e4a44491930702921ed42e085e910ba3fec29490330e3e1c942cb807108ae230c290812b004d039e00d80c7014a100c307802916321c944d4942b0dce2c4429886d681c7537c59840e1a9be33fa06fcb37029a00ea06acb2f029a2bea061c6050c1a079205fc60f027102de7f98002807b00f4073406b90be25ac962403b803600a41fb8b0100d600ea052d2f500350216878927b036901c6682865d197d01961ea8a2c80b3019404280590036029497a929100e251945b740a58036019404280592522519404ec0c729be2dea02cc01b00b2021600d92f505f20194311807d101e021204bd5a728ca2e3a042c02905c2064203ed3470035019617180292522019403acaf500fa0b6400d4065803600a4ad3828f05b22c6a031c0690037018c1658075005202fc03a80650052006c07187a70dda16fc0e792990a52115c0688007122e148203ac2e300c700a40328003080e01d401492910036000c0318af92b4e2c92031c065080e00a4948801b0006180c03180c30c060194014801b00060f5404281b1165d02161ea860300ca101c3078085027617aa042c60310d1018e1678065080e00a4948860f0006018c06a808515d22be40a68b28810b00a405f929100ca180c0428343013a0f54877813b0c8d0216301802900ca183c001808315de0f5407b406380ca101c014800300c601d65898075012d018e032840700524a440d6801b000602145758afb00c6262c1ea86032b960b6c56c956504c204dc4548ffd1ff2227c31893b5235a4c8417682eb00b605f2042c0292522000c04295a715f1021603280290036000c301819d05b602dc948819d159d019606f82cb005201940018ab30c06006c55a80850149037e014806500064a445568aaf0036569c55a40d596262b941a18b18817f006c0018aeb165e0d0c03140b7ab4e2b62032c0290036000c99a8064811f3ff47fc8039276a023c99040a181422daa054d50d20224cea014d0470051028e3d78126812f006c06a408d87ee0a9a03dc6110145018e00d80de80ab16ec0c4402589be0092001c17b000500a69968028809307841c28f8680431c9401040298052012402a85bf0b8e30c407f8c2c80ab00a4948804918263fbc61b933b12ba23640c98b510c1e4d5461786030c55012601493552522188c02a81331fde06d405f808d0092018c03d80b680931c6440a80491edd02362df85c719e603fc6744055a6aa04cc0da80bf00aa018e07f832080ab4a440c9935500523fbc04b9559026606d4031862b120225548348b8f19420424036815f02b202340d280550bc20e746788be321e214ac36381e11e1e05547814097aab22e1c64c8cf90c1e07ca03dc097026606d42f0807b034a057c17083a280c7182c3078b8880931bdc031402981c201249aa92911fde03cc0148603252205d430780a911622364316862b0a5616ec075815681530cbc014d29102ea0fe43078c1f030e3ff409981b50c6204fc0148c19015216fc608831500da0d9c0ac808d00a903ce60b8a35188d03ae04b813300f606941b3815081c301249aa819316aa180c9488b4d01d62d5c7f78b5d01e61e341da8b5301c2046c04b85db203e2d3a07fc13326c600a40da844f016a0442079c19300924a445a68b5d2676257446c935516aa180c29585c702d103ae024819326aa2d543019291169a16fc7f78b5d0f4e1fd2014c1330baa159c20f81b5034e06941e180b5011a00a206dc60d0319012606d9355026617549b181b5009202d419081110405036e0c9860d07ae4d5494881331fde06d407583f901e6067c0218133036a3fbc65c81ed070201b40af82b502b216ec06d40f383264d547f78133036a03ac94880ff0c0a180cad38cb281d702b4948955d01d604b407940ebaaba03aa096d55d0c46203c94887191ede04b437b81a0833f181416f419d87ae5594877813b115103ce5cc80f3174503ae0cf81a31732))) (q (q (ReplayFast.packedGroup 6 0x3a2030c16d1ef6126c2428fd6807700ec18f87070795015e9489101002100ee18f803b091a11d4758403b9d5212047e04029a522022467b8029001601f402b813f29562e740a48d1b0ba201f40448cf700ae04fc014800b29562e740a48d1b0076348c30b80ca807700a40058057011233dc03e813f29562e740a48d1b002a1e341c38615080e00ec0308d0a807700a4005808919ee01f409f94ab173a052468d84070075015e0448cf7002a028403e88071a4600a4005838700ae4c9468d40a181422e7403e94cf10be25acac492831a350286044954919ed022603e80890052002c03185d11a350226880807c805300a4098801480530be40144063811249f41c68063268a046c0e08b5b07ae4cda031c38d0b8a51945d583fb0c221e9c986878d00c501ae1fc806b2b29022699a829506e6430c1d7933680f70fec9a14071870e015a031d291002901862e682512619010e030808900860fdc99a80630156333cad392911921018e992806080874cd403095490a9a1ce4265813f011210143928193162246446608ceb220253842dd8967206620a4386807b0086166c2b0909505661f8c00780a30cd642dc49e879280c3018481f806280c3000c03a9335012e0ff4aa4809324fa018413086f1035601b409889dd01060584038409d82ee186c0ca812f07cd022e36186c517cd02269929285266a022202bc6110f4e171402b4059871a4cda01dc5d70a8e00ea022d291002100f601e8c0d0dee31fa01ec6f10dde301a00ac08b00b22de400a8cbf008200f464f40418826005465f808b00b22de40228aff008232dc04e85cd032e32a2020c08b00b22de400a8cbf00820c3c64a409da6e217441934015808a2bfc045805916f2057464f838d07b2005499b8cb6802b022c94187e3011601645bc815d1019000e00180148017000c00540978006334204ac0031a1d024e0018cec8117000c65d408380062c7a040c00317d101f60018d1e80eb000c68a407180063422036c003194d018e0018c7480c3000c61e40598006011457f8cbb0a9a519402c405fa69e04cc03685df016a057c04981a480b3464465b404580064aac65d403d814e52ac022941a807718540b540278006340c01e80270ba233fa013c0031a0600ec5c780270087186c2a6886c804f000c01d8b8f004e2c6c681928518de1e9ca4b896709964cd444c813f1996017c1708be28077010c682803b28ca2c6a021c04300ab1ce4406404380064a9c681403d80064404681403b8006340c2af803a804f000c0138d028077177c83b4037901a4b8a014d2ab0023000c00840278abe186c95740258de62e1a00dc15300aa006c066848d1f99006e24c957480270dbc14f400d8522250c4a28ff911224bb43fe40038036172c01b801b00060294013800d2522188c03e8013059e4cd44088029058e0dcc1c48bc28027009403e8037001a4a440098b7902262dea009c03707f601f4006801b2522000c009803b0c0a535445480171ffa565465c4013802601f401b800d2522066a01dc03707ae041a01bc0a5001a006c9488003006e0294006801b252201f465086050c1a009c315890112aa02dc60982bf059e327a01bc5c10b92326c0458c96801b0034012c2cf004d003600d8003002e003400d889d116223641fd80270006104c1bf862300fa204401480c7004a01c4a158bab174a01845cb4029a66a4cfc79782c726f9009601382cf003600341bf83d526fe22a47fc860f25ca1e84a75871f004e0fe4a8a80d1067604fc20992910c46204c209817b03223cbca8783a4801b02940064013816e006a006c00d0186006a006c0270036000c00694610036004c0068003012e02cc67f4013804e006c001800d05861ce4948817b004a0fc438494c700961c3c3ca80c90b964d142be82851e0a3d6401e8f5a801b006c00180270052004c00680290036000c00b8b892a5a3312009d347002633fa006c029003605ec0128003004e188c40985cb001a005c67f400d818e0374198829b02464d6c97888c30d22083c3c2857f0afa031404d80511f9e3b440068eed013e00dc05882068053006c001870d00524d1c6654029a66a006c38685c1252205ec0128003004e0a6c3118813012e4d6c97893eb02460fc402587850d22083c06e80c71212026c2be857f00a23b447c6800d1f9e00dc33d886e803701f401480a52522006c580816715e9006e0528043003600a401d83fb0152005c598403b814a006c014803a808700a414795a7163500ee00b8b14804f018c013803b0c1a00a45558083003602940638b6107f622741bf88b111b2010c16c8b6d012a0c52021c0291556006c00b942b16ce02849fd403b804e4a4400d80a500862dbc01d818b16f2016400b8b7480770294948802700862dbc01d801b013a0a640c2404380761014021807187ba006c04080710dce17041624043804e006c00b804300b20b645d240438c1a010c1ea81990036005c0a540438036020437380c728560294202860d171e2e1416c8b8d0a624aa201dc029004e4a44556803b157618140528043155d00ee306801b0052029416c8aaf029a2ae2013c027007602ec3028074817700a40528ae502262bbc014805915d6005c00d403b8036005c01d802701060294063942b0176321c6348c7329be22742e48a25190902ee04180590cba) (ReplayFast.packedGroup 6 0xb2c9539101084a10ac00080b90daa425c0824055818a49f417182dd25ea02a402080292a92000c02a805b07be5324979405b90fa220c7fc895b20d24c8c5a04055818a49f417182dd25ea02a401495490006011459c80d903ea019a01fc03f0352002a020d2f5018a00a4aa4800305c60b74022927d00822d245fa80a90c2a486c0fa805a809f1bcc06c404185c60104022842b084a10a416e82cb0372000407a80fd02021d5490a861906d500fe7958e8303063bda014c02905c64bd402282dd018a3004020842b007e002c81880fd220217741c786d500da015474e4001816a46cc16e82cb24fa013c8f180bd000100fe955804480530b8c01f92f50052000c13086f720d2256c44183df29920a0201fc00324fa0b8c022840505ba2ed497a854d2322312c88085dd0bbe01b4005803d871e003a001c2cb008a010440382e30006323493e8c0d0a9a4644642954916d6101c078807c80070b2c0228041100e00f400192ab15e1000e0228041100e0b2c01e954916da101c16e8bc10d8a0b8c01a8c870c2e46442e889bf02061b5400180551d7500f6aa482dd059649f401e8b3b16964c0c9488b5e807b011402084290372040407e80f505960b8c93e92f5007a201c38c842b05ba440401f8bad0d8a298c38f8521242a49a40bf403f808a010421481b9020203d416582e324fa4bd401e95490856109416e803f177a4c0c9488c54807f0f7c303906914aa254c4ad871f1ff220ac290940d00fe11843d0803f00ee0a4a021c4570085020e362838f0f4e00d42e283b70fb20a04442894c81031bcc0fa807f80b6019c3a5407587ae28b2039c08b00da2fe2001c5cd000501b6363800280cf1b0c001406382f605ba030c1250139017e0e882d0808f181c023401b80361344001405b8a5a000a02cc3f910ad015603f80028087133c03080028077133401d8002800f1e643c28006802f0dfc0a3897b0122164a006c6110f4e17149864007870e17143d386110019000e00192f5000e010c5c28003002e33aca3293551621005e00b80028087001c00180ef012500ce4f1878d128d00460c980ec8007000c0038033002233bc674804524fa30b481492d719e203c404a40338022001c00182cf19dd000e008927d05c630fcaa48b950006342a008d2910022016402f92910066016c834951d24fa3052019c9532522017c02a9549236600cc02c873900862dc493e91010f1a1c642be8f6a80873fe47fe9589299e4ed49919321281a4b4409f80d10e3e1e84021405f80aa55240198b971a1a49f40018c4080b74a448418ca280ab4a9c02a8033800e4a9c4038ce90e7202cc0198b8480b301649538807000e33a4379927d1859016693e80a70dde1bc461c4043816e025a011c3fb022d001e003804500461ce42098619254e15344069347255e002a011c04500be4d149a3932524fa001c02183fb082604f401183d729aa016445488ab1722341c7fe805a80bf01040038739079d01069538044800f001c02080450abe4644058805f05c22f9a02fc0b10f4e0b849a08bec8083001c01bd2d70089001e022854d008a00dc68b80071642018c9854007808a4ab468880072b4e0e5c0204037808a104c3f1803707b21f8c02284131642203402c92eb1a2100ce001930f0066017c17c927d0045017e001805e806700cc02fd27d25223052019c5d10ace185ca0b88a90b160cbc04a4023985a3054ad38c3a800700cc02f88ab080e000c03a906912b2224c01194d50125008e001929123664cb416e806d014a046c0418023010100ce02f885b299e04fc4b28615080e4a4405580670dee03c41ef906900e61ff44ad87a1110600cc67582cb206231cc05692f280cf22ac42d896500ce32ac68b951b254a33c2055c7e300ce02aa02fc4df12aa41a402f8ffd115202bc9488fef0016030ca3280bb00050316987800281870f5c807937e815f21fc9488cab07b6546c67880c5206202b416e813517d9017e4aa906909be101c02d80af1a2e01d42af91911a26001c9fe805f001502be02d80aba99e04fc30a800325ae4a447f7801516420e1c1ed84f71a22185c2e8803301961e8403d8cee80b72554834805b000601d202dc95520d2019c4b480c712da22ccab2888b0de6137c20380c304c2036415386c500b633c416e80aa80b7074c9da80d30de6533c02d887f09be4a447f7800b290605048828871048a02bc97983db261e325a063c06712da22ccab284df0e4a0114061c0c3018b31e41658cf081873fbc005946501774c3c04ad32519d5019ea67813f276a0344203932326425034962871f0f421ea404b80b700ea02540339180816f00cc63983650a9a564a058c38b0436104c1fd80bb1a2602541ec841911523fe405b8b9125a202c404b927d2522017c65280bf810a0eac81240bb87f64b144b688b328c502de99a800680e70fe403940b3808633ba03bd21506c20d7403b811502e502c693e8c3a812f025c00391910a9a025a051c3fb0145001e3dc80070f4e4ac2050c14305d604742b1810c811310140948800803f185400f407da5ea00a2030c061011201f40508eae81571b0c99740a9815202acadc8bf481571bc43778bb0815300a45da86f71801029e68686f318810296036878d00e9028e1eb825a8143022423f8eba8113018403e849508fa3ac203ec499092e)) (q (ReplayFast.packedGroup 6 0x30641bf83f9082a22a40bd80010abe0b841678c090756004c0478c24800b003c0068011008a4a440078019000e000c93e841d115222ac4aa80050e7200245ba8cb9008e1b346564009800a003c20e88ab12aa004400c8007000600244f18ba4801301140049555267e0f1411e4009801e00141fc927d0e72004438c8019000e0004004880d1a3a1bcc7b74009aa6e003a002d27d001e0114948801102ea00640038003000a2dd465c80a3004632b2002c0190006003c00383fb2522002c0bd800124fa001400480bf168500160d6800f083a22ac44888a91ff23ff493e9291002205d4005861500f6533c99080f90282051434c8015002e404c36d86f5000a227c17681ee800b0eec1318273061a001418540178032001c64382cf1a51005630a807b083a22a47fc93210d323ff4a678145028206b407c95af115621fc13081dd01a61c9c176805f010e4f5c05681b5023600c43388253048e00ac3e1805880234a440078019000e002c0bd8003000249f401b902b268a02b405a800d0136014400b8c4b174600541eb861500f656bc008833b29d61e8c3d28bf902820b1c642811901a61c9c02f4017a68a40ac05a809b2522003c00687970032001c005800324fa005c5ab8c1907aa185400f807b143a0ceca758c250f42302409f871f0611005e00b80452522003c00c800307f60034a0288af10560f5c9a3800b010200a200bd345205602d404d9291006e003c006811b01fa02b49a387970032001c005817b0006000493e8011002e00245a14017801e006400383fb001a50144568855115e20ac4558891115222547fc8ffd07ae002c0bd8001002e006c163861500f6533c9919611027e31ec10586f3279e01fa00dc06f07562f4c10680388023086c0f083ab1d89003e003927d00320004618800b02f601140078cfd05c20b3c0268bdd18d233cc1308011004e01e40f09291193500465ee8c3103be200c64d83ab0fe20122007c0450c32001c00c800300022e2493e8c310e724a9c00789bf101a0b1c9a38c6900ce013c679400f800e00640008bdd008a186493e8c31001605ec94892a7137e326c04283ab234201cc0124009a4fa0064003800316ae086c17082c7174600245b3400d871a002a003c007001a0b84005800324fa011496b824900d62d745a483d714b500360059465000e0b3c170800b000600040228b61167a101402b85dd00da00f2003c00b0b8a00440a4802d00360e1c1ed800d003a40ac9a280ad0236101c962800f000e25944b386e710fe2154819827f031e247c2cd401d8016006c008802d006605240008071004d003600d800b002200b4000801d268e40ac9a280ad023600841638387006605240d685c5080e00d4962800d001e01040174021a68a046c81580ad268e002c1c38033029206b42e28001080e008463392c5001a003c379802f92ca259c4b587890d7a21fc05089f710aa217c13f826304ca063c0df805300bd00869a2811b205603f41ed800b0c2600843738006803b00b400d800b002200cc02285c50002009c40c80670ab61774965401b8016004401680330c264a4402280010036018c1638c5304c24a9c40680010016018c1638c5306ce005493e93472056012c00e80fd0d761f24392825d03fa022200dc02f252200540058011005a00cc000803b004e002c0198001008a101c01a800f01e22f1400d8c9880774a4400a800b002200b4019861300024d1c815803b015a434c0418c53058e2f12017c0012522002c008802d0066287c00a81490c2617141d883ad07a655540db81b90076046c05687a7006a4b14006800f178a25944b389690cd60b1c43f8855206620ac629827f031e1664392802f0be2158401f808880670e3403a402d80224a44005800124fa00b40358c12805b0044005800124fa0e1c0328c35001600441c38065029201142e2800124fa00b461b902b020203f43d38407281a003c4b386bb00ce40cc2ee80430b3500b6005814900e10046948800b000649f4008838d2b4e00b499b4011800600043d3929116de49f45a88b8d0016171402a803300224d1c01340558006000493e8b5107b6002c2e286110f4e00cc013902b015a434c041815b16c1002e0058001008a0154026823680ab4d1c005404d89ae011430c85550a821d9c3ad93ed01ea148a020cbe10de62f6a01dc0150de63262012c38502c5007600a8c531826013c64c400b808a4aac005401196a200945c6400380d2007400884cb008a000c85e8241000249f4406933526ee0fc4815934501fa02d4030810f0182532c01d40118022011200ec24300890066020804c80130f5c130872507ee501445488ab1ff2221c4eb887f0ff64b6400c808d0d4217bc02e81d3040a211443888730efa210c06b8009013e0bbc00e827b03ce1bac127404da322011201dc04d0afa00ec9d087f680831534022403faa6a1b743a2824b0442476200dc5550d76019c2ee844d0132006a002c005023e09da014cb73145a32b2001c0450c36040407d872e800300a402080010de2016a000d2f524fa00a403b805500060b8c16e804505960f8c0dc80f501fa040439281811846102400092a7220210ac01f90971d124854a5386e5215100fe290803f242a441c744407780520104377805b808a0f8c0dc810101fa03d402a82e3018a49f497a871905ba) (q (ReplayFast.packedGroup 1 0xc93e8045252200440ba800516ae306462683f906fe105445480011896084c3668c428003002c007927d0032001c001800516ae0114948801102ea) (ReplayFast.packedGroup 0 0x3c00c80070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31239 : (runProg 6 (evenMask 217) (s31239,get4 s31239 0) p31239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 (R Z3237 u61 61) 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z957,Z4352,Z957,Z957⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5413,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6504,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩⟩,⟨⟨(R Z162 u8 8),Z3530,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1119 u24 24),Z4608,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,Z5557,Z1825,Z1825⟩,⟨(R u113 Z2551 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3759,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1316,Z4989,Z1316,Z1316⟩,⟨(R Z1974 u110 110),Z5743,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2768,(R (R Z7400 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z569,Z4080,Z569,Z569⟩,⟨(R u60 Z1426 60),Z5253,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6184,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u113 Z2933 113),Z7513,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z4426,Z993,Z993⟩,⟨(R u88 Z1637 88),Z5443,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1166,Z4704,Z1166,Z1166⟩,⟨Z1845,Z5606,Z1845,Z1845⟩,⟨(R u49 Z2590 49),(R Z6838 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3803,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1349,Z5017,Z1349,Z1349⟩,⟨(R u103 Z2026 103),Z5809,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u63 Z2789 63),(R (R Z7435 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z611,Z4199,Z611,Z611⟩,⟨Z1460,Z5298,Z1460,Z1460⟩,⟨Z2219,Z6260,Z2219,Z2219⟩,⟨Z2999,(R Z7611 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z4507,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1725,Z5471,Z1725,Z1725⟩,⟨(R (R Z2487 u80 80) u110 110),Z6632,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u72 Z285 72),Z3641,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4940,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1861,Z5653,Z1861,Z1861⟩,⟨(R u60 Z2642 60),(R Z6873 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,⟨Z1383,Z5199,Z1383,Z1383⟩,⟨(R u103 Z2058 103),Z6000,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2852,(R (R Z7454 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),Z4247,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5338,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2249,(R (R Z6324 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u60 Z3054 60),Z7735,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5527,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6696,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3691,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z4966,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1936,Z5696,Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,⟨Z1410,Z5224,Z1410,Z1410⟩,⟨(R u45 Z2095 45),Z6076,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2878,(R (R Z7474 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z894,Z4295,Z894,Z894⟩,⟨(R u93 Z1527 93),Z5369,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2283 106),Z6392,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7797,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z4363,Z967,Z967⟩,⟨(R u93 Z1580 93),Z5425,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩⟩,⟨⟨(R Z166 u8 8),Z3538,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1125 88),Z4616,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1829,Z5577,Z1829,Z1829⟩,⟨(R u113 Z2555 113),Z6793,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3763,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1327,Z4996,Z1327,Z1327⟩,⟨(R u103 Z2007 103),Z5756,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2774,(R (R Z7406 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z580,Z4088,Z580,Z580⟩,⟨Z1430,Z5262,Z1430,Z1430⟩,⟨(R (R u106 Z2188 106) u110 110),Z6204,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z2950 60),(R Z7530 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z35,Z35⟩,⟨Z1003,Z4447,Z1003,Z1003⟩,⟨(R u88 Z1647 88),Z5450,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2457 u16 16),Z6584,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1172 u24 24),Z4922,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1849,Z5613,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3818,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1354,Z5025,Z1354,Z1354⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨(R u63 Z2805 63),(R (R Z7439 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4212,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1464 u124 124),Z5305,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7622 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1026 88),Z4518,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1736 u42 42),Z5494,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2505 49),Z6648,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3647,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u88 Z1234 88),Z4947,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1865,Z5659,Z1865,Z1865⟩,⟨Z2651,(R (R Z6944 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨Z1389,Z5206,Z1389,Z1389⟩,⟨(R u103 (R u72 Z2063 72) 103),Z6016,(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4266,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z5346,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,(R (R Z6336 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u60 Z3061 60),Z7743,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3718,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1255 29),Z4970,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5708,Z1945,Z1945⟩,⟨Z2736,Z7122,Z2736,Z2736⟩⟩,⟨⟨Z554,Z3884,Z554,Z554⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6096,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u88 Z2882 88),(R (R Z7479 u16 16) u80 80),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z904,Z4306,Z904,Z904⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5377,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2298 45),Z6408,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7811 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3314 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4379,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5431,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6536,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u72 Z174 72),Z3564,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1135 88),Z4679,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨Z2575,(R Z6805 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),Z3769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5002,Z1333,Z1333⟩,⟨(R u103 Z2011 103),Z5775,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2780,(R (R Z7412 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R Z591 u16 16),Z4103,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1434,Z5271,Z1434,Z1434⟩,⟨Z2199,Z6220,Z2199,Z2199⟩,⟨Z2964,(R Z7556 u64 64),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),Z4470,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6600 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3618,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u88 Z1180 88),Z4927,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,Z5621,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6850,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z497 78),Z3825,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1360,Z5045,Z1360,Z1360⟩,⟨Z2047,Z5964,Z2047,Z2047⟩,⟨(R u103 Z2819 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u78 Z714 78),Z4220,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1470 29),Z5318,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R (R Z6305 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3041,(R Z7717 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3430,Z88,Z88⟩,⟨Z1030,Z4533,Z1030,Z1030⟩,⟨(R u106 Z1755 106),Z5501,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3660,Z300,Z300⟩,⟨(R u88 Z1238 88),Z4954,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1870,Z5667,Z1870,Z1870⟩,⟨Z2677,(R Z7021 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z536,Z3868,Z536,Z536⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2068,Z6032,Z2068,Z2068⟩,⟨Z2869,(R (R Z7464 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4276,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5354,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u106 Z2269 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3068 60),(R Z7758 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z4584,Z1101,Z1101⟩,⟨Z1815,Z5542,Z1815,Z1815⟩,⟨(R u49 Z2527 49),Z6766,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z4977,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z5715,Z1949,Z1949⟩,⟨Z2749,(R (R Z7200 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,⟨Z1418,Z5237,Z1418,Z1418⟩,⟨(R u106 Z2164 106),Z6128,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u88 Z2886 88),(R (R Z7483 u16 16) u80 80),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z924,Z4326,Z924,Z924⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5385,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2306 45),Z6428,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z4406,Z988,Z988⟩,⟨(R (R Z1629 u16 16) u64 64),Z5437,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6552,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3575,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1146,Z4694,Z1146,Z1146⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6813,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3793,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1344,Z5008,Z1344,Z1344⟩,⟨(R u103 Z2021 103),Z5802,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2784,(R (R Z7419 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z601,Z4115,Z601,Z601⟩,⟨Z1444,Z5279,Z1444,Z1444⟩,⟨Z2212,(R (R Z6236 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u106 Z2989 106),Z7583,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z4491,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,Z6616,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z277 72),Z3633,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1193,Z4933,Z1193,Z1193⟩,⟨Z1857,Z5641,Z1857,Z1857⟩,⟨Z2626,(R Z6862 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z502 78),Z3830,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1376,Z5193,Z1376,Z1376⟩,⟨(R (R Z2054 u8 8) u39 39),Z5980,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2840,(R (R Z7449 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4236,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1475 29),Z5329,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,(R (R Z6313 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7731 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1034 88),Z4539,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1786 u39 39),Z5516,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3677,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1242 88),Z4960,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z1906 109),Z5676,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R (R Z7074 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z543,Z3876,Z543,Z543⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨Z2073,Z6060,Z2073,Z2073⟩,⟨(R u88 Z2873 88),(R (R Z7469 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4290,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5363,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,Z6368,Z2275,Z2275⟩,⟨(R (R u60 Z3077 60) u64 64),Z7771,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3739,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1307,Z4982,Z1307,Z1307⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨Z2755,(R (R Z7305 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z563,Z4071,Z563,Z563⟩,⟨(R u60 Z1422 60),Z5243,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2176 106),(R Z6168 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2902 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z933,Z4336,Z933,Z933⟩,⟨(R u29 Z1556 29),Z5404,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3304,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z959,Z4354,Z959,Z959⟩,⟨(R u29 Z1567 29),Z5418,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),Z6508,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3531,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1121 u24 24),Z4613,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1826,Z5572,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3760,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1321,Z4991,Z1321,Z1321⟩,⟨(R Z1975 u110 110),Z5745,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2771,(R (R Z7403 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z573,Z4083,Z573,Z573⟩,⟨Z1427,Z5254,Z1427,Z1427⟩,⟨(R (R u106 Z2184 106) u110 110),Z6192,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2942,Z7516,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z4427,Z997,Z997⟩,⟨Z1639,Z5445,Z1639,Z1639⟩,⟨Z2435,Z6572,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z1846,Z5608,Z1846,Z1846⟩,⟨(R u49 Z2591 49),Z6839,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3810,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1350,Z5019,Z1350,Z1350⟩,⟨(R u103 Z2027 103),Z5812,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 Z2792 63),(R (R Z7436 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4200,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1461 u124 124),Z5299,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2220,Z6264,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7615,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4515,Z1023,Z1023⟩,⟨(R Z1733 u42 42),Z5475,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2490 49),Z6636,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3642,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 Z1231 88),Z4941,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1862,Z5654,Z1862,Z1862⟩,⟨(R u60 Z2645 60),(R Z6877 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z516,Z3858,Z516,Z516⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨(R u103 Z2059 103),Z6004,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2861 u64 64),(R (R Z7455 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4254,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),Z5340,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2250 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3055 60),(R Z7740 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z4556,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1797 103),Z5528,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),Z6704,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3696,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z4967,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1937,Z5698,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,⟨Z1411,Z5225,Z1411,Z1411⟩,⟨(R u45 Z2096 45),Z6080,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u88 Z2879 88),(R (R Z7475 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z896,Z4296,Z896,Z896⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5371,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2286,Z6396,Z2286,Z2286⟩,⟨Z3158,(R Z7802 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3311 u124 124) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4364,Z970,Z970⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3540,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1132 88),Z4675,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1830,Z5579,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3764,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨(R u103 Z2008 103),Z5757,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2775,(R (R Z7407 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z585,Z4097,Z585,Z585⟩,⟨(R u60 Z1431 60),Z5263,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2189,Z6208,Z2189,Z2189⟩,⟨Z2953,(R Z7538 u64 64),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3335,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,Z4451,Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z5452,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6588,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u77 77),Z3615,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u88 Z1175 88),Z4923,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6847 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3820,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1355,Z5027,Z1355,Z1355⟩,⟨Z2041,Z5864,Z2041,Z2041⟩,⟨(R Z2810 u39 39),(R (R Z7440 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z617 u80 80),Z4215,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1465 u124 124),Z5308,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2225,(R (R Z6293 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3009 60),(R Z7626 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),Z4519,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1737 u42 42),Z5495,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2506 113),(R Z6652 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3649,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4950,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨Z2660,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z522,Z3863,Z522,Z522⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨(R u103 Z2064 103),Z6020,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4270,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2261 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3062 60),(R Z7747 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4575,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z5537,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6734,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3719,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1260 29),Z4973,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,Z5711,Z1946,Z1946⟩,⟨Z2738,(R Z7151 u64 64),Z2738,Z2738⟩⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,⟨Z1415,Z5231,Z1415,Z1415⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6100 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2883,(R (R Z7480 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z906,Z4308,Z906,Z906⟩,⟨(R u93 Z1533 93),Z5378,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),Z6412,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u61 61),(R Z7836 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3315 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z4386,Z984,Z984⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3566,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1137 88),Z4680,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6807,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5003,Z1335,Z1335⟩,⟨(R u103 Z2012 103),Z5777,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2781,(R (R Z7413 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,⟨Z1440,Z5272,Z1440,Z1440⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R Z2971 u42 42),(R Z7560 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z4471,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6604,Z2466,Z2466⟩⟩,⟨⟨(R Z270 u8 8),Z3619,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1181 88),Z4928,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,Z5623,Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R Z6855 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z3826,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1368,Z5047,Z1368,Z1368⟩,⟨(R Z2051 u39 39),Z5968,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2820,(R (R Z7445 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4231,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1471 29),Z5322,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,(R (R Z6308 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3045,Z7718,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z4535,Z1031,Z1031⟩,⟨(R u106 Z1756 106),Z5510,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z314,Z3671,Z314,Z314⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4955,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z539,Z3873,Z539,Z539⟩,⟨Z1396,Z5212,Z1396,Z1396⟩,⟨Z2070,Z6036,Z2070,Z2070⟩,⟨(R u88 Z2870 88),(R (R Z7466 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4277,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u106 Z2270 106),Z6352,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3072 60),(R Z7767 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z4599,Z1102,Z1102⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6770,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3733,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z4979,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z5719,Z1950,Z1950⟩,⟨Z2750,(R Z7286 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,⟨Z1419,Z5238,Z1419,Z1419⟩,⟨(R u106 Z2166 106),Z6132,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2887,(R (R Z7484 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z930,Z4327,Z930,Z930⟩,⟨Z1553,Z5386,Z1553,Z1553⟩,⟨(R (R u45 Z2312 45) u61 61),Z6432,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4415,Z989,Z989⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5438,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),Z6556,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z191,Z3578,Z191,Z191⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z6817 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1346,Z5010,Z1346,Z1346⟩,⟨(R u103 Z2022 103),Z5803,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2785,(R (R Z7421 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z605,Z4190,Z605,Z605⟩,⟨Z1445,Z5280,Z1445,Z1445⟩,⟨Z2214,Z6244,Z2214,Z2214⟩,⟨Z2990,(R Z7587 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z4495,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5467,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6620,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u78 Z281 78),Z3635,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1200,Z4935,Z1200,Z1200⟩,⟨Z1858,Z5643,Z1858,Z1858⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z3831,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1380,Z5194,Z1380,Z1380⟩,⟨(R (R Z2055 u8 8) u39 39),Z5988,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2841,(R (R Z7451 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4238,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1477 29),Z5330,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,(R (R Z6316 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R Z7732 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z4540,Z1035,Z1035⟩,⟨(R Z1787 u39 39),Z5519,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),(R Z6685 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3679,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z4961,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5678,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z3877,Z544,Z544⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨(R u72 Z2074 72),Z6064,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u88 Z2875 88),(R (R Z7470 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4291,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5364,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,Z6376,Z2277,Z2277⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7775 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z139,Z139⟩,⟨(R Z1116 u24 24),Z4604,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,Z5553,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3741,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1309,Z4985,Z1309,Z1309⟩,⟨Z1969,Z5738,Z1969,Z1969⟩,⟨Z2757,Z7323,Z2757,Z2757⟩⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,⟨(R u60 Z1423 60),Z5245,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2177 106),(R (R Z6173 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2907 49),Z7490,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z934,Z4347,Z934,Z934⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5406,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2322 109),(R Z6448 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z4356,Z960,Z960⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5420,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2332 45),Z6512,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3534,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1122 88),Z4614,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1827,Z5573,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3761,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1322,Z4992,Z1322,Z1322⟩,⟨(R Z1976 u110 110),Z5748,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2772,(R (R Z7404 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,⟨(R u60 Z1428 60),Z5258,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6196,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4428,Z998,Z998⟩,⟨(R u88 Z1641 88),Z5448,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2446,Z6576,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4715,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6840,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3813,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1351,Z5023,Z1351,Z1351⟩,⟨(R u103 Z2028 103),Z5853,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u63 Z2796 63),(R (R Z7437 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4203,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1462 u124 124),Z5301,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2222,Z6272,Z2222,Z2222⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7617 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1024,Z4516,Z1024,Z1024⟩,⟨(R Z1734 u42 42),Z5476,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2494 49),Z6640,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3644,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u88 Z1232 88),Z4942,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1863,Z5657,Z1863,Z1863⟩,⟨(R u60 Z2646 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z517,Z3859,Z517,Z517⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6008,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7457 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4258,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1488 93),Z5341,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2252 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3056 60),Z7741,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z4567,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z1798 103),Z5532,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),(R Z6708 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3706,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1249 88),Z4968,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z7084,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,⟨Z1412,Z5226,Z1412,Z1412⟩,⟨(R Z2107 u42 42),Z6084,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2880,(R (R Z7477 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z900,Z4298,Z900,Z900⟩,⟨(R u93 Z1530 93),Z5373,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2293 u124 124),(R Z6400 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7803,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3312 u124 124) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z4374,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5427,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6528,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u72 Z172 72),Z3555,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1133 88),Z4676,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1831,Z5582,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,Z3765,Z429,Z429⟩,⟨Z1329,Z4998,Z1329,Z1329⟩,⟨(R u103 Z2009 103),Z5759,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2776,(R (R Z7409 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z588 u16 16),Z4099,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1432 60),Z5264,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2197,Z6212,Z2197,Z2197⟩,⟨(R u60 Z2959 60),(R Z7551 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z4452,Z1005,Z1005⟩,⟨(R Z1655 u80 80),Z5454,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6592,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R u88 Z1177 88),Z4924,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1851,Z5619,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6848,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3821,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1356,Z5042,Z1356,Z1356⟩,⟨Z2042,Z5956,Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4216,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5313,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,(R (R Z6296 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u63 Z3012 63),Z7690,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3424,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),Z4520,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z1749 106),Z5497,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3651,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u88 Z1236 88),Z4952,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1867,Z5663,Z1867,Z1867⟩,⟨(R Z2675 u124 124),Z6948,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z531,Z3864,Z531,Z531⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6024,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2867,(R (R Z7462 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z776 u77 77),Z4274,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1495 93),Z5352,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2262 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3066 60),Z7748,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z4576,Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z5538,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z6737,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3722,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1261 29),Z4974,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨Z2747,(R Z7157 u64 64),Z2747,Z2747⟩⟩,⟨⟨Z556,Z3886,Z556,Z556⟩,⟨Z1416,Z5233,Z1416,Z1416⟩,⟨(R u109 Z2122 109),Z6116,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2884 88),(R (R Z7481 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z907,Z4314,Z907,Z907⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5380,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2301 45),Z6416,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3316 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z4397,Z985,Z985⟩,⟨(R (R Z1627 u16 16) u24 24),Z5433,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6544,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u72 Z180 72),Z3572,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1138,Z4685,Z1138,Z1138⟩,⟨Z1835,Z5594,Z1835,Z1835⟩,⟨(R u49 Z2578 49),Z6809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨(R u103 Z2015 103),Z5781,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,(R (R Z7415 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,⟨Z1441,Z5273,Z1441,Z1441⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨(R u106 Z2978 106),(R Z7563 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1016 88),Z4474,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,Z6608,Z2467,Z2467⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3620,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u88 Z1183 88),Z4931,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1855,Z5638,Z1855,Z1855⟩,⟨(R u113 Z2616 113),Z6856,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3827,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5049,Z1369,Z1369⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5972 u16 16) u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2823 103),(R (R Z7446 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4232,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1473 29),Z5323,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,(R (R Z6309 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7722 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1032 88),Z4536,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z6672 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z317,Z3672,Z317,Z317⟩,⟨(R u88 Z1240 88),Z4956,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z1880 45),Z5674,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2679 u124 124),(R (R Z7069 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z541,Z3874,Z541,Z541⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨(R u72 Z2071 72),(R (R Z6044 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2871,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4278,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),Z5358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2272 106),Z6360,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7769,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,Z4600,Z1112,Z1112⟩,⟨Z1819,Z5546,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3735,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1292 93),Z4980,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5720,Z1956,Z1956⟩,⟨Z2752,(R (R Z7298 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z561,Z4058,Z561,Z561⟩,⟨(R u60 Z1420 60),Z5241,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2170 106),Z6152,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2893,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z931,Z4332,Z931,Z931⟩,⟨(R u29 Z1554 29),Z5388,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,Z4422,Z991,Z991⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5439,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6560,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z194,Z3585,Z194,Z194⟩,⟨Z1160,Z4702,Z1160,Z1160⟩,⟨Z1839,Z5603,Z1839,Z1839⟩,⟨(R u49 Z2588 49),Z6833,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z462,Z3799,Z462,Z462⟩,⟨Z1347,Z5012,Z1347,Z1347⟩,⟨(R u103 Z2024 103),Z5805,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2786,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2786,Z2786⟩⟩,⟨⟨Z606,Z4191,Z606,Z606⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2215,Z6252,Z2215,Z2215⟩,⟨(R u106 Z2991 106),(R Z7596 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1020 88),Z4496,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6624,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u78 Z282 78),Z3637,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u88 Z1228 88),Z4937,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨(R u60 Z2633 60),(R Z6868 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z3843,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1381,Z5197,Z1381,Z1381⟩,⟨(R Z2056 u8 8),Z5992,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2843,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z724,Z4239,Z724,Z724⟩,⟨(R u29 Z1478 29),Z5331,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2247,(R (R Z6320 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3050 u124 124) u127 127),Z7733,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z4547,Z1039,Z1039⟩,⟨(R Z1788 u39 39),Z5521,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6688 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3689,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4962,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5693,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2705 u61 61),(R (R Z7077 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z545,Z3878,Z545,Z545⟩,⟨Z1408,Z5220,Z1408,Z1408⟩,⟨(R u72 Z2075 72),Z6068,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u88 Z2876 88),(R (R Z7472 u16 16) u80 80),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4292,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5367,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2279 106),Z6384,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7776,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z141,Z141⟩,⟨(R Z1117 u24 24),Z4606,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,Z5554,Z1823,Z1823⟩,⟨(R u113 Z2549 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3756,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1311,Z4986,Z1311,Z1311⟩,⟨(R Z1971 u110 110),Z5739,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2763,(R Z7391 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z567,Z4077,Z567,Z567⟩,⟨Z1424,Z5247,Z1424,Z1424⟩,⟨(R u106 Z2178 106),(R (R Z6176 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u49 Z2908 49),Z7495,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z936,Z4350,Z936,Z936⟩,⟨(R u29 Z1564 29),Z5408,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3306,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,Z4362,Z962,Z962⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5422,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2337 45),Z6516,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z165,Z3536,Z165,Z165⟩,⟨(R u88 Z1124 88),Z4615,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1828,Z5575,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,Z4993,Z1323,Z1323⟩,⟨(R u103 Z2004 103),Z5755,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2773,(R (R Z7405 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z579,Z4087,Z579,Z579⟩,⟨(R u60 Z1429 60),Z5259,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6200,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z2947 60),(R Z7521 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z4435,Z999,Z999⟩,⟨Z1645,Z5449,Z1645,Z1645⟩,⟨(R Z2456 u64 64),Z6580,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4716,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6841,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3816,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1353,Z5024,Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z5855,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 Z2802 63),(R (R Z7438 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z614 u80 80),Z4211,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1463 u124 124),Z5303,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7618,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z4517,Z1025,Z1025⟩,⟨Z1735,Z5479,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6644,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3645,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4943,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1864,Z5658,Z1864,Z1864⟩,⟨(R u60 Z2648 60),(R (R Z6942 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨Z1388,Z5204,Z1388,Z1388⟩,⟨(R u103 Z2061 103),Z6012,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4262,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5343,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2259 60),(R (R Z6333 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3060 60),Z7742,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4568,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5533,Z1799,Z1799⟩,⟨Z2522,(R Z6712 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3716,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1254,Z4969,Z1254,Z1254⟩,⟨Z1943,Z5703,Z1943,Z1943⟩,⟨Z2734,Z7089,Z2734,Z2734⟩⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6092,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u88 Z2881 88),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z901,Z4300,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2297 45),Z6405,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7807 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3313 u124 124) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z4378,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3559,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u88 Z1134 88),Z4677,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1832,Z5587,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5000,Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z5774,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2777,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z589,Z4100,Z589,Z589⟩,⟨(R u60 Z1433 60),Z5266,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2198,Z6216,Z2198,Z2198⟩,⟨(R u60 Z2961 60),Z7552,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z4463,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6596,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z266,Z3617,Z266,Z266⟩,⟨(R u88 Z1179 88),Z4926,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,Z5620,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3823,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1358,Z5043,Z1358,Z1358⟩,⟨Z2044,Z5960,Z2044,Z2044⟩,⟨Z2817,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4219,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z5317,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,(R (R Z6300 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u63 Z3018 63),(R Z7704 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z4531,Z1029,Z1029⟩,⟨(R u106 Z1753 106),Z5499,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3658,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z4953,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1869,Z5666,Z1869,Z1869⟩,⟨(R Z2676 u124 124),(R Z6970 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z533,Z3866,Z533,Z533⟩,⟨Z1394,Z5210,Z1394,Z1394⟩,⟨(R u103 (R u72 Z2066 72) 103),(R Z6028 u64 64),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2868,(R (R Z7463 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z830,Z4275,Z830,Z830⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2264 u42 42),(R (R Z6344 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u60 Z3067 60),(R Z7753 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4583,Z1095,Z1095⟩,⟨(R u103 Z1810 103),Z5540,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3724,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1278,Z4975,Z1278,Z1278⟩,⟨Z1948,Z5713,Z1948,Z1948⟩,⟨Z2748,(R (R Z7197 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,⟨(R u60 Z1417 60),Z5236,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2128 109),Z6120,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2885 88),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z920,Z4318,Z920,Z920⟩,⟨(R u93 Z1535 93),Z5384,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2305 45),Z6424,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z4404,Z986,Z986⟩,⟨(R (R Z1628 u24 24) u64 64),Z5434,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6548,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3574,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1140,Z4687,Z1140,Z1140⟩,⟨Z1836,Z5598,Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6812,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5007,Z1342,Z1342⟩,⟨(R u103 Z2016 103),Z5784,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,(R (R Z7417 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z600,Z4108,Z600,Z600⟩,⟨Z1442,Z5275,Z1442,Z1442⟩,⟨Z2211,(R Z6232 u64 64),Z2211,Z2211⟩,⟨Z2979,Z7582,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,Z4479,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2469,Z6612,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z276 72),Z3632,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u88 Z1184 88),Z4932,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1856,Z5639,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3829,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1375,Z5052,Z1375,Z1375⟩,⟨(R (R Z2053 u8 8) u39 39),Z5976,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2835 u127 127),(R (R Z7447 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4235,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1474 29),Z5325,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,(R (R Z6312 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7726 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1033 88),Z4538,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3675,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4957,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5675,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2680 u124 124),(R (R Z7072 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z542,Z3875,Z542,Z542⟩,⟨Z1404,Z5216,Z1404,Z1404⟩,⟨(R u72 Z2072 72),Z6052,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2872,(R (R Z7468 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4280,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),Z5359,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z6364,Z2273,Z2273⟩,⟨(R (R u60 Z3075 60) u64 64),Z7770,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3505,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1113,Z4602,Z1113,Z1113⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3737,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1293 93),Z4981,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1962,Z5721,Z1962,Z1962⟩,⟨Z2754,(R (R Z7303 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z562,Z4063,Z562,Z562⟩,⟨Z1421,Z5242,Z1421,Z1421⟩,⟨(R u106 Z2171 106),Z6160,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2895 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,Z4334,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5403,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z4425,Z992,Z992⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5441,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1161,Z4703,Z1161,Z1161⟩,⟨Z1842,Z5604,Z1842,Z1842⟩,⟨(R u49 Z2589 49),Z6834,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z473,Z3800,Z473,Z473⟩,⟨Z1348,Z5016,Z1348,Z1348⟩,⟨(R u103 Z2025 103),Z5807,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,(R (R Z7434 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z607,Z4195,Z607,Z607⟩,⟨Z1451,Z5283,Z1451,Z1451⟩,⟨Z2217,Z6256,Z2217,Z2217⟩,⟨(R Z2994 u124 124),Z7607,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),Z4498,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6628 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3639,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u88 Z1229 88),Z4939,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1860,Z5648,Z1860,Z1860⟩,⟨(R u60 Z2637 60),Z6869,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1382,Z5198,Z1382,Z1382⟩,⟨(R u103 Z2057 103),Z5996,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2846,(R (R Z7453 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5335,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2248 60),(R (R Z6321 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3051 u127 127),Z7734,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z4548,Z1042,Z1042⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6692,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3690,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u88 Z1245 88),Z4964,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,⟨Z1409,Z5222,Z1409,Z1409⟩,⟨(R u72 Z2076 72),Z6072,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2877,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4294,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5368,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2281 106),Z6388,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z161,Z3528,Z161,Z161⟩,⟨(R Z1118 u24 24),Z4607,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,Z5555,Z1824,Z1824⟩,⟨(R u113 Z2550 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3758,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1315,Z4987,Z1315,Z1315⟩,⟨(R Z1972 u110 110),Z5741,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2764,(R (R Z7398 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z568,Z4079,Z568,Z568⟩,⟨Z1425,Z5249,Z1425,Z1425⟩,⟨(R u106 Z2182 106),Z6180,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2921 113),(R Z7500 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z4351,Z941,Z941⟩,⟨(R u29 Z1565 29),Z5410,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),Z6500,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31239 ok31239)
