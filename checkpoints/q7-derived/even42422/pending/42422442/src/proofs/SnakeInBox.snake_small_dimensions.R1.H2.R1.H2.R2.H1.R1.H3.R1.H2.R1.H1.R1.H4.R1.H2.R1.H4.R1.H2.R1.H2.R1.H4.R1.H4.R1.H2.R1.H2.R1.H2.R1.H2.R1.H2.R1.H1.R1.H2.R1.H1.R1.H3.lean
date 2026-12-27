import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s34518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 129751768203276) (lf 57349)) (node (lf 88253503491431971867082756) (lf 11544059948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 7084333436405832597532) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 16912449612) (lf 6510338079) (lf 6510338079))) (node (node (lf 13745036271623) (lf 3424565) (lf 8560036929110215540756) (lf 13745036271623)) (node (lf 12416524425) (lf 1335372) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 7084369466302363254814) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130504671472320532) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 3359083) (lf 127556503011396) (lf 11745222791)) (node (lf 16174817453) (lf 819750793317302288) (lf 16174817453) (lf 16174817453)) (node (lf 44535388872717) (lf 783720898263105580) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399416036) (lf 1130504672680280102) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 118209782210711) (lf 819740898585133084) (lf 1153030367398641702) (lf 118209782210711)) (node (lf 135802102669479) (lf 7379481339386699038744) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 105565196386356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513980596) (lf 6124994647185017716744) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1597579) (lf 3522833) (lf 8560226075896518934540) (lf 1597579)) (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 7896071240443822080028) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 10402988040) (lf 17248821471) (lf 17248821471))) (node (node (lf 756688309476966532) (lf 3506497) (lf 90170020102166) (lf 756688309476966532)) (node (lf 1417261) (lf 16912769148) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8855446048566051340318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1130531059885998102) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 3506553) (lf 17181573200) (lf 14161207443)) (node (lf 29140480991253) (lf 1080969471201902608) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966988943) (lf 7896071249239915102252) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 1130533261190987832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1261038683667202056) (lf 783715955963707422) (lf 1153051259327840312) (lf 1261038683667202056)) (node (lf 3825655861) (lf 864774696439644184) (lf 3825655861) (lf 3825655861)) (node (lf 1761481) (lf 138550545711156) (lf 1761481) (lf 1761481)) (node (lf 7986913337) (lf 6789140484234552836104) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 127552879132686) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 12214362166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130538755527983112) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582155) (lf 3457353) (lf 7674674279463350894614) (lf 24740152582155)) (node (lf 15906218149) (lf 810733698323546128) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 7896017203845363302440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 16845946950) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537345173) (lf 13086851088) (lf 8781397866791225835556) (lf 10537345173)) (node (lf 101716973625493) (lf 16107044880) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 138550008840236) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194345) (lf 1130537660177088582) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478020865789331144716) (lf 878297596123529256) (lf 1153052359644790852) (lf 10478020865789331144716)) (node (lf 3825541145) (lf 9298239960631389061144) (lf 3825541145) (lf 3825541145)) (node (lf 778267) (lf 138550679928886) (lf 778267) (lf 778267)) (node (lf 14020088513050675347548) (lf 1153029265873731592) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1153035863346249742) (lf 2617368583)) (node (lf 11342766245) (lf 13087801408) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1130538755796418572) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3318163) (lf 108862791794726) (lf 774704907278172292)) (node (lf 12819226791) (lf 864783491727163408) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035269) (lf 8855337967672552390696) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722712141) (lf 2097307) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650327047) (lf 900827138058944536) (lf 9076689887159191650340) (lf 30238650327047)) (node (lf 30239992635415) (lf 9297870665461944008728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 1008901980485681198) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 1130537662861443182) (lf 16577896691) (lf 16577896691))) (node (node (lf 855771350710796430) (lf 819749701120606252) (lf 1153051260938453072) (lf 855771350710796430)) (node (lf 864792845495894168) (lf 6641584557038233780252) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 131954281152576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304157569248) (lf 1153052355618258952) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 17181016076) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 819750800632234030) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056383) (lf 8264925057125391384604) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 131955757547606) (lf 15101321375) (lf 15101321375))) (node (node (lf 40134926016521) (lf 3506487) (lf 7305793440084505690132) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 14362632278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 7896071241543333707806) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130531059751780372) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 3162479) (lf 17181474884) (lf 44531361898509)) (node (lf 131954281660588) (lf 1135002771930857488) (lf 131954281660588) (lf 131954281660588)) (node (lf 100344237589254090412032012) (lf 810742496027377708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 1130531060959739942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026202252887867526) (lf 89620667269148) (lf 8707908129171172032550) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 6715425574329711493144) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134471) (lf 963869282075770932) (lf 14430134471) (lf 14430134471)) (node (lf 7986798679) (lf 1153003977105915912) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3211543) (lf 1153049057351761932) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 12080930868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107757) (lf 900805692481929244) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 747682759421771784) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812294652502150) (lf 3195205) (lf 127553416003606) (lf 900812294652502150)) (node (lf 59926403915789) (lf 756688302966505488) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 131951999451166) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161895) (lf 16845668388) (lf 7584161895) (lf 7584161895))) (node (node (lf 29138736029715) (lf 3391869) (lf 135255768875116) (lf 29138736029715)) (node (lf 64325255864341) (lf 1008916274136809488) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 105564659515436) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946257) (lf 140754334187576) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416393367) (lf 864777994370547742) (lf 7674737355146901635140) (lf 12416393367)) (node (lf 31339772715033) (lf 9298023787849274884120) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843401) (lf 105565330604086) (lf 1843401) (lf 1843401)) (node (lf 1693418338862825528) (lf 7674593206973476683784) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 135249460641806) (lf 11074117765)) (node (lf 22542605918217) (lf 105558217089088) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228309039) (lf 131951865233436) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130484879725854732) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3490125) (lf 1153049058022850582) (lf 24740957921293)) (node (lf 130304812884133) (lf 85767007469584) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101424440460528091144) (lf 7379517376979811090472) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080992019110232232) (lf 16846225512) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10537312389) (lf 138546786885648) (lf 7231952429390097743908) (lf 10537312389)) (node (lf 134702322458773) (lf 6420169582758764707864) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 819750794793762862) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 1130533262801600592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85837127663780156267462668) (lf 900812295390167080) (lf 8707800060372300988486) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 6346391615862070296604) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 963875879145537600) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 1153030365385375752) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 1153003977911222292) (lf 4765048839)) (node (lf 12416524455) (lf 1080973874818842696) (lf 12416524455) (lf 12416524455)) (node (lf 12953575609) (lf 8855211861385427648542) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 1130494775464869902) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204103) (lf 3473761) (lf 17181229094) (lf 17043571204103)) (node (lf 16040452239) (lf 1080956277062172688) (lf 16040452239) (lf 16040452239)) (node (lf 128106595131529) (lf 1008898681950797864) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1130494776941264932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301523) (lf 1134996726496591896) (lf 1153049058962374692) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 7084306412609045069848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2007251) (lf 117659421818926) (lf 2007251) (lf 2007251)) (node (lf 2007157) (lf 76974940848136) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 94568939356204) (lf 1153051262549065832) (lf 8191210140077751713934)) (node (lf 499755) (lf 8264898035527627112476) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 117661166649416) (lf 6510321693) (lf 6510321693)) (node (lf 141303352131776) (lf 7674485122781442850828) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 7305649320498383061004) (lf 1335429)) (node (lf 125906229469349) (lf 963877534318641198) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056363) (lf 8264952078723155656732) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 138553498501216) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 1153030366190682132) (lf 79791760605864921497911300)) (node (lf 7181033515) (lf 15033172003) (lf 7181033515) (lf 7181033515)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 140754333892628) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851340) (lf 3342703) (lf 134153707094086) (lf 1225023080250851340)) (node (lf 3691421747) (lf 1008905279020367888) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 98967589650476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718709350) (lf 1130538757541249062) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 13745439023113) (lf 1134996726765027356) (lf 1153029269094957112) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7896017195049270280216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038103) (lf 12080218164) (lf 14967038103) (lf 14967038103)) (node (lf 135805189939383) (lf 107761266884616) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 6789077437138304417806) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 864791194952532022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 109961632350236) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 1130511267736879112) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3342661) (lf 6125057705276382412822) (lf 9597722763)) (node (lf 11068532865973856059404) (lf 83567984181264) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 774711499985092648) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 12349300792) (lf 7584161833) (lf 7584161833))) (node (node (lf 10182836929063844724740) (lf 3506557) (lf 135256305746036) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 131948912148496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999913480043151502) (lf 1008900880974053420) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1657386792662138960) (lf 1130533261996294212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 828746454143238280) (lf 963877533244899358) (lf 8560226106682844512324) (lf 828746454143238280)) (node (lf 35737953542169) (lf 963853888912982040) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159665246360) (lf 1008906378532192310) (lf 123159665246360) (lf 123159665246360)) (node (lf 2056315) (lf 8707691939896383438856) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 57727112241161) (lf 1008911876090257472) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575599) (lf 7084306415907579953182) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 16845471756) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3244369) (lf 108862657576996) (lf 42334217805837)) (node (lf 25841409253391) (lf 756691601501437968) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 100066832859176) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 16846274670) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 548880) (lf 9076626836764408348708) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7895909108658213191704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755400) (lf 100067235512366) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177937) (lf 1130533264412213352) (lf 16175177937) (lf 16175177937))) (node (node (lf 990895282651873428) (lf 1008913530189774888) (lf 1153049061244076102) (lf 990895282651873428)) (node (lf 106115288703145) (lf 711654508132024348) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 12885524544) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131196) (lf 9076734907762302648328) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 114359142055956) (lf 13355786375)) (node (lf 128105521160359) (lf 13423370312) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559293) (lf 8264925058224903012382) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 1130531059349127182) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750407) (lf 3162467) (lf 127555697705016) (lf 25840603750407)) (node (lf 11745468585) (lf 810742494416699408) (lf 11745468585) (lf 11745468585)) (node (lf 15638012041) (lf 8855401018067335692328) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 1044925283906158628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171548823) (lf 13087473688) (lf 1153056755543883812) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 8264898033328603856920) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810581) (lf 138550143057966) (lf 1810581) (lf 1810581)) (node (lf 8389566517) (lf 5534662808028219293704) (lf 8389566517) (lf 8389566517))) (node (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 516139) (lf 6420241642551826022428) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 138551887888456) (lf 1843421) (lf 1843421)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1153011673955860492) (lf 1335431)) (node (lf 8412526040113757855906) (lf 11677491246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575925) (lf 7084369465202851627036) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130480481410842632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3375425) (lf 8707908119275567382548) (lf 110512261111943)) (node (lf 15772000427) (lf 1135039060579942512) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 1134993975838081054) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 1130504671606538262) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3539313) (lf 129756331606096) (lf 1543675923)) (node (lf 12282388627) (lf 1080963973643681808) (lf 12282388627) (lf 12282388627)) (node (lf 14966988999) (lf 8264961094718503436332) (lf 14966988999) (lf 14966988999)) (node (lf 16175194347) (lf 936849887965347896) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330428896601853558792) (lf 10469531676) (lf 9076734934150581715000) (lf 10330428896601853558792)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8855446060660679245876) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 129751499767816) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483200005) (lf 3375389) (lf 91268994875406) (lf 2483200005)) (node (lf 127005875364007) (lf 1080963977066709046) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091061) (lf 1134992876326453276) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1130531058946473992) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3260743) (lf 8560027923010472411158) (lf 13624270987)) (node (lf 15906218155) (lf 711654505045000208) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874311) (lf 8264925063722461151272) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 13154607172) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537312403) (lf 94560953065488) (lf 7231871364596804927524) (lf 10537312403)) (node (lf 99517816152213) (lf 1080987063388209168) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978770662473870) (lf 8855446056262632734764) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107217) (lf 1130517868967493702) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 10603749406) (lf 1153035866970128452) (lf 1302683)) (node (lf 3825639449) (lf 9298122867041077215256) (lf 3825639449) (lf 3825639449)) (node (lf 1007709) (lf 9298167919530025418806) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 8560172030501967134728) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1153011674090078222) (lf 1543577607)) (node (lf 57728185999369) (lf 1135014321366990912) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819226783) (lf 9297915704756752678942) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1130517865075179532) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3490135) (lf 134151425392676) (lf 774704907278172292)) (node (lf 11142328850567594852366) (lf 1134993975837704208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012103) (lf 8265006128515753967656) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 16510050422) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830433718279) (lf 810737553325326360) (lf 1153029267752779812) (lf 47830433718279)) (node (lf 31339772796967) (lf 6346391613663047041048) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 105564793733166) (lf 16174948553) (lf 16174948553)) (node (lf 17248952529) (lf 140754334580840) (lf 17248952529) (lf 17248952529))) (node (node (lf 10551816850382935736334) (lf 11275624488) (lf 8707908152260916215888) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 9297870667660967264284) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056403) (lf 8855446067257749012544) (lf 2056403) (lf 2056403)) (node (lf 141304224686305) (lf 1153049057083326472) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 17181081620) (lf 11208417415)) (node (lf 15637749925) (lf 123158389325900) (lf 15637749925) (lf 15637749925)) (node (lf 565315) (lf 810734799445983262) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 10403086356) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3178857) (lf 135252279214136) (lf 10671480971)) (node (lf 16174669993) (lf 1008900880973791248) (lf 16174669993) (lf 16174669993)) (node (lf 5167996939) (lf 123156577386536) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 1130537657895387172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 774708756574732316) (lf 1153022670817132582) (lf 118208171532435)) (node (lf 105015777091751) (lf 774702703892070424) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 864790089602433076) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 81372987424776) (lf 16443662517) (lf 16443662517))) (node (node (lf 1466531) (lf 1135001672419213347) (lf 1466531) (lf 1466531)) (node (lf 94905178124558540946620442) (lf 7895981168451274506268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 1080987063388209228) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 107761535320076) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 130851279847436) (lf 90117)) (node (lf 88255274414894044227608610) (lf 11543273516) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056381) (lf 7379481341585722294300) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 8855446079352376918102) (lf 6376054815) (lf 6376054815))) (node (node (lf 13745036271621) (lf 3359031) (lf 7674674278363839266836) (lf 13745036271621)) (node (lf 15637881001) (lf 622659) (lf 15637881001) (lf 15637881001)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130511268542185492) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 3244397) (lf 129755526299716) (lf 11745353871)) (node (lf 16174817449) (lf 900815587817930768) (lf 16174817449) (lf 16174817449)) (node (lf 59928820162573) (lf 8264925065921484406828) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1130511269750145062) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6715326495144419672198) (lf 864780749122306076) (lf 8560226090190170095654) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 7895990173451506008088) (lf 100617327796375) (lf 100617327796375)) (node (lf 12617996332616565440534) (lf 8265042163909842763828) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8707800028486463782924) (lf 1335443)) (node (lf 30239724216359) (lf 107214463926324) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074909) (lf 8265006121918684200988) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 16845438984) (lf 15101305041) (lf 15101305041))) (node (node (lf 900803497552822404) (lf 3522881) (lf 101165136543766) (lf 900803497552822404)) (node (lf 24741897609229) (lf 16912449603) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736550504384708614) (lf 9298167906335885885470) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1130537656955863062) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 129757942218856) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 1135012667535654928) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730767) (lf 8265006130714777223212) (lf 16040730767) (lf 16040730767)) (node (lf 1080995317913796782) (lf 1130534360702631992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 810737553727979550) (lf 1153052358839484472) (lf 84122774184073)) (node (lf 35737953558569) (lf 7896071238244798824472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761433) (lf 7379562420672666271798) (lf 1761433) (lf 1761433)) (node (lf 7986815033) (lf 8707601867903835865096) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 129751902421006) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 8855446047466539712540) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 140747891343368) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626571) (lf 3539273) (lf 1153022669743390742) (lf 42332338626571)) (node (lf 12684992653) (lf 819740897712504848) (lf 12684992653) (lf 12684992653)) (node (lf 57729259970569) (lf 8264952085320225423400) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 13959913552) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516071190661) (lf 123151745310736) (lf 9002758795676143108132) (lf 99516071190661)) (node (lf 134702591025317) (lf 16912449552) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192781) (lf 8264952088618760306734) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 1130538759688732742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10478164980977407000588) (lf 810740302842593320) (lf 1153055658179723332) (lf 10478164980977407000588)) (node (lf 94298575369917379513745432) (lf 131951596797976) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007699) (lf 900825483691229248) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347516) (lf 7674737322161552801800) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 8707908115977032499214) (lf 4764852231)) (node (lf 101716168335525) (lf 109962102145096) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028284) (lf 774706002426953758) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 140754333827084) (lf 7852564549) (lf 7852564549))) (node (node (lf 94568470126724) (lf 3375457) (lf 114360350015526) (lf 94568470126724)) (node (lf 11745419407) (lf 900812289282998288) (lf 11745419407) (lf 11745419407)) (node (lf 114912455598217) (lf 9298059825442386935848) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 2097275) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 89620398833688) (lf 8707908128071660404772) (lf 47832447049751)) (node (lf 65424633258023) (lf 86871619387416) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215443) (lf 11677564974) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1130538762775740532) (lf 16443662515) (lf 16443662515))) (node (node (lf 999886538786652302) (lf 864785697394393132) (lf 1153056758496673872) (lf 999886538786652302)) (node (lf 864792845361676440) (lf 6715371533333206204444) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 138551351017536) (lf 1810525) (lf 1810525)) (node (lf 141304157569216) (lf 1153055654153191432) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 6125057699778824273932) (lf 1106053)) (node (lf 99517413531813) (lf 864786790262095907) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 95667980976156) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 138552827412566) (lf 1827031) (lf 1827031))) (node (node (lf 40134926082057) (lf 3522871) (lf 8560172037099036901396) (lf 40134926082057)) (node (lf 1400875) (lf 14362001475) (lf 1400875) (lf 1400875)) (node (lf 55530505183301) (lf 8265006123018195828766) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986798663) (lf 1130533258775068692) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 3211631) (lf 114362497499206) (lf 44531361898505)) (node (lf 131954281660584) (lf 11677319184) (lf 131954281660584) (lf 131954281660584)) (node (lf 100344827885064449117683724) (lf 7896017206044386557996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135039063399366828) (lf 1130533259983028262) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7896026205551489900678) (lf 107212853313564) (lf 1153049059096592422) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 7084360455804573614104) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 1008905279020564532) (lf 14430134423) (lf 14430134423)) (node (lf 7986798647) (lf 90169080578056) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3277079) (lf 1153051256375050252) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 12080144436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8389107741) (lf 8265042150715703230492) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877))) (node (node (lf 900812294652502148) (lf 3227973) (lf 129752439291926) (lf 900812294652502148)) (node (lf 11068316684945203691532) (lf 774702701744422928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 138549069316126) (lf 15503909063) (lf 15503909063)) (node (lf 7047274537) (lf 11141341222) (lf 7047274537) (lf 7047274537))) (node (node (lf 29139004465171) (lf 3416479) (lf 17181802604) (lf 29139004465171)) (node (lf 64324987297813) (lf 1080973869248479248) (lf 64324987297813) (lf 64324987297813)) (node (lf 14966907023) (lf 8265042159511796252716) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 1130512371275055172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876937) (lf 89620801486878) (lf 8560181070686570725444) (lf 10268876937)) (node (lf 3825655849) (lf 105563317338136) (lf 3825655849) (lf 3825655849)) (node (lf 1843353) (lf 900819986133090358) (lf 1843353) (lf 1843353)) (node (lf 206716105818168) (lf 8707610875103090622472) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 13221601413) (lf 3473695) (lf 17181032462) (lf 13221601413)) (node (lf 57727112241189) (lf 107215269232704) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309023) (lf 138548935098396) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 9395462156) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 3539277) (lf 91270471270436) (lf 42333143965709)) (node (lf 130303739076749) (lf 1008892084880637968) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077006856) (lf 8264961092519480180776) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1080992018976014504) (lf 15838961772) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12147990677) (lf 138546787147792) (lf 7305739405685070168100) (lf 12147990677)) (node (lf 6936804533563976614036) (lf 7084252369413516525592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 7896026214343152943150) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177961) (lf 1130537660848177232) (lf 16175177961) (lf 16175177961))) (node (node (lf 103914386137229) (lf 900827139132686376) (lf 9002947965552190685254) (lf 103914386137229)) (node (lf 106115288719529) (lf 6641539521041959993372) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 1008911876090331200) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 8560226073697495678984) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 90169885884436) (lf 9597689991)) (node (lf 11342766217) (lf 1135017070347386952) (lf 11342766217) (lf 11342766217)) (node (lf 141300197744825) (lf 9297933719155262193694) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 1130504671069667342) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226311) (lf 3490145) (lf 107764488110136) (lf 25839664226311)) (node (lf 96218744414351) (lf 1134999473395925008) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638077641) (lf 1080956277062467624) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930605) (lf 828752501791981604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615582834835) (lf 10200834072) (lf 9076861023945032040484) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 7379454317788934766616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728661) (lf 8855446057362144362542) (lf 1728661) (lf 1728661)) (node (lf 8389566579) (lf 6051162634893771505672) (lf 8389566579) (lf 8389566579))) (node (node (lf 303139) (lf 107213927055404) (lf 1153055660864077932) (lf 303139)) (node (lf 499739) (lf 8855193845887406506012) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 9298167929425630068808) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 81373255860236) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 8560027917512914272268) (lf 1597573)) (node (lf 99517413499013) (lf 1008901984982138926) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056347) (lf 8855247889082935050268) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 138554572243056) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869319544422404) (lf 3473723) (lf 8560226080294565445652) (lf 79791760605869319544422404)) (node (lf 90068884478223274941366282) (lf 15033720928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940559313576148996) (lf 963857187447865374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 10403102742) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 3408241) (lf 135253218738246) (lf 1225023080250851336)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 14027415751) (lf 7084369473998944649260) (lf 14027415751) (lf 14027415751)) (node (lf 13503521126143666995246) (lf 140754334040102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301653) (lf 1135014318951071772) (lf 7674737348549831868472) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 8264952076524132401176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 8265105214304626065460) (lf 16577650887) (lf 16577650887)) (node (lf 135805928259798) (lf 108860778528776) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 8559964868217642598414) (lf 1409392645)) (node (lf 100617059377319) (lf 864791188510081078) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980123837) (lf 963856087936237596) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130512367248523272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3162439) (lf 6789140491931134230550) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 1008889885857349648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453701) (lf 8264916056523206393896) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 12349038648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321931657363) (lf 3539325) (lf 17181868148) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 138546787221520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071971074081079438) (lf 11543347244) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1657386792527921232) (lf 1130537660042870852) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 237595) (lf 1080971123556745246) (lf 8707800059272789360708) (lf 237595)) (node (lf 4362543157) (lf 1134990677303197720) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 12214435894) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 1153022668803866632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7305649321597894688782) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1080969474624847936) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575583) (lf 7379454321087469649950) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 114360215797796) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 774706000279355408) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 7379562412976084877352) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261412394) (lf 16375832692) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47830433718291) (lf 1597456) (lf 1153022670682914852) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 864786791067549742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419314385) (lf 1130534363923857512) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 990895282651873420) (lf 1080956280485314600) (lf 1153051260267364422) (lf 990895282651873420)) (node (lf 106115288703129) (lf 7895918118056491204636) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345000124) (lf 1153035862943596552) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3506477) (lf 127553281785876) (lf 10134610055)) (node (lf 128104447402121) (lf 117660831105100) (lf 128104447402121) (lf 128104447402121)) (node (lf 17248559289) (lf 9297942726354516951070) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1130533258372415502) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 3195235) (lf 129754720993336) (lf 9961376916589078724614)) (node (lf 12953444525) (lf 819749693805658128) (lf 12953444525) (lf 12953444525)) (node (lf 8560226109437932765320) (lf 117659019165736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824881924623630630988) (lf 1130531060825522212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615582834823) (lf 734173611149213724) (lf 7674674288259443916838) (lf 100615582834823)) (node (lf 101717107957927) (lf 8855193843688383250456) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007237) (lf 7084369478396991160372) (lf 2007237) (lf 2007237)) (node (lf 7852564533) (lf 78074452492296) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 516123) (lf 6641602571436743295004) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 1008923970718318668) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 90169349013516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 7674593209172499939340) (lf 1597575)) (node (lf 8412490009117514285188) (lf 13087653934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575917) (lf 8264961085922410414108) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1130481580922486792) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 110511187370117) (lf 3408193) (lf 9003056024455457079316) (lf 110511187370117)) (node (lf 11745452171) (lf 16107462768) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 10603823134) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130511268676403222) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3252619) (lf 130855843250256) (lf 10134659219)) (node (lf 16308953267) (lf 1135007169977434128) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 9297978762848117375020) (lf 16040730823) (lf 16040730823)) (node (lf 16175194343) (lf 1130517868027969592) (lf 16175194343) (lf 16175194343))) (node (node (lf 1261021641035644936) (lf 13087506460) (lf 1153035866164822072) (lf 1261021641035644936)) (node (lf 35737953558581) (lf 8264961083723387158552) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 9298167918430513791028) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 130851011411976) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 101164599672846) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 1080971125167358006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12684992669) (lf 10469605404) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130533257969762312) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 8781388851895389683734) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 756690501989793808) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 95668786282536) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 13154345028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12147925139) (lf 100059182293008) (lf 7305658340891777351716) (lf 12147925139)) (node (lf 134702322573477) (lf 1135030259721961488) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 9298167914032467279916) (lf 1712209) (lf 1712209)) (node (lf 16175194349) (lf 1130531063107223622) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 13087522846) (lf 9076843027138708570180) (lf 1269907)) (node (lf 35737953443865) (lf 117657945423896) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 123157516910646) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 8707745983091911983112) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1153012773601722382) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 12885426211) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581121) (lf 92369580261406) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149))) (node (node (lf 85771370446980) (lf 3539287) (lf 135250937036836) (lf 85771370446980)) (node (lf 11745452199) (lf 10603446288) (lf 11745452199) (lf 11745452199)) (node (lf 13490512009) (lf 105564391079976) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 16509788278) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447000599) (lf 819744752580083736) (lf 8560181053094384680996) (lf 47832447000599)) (node (lf 31339772698647) (lf 711652309108768792) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 900815588086579246) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014928) (lf 1130534364192292972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960965571011592206) (lf 13087604776) (lf 9076843033735778336848) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 86871887822876) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 9298167925027583557696) (lf 1728667) (lf 1728667)) (node (lf 141304224686273) (lf 8781713103371979554824) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 7231862348601457147924) (lf 13355901063)) (node (lf 101716168319113) (lf 131954482479180) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 16845537300) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222795) (lf 3211625) (lf 17181376568) (lf 11745222795)) (node (lf 16174817455) (lf 1080958476085461008) (lf 16174817455) (lf 16174817455)) (node (lf 1925323) (lf 131952670539816) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 1130538757407031332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782145171) (lf 878296495806578716) (lf 7674728331454972461094) (lf 118209782145171)) (node (lf 105015777091735) (lf 7895981166252251250712) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269451923604) (lf 7896071253637961613364) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549861) (lf 8707529810309797806088) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 1351717) (lf 1351717)) (node (lf 1564861) (lf 8264916049926136627228) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1135030259721961548) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 134149814779916) (lf 155653)) (node (lf 88255274378863047984037892) (lf 13087637548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 783712102170083356) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 9298167937122211463254) (lf 15101321431) (lf 15101321431))) (node (node (lf 22541666230281) (lf 3408183) (lf 8560117993903508357140) (lf 22541666230281)) (node (lf 15637749897) (lf 1597516) (lf 15637749897) (lf 15637749897)) (node (lf 1663171) (lf 100066161770526) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1130512368053829652) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3309933) (lf 134153572876356) (lf 783713206178758790)) (node (lf 105564794618024) (lf 95662612267024) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 1130512369261789222) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7895918115861830975622) (lf 900809546141335580) (lf 8707800042780114944038) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 8264925054926368129048) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 8855337974269622157364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896983) (lf 7674521149379438624776) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1597587) (lf 3277077) (lf 9002947933666353479692) (lf 1597587)) (node (lf 30239724199943) (lf 1008905283517022260) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107765) (lf 9298023790048298139676) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 738675560167014408) (lf 17248821469) (lf 17248821469))) (node (node (lf 900812293645844612) (lf 3547567) (lf 108861718052886) (lf 900812293645844612)) (node (lf 59926403964965) (lf 16913031292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430052551) (lf 123155906297886) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 1130538756467507222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 3187075) (lf 135255500439656) (lf 1220629)) (node (lf 31339638464533) (lf 12885426192) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 8855301941074556616748) (lf 16040681671) (lf 16040681671)) (node (lf 1974385) (lf 1130537659237564472) (lf 1974385) (lf 1974385))) (node (node (lf 101715094462601) (lf 819744752982736926) (lf 1153055657374416952) (lf 101715094462601)) (node (lf 35737953558553) (lf 8265006119719660945432) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255881) (lf 7896071254737473241142) (lf 15101255881) (lf 15101255881)) (node (lf 7852597305) (lf 1153011673687425032) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 130851414065166) (lf 13221568645)) (node (lf 1384489) (lf 900825489529700416) (lf 1384489) (lf 1384489)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 140754333794312) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3391821) (lf 8707800033984021921814) (lf 24740957888523)) (node (lf 15906349229) (lf 864776894657298448) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874249) (lf 98967321215016) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 16846028880) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12147957909) (lf 123158389325840) (lf 9076545771971115532324) (lf 12147957909)) (node (lf 134702591025301) (lf 5829873772398985314328) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395921) (lf 98967723868206) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248952559) (lf 140754334302278) (lf 17248952559) (lf 17248952559))) (node (node (lf 10478164998020038606868) (lf 819747502097350696) (lf 1153056757691367492) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 138548666662936) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 8265042170506912530496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675216444) (lf 8560181037701221892104) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 1153051256509267982) (lf 2617434119)) (node (lf 92919941079177) (lf 109964249628744) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028280) (lf 7895981169550786134046) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564517) (lf 10403037198) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3408225) (lf 127554489745446) (lf 1171471)) (node (lf 16040452263) (lf 92364077334544) (lf 16040452263) (lf 16040452263)) (node (lf 15638012101) (lf 109962437656616) (lf 15638012101) (lf 15638012101)) (node (lf 59930564993069) (lf 2097403) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 84022336846697872777953286) (lf 107212584878104) (lf 8781695104366632828964) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 6641584554839210524696) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 140754334679156) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581552459926) (lf 864785690951942188) (lf 8781713156148537688168) (lf 999903581552459926)) (node (lf 516157) (lf 7379454319987958022172) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1080973869248512072) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 1153056753664835592) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 6789140486433576091660) (lf 1138821)) (node (lf 125905692598437) (lf 864786796906020910) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466523) (lf 7379508363183486566428) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9298240000213807661152) (lf 14967038111) (lf 14967038111))) (node (node (lf 79790579942186610048679940) (lf 3277113) (lf 9002893894868871446548) (lf 79790579942186610048679940)) (node (lf 3154485291) (lf 14362894422) (lf 3154485291) (lf 3154485291)) (node (lf 11953940561512800755778) (lf 9298023791147809767454) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986798631) (lf 1130537656821645332) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361882121) (lf 3244399) (lf 127556637229126) (lf 44531361882121)) (node (lf 131954281644200) (lf 900818886352863248) (lf 131954281644200) (lf 131954281644200)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 1008895937198424092) (lf 1153051258119880742) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 7379508360984463310872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038151) (lf 1080962874132234292) (lf 14967038151) (lf 14967038151)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 81373390077966) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 13087703092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 8855337961075482624028) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 828747552714588168) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3260741) (lf 135249997512726) (lf 1006739467)) (node (lf 11068532865973856059428) (lf 810731499300257808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 6715389554328785485864) (lf 14430036103) (lf 14430036103)) (node (lf 7584161893) (lf 16845684774) (lf 7584161893) (lf 7584161893))) (node (node (lf 29139004497941) (lf 3441021) (lf 135255903092846) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 13422362640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040648847) (lf 109962706092076) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 1130517868833275972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393365) (lf 86866519416862) (lf 9002902928456405270596) (lf 12416393365)) (node (lf 3825655833) (lf 8855337958876459368472) (lf 3825655833) (lf 3825655833)) (node (lf 1646745) (lf 8265042165009354391606) (lf 1646745) (lf 1646745)) (node (lf 206716105719864) (lf 1153012773199069192) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 31338833174537) (lf 963875879145439267) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 10403020812) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3178833) (lf 101166076067876) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 1134992876326060048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 8855256902879259574312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 16846258284) (lf 7449976939) (lf 7449976939))) (node (node (lf 12147925125) (lf 286736) (lf 8560118002699601379364) (lf 12147925125)) (node (lf 9002857885867424759972) (lf 7379400274593406222360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843385361) (lf 8264961095818015064110) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347153) (lf 1130538760359821392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 846763051944411276) (lf 107213658619944) (lf 9076734941847163109446) (lf 846763051944411276)) (node (lf 106115288719513) (lf 7084261378811794538524) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1080969471202000960) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 8707800026287440527368) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 101165002326036) (lf 10134560903)) (node (lf 15637749927) (lf 13423108168) (lf 15637749927) (lf 15637749927)) (node (lf 17248559295) (lf 94568603549726) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 1130511268139532302) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3514795) (lf 108863999754296) (lf 25840603766799)) (node (lf 131403384938639) (lf 11274616848) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399305) (lf 11274911784) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 1130504672546062372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301511) (lf 10939990040) (lf 9076870031144286797860) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 756688305382555672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810629) (lf 123156980039726) (lf 1810629) (lf 1810629)) (node (lf 7852679221) (lf 7674476113383164837896) (lf 7852679221) (lf 7852679221))) (node (node (lf 319523) (lf 963864884028997667) (lf 319523) (lf 319523)) (node (lf 1007677) (lf 9297915703657241051164) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 123158724870216) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 8781388846397831544844) (lf 1138823)) (node (lf 125906229502117) (lf 1080971124630487086) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150015983770) (lf 9297969746852769595420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 137997836312584) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605869320014209030) (lf 3506491) (lf 8707800032884510294036) (lf 79791760605869320014209030)) (node (lf 11745468587) (lf 15033172035) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512599404548) (lf 1008893184392658974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257863) (lf 16845553686) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 3457393) (lf 17181491270) (lf 1225023080250834952)) (node (lf 12148170899) (lf 12080021520) (lf 12148170899) (lf 12148170899)) (node (lf 16040730827) (lf 819749695282135084) (lf 16040730827) (lf 16040730827)) (node (lf 13503521126143666995246) (lf 1130511270958104632) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759301641) (lf 10469269532) (lf 1153030368606601272) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 9297969744653746339864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 8855401024664405458996) (lf 14430036119) (lf 14430036119)) (node (lf 135805928259766) (lf 114358336749576) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 1153003977508569102) (lf 2483134469)) (node (lf 127005875314855) (lf 100066497495094) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058221) (lf 1008892084881031196) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130517864806744072) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3211591) (lf 7231862349700968775702) (lf 13624254603)) (node (lf 11611234469) (lf 1134990677302771728) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 94569274638376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 16845832248) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190675) (lf 3383707) (lf 17181884534) (lf 99516071190675)) (node (lf 101716973740197) (lf 622608) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065159822) (lf 8265105209906579554348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192107241) (lf 1130538759554515012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 1134993975838007326) (lf 9002947964452679057476) (lf 253979)) (node (lf 31339638497305) (lf 10201169944) (lf 31339638497305) (lf 31339638497305)) (node (lf 761939) (lf 117659958689846) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 7305793433487435923464) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1105927) (lf 3260709) (lf 8560027918612425900046) (lf 1105927)) (node (lf 57728185999397) (lf 1135012667535654947) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 8264898036627138740254) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130504670935449612) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3408215) (lf 127554355527716) (lf 95118293049483)) (node (lf 61026049777679) (lf 810734797835190288) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399367) (lf 864783492532666408) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 16846323828) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650343447) (lf 734172511369134104) (lf 7305793448880598712356) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 9297861658262689251352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716465226405969936) (lf 7896071250339426730030) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952553) (lf 1130537662458789992) (lf 17248952553) (lf 17248952553))) (node (node (lf 8117414155484147122316) (lf 1080971124227833896) (lf 1153055658313941062) (lf 8117414155484147122316)) (node (lf 101716973658265) (lf 8264852999531353325596) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 8855401031261475225664) (lf 1826971) (lf 1826971)) (node (lf 9445872513899808129212) (lf 8707908112678497615880) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3522861) (lf 129752305074196) (lf 11208351879)) (node (lf 12416524453) (lf 123156241842252) (lf 12416524453) (lf 12416524453)) (node (lf 1153027620231151800) (lf 95668115193886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 140754333843470) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3309923) (lf 130854232637496) (lf 9961448974183116652550)) (node (lf 16174669997) (lf 864785690750451728) (lf 16174669997) (lf 16174669997)) (node (lf 1663051) (lf 8855446054063609479208) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1130533259848810532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 8707691956389057855526) (lf 118209782161559)) (node (lf 101717107957911) (lf 92369177608216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1613973) (lf 8264961099116549947444) (lf 1613973) (lf 1613973)) (node (lf 16980549875) (lf 8707502788712033533960) (lf 16980549875) (lf 16980549875))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 1007679) (lf 6715389547731715719196) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1080981565829988428) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 91268860657676) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 7674674273965792755724) (lf 1204363)) (node (lf 8412526037914533249156) (lf 819754099167117364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575901) (lf 100066027552796) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802128) (lf 1130484879457419272) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110512261111941) (lf 3440961) (lf 1153049057888632852) (lf 110512261111941)) (node (lf 15772016811) (lf 16107044931) (lf 15772016811) (lf 15772016811)) (node (lf 56630687899719) (lf 8855401012569777553438) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3424633) (lf 134154378182736) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 12214255632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 100067101294636) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 1044936279022436408) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261038683667218452) (lf 756694358199435294) (lf 8707908139066776682552) (lf 1261038683667218452)) (node (lf 31339772813353) (lf 100065759117336) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 123157382692916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 135249057988616) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 108861181181966) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980091053) (lf 8265105201110486532124) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1130534357481406472) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3342663) (lf 9076536757075279380502) (lf 1155085)) (node (lf 12684992677) (lf 774704900767711248) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 6715425583125804515368) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 16845930564) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657349) (lf 109964249595920) (lf 8560036937906308562980) (lf 86321931657349)) (node (lf 134702322573461) (lf 15033171984) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 123156845821996) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 1130533262130511942) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 774711505823563816) (lf 1153049061109858372) (lf 1269899)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 778315) (lf 9298239977124063477814) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 9002893888271801679880) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 1153022669206519822) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 12886237248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 6641602572536254922782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1130533258238197772) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567463469188) (lf 3359067) (lf 17181212708) (lf 94567463469188)) (node (lf 11745452175) (lf 774711497837576208) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147913) (lf 900812289551695912) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 16846340214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327059) (lf 864780748853870616) (lf 8781541981979301953572) (lf 30238650327059)) (node (lf 65424767508519) (lf 7895918115857467949080) (lf 65424767508519) (lf 65424767508519)) (node (lf 131956429430984) (lf 109962840309806) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986913395) (lf 1130537662727225452) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 783720904101576748) (lf 8781713142954398154832) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 6346436651858344083484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 123158187999296) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 9003074032256896827400) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 7305649324896429572116) (lf 13356032135)) (node (lf 128105521160357) (lf 138546787221571) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 9297969747952281223198) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3309929) (lf 108864805060676) (lf 96217938911367)) (node (lf 12953428137) (lf 1135001672419213328) (lf 12953428137) (lf 12953428137)) (node (lf 1663115) (lf 138549740404776) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 140754334023716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488007) (lf 783715955829489692) (lf 1153029267886997542) (lf 100615985488007)) (node (lf 135802505339063) (lf 8264916047727113371672) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1153002877594271752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078370853) (lf 1135001672419401772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 15033172044) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 114358605185036) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 135249326424076) (lf 548871)) (node (lf 88255274414891845003001860) (lf 810743601377476654) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 7895990175650529263644) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 123159664394326) (lf 1843423) (lf 1843423))) (node (node (lf 40133852274697) (lf 3424567) (lf 1153022669609173012) (lf 40133852274697)) (node (lf 128105521160329) (lf 14362001443) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 864777994974527518) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130517865612050452) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 3342701) (lf 135253084520516) (lf 9346855575561)) (node (lf 131953073684648) (lf 1008901980485435408) (lf 131953073684648) (lf 131953073684648)) (node (lf 100344827939109294114947140) (lf 7084360466799689891884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135039063399415980) (lf 1044926383417786406) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7896026205551489900690) (lf 900827138327379996) (lf 1153035864956862502) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 95667712540696) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248573974) (lf 109963242962996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896951) (lf 9076473698983914684424) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 1153035863212032012) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1008913530995081268) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094009373) (lf 105563585773596) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 1130493675550572552) (lf 17248821457) (lf 17248821457))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 114359276273686) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 702645106632753168) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 9298239963929923944478) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 11007123492) (lf 1908841) (lf 1908841))) (node (node (lf 15944596496403) (lf 3219847) (lf 17181769832) (lf 15944596496403)) (node (lf 64325255864357) (lf 109956263641104) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 9298023798844391161900) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946281) (lf 1130538758749208632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893321) (lf 864780749256523806) (lf 1153056756886061112) (lf 10268893321)) (node (lf 4362543159) (lf 8855301930079440338968) (lf 4362543159) (lf 4362543159)) (node (lf 14430052505) (lf 8265006136212335362102) (lf 14430052505) (lf 14430052505)) (node (lf 206716105818216) (lf 7305658325498614562824) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 134149948997646) (lf 10000375941)) (node (lf 31338833174565) (lf 105564055633984) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 123155772080156) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130481581190922252) (lf 1990891) (lf 1990891))) (node (node (lf 24740152582149) (lf 3457357) (lf 1153035863883120662) (lf 24740152582149)) (node (lf 15906218125) (lf 900805692213133328) (lf 15906218125) (lf 15906218125)) (node (lf 12101532530700077023300) (lf 7084369471799921393704) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1049465172316979368) (lf 15570526312) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626117) (lf 131954482479120) (lf 1153012775078117412) (lf 99516339626117)) (node (lf 134702859460773) (lf 6346382606463792283672) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418129) (lf 7084369475098456277038) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194321) (lf 1130531063778312272) (lf 16175194321) (lf 16175194321))) (node (node (lf 10478164998020038606860) (lf 864783498371137576) (lf 8560226107782356140102) (lf 10478164998020038606860)) (node (lf 101717107974313) (lf 6198817663272125448220) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 109964048269376) (lf 1827037) (lf 1827037)) (node (lf 14020088513050138345532) (lf 9002902895471056437256) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764917767) (lf 3457321) (lf 8559964871516177481748) (lf 4764917767)) (node (lf 128104447402149) (lf 963880282359513160) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223011896) (lf 8264916051025648255006) (lf 175926223011896) (lf 175926223011896)) (node (lf 6778560549) (lf 16845488142) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204107) (lf 3440993) (lf 135251071254566) (lf 17043571204107)) (node (lf 16040583343) (lf 1008898681950502928) (lf 16040583343) (lf 16040583343)) (node (lf 13490495625) (lf 963862685006004264) (lf 13490495625) (lf 13490495625)) (node (lf 62129722662989) (lf 747687708499165220) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 9076843009546522525732) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 6715371531134182948888) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728709) (lf 8855401021365870575662) (lf 1728709) (lf 1728709)) (node (lf 9224480056519836713138) (lf 140754334695542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 999903581552459918) (lf 900827139401121836) (lf 9003074085033454960744) (lf 999903581552459918)) (node (lf 499763) (lf 756690504405811228) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 13422395464) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 78074720927756) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 7231862344203410636812) (lf 1204357)) (node (lf 99517145063557) (lf 95668450983982) (lf 99517145063557) (lf 99517145063557)) (node (lf 2056371) (lf 810733699934355484) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 131956428636256) (lf 1826975) (lf 1826975))) (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 8560181044298291658772) (lf 79791760533807327459983364)) (node (lf 7181017131) (lf 1135030259721961539) (lf 7181017131) (lf 7181017131)) (node (lf 11953832472922519257092) (lf 105563719991326) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6912794663) (lf 1130538756333289492) (lf 6912794663) (lf 6912794663))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 129755660517446) (lf 1224988445433233416)) (node (lf 1466419) (lf 98961147199504) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 8855247897879028072492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929839) (lf 1130537658029604902) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253401) (lf 1080953531236483100) (lf 7674728341350577111096) (lf 1253401)) (node (lf 9076653869361651925158) (lf 810731500911099928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 1135006070465986612) (lf 16577716439) (lf 16577716439)) (node (lf 135805995245751) (lf 101164197019656) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 82472901722126) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 864791188308672547) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 9298059818845317169180) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 1130504670667014152) (lf 827427) (lf 827427))) (node (node (lf 2885787659) (lf 3293509) (lf 17181098006) (lf 2885787659)) (node (lf 11068532857727317475340) (lf 900803493189845008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 7379472340983537303592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 12348489755) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004465157) (lf 3473789) (lf 17181818990) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 123151745384464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065159878) (lf 963864884029259820) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1657386792662171728) (lf 1130531062973005892) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12416393353) (lf 963859941058854942) (lf 1153030369411907652) (lf 12416393353)) (node (lf 35737953542185) (lf 109961363914776) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101141145) (lf 109963377180726) (lf 15101141145) (lf 15101141145)) (node (lf 206715971502136) (lf 7674674271766769500168) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 6789140487533087719438) (lf 13221666949)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575607) (lf 6715371534432717832222) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 9396248588) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888517) (lf 3211601) (lf 107763145932836) (lf 24740957888517)) (node (lf 1433647) (lf 10469212176) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 9297978760649094119464) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 15973179502) (lf 7315742763) (lf 7315742763))) (node (node (lf 6641530511650192507012) (lf 1335312) (lf 8707691955289546227748) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 702645109854011416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192721) (lf 8855256906177794457646) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952557) (lf 140754334384208) (lf 17248952557) (lf 17248952557))) (node (node (lf 990878240020267148) (lf 1008898686447255592) (lf 1153035867104346182) (lf 990878240020267148)) (node (lf 101717107875993) (lf 7379409283991684235292) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 1135012667535753280) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 9002947931467330224136) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3440941) (lf 107762072190996) (lf 11208302727)) (node (lf 101716168335497) (lf 13422362691) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953559225) (lf 7895990176750040891422) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 1130512367651176462) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3539297) (lf 114361557975096) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 783720896249823248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 8265105207707556298792) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930162339885) (lf 1130512369127571492) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985504407) (lf 10201096216) (lf 9076897052742051069988) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 7895963151853741735960) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2007261) (lf 131953073193006) (lf 2007261) (lf 2007261)) (node (lf 68727329415221) (lf 1152998479547695112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 963864889196724268) (lf 352291) (lf 352291)) (node (lf 516147) (lf 92369446043676) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 131954818023496) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 9076536751577721241612) (lf 1204359)) (node (lf 6641602578041397330052) (lf 11678277678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548349) (lf 98966515908636) (lf 1548349) (lf 1548349)) (node (lf 193520556818524) (lf 138004682096667) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 1153035863748902932) (lf 79791760605869320014209028)) (node (lf 11611234443) (lf 15033983072) (lf 11611234443) (lf 11611234443)) (node (lf 15369543813) (lf 1080950779504328734) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3482023) (lf 127557308317776) (lf 1204243)) (node (lf 16308936883) (lf 100060658843664) (lf 16308936883) (lf 16308936883)) (node (lf 14027415695) (lf 7896026213243641315372) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 1130512370469748792) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 31337759285257) (lf 10940022812) (lf 9002947957855609290808) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 98966247473176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 117659824472116) (lf 16577650839) (lf 16577650839)) (node (lf 135805928128694) (lf 127552476479496) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 90169483231246) (lf 4630618117)) (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 1080949679992700956) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1044920334828765192) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3227975) (lf 7305649325995941199894) (lf 11476787339)) (node (lf 11611234445) (lf 10200743952) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 6715398561528040243240) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 13153894427) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626131) (lf 13086851107) (lf 6789149506826970382372) (lf 99516339626131)) (node (lf 101716973740181) (lf 14362001424) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065127054) (lf 117659287601196) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419363565) (lf 140754334285892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286299) (lf 10940039198) (lf 9076734940747651481668) (lf 1286299)) (node (lf 3825639465) (lf 8265105198911463276568) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 8855446061760190873654) (lf 761931) (lf 761931)) (node (lf 1007723) (lf 7674728314962298044424) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 9002749776382260445198) (lf 1006706695)) (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 8855193846986918133790) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3424599) (lf 129753378816036) (lf 95118293049477)) (node (lf 11142112669538808283150) (lf 86866519113744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455614601) (lf 7896071247040891846696) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 16509747227) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836387863) (lf 756694357796782104) (lf 9076680879959936892964) (lf 47830836387863)) (node (lf 1499191) (lf 85772107743256) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 8265006131814288850990) (lf 15101206729) (lf 15101206729)) (node (lf 16175145169) (lf 1130538761970434152) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302559) (lf 1134999476013858856) (lf 1153056757825585222) (lf 1302559)) (node (lf 106115288604825) (lf 8855148809891132719132) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 117660629778496) (lf 1728715) (lf 1728715)) (node (lf 9335178535360133824700) (lf 9076842994153359736840) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 135249863294996) (lf 13355835527)) (node (lf 11342749833) (lf 123151745384515) (lf 11342749833) (lf 11342749833)) (node (lf 1597507) (lf 7379508364282998194206) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 9932333076) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3342691) (lf 134152767569976) (lf 96217938911371)) (node (lf 12953444521) (lf 94563100622864) (lf 12953444521) (lf 12953444521)) (node (lf 7181279307) (lf 9298167911833444024360) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873069) (lf 1130534359360454692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 756694358065217564) (lf 9076626837863919976486) (lf 100615985488019)) (node (lf 135802102669491) (lf 6641602569237720039448) (lf 135802102669491) (lf 135802102669491)) (node (lf 2007189) (lf 100067638165556) (lf 2007189) (lf 2007189)) (node (lf 139104664576181) (lf 1152999579059339272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 1080971124496269356) (lf 1400995) (lf 1400995)) (node (lf 417835) (lf 7084324429206577840156) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 14362001484) (lf 2072797) (lf 2072797)) (node (lf 3293443) (lf 101164465455116) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1153029266142167052) (lf 1335435)) (node (lf 8412526040113556504708) (lf 864790095440904244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140541) (lf 864776895462899740) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 1130485978969063432) (lf 15101321425) (lf 15101321425))) (node (node (lf 110512261243017) (lf 3473729) (lf 1153051256911921172) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 16107724912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 117658348077086) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 1130517865746268182) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 3449251) (lf 135253889826896) (lf 12013723795)) (node (lf 1482805) (lf 105558217064464) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 864785691555921964) (lf 16040845521) (lf 16040845521)) (node (lf 16040943791) (lf 1130531062167699512) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261038683667218440) (lf 774708756708950046) (lf 1153049060304551992) (lf 1261038683667218440)) (node (lf 31339772813337) (lf 7379562404179991855128) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843415) (lf 131953475846196) (lf 1843415) (lf 1843415)) (node (lf 7986913385) (lf 17180983304) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 114358739402766) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 12215148598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980091037) (lf 8855401011470265925660) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130537656016338952) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3408201) (lf 7305658333195195957270) (lf 15944059559947)) (node (lf 11611185293) (lf 783712100156669968) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 7084360464600666636328) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 13288824902) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516339658901) (lf 10939367440) (lf 8707610890496253411364) (lf 99516339658901)) (node (lf 103916265447589) (lf 1135039055815114768) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 131952938975276) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 1130534361642156102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 783718705078321192) (lf 1153051260133146692) (lf 1286173)) (node (lf 4362543129) (lf 123155503644696) (lf 4362543129) (lf 4362543129)) (node (lf 1007711) (lf 131953610063926) (lf 1007711) (lf 1007711)) (node (lf 2072701) (lf 9076680864566774104072) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 8707800029585975410702) (lf 1543626759)) (node (lf 10920940896786378424328) (lf 12885450816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 6715389548831227346974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 94568470126730) (lf 3391835) (lf 101166210285606) (lf 94568470126730)) (node (lf 16040452267) (lf 819747494782369808) (lf 16040452267) (lf 16040452267)) (node (lf 14027399365) (lf 8265042157312772997160) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 2097179) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 878307490654584856) (lf 9002902910864219226148) (lf 47830836371475)) (node (lf 65424767508503) (lf 8264852997332330070040) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 963865983540887598) (lf 1761491) (lf 1761491)) (node (lf 7986896947) (lf 140754334613612) (lf 7986896947) (lf 7986896947))) (node (node (lf 10551960982613777399822) (lf 810742501865848876) (lf 9003074071839315427408) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 6420223628153316507676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 9298239982621621616704) (lf 1663131) (lf 1663131)) (node (lf 141303419248833) (lf 1153051256106614792) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1122313) (lf 3391797) (lf 8560027921910960783380) (lf 1122313)) (node (lf 128104447385737) (lf 138551552344140) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1130494775867523092) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3342697) (lf 114362363281476) (lf 10671480967)) (node (lf 16174653609) (lf 11543085072) (lf 16174653609) (lf 16174653609)) (node (lf 59928820162629) (lf 7084333445201925619756) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 828753601303609382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 819744752848519196) (lf 7674737338654227218470) (lf 118208171532423)) (node (lf 101717107859607) (lf 94568200896536) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298023803242437673012) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 82472499068936) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 1135014320024813612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 94568469331996) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 16107044940) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p34518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229a98ac6470e45164616380dc8b1716442c585e0a6274a4c47c531188f2198c24948b988f2019c25a857f261e22e40b3400580b2059c0028092a5f70d9c97d48b9905622e2987c68b0afe128219bc047003a02cc19b8414a61b23f4985c093101723844055309834e01b405343958d3e01c42574393872610141ca53078cd61b1a944c1eb25114bee0f692faa60b062400780a2a607217c40ac91b10294c062ca84aea5ff003c0058182a5fb002c0c252fb8d060194117490f83da04640c9835b045e059c430882b921e20aa143c28709e202a21aac20f029a0d461aa83fd06a1492e03e924aa5f3156c97bc6070c51062e01f80a1002a03720c3c18b002e061a97ac3af25d54bce97992f521aa094c87852f584ae096486652f39f2e3e3c12a8f8aa5e307cc0248216a5df111c30085b6a5db0ed41ce83af17314bae1e083bd17151c2e08d814e8e0f1c2c31b8706a5d31ecc2f580cd25021bc4158892f10e3245c43852e78a6e14bc05c810490eb229443a52e58cf6087a971c5f9039d4b8605880d8a5bf1d843c041e788020fec30481e6a5bb03e401352db86fa0ddc20a5023819a408a96cc45507194b5e08d8184a5ab18d431b8722a5a7174c29841d3836e074a968c0cd186923fe44b88fea59f1fbc47c420583d600d4154820483a717e40e952cd82960d3a965c0b102094b2630585e0a58f02c406e479b8f721f923cbc7970c821e6a962c139257d4b0e2e385cb0a5d221e48f8886a5831e345ce52bf8bf2119a92ac45924a94af60db81d2866f0cdc0a7429783ee0a5c01352a780ba4a9a235c46b0fd122ce1ae822e8fdf1fbc45992b6a577006432852b98d1e4ade23d849e85cf0b9c39152b588f601a425052b386261052958c1f50d3a1942957c85b100d4ab6303853090a32144955c92710114aa642d88f8a54f11ec24f8091254b22cc951c925100d4a8626284b91c654a7e79283251d191d9632887bb0eca178294ec6710e6e1f2c380529b8d221b0a94cc3f9113224d444752978b521faa494c44508bd1ff649487fd11ca185a48ec92d0f561ffe3ff891ca52b179c3e0449188f212427f7c035007a3fba949c92511654a460f582048f871ecc3e1528f80da028a2b4c5690bc11f063d987c0a51b01f4298528b88f2196425f8490a5130c9432d8039040d4a1e14a80b70209038e3bf87d281bf037c00680e2a427115c90945b78b6e185a942c1b5089605540ee5273888a49ca941c77b0eea1942940c4290de21f1a93fc41f0bce17fc870c6190b6f118c288c8eb11da22820f2c1b903c9142e28585b70a2140f62c2827b91ae2122055c1f3008619e41a1827b043902a6055800b01511fce03680a88fe300243f987f0a05f02d406e4831923e20c2138c1f506fe09c4120424380b2016c02e805700aa40bc81e90a521c20b8c0fa9279221a090c35091130f4643b4134837f0475090e93c910d03ea49fc12190ed07161e8c88952718cb60812817c10d00b2015c93890a70a3a40ba938c10d00b6015c02a9271207e438c17186a324f2494c93f9117071643bc3d1911ea4e3016c02b805524e21a8c932527f83ea49fa932c48324c949fe134837f048149f62c984aea4f71a5c120527983ea1a5c136823ea4d70e2c93542eb816e0bac08252778636105293ac313071d49ce20f8462911b243c44652718a3a40e22ccc9251211146628985190b321782937c67b00a21262457c8e1115d48463ab9210a4db249c428526b8ec21e62934c31f07b9499e1cd8b64a4cb165426a84ae90b3164c3cc47fb8ff6216205dc1bd0175496e17082db082920164268619100a23ba422d25b1089498e33a8704a4c31a84120525f823e060a8ffc5f523fd497621d81d0a4b724d44715259829204e401341d18bf2074292bd2450c31495630781b90206079a929c1f50d46090a928c55f0af5203e48d880ea49f196432f8732a48706dc92148ad826222b4412c90f1049001e00380010cbe124492486f29207246c48147d58f721f52926c9271151492e3518240a493240c48d88aa91a724d4469524790762392436c92b10d9491690488e491b323b446c48d78ffe235a444c8d911da222291fc1b7247d490e21881d2a47f17ec91f52419152249c47d523f887e074a91ec771084a1f1291dc6930d811b2e31a87948d931b2431a86caa47347e449849158d321e52400c8011229488e2139222a463108c918523788160bba91ac1f703f2105290ac7b3242948ce12590daa4631ecc2f787710f8948be400881d022148b644d883b925620ea915d21b08bd207e45081111007200c40f5229913621fe495887ea44f121424385e0a44b244c39952238bde1bac3e352218626487e14a8435082948760d985ef0389486e904889aa43310dc90bc13f08cd48562f787c4a42706e40b781e4a4230a0c185520f909e216e492885a9147201445148f18fde23c43194879922e21e243bc93510ed483608d8026a41706e40f34913922648264958928a40f2264902c9351089480e31988f9124a23c2900c3f1056147fe21d81d2a3fb11148fdc41d0366118c06488a1038e47e64018840a3ef06cc06481c723eb04448f9c83b125620628f8c43f0bf607460db814103a1119e0db81d088cb119c1f28464a3df06cc2f4841d038918760da8601088e077230dc61d0b66186a8f6c4fb0a5d) (ReplayFast.packedGroup 6 0x40dc0848ff2a77b4e1c007806d034e4bd29ddd24127654ee69d98659007623ec9dbd24d09254ed627e8534a767196435b53b1a29a12e48a553afa1aa12fc8675317a62e4c9a9d6c50125154eae280848ea6934d2495c53a98ce612629ced0d50f46436a9c3c06d034e028a9bad0d5097243429b1c6092415073e2fa81cea69322f4432822ca6871cf436453238a664c86172930f8d3a08fa982c82500114bd60c2818908ae4ba6307920aa53b1a8c25752818d2a12ba938c0ef0fe148f634c9322866f06f419b424184d20902911c073260947de21391f6926b1a649c3492b8d0e4c82492c42925d1247e36a929c923700fc9ce491780d64e72480c69126e918be032862e91ef19a49a148f580d24d22476c47b261d23ae034936291c3116c97a48df83d649c246ec7b32501038e3dc80e2838b06cc0e241d9836a07620efc1b503bd1f263d987c8840707ac101420983d60822100c1eb0401081e0f58206838f06cc0e341c9836607220e0c1b30381070e0d981c2891b11e4246448f88f2123a24ac479092907760da81dc83b706d40ed423183da08c2114c1ed0451128623d84a0845b07b4116422b83da08aa468c7b3244522963d9923c8f8b1ecc3e244a388f6128a3e3c7b30f8d222e452888a909b22944264843914a210a41bc8a5106d20864528820919323b4475489791da232241ac8ed10690a4e44b82928ff3225c3fc480d912e20323fbc8e10fed22ee47088ba9023238440848c7922e231a460c9171181219e48b8866903b245c40e4881923e2202448c92b11211fd649587f4918b24ac46246d3926a1b4a2e2c9350b89220e49a8882912b246c46847ed924a1fb2369c9010da518ce47b8632912723d431945c591ba1712448c8df0b890fe644a83f890d3224c1fc47f591220fe2149c869052500263fa80088fdb1fb400447f78fee00223fcc7f900114b8e0db92e2a547018c9514287835e0a1a993c069264d0e562418394a5cb07cc97242058cc2081295cc06925713fbe01c8feea5130954944526580f64992175c07505d547fe0db91fe824706ec09147678f761d9a14fc1f7053d08fe0fa823e847b07d411e41cd836e07320e7c1b7039d07560db81d4843f07cc10f421d83e6087210cc1f30431086e0f9821a847707d411d46dd8f7a1b723e9c7b90fa51f463dc87d08f9f1ee43e744af890612ba18ec1f90639085e0f9821683c706e40f141e9837207a20f0c1b903c11f5e3dc87d6a42b10ac90a4499890212621c5c0790715166e34f859a84e301e4138534783ee4d1a9a6c0752699494e03e9252a4df120493753a780c601a482653a5804e190c11f53a382d2009a3f9c1a505021fca9d0c06f03ea09ac171823ea73f172c29a539d850202829bdc03b26f54e6e0a7801d01b14e6626d84830b260e529cbc5c70b9614c29cac67326a94cde185921f0619488622a9220908321041fc88ed112909be037826f266d219644b8864a6af093c9ab5393815a03ca1b9c37308294e46082830525960c2c05b874f05994e3e34c8792a5534aa435b51ed8daa47b2930c681259d0e2e0fa838b24c14c4e98986b691730d7c45c538d8bae16729c5c1f507021a8411e424183ea090411f837324b54cde0fa9336a49709a49255389a45a11729c3d3150f254e160f682d50459124e23c8492a65b11e432c932c845f07b4117535783da1a0c9ab53478db24d1a24fc47b06ae127c993538384d20dfc1f0532183da4a8c16a9320893f219444b849ea703041c048449f917a127a9bfc681256d18b631686b6a49707d4925537d81f6009a9bdc4790cb2124a925c37f24954de605a85e0a66f1a8499b48ff901a23fc35b530180f64c029bbc56b0bc114ae29585e08b37120c03d859b095d243e032890ea6eb0a1429b5333850a4cca29bc7410d8914ce29985d10a6d4dce0eb818490272494409490d923624329b8c1ab0082029a9b7c865112e2442447c935111e0fe299cc69526714db631f86c2a6d710d41a9437783da0d5c1bb83c504624da61678304a6cf1d843c9533da67a4a8a9b2c62b256d4d8e1ad9326a6c306ac9afc04101454c76034931d264d4d760fa924aa4f707d493d535b80d222cc98ed31d10c94d6695b933d81ea205445b49278d261b0a454c8a9124e01a499e4827924a209a317c62f0c564d5e1ad822ea6ab12040258498a6a70b3c38a531f80ba4c7c04948b383da22ca1bec6cd0de90dde1bb837d056d4d462be8796a69f04640b353018d2a120c26c9300a69b0b8c93c534b86ea10529a4c47b06ce4c3c9939317a62e22ea99cc66d267149f6241869309b249f2951c687256d24269518908a68f0b7415c80b7053d4d163b18414a68709b43a586c287130e141c4841489a3134436248f3924e23cc31952978f964a5a9a0c1f504814cfe34a84d10cda1b1a99ec8b525714cee0f6805b11671a3445940978daa1c1204ac0950002025a99cc4d10d814cde1c08240a66b11e499653338e821b22998c83b108d4cbe14e8414a5574aac454532d8062124a995c1ed0d1a0d9c11753298d2e09b43aa86c2a64f07b4347822e84e31a5c138532586ae15f43cc53238d1e07b423d89150f2e191c2be872309420b3c990c8bb262e08b298fc80d263b225c45e92b8a63706bc161c28101510ade16182b708294c6692688b4a62f238443147ef8fde)) (q (ReplayFast.packedGroup 6 0xe00190368c5b1b6431648b7806e140434548158c2e2244472468b8aaa233c466924d25264d921cac313069509be350823e822f0a74328400380060e5408b881509e2018c258826f21b61a2c95b88b5249a43543cf90d909ce433c32c8577092600ec835481580060e5427890cd21aa1e8c3d290db0e6a4362409c5d50bbe14c23f8d31925451d8631f87008e6b1a849b3462d81660a7a244c6910cd21cd43614003a06e0e54278800286ef4dbc11840038c5a0e5400181170912432c86a839509ce12c486992b9117a219445a868f00c611ec3b08109219e42843f8935706ee43323b0c3950962434c95c88b5249a018c45e886509ce433c999868f08f61d84866881306ef15dc7538ea91fe643643cf90db21ba11cc1bb4813a1a61fc692693d920d600ec94584ff0fe11fbe27f928a8ec3093c98e83ad15511226865806309624ae445e8865035e23d486a4117872a136c86840f3a7ba1552001c62d072a12c4869806d034e40349df876100c6204c001913d0fde402a001c3950912018c869847b00da40349df84b103da1a3c95c88b5116e22f4926881510ca404c08b865901e6000c24948139026139c89c481380c611ec036900d096207b434792b9116a22dc45e881510ca404c273900f022e4e4a3b0cef30ec2069c03681ed00c2136c409915a8ec3136c3b04fed8e824a6a3f8d0d7058e062a1bbc3e106ee0f8a08bd24d00c207b40eb8185030e4b5c08b8357046203bc3f8904f201e00ec7f6504fa66600cc83d504d88e61d14185501188e60c32409c8132021404e036900d202602b407981d7030a4b5c08b907f00661fe23e7c5f30f9d405e41d91ee86eb0dd40c4501580ca4d5a409c479015a4ccc01b8813114d403601f80a09027204c3f680f3022e4dca47ad0cd26ae4282316c2850c591d8627391548c5b0e5412284b1050218b43b0913d229a4fb426d915a8ec318b41408245072a12c43b0904d209e0d6c98e84db20a51d86316839521a623d43b086811de7136c89d4761850244dc27391390cb2017c12284b10f461e948a2914309b61d8489d938f2282247e95b872b262523d614082450962139c48f84db229623d498e915106ae1e5a48fc68300be0914258935710c6216c45d88f92572136c8aa93b30f461cac8b087a521764572316c281072a091425890d30c5a413482a904f0d06136c82993a70f464c741ab92cf20a21cac3d2891e925723e436dd293257118b61408245072a12c486986db217242c485980610d06136c85b92b9263a18b49498357217a23e4273923d21691b6e14083950132027c04e8245096240349919015202e3bcc778915b227a453403192b912564ebc98e88bd22ca0d5c1ae88650312061c8b3822d003a048434c86daa02f09148699017227644dc89c80630d024adc94988f927661cac3d187a5228245144869142a02f091486993af202e452c8a492b9263a4a4c1ab88f903124ecc00e872d0b22453a80bc061048a415c0c48357045e218c80b88bb25721e942bb915ea0af0184122811b202e08bc11688b306ae0b543d2905725724a4c47c891f27661e5c8ab491fa1a61cb43cb917122da45ac48f916ea0af1e5c8b0501790ba218c92688bb257245549bd907ca02b139c1ca46db859e4e5c30785e101ba1b6c17f8722a01b0a041ca8099013e091425890d326464eb480684e7202a405c89d93df2271405e0f6939d20ae11e48aa5015a022402c80780630d024ae4495931d252640543d1835711f2405c91ed3b30e4a48f282bc0ad00c24ebc9ce9155006e415a806d14b226e4e7480653ada2b644f4809939d80c202b408492b9263a22dc1ab8815030e075c079532389b60e5282bd333114e216c3f6822f022e0d5c0c450518d6e4ecc32b90510ae6415a1cac39500de4e7494e9322a73b09ac1ca53758276048a999c037275942ee8af890d8ec24e3a1cac39527a64cca42fd24109190e569d880a9072a4dd49de8281048a428486890cb27da43321cad3b101520a041ca939c8c5b42e485890bb00c20b54395822d10be216c48688f90c5a1c529f3c3fb072d4dd69d893e726ea16c42f886c927aa4be29f3c28526e94f5e2e88628a75f1a0c347915aa6eb434c9ba8071250212bc31a90d3275e011424c53c98d261b1a9d8d3e727624f5c9de93c926674ccc29953c9807e4f249fbc06f04d602929e4c1af27914fd62188466a7e7114c0f053f180764c429f7c45703c14fb61ad931ca7cf01c41ca9281035e4e769ce90cca7cb02d406d53b1a1a64ec49f293e721a54fae39e86c0a7d31a4c9b353d79fe6434c9eb93e9219e140486993bf164d4fa69f293e7a1a212cc86753e580e24a049d753e3a63212823f7c037275a1a043f753e184d601bc99053df8d02018c01b87ef27594f7644a88aaa7b718240f153d980c207b48358ff32142046401980ad0fe14f2686590cd27b24f2498e90d0a7b30d6c85053d7a762434c9df8b2ca7ab1d5436453d380e24a029e8c6910a654ec69d893cf808a4f363368498a797240429953b1a1a64ec40389374a763434c9ba93b1277a0e5494e81af0726433486590bd19a24f2612790d4a763434c9d8849b26e94f1e30781e2a763434c14093c722b64ec42b987a522bd4f1e02284af278b18d424c50bd86b60d7485e53c3a49a123a9e0c50109214d969b28490a77f) (q (ReplayFast.packedGroup 6 0x19cc04b54cb8b4612baa64c05d0941531e33994c589be1262a61d32710c622ec25154c18cf215eaa5fcebf096a3b1aa5ec50509861242a5dc60107d14d3e2be835700b206449a754b98d2e08faa5bc593072152d64578494a967111c23054b182ae076a071c5f70872038a85ac6a300fa42d2a57c343043152b606881c6910f221c44e54ab8bd2505a0bfd23f008e51fa0bcc17902fe009aa54c3492909480e3bb877d0ca11bbe04281148dcb1bbc3729202a94f115c306818103c952962ff8dd6a947115c0b781e082e318340b881e4a943115c0be81e0a93f17a4a48549d8bd252449238616a93717a4a489499a48e1862a4bc61b0222525641088ee87d3077c159c8450c2d0abe15983e9055d524e0728538a71b182c9c68538a923109c06481c6a91f180464751b188a61fa239cd1b11f9612dc8e340978e72025a901d2030d6d52362c48530a91710fc3e954478bf6511aa3fc5fb28fd522609f8350a90f106ca25513f9f46458c128913ea90b19e410f54818bf65202a41c14125c5517e21b945e91bb179492b88dca90304fca3fc43f08cd51062f9944087ef1dc421486eb0f8624b4497888110e20fdaa3ec5f325f14c562f99314a8f721dc16b54798d4208f2a3bc0bd039951d62f388a4a8e70a3449245658aca048aa38c451060d45360fe83b70d6211cc8a6546f88661f7485f546d88661f52a35c43103a151a621683d308e9519e03a823aa8cb0a3437680d10561518e2cd929d071d518627e80baa8bf04fc0e6545d8cea086aa10c12528414c563ee87d48c83190498a545b8bd61f1aa2cc0790475515e33a8218a8ab17d497c47c98be24be20e4c7c924720722a29c431257d514628685bd0c250fde0fe82ad065f0fdc197544f8432513633c86750fad512e14682b0a89317dc3e947c98de217ac3e45447887e1f52a22c5eb11b921be1588331110221baa21c86d10fe510a302c6050c51510e15883f7066151063ec92f8a87f505444d543d846e4b623fbc7f711251bee37d86f70ca124d61d7892882eb0e341c78175126950b618883a1285950be21e942ea8770ebc22f543984160d2aa1bd21b0f8950d691587c4a80b486c3e34507a80a141aa16c425285950ce4438848a85f17cca1754318d3a08f2491c8a3124550be3ec941ca85b0cc4440892d0f8950ae3588732a85348fc2fd82c70fa9509e09f834ea84b2004398542389561942a10c769069d0dae111836aa83f05141a753fb8c724feaa0dc5f52835507637e87d4a8371f7c97c54198c12484aa0bc12d0389505690488a4a82716f428654118296119aa07c5f527e90a9615287f4a81b056c1b6540b8622223aa03d4070a11502634b823ca80f231c41f5405912e24c2a01c6790431500649687ff0f5d4ffe49788c70a194ff6338878127f7191c38053f9809a085a9f6c66f04314fae2fa9242a7bf086410b8635001608fa9ecc5f5257942fe22783cd08e93e9e40e884a9f0711541b982ee9f0342fc7c1806900ce3e027c1d0bf1f4e01947c150bf80b2016c02e90bea7a719bc428c0430435134633684d0812b065c8a2885101294836039920ca7831a3c116431d823a0c7216cc65b005e2024403926d10b6237c103901308420a3416c48698126090c04a42d98d06016c809822f0622112416c887910d14e9e2a393a6a77b1c94495473f8e7e1b129d8c03122b90bb603a82eca75f19bc7f65271911e21ac15846318092086a0b2c807104e216c40481ed22820d6c08c8631045249c40b253ad88da10529d3c8a909214e7626f855c911322242c253938962124a989c04d26254e06333904ea6f718349055377801608723b1c763063942d633d805121694dce0268679069208729b7c29f08294d9e0188092a6cb00ac02b9380a6af09d41a1821c91ff00ac33f810d0e5623fc048458d8a2616262c685890bc1215642a8206a6470b5480953198322024a290c56d0ace145c29085e0923f19fc48f44e18cda13849aa50b784ce42da295c5270a554c4e13e866f261f0d0410e52af864e4aba967c66b0d814b263338490a55f199410352a58cce4f02945c68725154a6e3ab84e10d894a2e015810d254d49ae3ab86c8a47b0c4c1c85171823607928b7c689045945b6098882510c145ae33684e50d8d459e03e8240a2cb1a2402d810b05aa0244957822ca2bb4574049516189d61b228afc69509b21b1a07ac0ad05aa03d28aed3b71011456e8ab82410c6a087410d8335056a496c20a83790475455e15e833f042d4556351823ea2a30ad420a514f80ae4a8c952808ea29701bc05351498922490435b514580760c94103514389e2010c13f9308a28301941ad822ea27b19e410e513b8c6a086a89cc66f09ba44de34a86c6a1b309fc021806f216d435e337821aa1a3157c96450cf91621fec10350bd807a199c9db50bb8db6213a495c92b0d6d42e634893ea90ab21544128130a16f1a5c33790b5a68208fc10e9221043542ce33d821ca1631d5c36250a18cf6086a83ec2bf0435069603681a5014141ee0218216a0d701bc13580a0a0af49b4103505580e2137405250538c1e0792828c04509d20292827c03d0925404e341825104592216442836ca01f18443f4448f8076123a176c2ed261d402e013817702093bce9dd933291eb115c1c848cf8ae24dda0b2c11903260592466c6a124d5) (ReplayFast.packedGroup 6 0x37f2a9ac5ef292154ce46885ef24725242a98c3bb08c954be375912aaa5b102c166552ba842311aa94c2cd052a0c2aa93c0cd0561549638c871b0ca123d618988f4aa4710dc23354f98c1614d29d3c0cd0ddd05960328164a2b715349d348b7896622da131c26322b54a3625c928c9c5b1d3c71654ed8d0653b28b3c6a322cd4cf6031933c923f12e448f4ef3897e3bca954c665255152c602e94f8a853180ca5843f7876e0fdaa13c437284d505e21e9428a647108ca0b4869805621a294dc66d25354a9602d932286eb00d4952411f823e0dd22c8c04b0b211b4e3db86d2852707bc149550f884e52b2a6cc42b29b149a633c9268a59300f496448f784da23da9e0c069278152be33c94ae89a31a5426854118bf25042466c5971199455e13a915691db019c476548b88a64d8a19ec60f2a1d0b2e33a82ca823b0cf408e50a180a2428298ac43326294f4e2fd948a84ff09fc9e953cf89d24f3a94ec07d25394b9602892e4aa43114c0b8551f8bca150c30c432f865e0aaaa56c5ed295954762f68461245a52b2a8dc5e90846185c92394aaaa334af40bf80dcaa2f119c95e80b124b154560a481d4a84310ac2f7883b24120714a109214aa2710e40a2877f069d4b6611992d8aa23106c22e46e58dda1b929b6c5ed26d9543e22c810303d154362ff85e90c2d54261df8464aa0f06049f7503da07a0772a81c3a308c93e9e0ef8fa7022553c621b81d0a60b02b40199304a9df180c0ab81dca9d318243ef8628a9bf05bc22b838ca9b317bc0e354d78a8e04429fec07725954ede40281dea6db032c0e353598bca18621fcc443051a11741fc835905ad0dc602182772a010b2e02482cb043d0dbe1b883ef06dd047608e8762a027016c809534989ba4f3a988c7cb2617189c3f052bb9c9a041c73252a98656081a946c069123d49a613a94aea2ab09d41a75145807a4eda867d2a904593c760dd81bd139627240134f078cce00f47834ee780d23b9a783d3110656433a77fc03d0cce4a42133c2670bb53bc600d92ba9dd73b4c0cb930b10ad3b9e3479348812b199c04a4ed38cce4512749c18f24d139e632c8490899b13349d44e37a4ae1f1a2edc0490bb538b63e58e2988e61f8a712c63f0e091bde02695008bbf0144a8045d5881a3b2a2e7c0750ded103620682451dd6173c712867505823c742ef94d90ba9177e7698e371c52093c71645d58bbe3bac71282452a02002c2ea94f09c4b173c775840d048a177c2ea8e2529b239e47168e931dce38da73cceeb048a10342e78e2529b2177c2ea8e791dce3c1a73cceeb048a10342e78e2529b2177c2ea8e791dcf23dc26c85309c4b3b9c7128e29048e38b22e7ceeb081a09142ef85d50b9e3bc43348efe8b9f091420085cf0cea0b04a5790110fa653a438350118e9e4042778c2450bbe175477894d929e217542ef928d1de13c763a5936d10253bfe8af94d69de33bc48aa8e369dd710347108751048a3bac160830d1dfe11cc7704eff848a4584763ceb104b23b1a769ced326b13bae1228f1d29ea13ac47b8ee79dd6094c1268ee69dd73bfc1248eea9e3b3a9c12b8ec69e0f3c7412b8eea9cf3096473c4ef1a7fa3c1c1248ef0a7fb094412b8ee6a6b33c741288efea2ab38a41258e249da709641268f069d27095412c8e249cf338dc1298ef091ef1d2c34b94de8def06f40dc82e302091b160d180a08bb719d4165821a881b176c2068eab09531a5c47b440d881a3ac412282470951176e20682451d623b1c12a84a8881b06bc20644a98bb63a9a206c2450bb610340dd81b91d2601b40c1837f1d4e54143a584a88bb7010ca8044a989e21b22206c2452a0600a40228043007e010420686370c7e12a415086f70df239347538eb90cce537476185010bb6082442b88af25924ccc25886c51d8d176e73c831f06564ff476944a9aa06010402294e90b9e1c1c2ed8ee10f9615ea206d503048a12a4a74804100861004206950708e61c1c1f187cb06a5204e3a586690e0912a6a81800b00860914254881305e608fc12280a91d4e13c4a824813815212c4005803f29d20c2c1678e4d09b613c42768ebf1d8e53bc76180670d02399408493588953540c021800b095253a4a8644a9848a02a40de81b905e6041440984d709ba45542549508902706e40de81051025543631a87012a0601040218245080210341f1950b8efe0d4aa81c2452a060282a84d5050005541e20085cf0e0e1c1433887d2aa0701c448b8813aa06204aa82ceab04963b1aa81c24529b95406160945ca6af19e49ab48558cca0cac42a54ff8cde1d5c13c86c49203240429c54fd92fa03244ee4af195e2034458754fba41e4a42a7cc4b7256d53de02380d8a9eb1d5c1419160a9e700fc05254f1a64214d2a77c5df0baa06f40dc810505d214baa75c0e50a6153661718075264253aa658c24901212f9ea6c8cb101922f9aa76c65504a21adaa75c5df0baa538c29754e98e9e3b82a73c5ef08561f1aa72d20708c1538e03e915491ff131432d825711fd5386438889ea51712ec9455305a60a04c2a6fc6690d89138e339804509c61262a6ec4ed015152fea5f8eb8a9b7120c29754d995762b940688adca9af122429754d59d7212dc75f54d3837a06e408254d18cd21c1431f86c0a96b52d442b54a9809a52a29acc0ad26b1533e0688aeea99b)))) (q (q (ReplayFast.packedGroup 6 0x571e21a84152b8e050c14b52879d6240ec20a8073250d58460078188ac1f0eac86f560d88a610d423a46cf88b61b3ab05c30f06a558260a881e4ac0f02f4aaa5605810e0682b01c541022555562fc9554ac0317ac28187c6abff01e49c646cfa8221b3aafecfa504963f62abed21d242a0494abe55fb80820d2aafcd5f907760e9466555f997360e8c5b846cf815e0c7c36782f50d7257cc3f38f9f05e202a2afbc0af063e2efc35c8cf92be602a41dd8f8eaa57042c89046cf8d9e1fac057830b063e54acafac2811f3e57ce5df86b9010e37b2a95c7eb086a43ecad4959306261114a95927308c61074622552b913654ac70846cf85fe1b3aaf7c41f0f891b3e05795ef113620ec18f86cf177e1ae43f280852be302a47cf46cf8d9e33daaf7c4652b2649cc1df8bbcabdb1e6c77255eb90e2212aaf4c26105dd579e44c8464abcb101418a95e3a5ba482aaf0c5f70fad577e9c481c0abbb05a496e55db851a032420e846323fa226c2f1886d0fae1b7c158554b8a8e37ca057d54b027e02bca3f8e10abb35384a434877a40a03b443b85bf03bd575e15895d58dda37f2ae9d5a526d957461e495cf8626544aae6c7e901c5083e107834aab97083c1a855a78bee10e4ad355c9a7124db2adfc435059a1f2c1a8554baa960f24adf5569aad2502481c55c38f723842adfd54b015e0c4ca898e10aa9736ec2218c47083a0e9c230889b1076552aad8c41d26d9569e3bf87d68d9f107cab040af815e0e6420f86cf08ca226c904953d1c1d565677292348d9f53c4367542784460972367c0af07920f5436782f50f7e0c7c35c80af07920f541cc841f2ace117444f88671ada37b46dd8cf90112088ca1353a383520792057c0af27455536aa68e0eab030a6c20a553f894a14caa3dc2ab286f07ec1a85217877a1192367ccf91b761b3c91695028d6707e4ac140afa42e107c3df831f0d7202bc6f68e0f1bfa489417886b319f102bea088725242e311c16780af088e110c65295a31b7502be20f80af08c5509e35a825ca42f485c20f8d6d1c1e54fc9395217a42e4e8e69e89251bf9485e90b83132746509c3b4841f1ada37f493985eb286d4e8e6b69217088a10d4189841f08c654ac44d4877836a481443b9581111d485ead392171a0624946b05217aace569c20f8463113648249d1921728f652260768ca4a8f7559c20f8463113248143d98dbb1a7a51ec6525217886e517c90b85c70bc61f143b4942729121014adf53a3ab4e559c20f8463113620ecad887bf0fca5652367cd3d2a6a311a32ec16d274502be2f784350542226cae1883b241253649b692150f8e02bc32e86ceab4f0bfcad355c580d60292ad3c7bf0fca569c87d547b836a076414695c528f532866508d6aab8f10d420a834b04260a5a917d22f109557161b0888eab6356c468c52dd81fe4b72483c0890d6a097a367c6cf0526241c37a55c3913622643d981b328420c3c44755c1889a077aadfd20b00924b1a9bec10126f903f62f7842b2b6e071207bc0fd01ed56f6109814306a15546076844d2aa156ee81d946721bd56e611190deab6f48e490a55b590e220faad9c145069556c6a9a8c1aab4f0ef4ad355afa596002c96355ad80f208faa3dc44524e60a34a3d8898ab5704dc0a38026ab530efc1d38b9aab4f0e9c66555a5a45a118aad1c16f067956869038462ab3f111c1df94e529dd56765be83bf1fed4b3621b92ccab37481c0ef5599877a0efc5b85597828a0d42acac3a721f5564e1df8b84994303b4650559185161052ac7d12f224e1c9c895558d88160ffc1a640f781ee009aac5c3170ecd56261a6834f009a086aac3c19d106b20d445055858dd634c236ec4fb0db9560e18a8026ab030b5c1b081d8aaff176c1a9557d8ed20d4a401c803114155ee88b90d30496438aabac4672aea4af208bd235022e1052abcc4470886320aabbc04921ad559e2229566aaeb011c06e5573a57a119c02392c6aae354d4ab7d22d08c955b67fa945f0196308aab5c223207155a681b904104ae092c7b995592071559e2218d4c8f3318e431a8798aa5b54b41a955659206214aab1c415246a0a6432854db890a536aab0cce926da2fa28a8c435066a4542aafc01d031155769078206aab71ba4895555980de08eaaabc335082955560a581d4aa2f17e4a8b55278de2549aaa9c207241e08baaa8c60303bd553e22381deaa870394905553981da05540ec46b99bba38446ce841f0d7254e4aa1889b2aa15536a998c46924b107ca22892512660fc44518462aa73377420f95391136550e41d8dfd26da17e4623553788ae105235cce111bba1f9435c9537113654e4aa855378dbe377420f9536aa730e642325537a4121f1c2f7954c8d73377420f95432a9e554444d883b2412552c623843702960754a9b86b90d7e54e41a8907d809241f2a9bc41f2aa2226c904883b2a96311c0a584372a6e0d3c1898dbb074e467c8d2879f234e16843cb5551883e11949398463077a0e9c1df8d6d088e33e46dd8bbf0466329418994deaa6f1da420f9536aa9f377420f839908ca226c41d954b2a9b311ca08c4372821552e9b68dfcaa93058caa3c60303b948963748547244a516aaa2c2f119f1550e707912b0dd237f2aa0c8a32a1154fe44d92092a7b37f4a2dc6e928b554ee3589126aa731da4a9bc7c50bd6) (ReplayFast.packedGroup 6 0x7ec1a6830f06265884447564b878202140d0564982760d3ab22d5f9038150de0929436a8f758340ba96451bb6355c69184292a6a0324146883f10e251eab23c30f0626223c2248da6ac8b10b40d9960d1ada57ec213828d283e0c3c18996212c8a223c3d98e10ac8b0324213886b28f70514a3d559d82ea037c6918d31015e032cace559382ea355c68180af0192564c7fb5617a436118a5d2d6171749590e965800b25c1590690d9214ac7f10b43ed8474ac7b13fc964563b88a6482ab1cc54d022958de1898db8ac631abc399562d8782067ab14d4e30a65589e34f8794ac1b1dfcb065621889236ea909c60f2425586607292e890ef21dc6dd5613904604c2b06c7692bf6311c70895b7ab6e54d2afdc1751a7957e6ada82aaab8f05bc189957d24f20e429b7c44d194902e62ee80b909f64dbaadfc6710cd61d6a622cd3b01923112adecc47019234f2accd62921e256ec1288f8ea9bf06c42d1818ca50f58a47c790df04a243c21a2c7e9282d08261a2947e82eb05d410492870dfa5732a49c8c5103a143408884f5292552262ae9120a07b180c81e543da3e60452994c5fb28fe0d143eb52ff80b608ba943c209086a1dfcaf0416d82da4f1a835c5fb247e0b1c3eb4f71abf20d7c66c4db7a51a43b26b5c24b21bd05ce0b9943c924f566466c83c1174905d617e8175041211cc07145cf886a0cd4a44417585e605d467c421588a611d20bac17504121ee421a82150372114c2e789271ad60c4c7b884152c5a437c15a96311f1d35ae1af8f8f010a2efa493d0532bf601b4205900d0142084c02095be8b9f583410a435f87560f045cd4215860205d410487b9086a35ac236835f06260854835892725e60ad415f84150b9e4aec7104215862610d41c7957d2bf6085475892871f1e0adc0838ff6842b58ac10a962886bf4bfc110823d28f2519c11d95590d2e01e41af4d6b886a11d4104817506021014227962124a650c4a3395591ad64bcc1608db728d91df634e872282eb082421a817508a611d4180877d13a21ee421a81b9246a57743bf95bc8efb1df46dd83131ee2537a3becd6d1c1e1df499486b1075643c23bec7b9086a06e491a863b0efa589a994c2232652583a0bac3012c7258ec2368dbb19f2329418982090f7210d46b68a971c1e03b43588175124e5864b09904082eb0c4cabe817502e605acb1b95c6924f249c994563bac7210d485f8dba9ad71a5c6b55639994a0d5c67c8d6d01da088c1d595baac471f6c071561b8196070a2e8c5d101aa02ea367c42b26d9082636782091bb957f696e93c68df710ac90e4209841211a4afe46dd8df61b7432855fd8412113c6dd82fd19f211b4afe5615844643a2ab5c0ed2ad557f61d590fa84130824b0a55238b9a548a7e1c4b51f8508261798208aafb0c4c1c6556d810e067aab4c42b2af9522615d8414a7170214710521183ca01cc905515b886a051c06b81cca067028480680410399376696e81e09b6f171c2e585389ad71b0c493c4352911085610a892699431294305852e85d700fc0514209a066082413494e327161b3c21a8ca11aae33646b5831307920dfc5d280851b6e3e747c98e211c463dfc2bf84151ba6529c64582eb01da3dca6dbcd5720a6322c6db80ed0fca412a6b5c26919b2355c110823b28ce01e40f08c8b01da399cb0c91512ad132861348301078a11cc11e823b28ce1a5c03c81e12096449c67c86b1194113a6afe8fac84131b3c8198d6b078e0f1466c83c9174a02141858725062610d4150831f09d23e347108e23056e454420a8f691f160ae401a824b1f323e5c33092110e8208247ca8f9b10a6140c36689030de913a636790331ad60f141e38cd907920c4c05487e51dc23b9487482b722a2402486e824b224e48442749121221214046e54d6b9bb233e481986cf1ad6355c1858da704463ab475591512196456c7c6825721ca1d54874515b87c2355c6d3822322b6322c076956900d64b2cab68dcaa2b7369c0b88dd30f1a1e5c8734db780d6041400689169ad711cc7708473060243a4772915121ba092c12491271f3e1b2427784e909ba448488491150cce00f48ad8d6b044636da6ecd0330d9e0bf417f82831bb21fac18f91270d5e588aa44c2150cd60d32763cec71c413dc61898f712c3549e63508075047d3dc60dc8313086a05bc0be95fb24f24bcc15a84151c463ad412c8ec886bf0d7c5c28d4d010a0ea47c7435f9b7652247b895bb06be4122b1bc1bd1d563b3c08282d51cc95886b108d4d19062e6c0768085078240ec7c7962f80d658bc05056218756588486f8223170a02140aa8f8f214601b492f95faac6b1a4c3ca563380d60294b17c00d02095886b108c70a5ff36ecb178b8518e202141d4815521463e3c97f806d014158beb1790df07522efab18c249219958be1118dbaac5b58ac15a84151c460934756562bac56094c12690caac573e341238f8aac5358a4127824d1f2d58a687282591f19589eade95dcac4b1f84a345033ac2a0c0421a90318fc211d27b8cf712062096481956238d723712b10c2232c1d57ee21a806d2bf60282b0fc31302de586ca6f55dd8c1e0794aee920aac3b0954865561b87221a8411f807503c141ae21a906b2bf7084cafd56198b9e3992b0bc0871b8958563678ddc92330eb45d2482190422462b09c2eb0829)) (q (ReplayFast.packedGroup 6 0x83e0c5817505ba083c1e283c70619083e16e855105be0bdc3f480af087215440c5831302ea1ee422a820f2be90b7e0ba82dd05be0c321bbc77f28f50b7e05784390aa2062c22a847506ee05d43dc8313041e0b74ade96611c9a274491a871f082a496c16f838f1c1e400c31885f728f518c63e5920320021a4c3938ffe86ef02bcae7818a841f0ddc06c820f037a18c21bbc049008e0d2a16ec551031611541898357015e10e43dc8175286e249c1e396552b7a1c941678e4d082a40443aa874524b60b748008fff20063fd47f386830d9a01841bb8714924f05d42a8925f05f6598417c8926a9bf092c7ff543782ea56f4809525f815e57440c5501381be40225cdc439041211d20c5c55124aa062a5afcdbb0fef1e34703418b831602bcae6901303162464057965b247e15440ba96632cc1062e0578175031648fc3fb95bd2cb91fde057818b247e1544809817505ee1fdcb12418b815e062cb2a84730411062e0ba80af2b02154417b90130fee59542fd947b03163e3c5af8b9b202605d4ad4925f214605545df5013aca202bcad3958107a605d405794812b7a10e42a8845105ee598480987b9286e59947269591062a05141a895010086002ca6f5665815e5204b2a55818efe02ba318d5810c61596620d82aca2ab45541a95611ab52584406e56538a7212942ae55f788360ac2af9c6d70a712d7e5af808518a951ee21c947b0fad27464b383c113a157c61a7804d069918c6a7b8630ab53005400580dc841f083c06c81bd082950de68c83ab19654fde01f93f6a0272fa41d58c1a92332464b2c4f71886e594a35cc72100860d2a057ce112b5257c480995f12b5215447b8831302ea0c7c3f3830d25b2377405794370d7257cc0a3928f1f3d57c6ad48f712bee0f1c1e4831f0fca1ae4af995f0abef154417c95a92bee3772b29c13f0c62517aad4c42d1ee20f142a884552ca53dc67b895a92cca404e2a882cf02ea0c7c3f3830d04d20a0c1408275048a43a48938f9f21ba404c32d802f2ab959967b895a92ca21544b31c2f907c156a6a088175286e0bec2a84919ab522462b30c0df2c4b56f47fb4f719ee25892b2cd5a91b4d58960ba9411286d3dc67b882f90aa13dc6b1296591ee2597e3f290faacb3154421684512ca711d417d87e0ac4b5944b29855105f65892b29c55108a259460578ddc9bf31bc46fc564f819a0452aedc44308b95536337866b06a14c16215921d260a5362a1bd54d1a794cbe14d9460a65313ec86847f786be332c1d68b7086d350cc1b447218696576c10d471f8f7a4cba0bec71f0e4219420bbc17d02ee009a107c40b05360364023820e8aa305d43fb8551078a0f1c1824b539f2e3e341258f8a8aa31fdc0ba831f0aa22d4ca1b8245061209a4141828104ea1c94994923f2c9e1d643a795bd1fea3ffc7b48ff31ffa4004017865b040e131493688fb29d9593e91f95f582ea56f4804532996a605d4184855108721fdcafa874f26525952afac20901bd50deb2c8b538fee11cc5a953dd9b7633e41118d6c96a7038c2a8420984124f4a2a8c7f7063e154421696512be915460ba87f7063e596c2a883092ca21c945a982450fca40241348283050209d487491271f3e4374341865b021a00ac103912124da1d4447d912b0d6e0aa40438b7c96a71fdcb278551acb605d43fb83d307a250dc229965d16a6171c908823b0aa2594c08680cd08e60c1c87491210eae449c1288ce88aa3596ca1b845302ea1fdc1e983d116a6171c0f2965d08e60c1c7cf8725015206942588043008a43748848559224214042a893dd06e92d4eb2e92bd2cbe594c0648b53010a2fa2b2fd2bd08a6597423983071f3e02a482981a5008a44242ac912125a21404698565d88e64022a1bc175286e34f40668dfcacb705d4a0880deabeb59643f295f4acb31fdcb27d64f07c1595e806803f002a0362b2ac17501bd594e5be808519652e6e5cd8085199559463fb81752c9950de0ba87f707a60f446b68d3d177e0a347088429286e3292aecd5d92c894b4606492d0ac0f10dcb03564f8fee05d41e9964d87aa0c12a06c78d2819591e2af857b0b424e520a3c437028e083aaf1c60f244e578ab22c41b08c558de3bf92ccac1b2124afdc8310339579606694d6a84714d429984fb284529e653a8a79004d18c6aed86310695576e1a58679069d575622b838eab97183caf2559d80f60622a9bc3132a6d1fdea0887f6ab270494a3f547b869a19d4ac4543781da4dbc43b8cf9102e0214087462d8c5a10523fbcc470fee5834a1b947b08725674064828d2c8a0c4cb1095db1bb951eea1b817501be564aa1bc1b30fee10e4b06947b1ada57ec21380c9051a50dcb22830f0626588444785b91c1e524441f88712baa512aac8d5912c8951eeb1187f6977b56d41584ba58286572a3fbcc471c2217bc3fb8d6d23fa57ea3fbc1b32c1a05d418f947b0fee376c6ab8d230f6610ac064828d2a6a50dcb23964507f62e9407280ed25d2322a5d2c83f103a043c35c8ba48fef51ec5de4227844e08943fb418380e6060a5decd6d085a06ccb0681752c9a34ec6228bbd084e0a34b22830f286e58dc69d828d08920eb4759888ea86f109c41c886b038250dc1555645884e0d341a781fb024a5912b26cd6d085a06ccb0687b3085657ec064828d2a6a20e441f88710556) (q (ReplayFast.packedGroup 6 0x5a0635a87aeacff1514a4b567d8c02111c9db4c81889a52ea628cc5107563202b3dc3a718bd59e6344890eacef152c2a28d5a86d711241b543e98c02111c1f456759192186a2c0c5ff0b01557e00a955eace714fcb185671aa1e48b4b22566f888e3292968c0d10dda4b42b36c5f725061f4ab35c6ed01a20abab33c1572c1a53bab29c125257d586697893f9039958260a081d4abeb19e43c04eeb80623baa778d4ad1de219420c1d36f030518c63188ccb19860e6c66c55b981ae04f40e6544387ba43ea9b7c01d002e0412778cef100420412493c44b124d2a46a3f81331522528a7d3d25506111fe607294a282d705ac3fc41138c1e5822060c0af0182367467c8e0f2bea32940898ddd0832111c1d7845d1136227c41d88012b7237f42a3936d188e51eca23420fa886535a089d5f51c1e030410796192b7251ac6fe94470dbe17ec17980af1b3a33e45df83b5010a151c2188ca51ada4dbc0768fa7022616f42d9881910362314418850d017a075409281a0ab73384470780c1015e3674adc8cf8ac33083c0609619015e10c4a9e8d9d19f2311469e56199a7a383c0608cf9015e36741fb8e10841f57d46528e0f015e36746238423041e37f42a3936d019620fc40e811101da0bcc6b6420f815e36741078d3cabeb0304afa9255061557d6afa8e0f018233e40578d9d2c32505c70895b99bfa1094adc561988a6383c0578d9d188e108cb0c8dfcabeb030492a8306ab731ac491255158bf210ec06b9514a8e3032ca1e936c9f97092c7e54d3981da3e9a1cec39d2b7133d667a81fd1a7131160fe90dc988751c423a420f8182310c10780af03fa311421995d7a1ba54f6a0194570fa1311610781fd015e4374a9e94572a5e3112621c20f015e310c69c80c903fa54f680492f121b9510e05e923e8183091410794430182116c0578d9d2bea383c232889b241254f4a0b8e10aa7b367420c953ca887091410780c108b602bc6ce95f51c1e1064232889b241234f40638e1127a61da4a2386df2885031e37580c6aa7310641985443a47e51fc05e8125288553e607294f89bf7106420d8d0c952305fc07b487d858e0c2243bc41f0f8d21ae33292908f8717e486847b7ab520baa0b6d2dd02da009a3b2c69f0ec90cde3c187aa844f150408a41ff889636ea094c28d08421fd2063c7710f8503066fd96671bba083c17e82f72ca6511c36f93d30ed202bc19b8dbb01820f5c91f80bd1a7a36746b68ca52bae10841468311036a3acc93840c19b760cdc0578d3d1b3a2a4454a8d6d194a2efcaeb8421051a0c440da80ed2a7221dc423884b10d621f43fa887928960ab419887b50f6e0b5c06380c103fe04a41135653887e5612a7cc60b2ca653e2b34c39f0661599e1078dfb1bba18b6a2393d3087e1ee40db8453042a48fca3f83cb023a0bdc17e862c9bf7377417e8dfaab0b113c1e58474864721b43fa8323055938362dd87c69bf71c1c8958df99bf237ec69d86ed1c1937e66fc86e92b0937e66fc8d38accb0ec4ab79322aa9310f420a521daa924872ac8c4232b224db2aa2c6750e014cc69989550a95b007c00c8104a8171124a055433885650ca107d4ad2a8a083ab31c7692bc159861cd95daa73f171c9cf565d89ae028ab2dc5ef2c4959562fb87d4ac43107423155c98dfa1f6cac054ad9ada588405794ad188e36746ee95f51bfa108cae455d3883a574ab28c42528b55866065936d0a8e20fc40e9619022158961d893892645588667c82fd041d42ce2f78550841f34f41078cf8a027110c6dd420f841e0be485987e9202557ee0ab819c903f207c2325013988e032480955f587663772af2c6df0ed21f5aaebc3a11b7542ce10782f719f11dce8598330841f34f46b68c47041e02bcaeb8d9c841f083c1818cf8841f311c0578d9d041e35b23b6c76d0ee618caab0c6950ca1083e146820f26de558440c8ca51c1e03b4af28dfc841f083cafa8d031a4611140578d0d17f6108ca7b80af1a1a2fec211889b10764db469855f5988e35b40578d9d041e575ea568ddd051a558444d842729ed5586064883b2bea16e4a4854ad888a3772968d44b2b6a52b2107cd3d041e311a859c7692891083e21390b3041e1f6c968830319725584146883f10e20ac436f95818bee51b2107cc4719f242ccafd820eaa8717f4aa14337ac4235b2107c0c90866114c3dc820f2b020f5c23995d7170a04b4804833720f1575e064828d2bad210642081c0ab03032405795812a421e5c6dd87f7074243e2afdc3cb019202bc6ce92132b032efc09683b92b01575e2138e0f177e04b40e0883f10e2575aafac427036620ec43687f503820c8415555cfabf620f2859ce11188e02bc8598d9ca9ef0ecc2304337866e53daac0cff720da4e6e023939aa5b310acac047f986324b62097c4432a2104ae095812f0ff156f6337821cab23210c49992308aa3154491855819076482490e8329242955261959214a8f71b7ca1554378082053aa19c6cf2472516a92fc44b2a9142ce69e87712b6d35ae41d81c493a30144859492782c6180c1b6943303b91c7e33587808c6318c46ba83af1b4d18c61ce83a31af9154649891f926450b7e00780170141083e0578d9c8317012489e4175803e004406d40af82ea154405787b90872062c1898455041e06dc2fd84150536546216ecd6b21e1) (ReplayFast.packedGroup 6 0x9dcb908e32800b3e043dd80050f2a3902002c82b000a3a12415c7bb0f2a3a92002c35b032a001447590151e7500163dd886110c620ac4058005012615f4018879d1e693a163dd970a9cc309dc7c08279081e10241c682450cfa39847848e2b1d2e3c1478884bd1d0a201c949935109413a160ca84bd10d2024c729802d057e39fca5497049cc309dc7c08279048a3a1434c8f571c823a947a184bd202a0654431880b10d2024c3d28e61005a3d8c15f94a91d1d3a1613b8f8104f2103c204838d0d4a3a141ad8e1f1d421e5c74e84bd0cfa15f425088b5249a1e947518573265a3a6a742c67d04f209dc122822f10c2218c415880b11761e5c2be97231e763a74719890f032a3a1400284c30aea3caab91c277048a1284b9084bd1d425b7c48785751d115c8613b82451c72387c25a890f1c6215d470e571f9e6e12dc722571d9c823d0c25b8f34ae3738ac78284b71e0558d63dd9634adff5bfc79397198f4a3d8ab7fc7a32dfd5c5e7a697158f463c6ab89c7a31e295c4679487a31ecd5c3e75e84b51d815c36b8684b9097e3caab86cf39096a3cb2b85c7951e215c2678b80691e01488e26d8595034e488ab83c7bd0f7607cc240867b0ca15c163d28f0eae071a043418f04ae0315ccb7fc79f1e495bf62b98f40adbf3cec79784b71c7138de32c86571e652cfe21996de84cb01bc021826501492cce2a186e91c6d2cc65998b3f0de22cc2599c6ed0dd62ccab7dc7290d9a0aa437a50cf8d06433a865cb5304ae094486556f98a22576ab7bc54f01da5bc2b7ac4470c024382b79c4290dd638dab78c6010bce4edab77c3a72bb55bb6304845303c95bae018865f0925062e1a1818aadd327144e3839b13855b9e03580a2aaef09e4abb4cb1805e32c2b72c2bf214155de15f9576a16313bc85852b58d1e4ad2858c28521615b8e86690df04923e3a6ccd5a523dd33d667a8d98ab8b10c40e94b2bab8a2cac29e8b30ab8b152c2a28de496e7571429c4b278a92153c5934ae999c22dcc0438ae88fa310cc3e856e182aa112cb4b56df8fba1f4aa96c435041654b2a0fc3130792507aaf7c91d2bdd5b7620f86eb280a5912b6dc72f100223a2b6cc3b32b3124862f48ace91b3236449056d7883253dab6ac6b121e149e62ff8616871749e41c556d3842e08640058635268141ae21e906aac3717b4b0d53118e9a4c42081c41d020505ae1e7816a974b0f545d256d188620852954c039255152ae21194aaa65f03ec997487b805e434a1fcc87b07f10b6612882d8865f1084197548d8c165232345c4b30d15402e039900a9c6f179c71b546380f6518aa91c1b70682548caab5389883a4e22b4dc5952d355b3e22284431aa15b3621487c4ad97109c0e356c988821052b63c60118b5040e2138102a74b07d49d25389a712071ab5fc6010bfe327a05bd6bf016e1d143ac85330eaa0c0423982fb0606504406f94e3250e5a6457656c38ae60d3a640c0ed19015b063008adaa47348e4a2254ef888e53bab5bc60b0a71570607695c0ad5735043678bfead4f174c2ee8534ad3701ec2575183ad361862570c6a30ca12aa657083bf15511b7612b824923050a6632882990db959feb55857aac93109c0e25643a4aa0c12ae5c4390fad0e2e1c593ef28f1566630d8be78a22119200ec01d001e037205bc745016d2c162828ffc827717ec3eb40b7816e1844b6140b98ba6177429740b78eb2184405b874f05f6214205bc74f0eaa02e4b6086112b4e1f942368303085a5044b2180e5160a02dc09d4b059d8a3ad47668e231d92394412c850317cd02de1898b05020a06f405b84148ef3179c2f48c2e8e435ad4b5b46b3886a1acc1a6835103f20534ae546b3886a03fc07c81f304264b743599648820710ac69340b9a822040c30796c101ca5afc216845303ca1d543ac8303060202e4b53813ba8ce04ea253c5450a9630a209dd5992cfe2bb205cc13b01fe16b42d080b9031104ee007831502761c8205cc1030c1e06e418980b90a5e538c253838f0f2618e43bc56a78c1e079407f810303720c4ca5380b928c614baaaac4372aa959feb53967f0a8a2f9a428d5a70fc915862b08850ad8b129c35256c3ad760c043f256c188e65afe30887e50e9e569aa9bc1b92a6d5af63f296bb8dfa569ab5cc9410a7a24f2b5bcb350a7a2cb2b5ac54b0a8a379ab59c5fb247e02c4a8c56b1984e37440658b24aa3b109ca8e52038872480c3eb567facfe33b2ad5c4370d660d3c1a681f32b555abe0f981f505115ab60648988ad5749bc1a8537581962f22428c31526e90ace33a885083b7180415981da9873179c2f485e5187156262f385e516650b7616e90cc8ef31de4ac456a9801a002c08245698ade15a2b53d49717bb2f9c06580cd17b9370e2a28dc2aac710d4ab156a59076543ab51c40507f60d4a628cc51077a0e9c6274bfd883a106c20f8bfcad4340ec87781091fed5a66b4c969f1ffa041c7ca569f8212042c7b4569d80e2010c052569b908a0772b4cd03f1fce04347b956978c020acc0ee5691ad225a5606680c917a15a4e223959aad232b5c0688ab8aaaf0cfcaab568f828604d496e568d888a585aaf3d2052bcd2c1603980752af92c0e581853d16095a2e2f385e519315a262f395eead0f179c2f28dcead0b10dc0db9583a46a560c20a56838ed2585e20f96172bdd))))) (q (q (q (ReplayFast.packedGroup 6 0x14021930b120256f44e88f3b015201bc0368e9d1e0a01ac6278e6e93a318cc002890113a2010cade930b00d601b40378adf096a3b2256fc4b10bba174c204840f1e5e3c0c7368e9b26362b7c78a490189620014054930b00d6174c00d86330f7a17743dd81f3120232dc79d866f262e194265bd30b00da18cc74e806f1e0a01ac7378005189f17742e98409081e2b7c0d78f1695bf07a41cc824f06b60e3456f8c4f01da32dc29c86af0e3a3332480d30b081201b40378005081e240425a933507320e349b393510806103c9ad8e9aa6cf100c2078f0326b706acb61535186b6093c66853358806103c0d781ab2d863c52480c9011d914cb62e985dd0a712406985806b0c6612c42ee85d30cde240298bc6910a714c2e02184b1000a02923cecf3b1e5e12cc7a3463389620014319969d0f3918ce319928b09624c2c9378f2ea61718cc26288598f72398498587a30f3e5c041a18f4b10b23d92985c5d3090607cc2e687bd0bba104c33d87650f723d3442c8f669cc31eec5708e611e692b863d1879f1e2a0d0c79946f58d9a1c9c37a479d8c6638c43aec4b124dd18ce0f987bb0f7a120c31986510d3619f42e985cd0bba104c3b28ae125fe12fc261865908f212c49858e351c56390471e851d1c360b5403081ed0f3a127c71d86cd0e2a242c48888f310ca1d741168e3f049e0d0c7174633a5fe12fc26184b1000a19e402a8e351e96010c03880a7035e1e9478d40558cf219d432c84790a3a4c5c02a807b00fa01c470f8e2b1c7638fc70d86830a3638f436682d50c664c7e7518e408c6707b43ae83670c664c664328230a62f18d42578679261638fc2c9879f1c814c2e002969ca5ff3b24945c1f30cde00aa930d35d296e4a728aec059032a20aa7b0ced50f4a3ad27abc0310fdd2b863de87bb09062b82002c26100093d0e2cb8f109e832024791d24d11193c463dd86a10f253a961a18f0f1d461e7c7884ea38f763982750c7bb2c4d3a3e25a93f0800b09d40024e8d868638fa730c69f0b261e4a446c659111924562618f2c911b130c99a43438f761ee41a195f486bb1eec3c987950afa0d5c1ae4005800a09e476440f580b6041c07a435da62e4ad21a4c5970f2500ae3de87bb09065582002ceb5000a09dc01583491c560d74718486180920afc963435d84ee21847198595111a1eec1ae48618d0609dc12284b50f46390443093b30f4a1e7471f8597121a38f2430c4b500d2498224fc7511d090d260158eb5000a09143dd87b903e61e8c3d288610cf257d41a48915093e2eb42619335114e22c442d880d1cc2165c3cb879306ae19f434f92ff1e0939867888e8f00b6065c4154bad8f7a177420985d30b9a3cd479584830ec9245632c86551e6e3cc43a78e84893f12f402e8245000a00ac75a87a30f4a21843dd87b92bea0d2424f8e7f1e0600b40cb915c893f12f402e86810f46091424f93bd1229127e34097110b2e127c3cb4915848a1ee43f0859f122a0d5c3cb8edc922b4c9c42e924d266a3af2430c7bb0f7238dc7b18f651e1e165c9c7805b0f263d8434f8f41123e3d2c42cc759261500ae75a802b0f4a15cc787402b922a2184b838eb510b21a642b982450806103c2ba915525ca0bfc16082bf1cc200ac746818f032e2eb49458e489d1b12f498f402b805600b47244e618f4a3d825d6c4bd0f4a3d2c7468f5d09be065c3938bac90b3218448a8eb510b212f4122935a922b3ad42b982770f4a38fa446c7a31c81218633d805110c2133c24c48619d6a1e94b7e46a58056043404843c38f724c2a1aec69f0f25001613b82450f761024207838d04f200147178f011e3e3a64341835d1e4e1a944308f1507862234b138f1687871eec9d987251d0a24541e18f20911b1a0c02d88f911fa216c949880b264e12840ad882a90c309dc71782791e3e1a9402d87bd0bba104c2e985cd03e6120433d87651e2e4984b8386991e46174c0f984810b9a1ef42ee84130cf61d9478b805104ee38bc13c8f1f0d4a091443085731e4921863418657251a1adc78d8727298e3c82352c4c3097a3c5478b869f2e0d0d7613b80051c5e3c0402d8e9904f23c7c1228403081e4bec431880b06ba1a942618f150aea5b0c97246a58f3e3c94a548e81005a4c621aec279000a3c7c78082451d324bec42e924d04ee38bc16082bf1e4239541ae97011e290f0e3938f2286bb00ac32a94bc841b1414248400584f209dc12287bd0f7607cc00287831cc23a8c7848ea100b64cec0ca885d10c6202c7528f2f08f200c4049808d2dbe13042418f4706ba0c7c1e18861041a1a9432848618d1a07b4a42821f1eaa194c33a875d1ea223cc366851b1ea50f0e0248e5b020e1474738435da6762184446835d0f720f0c22d8f590eb21f8a752c2790f4215cc7aa46a584f23c2402d8245057e396c015808d020e04347388f470a3a148c3524ea38f460012742c7bd0f725512730c27904ee1e8c71c479d8f7a1ee439287272a8a38ea002c279081e10241c68277048a1eec002879d2c4e39023cec7bb0f3a589c788479d80b61e7434f8f571d4a40540ca8863101620ac79a88598ae65c62415c4c326cd1e7624187bd0f7607cc32886790f3a2164b8c479d8f7621647ab400584f2103c204838d04ee09143dd8e612e0e0014b8e971b2dbe1e74b81857d105612f42618f2a9057) (ReplayFast.packedGroup 6 0x2b861a186a7078639b256fc3c31ecd1d961768ec08a6314c427680430e1a00142ee85d316e514c600284a080ab135402a44d79eba1e7c7519128893f127c1e18f5e8943135cb4e44139e6219d45708bac88230bb479c928b1e8e0e041768f3925163d1c24187bd0bba104c2e985cd03e619e43b283432e2d0e067a5879f1d463d32176ce1d000a38dc9d78e371d7a104427f85010a6212841c0849b0c6600142ee85d3119a1d141768f511cba3c2c15f907d10c2093c97886791ce63c841a08e8f0bb114c61c0849b0bba174c7428e7f1cb9104671b8ebd070210442988e851ea2197c319877d1e122b7c4308e751cb514c62088381093618cc00285311bca13cc0218cdf00d61d262d680a08a6338dc208877d07023a14250849b0bba174c3968f0b04a2093c71d8f210e9214c2208ce6f1c6e12841c0849b000a17742e982ed1d063a1c20888611ca609441278e190e923952208c005082210247348e47049e0afc73592f12a46037a743c49b0bba174ca754e83893617742e98e5b1cff012415f92c70a6139be3928e371d7a0e0424d8633000a17742e988cd0e8a0bb47378f511e12197c73ac8a9041939be2e985dd000a126c1c08e3705da3af472f9333114e493494988fb0c661eec78992b50afa39bc9c797109cdf3af432c86810c6639d43a48f049cbf018c08488b69cb31a44724c72305d30ba42984e3789360e0405c4cdf87022b7e24d85dd25a523b628181090aa923363de87b90cea39223a4c043035e245a250c4a11d791766031937e85db0bb429844a1800a1d2471b85d90cde1d2432f84a100760e043198005119a124c1a188a711623c6c949880d15be38d402184f126124f2474f88ed1e992b7e02e8e7e919b049498745d9894204942e685d929822332486c7ef24822b7a466c749070200144668e371e8d23364668749000a243427f872d19d524363a48381000a41f472c850519d9233625086330e4a243439287490cbe128401d8381093618cc00287bb03e63d1c27f8cdd139a124427988ab0086240c10d82a106fa54947a9474989420e0431987bd0f7223347a486750e021c943a48f47121b1a049dc48cd894204941c086330b9a17642bd8679068623340f985d30f7617743de80050c66126c33c890d0b42167c4e58cdd19be19442a18ce10e3614ba486c3430cf2126c002890d19e61e0c3de87bb0812103c3c689db19a20e3c95880b8921b19e43de87b9121a39261608708921b3d449f49128919b1ef43dc868127721c9439587011ebe3c847ad87e10f46167c48691288943001470e84a10a0233b2250ce1d000a128471b88cc95bf1a0439693b2919b00144668f17068219d49fc82bf1cb9233600293731c922b7c72f85db119a395272fcf210f4a3d42724c0051eba176c72f4adf809a3924337800520fa2b7a724c0051c6f13fc6764e1d87023b12106c03704191d263a48f4e95bf0014a808e5c919b1e9472d44a187023a1c250800519d9128600284ff0a023a2c2ed8e4887033a44250838107861e9479444a195be128476443c38eb20f0a250c4a10cb2195471b8f3126223cda250c8cd11f623e447e924d1016128476a46a18d0252c2250d293070239bc319800503e619e49b984a11c3a3cd478a8e830d4213b47188e8980ba00b473fc19701251a8694987bd0f76272c32886a125723c0a70ec633092600049bf48cd8d020e043198e7f09421adc39283c31dc9128600293730d020e04737863312c23c9c78a8e810076124c45392931c3a23347888e990afa019c2504e1d8d02126c31980050812103cb848f01094209442be8e2f0f2e4a841c6496184b2093c756800526e619e431987bd0f7607cc9858e411c3a23343508f111c3e19442d085a30326258273fc6331e4a3d1412c824f1c7e4c2c78743819cde2b7c3198005068639fc7aa8f630d0238dc1c08f0f1d1223e474b8f458d6e1c941e18f649d2f09447a28e3e9d130e0478780690d02216c94984a10afa1e5c1ab932704a238fc276931a9cff39bc76e8e891cfd0e063dd86a107021e52744c759068617342ec93170af539fe56f86330f760f0c98b8e890d024cec3c987950afa165c1c093351e0639fc74b93f100ce4f8a99dc3c30d423c4c3198adf07864c5c744933586860f0c034863326fe3a3e45a924d1d1d3a267978e8927e2229c94993350d424ae478453358f761e4c3ca857d07024ad4784531795be18cc00287bb1e2e0d040d693f90ca618d433a83df0f260e042be94dd262e3cbc71c8f511e1200c495a88b5249a0afc24885051cb54c5e7228f1304a20d72782cf050d6d4c3e2e685d90af539be7378e9195be3b22737ce6f15be1d64748530b89da09923bec7bd05ca1df2950c04309da4c227a2c4ed1e5b06bc0544f059c8a3a761288f129d231e0c73683432e2139be7828e9d1cdd3a3e7b28f371d1e3a4278bc04d261d3c1656f83c31eb13a761a1878307865c42737cadf1cdd3a6e0d580a89cdf0f0c736cf590f3e3d9256fc4eb15bd313e126933a95bf001493549018dd23b32319c4b112022b7c93786331cda313cb8f4e6d9cda12ec25b8f2c9cdb38d42598e308c672404258926f0c662b7c7198f2b09823ce465bcf45189f189c627473f8d221cfa627c7b90ea61f8256fcec90c66240476084bd1c4527469508e35097a3ce2480c6330962)) (q (ReplayFast.packedGroup 6 0x18ec326848106521e048824411817e197c44a84b10036104425b84b51f2e163c8788571017a53649b0883b108641cc47289330c36485419488ec8ae302fc20884b50cbe22542589117096e3e5c2c790f1224e1efc012801b002600847ff80370ae24d849c380a320e642a40c78119115a239430d8a78915b4b644569209242a198c24a45718c9218ec28285712245163e00d80130b1d104605f865f112a12c4241801b002644342618f93082243b42c7c1af0145104605f84830cbe22548868ec1090252fc24284110ad21e8c889858f15bd104605f84830cbe2254208910c912b12c4321863b090624dc8858895222924de49b84b712ca44844e68f9e9447483c95749cd8c76190c85849658962190c31d87550d8124de25886430c76120488490ff112b1d4c360465f817e216433c87550cbd2166241848110b243f425c910090b312cc25f910c8cbf197c05f46798906120488484b32229197e25886430c761b02283c4c31f8511de91c950e848707bc0f887f482b31134b7b41278eca3b0c7628a27224102fe53885a9152e02fc283812711ca20ec90494d90a0a539a093c8950c3502fe44a861b0a0e29c42f788e511ce20ec90488310df6536490a94e7007608343b486df114e16b42d088a512ca29cc51189410df6049ca6c80bd024a24dc23b9535017e27ac3f6952d04860564b1689cc8adf032ca034507912a120487f8507112a19e45b994d88a0f225433c8a710ade25042838559128d141e21585ef1666516c37485bd0a0d15be05e865f10b2032c064856e90b31efc324863b0ae31d34380456f912a19e442c8a71090227ac27685ad0b4215c44b28a730bfe2eb42b7951b139a54b45114bad810a3e4242cc859024a1bec5b9c83b167f239430d485990b22516b3a893090b312042438859242919e644a8a710f7e18ec3268679128a23b405787710f0216b40df8025002612044b3812d029e423256fc6430c9a1e4a33cc4810cf243fa44ac89514e1289e3128621244d225644a85a9152d22562f78a85112a23942d088a99152185a476c945015e289a466c503220522a62ff8a8c912b10ac41d92092c025362430c769024a03f242cc7690af51d963138ee10c4e187c3118ee5244d19e6313865f890244221bcc4ef24d50dce1bc83728c6718d471245df820e02322edc05702161314048455380b2154a2aac65b0d6d154e017819504a6024a26bc4290dd6179c3e344138862545a106c65f041910463d2911085db12cc454963c80ab17cc59f4005800a0f0c7724005800a015417690a10f7249bc2d484110fc23d3a1a1c42b2456539a176c00500aa177c766805524de0bb42738e2285db0154b8380050f720bb427283430d3a104cb7285a90fc2154c26b8e9d1eb1154e3968f5889af33ac2818e62882701541a1867b09021eec0f9952488230c04af6434380aa0bb4267853b01710bb69378055800a015429d876505da538c03e8ade85db0d0c3b2928b05da015431984111e5e3c24018865f09fe016c24888ab1162225440684130122093478f87b90aa6155430887251eb211cc3f344138eca4a2c17680550216043473888611cb510462088e610ec9104602a83430e5a1d9417686331eae493447d94ed082209647528f00882318cc176834300aa1cb47ab924d11f653b427f800519d64ecc33f8f130e8a3c321a1c7652516120c17680550c6600143de87bb03e60d0c4668f311ea200c42808e5d009210447ad869b0ca219e47ae84131e16094402d8861057e39cc10b810b0122202492693f10f4a3a2c1a08f20882723343b284111eb6001403e93208823233402a876508223c2c00294e30e1a14ec4b04411919a01541a18f310a0239743b2928b1ea20bb4018863304a245944308e7286871d949458859000a33b43b282ed04b22334790834309ad0bb620882ed251638cc13f82a11e5619bc02a853b0c6600143de85dd0ba607cc466907d1e7a395c32f84ff041a22ac48184130e4a1ca472c8f3e88271ef43dd837d1e7e1a443a08a7b0ca110461768ec108222dcc20988cd1c75104e17681f30826010c02a8633000a102420784db273223b42ed930926ba140474a8dab1d5a0d9c76e45db800a3b342ed8e5096e7104442cc8cd1ea110462088ec91d7a010c0028409081e2164476935c95bf4c844b0c2e32d4d23b603884db2732029c98481af0721216602a84ff1d5a18cc0028859049e136c66e485980e2010c00284db014e06bc75a44118822120c3de87bb03e638e471e869b0ca219e4362ce3f0f3e4c7a208c0550c6600143668729082238e471886550cfe13fc3628e191de64ccc45388ab1206225437988591c3623b471582e329c523b6718847903da093c4788e2f0ed63a3242cc72911d91b1602a870d0a762184b534411800a136cb4e405580aa104417686c51e760bb465b46c580aa4bfa24fc7b90eb238a202ac055093e1042298c06d0d89127e3b2851b1da101562088adf0eca14c433f849f0e4e195431980050f7201544b0924d09aa3ad412c8ce319c21d6442c8031041a39e43788caf057e398a4b0c67f0e4e1b3432a8633000a23ec48586b729da09645708f0080ab127c32a86331c5e015447d86b70f4a1e8c4b08e3e80ab38c424f86550c660014926820d1c32015483e4adf95be1d92570d35329c52b7e5708ea315bd) (q (ReplayFast.packedGroup 6 0x275448087091366439a480c0e110260bcc32486430c76193477889652091204e18080e08e93525430a40e190260384472883b0e910386070853b0822186c54b48b9878a48f242cc60b0b39204e2fc8431004255d23cac4e90492095c8c54765944e43723adc11f08291c261e6816f072515ee32186490c9a18ec7788965209512062f39257114903862088a9701c22a642bd91190c92204c07086490c76009400d801300421204384870506060bec724950101ba02949d290d31ce2272c4c38b04890315ec0708483090247248d991d9096a29944f3801300420374811893c8af71e5407080970dbe15ec3ad88590ec91d6e3ed875a8af71e54070801b002624042bd8303014a39c23cac0e10c8618ec36080e10c8618ec18186c68ecb279c53286ed14d10386009802101ba192431d80e10e0a1d94542848113991d264cd8a852a1e2812070c7650c86120c00d80130c9a120407084330fb61d242798303014242fc0d781ab034e1e5445c47498c92204c07087db012e120c961946c81c30384009801b06061d22070c94108222a5c241848109e61d540704941804210c404b8483258655d23b2c483012e14cc242852f0c1e104454b86490c8618ec326894105f63bc22bdca6513ce1bc45354571897213147da44118eca19e404bc0970af615c454b40978af62a5c2088e610af62a5c04b8607131510462bd8411152d1f263ef87c89cc316a45354b05a036092c8104adf950a266c0658952812f15ec54b80971d0e1f642bd8a9728fa025a54cd6b90a8a152c53248958aee0d2a2bdc0970e8a2a142bd89530e871514890457b812e14ec3a185591129121e2408487028215ea546cb73295529fe28084ff200127fe22396449203240454c89ff0dda29fa521c44508c5273687f8b052231259eb6d861a85d30fc41f282b0812f0ba404b85711549251e521878d1519025e17480970fc22a5c4a0912081c32b7c070451fa63222f2174c6430c921c8c17485c70c0e2a5c04b80211282251c21f95752242103617987e885d3190c3248723012e120c24282e8812f190c32487230c76120c00d80130902147c4b386270aae188c4e687b9244e100436087d5081a025c1788e96939b188c31389cd1cc2489c321863b0d82120c240970f1d913986321863b09061204a5f90b10906120473049679d22190c3248723152e147c29d861b128e262c17989669d2f52fc78e4e91952e14ec30d88e52412147c4a3898b153e29847488a84912b22545384e919d0a2a92747d4992a1d3a3621392d09d171ac48144e87954a02fc4cd496791ca48244b38aa494f748bc0ef49478c92190c3919255153e26ec4cd8a850c02547c47288ef1076228ca878e87140a0bcc53049419282251c2a28a7a92cb25944a34e87888e58824a0c54312813a1620f945a9d07107c2db4e7fa9de481ca59485990b2120c24090ff221612d488b4e758bd21074b7a4b2b8bce107cb7a4895890222548844a118bce107c97749b193622844300844d276d2c9e5958543164d39c624184811ce21ce425a8e73897a3eda738c483090246a428391c69173120c240910b214e43bc88b90ff223e41c408c8193117139be46388e89cdb4f4c735c57728fd144628884609cd35a944724e63887a1bf4b2a4e61a9aa388272dd41511c939662f491f69caf0f1423a4e55825a0672422c8450c3534e62268d389ca74814ae04e498fb6511c37e85fb087e0084a8c4e47a8221e0271fd3d30e9e1f5a71cc7b90bee489a717c5fb087e38bca234e37887a5072717c6fd2a3138963ed8e1d8dfa51b26f2c78d22ed36ae90d94b299d710fc3c04ce3887e07522bdc5f90af525ee216897a99bf516c374892f118e142a66ec481090e1dfc2fb857a996f12dc7cb4caf8fd20302493c31107421e344934bad8756088c8bb4993883e50d24c5c7b9036e17ec913497b86260f141a740e19316264c324863b0026120401080e10e1225eca2286f1126246fc81588c90a02186a59fc313078a113c1c64adf817e29fc324863b0026120401080e10e1227fc068950f203e40ac41d84ff167d22562419115112a12d48934a7396e6543a4c3c98714ca03444f349418a9e250251dcee51dc2489a513cf9f049243a250dc54f0c3127deb1596e293d7151487049cd94ca29a4324863b090a121c53587010dd23b2c7af85e09367088c51d4967950a51145024965936603b450a4937937603b450d4901920229ec37889f692031ba437589ea91db114c9bd48ad8b8e119a32fc6010896460a2c7c3a5083e5be430d4571817e10442b8858f0cbe16a420889870bea19243218483090a121c30385e11c9202e232fc5f125f202fc20885710cbe289a33cc60729b5197e2c78483090a174c77287450a5d163e2ad8557082202fc2b889870bea1214243858f0c0e17822c7c557082229a43df86490c76299438089008ae306dc2d489868823120c2b840bf890602fc20885718ae2197c2c78ebf0966049a32fc4831d8212d425988951d91163e5138679024d15c62408ebd22123ae45134411817e12c424184810cbe225420890fd220212f47c885710c36239490492150b1e06bc3d290ea8b1f006c00980a28ae323b42088481090643f405f865f112a440425e8f91037e1efc18f858f20de04b42b88967035e43aa2c7c025002606ac0a74571863e) (ReplayFast.packedGroup 6 0x3ad432d87a31dba4e64760928d044a0d72209c0b9069209bc2088ce48723004c209426f8da202e4204840f04de02e438986e31dca0d241c883810efa3d0cb7f477d800a103c201834b03623a545c68e23032239ea1c8c005081e100c1a583910d4e1eec3dc83c30f0215cc33892f30ef91ec62bb834c8efb00147608ea91c463af47628ecd005e243238fc06f04d64dc2389c0b9069215dc7b046e38da23b9405c834907221b8c1e189d08dc71024207826f80de09ac13781a701511b4677280b907220b94171932c8723103c94e859308121a8cb4d839124a649843dc82f705f21f8a137c26f072208ea34cc02f00b2024a208c0050d3210447764699800a09541278ee8893f1a0c487441184aa092c78043499d923b9405c93d504da0d2438f96351daa3b743d08eb4870300141c08eed1df20ca473e4381a53e0c9c1958e8084e701bc139937086cb0dd495586a486c7016c65842258d323b4205ccee5093e3b9400288a90172196c32a877d1c5a3bd205cc2251dca02e41c088a90fe61c4c756805b06ae00141b1836511f623e447e926d2526202c23986d108223bea368c05b000a3a843cb857d256a3bbc208c02f040e3a4c04943658d061ee41b2436391523b9405c8381044a1fcc75686830f720d8c47d83658da21ada1b1c41106ca22a405c8ead0d0607b41b188f288230e045374365817222a411287f30f0e1c4a1b1cee5017210441c088a9044a1fcc3898ead06c60d941cc87b10f7237c467284731b8e107c22f8899113648243718d2d05e20bfc6ae8def05221c3c70b888e8dc70a3c3718e0d111d1fce002825104ae3ba2389c22511520e0477280b9082200143dc87131dee3c34239868300b608bc42d87e311f21c942aa4713844a22a41c08ee5000a1ee433f87f300b608bc389885b21a623e4239872b29da1f8c3a78ef48fe702e475647138cfe08bc42d88f90f721554368c7251c51089600987f311520e0477280b9082200143d88e351c5638f47138e1508e61a0c395865b0496155494688fb11f238cc926926d10b6166448a8e1b00ee251c05e80b112a60004032820711be387c150859b1c8208941158daf059e4b2c18481810e9e12bc71d86452c7a402c0258e30844b1084112836506221c4c36886cd24e1254e0028e2704961a0c2aa88fb24da251c05888f910b608bc1ab8ea11c824bec70f84730f721f8c0d4859507c20bfcb084947800a389c3dc8e19006a081446f8e3b05421d3c38347f391520e0477280b9082217742e987f30a69245616a8061219d1fce00284030ba6102403587f308e60a0474a81e51d5a3b147688ea900ca4e44395865b04960b3c86748a991523b221c0c8a91d924c6c1c085730d8b1b1426284bf1c611b1648a8e348703274436284c507012506094889a882311cc3a284108efb001432d86571df102e677280b90e8a1df23ced70d0f3902e613480b912c2538a49bc0051d51217e42f86b692034ecc8a288fa91533b9414193d4912b1a3c03494c286931eec204840f071e0e3434983488e3f00143dd84030f72103c44a871e90271a8cb4d4709808201b40d180a28cf318d43c9464d87f6119a321c447083a17a4ad281c68c770ec473f45fd8a9e43820e4c42b01a20722243c0ad267910463dc87e2824f07f415740e181c22da41d98b6481c30ee41df8cbe812f003c97e4021883250ea009c0130b5a0082009c41114e22a5c070861b11ca20ec54285e5012e004a070c411152e14f454240139336190c00940bf883a5bba04bd411004218ec32681d119d6121a009c01314c100860108a97024e008454b809701c100860098a61017e00844cd44838a9e5662010c02112e22a941df85e717ce120a010c98b0bfa008447788a32a1225c2010c0210c2d12162f38e82817f02fc242464981c65aec3f440bf92a6004c05f88e5107619244af8a592956288466e81252c36292a324c5e911ca20ec0df8643883a2b7c0e344858bd2120e04b8483090a185c30d85fd0a7614ba2bdd01711c914e620c83b108c1038629d8678804b094c77540138026254a00dd3a30429004e009946b08222a5c00d80218bca2a1200dc0130036204c208860f13161f842fc8a3a80371c242088a97012e1924321863b090612143268ef10a7214cc305853b12e222a44719205137624dca1489b08027006c00980e10c92190c31d864d05e63bc449b89652091006e0dc860f1c723a1a009c6430c921c24326863b00423bc43c18013012e120c012801b090a25c42bd85390c16251c0c288b9889e22e2010c01312e21c24010878308a606e42bd8901128e3a1c3068e3892030f1493a457b88222a5c2bd854f145a2a344cd470985e60382009c0e105e6004a2bdc813153d004e48089410c86006c11f8709102618ec361878313b6261c4a3801308e654ec2bd401393b6190c31d801b047e1b0c00992870b4e02924c3c3cd0726069c94347098f065484384894692830bf4070490192020384179802181c2009400d801300420bf49d2490192022504321864d2a421e4a4a0c0e105e6240432186490c9a18ec7788097090612144a04965812e190c24184850c9a2506b5b87929203204c07086430c760bf417986c31202270450a86b1224924f6873912d05aa4122480c8130c8618ec07082fd0d86240489286b113b5240607082fd1026)))) (q (q (ReplayFast.packedGroup 6 0x1bec0928353086a280415490da9c5b0e9c51f4e2b886a0b32714c3fb2b6536ae2f3841f076636ac4524e278bce5a2470fd24524f128e651c89e09c3759042304e178f1a1eaa706c60119c7179c30b4b0581920702518c5fb19c50a261448a1d14620ec44ad49fb88522cca4fac9e3133e27ec4f889f513d2107c5824a3d8c2e491cb654a39947a1bac51c4ceb897e45225a9c453086648d24edc1f50032008c0fc81852baa062222fc92f126621c445195f707e2117a4d1c43b01b926468658b5321ca092486a49618c8a18f40fa81f321ba43a41258249224e42c47cf40fda1ba43ec19280fc92b32644375897889271da419840fd864e03f21e7c60302ae276a1c6c4232c490a26144839f07362572144c959074a287a08bc0110032007c7068117079e0e343b482890926258406c8ff7050a1e947ff449394520e341e78e0d002207cc00f80dd092525a60db87b9087e48d2249cff3064e3fda144c1f3022e07d41e78289071a0914706801906ae38647f98ff51fee3da43328327005e081c427885b264e313c7fd927d200d0e361e78e0d13460e3422b845507f615dca56863d0022193c0fc81f3003e0d2c3c0947f01b23fcc7fb8fe71fd60c944b4438d93460f3c08b82451c1a07d400881f903e6007c1ab838f071a33ac06c8ff31fea3fdc2bb85731fd63fe47f786671da6213c42b885b115e4c9c2498ffb0962166a675c1f5079e07e41c7863d0c9e33ac3dc8e4699d706dc31e801103ee00640fc801f121a105421f92de9347004400f8e0d01ba40124b4c9a301da281a1e7c1171c1a004400f8357078e0f3c06e8968839706dc09281cb034220c491a889d08821172594c5e724f125a6594923f12d1275e4ef877113f525a631e864f0f0240144b48ceb13ae020c1408f6899d707d47fa81f31fe609141958feb05060a047ff8f690d06016c043822f10ba15d485e8ff892d325643b88968965307d47fa81f31fe609140088023029e3fac01c89d70656401414182811ffe3da4341805b045e2174926888d0ae63fe24ebc1f51fea07cc7f9824505060a047ff8f690cb61a0c02d9552822f28044ec81171c1a004400f80dd0fb307d40f98ff31fea091c7fb41179c1a191431e81f5002200640f98e191ca23fcc7fa8e4d022e092c1248ceb061a3ffc7b4905520a242c43a58ffb1ff23ff41769000822f383470c8e4d1ca2385c1cc86450c7a193c0fc89bf08aa045c4eb8433138e0c3491f8977201226cc3ec85e9139d275e70b89bf08aa383470c8e510732275c1e28b29138d275e7068e191386275c31e864f0f021dc48024e198022007c06e4e179c1a18f40fa801103ee006432781f903e6007c1678e1701b206dc9b4844f08620f341e2841501421ee47548ead1c461e041248ed513861dc44eb4e179ca2393467583049c2b06e4a568eb125760a047104e0d940203345404dd9ad261192675c44f19bb11bc91a4cb1996225e406589e899630334b564b8d88aa0bba5b2c9bd019225da594c01f003200440fb890d01b207d40f98ff71fe63fd472683c7079248d405084391ed209244eb89bd2ae225da57dc0cd01962ffa57bcb3115ee2bec3748afc960b18045994adf815e2ca2552c0150016036a3add5cf0df511d6229860924225bb4a4581b90f7210cc98a87dd08ea4d1c3ad4a9fa9ca077254cc31307920d3a54bc5ed01964e22548c4452ce12a1622395a12b8129c62a5861a94d7055cb4b4a698a8a4d62532c54514c31794b7a401388b2004a52cc0a31f1d28b621885f527b228b42334a4b8c1e28ee9059211094128b6b7689cb2915289e30095c09443107ca02846281f70a5406a80fb28c1285636f95a6940b049441d86fa906b068441a846093cf1064b2d40138c124d8c00981e493b7111cb0681dc93ab0efc20f8e7e93a31dc41d995ee86ff0dfcaac42c9805e092402d94fb045d0aee15d82c90829272e05880470025270690583fb257926ee3bf96472b4d26ceab79490936317cc304843f08ce4f640bf936303ca02c4009499b825a0ec4ab781c08d33064434c498b8cce1a64955904e930f1b5434d840e92e3447c824810b1f39259608791f3038d1a7634e82e506e608f2009c0132419258600995aa92bf004cab1429980260a624a9c01324051ace00986b2928f004cb47490f8026560a486c0132d0922a6009966c82ef004c0bb416d802605b232ec0130cb91fce00995fc8f3b004c548417d802605f23bec01328451c4e00995248dc7004c6ec46d180265772362c01326f9194600992dc81ef004c07b41178026045a250c0132a2d05e600981788827004c92c429780260a5a208c0132505103e0098650804f004c0134403898258f21e1c059032a02321b1c2c7258d0b6602d82d906c50e063f080c086bb042c9534349809a42da137c2612169089613b84a081733b9405c834904de08941e184110d4e00142ee84030ba61024207835d0826166cb4d838f0d3614d491182890d8a15d41a5857307023312209c35d0812103c1c68ea1082615cc3688f4d097e3cd2368c6d1097e5c52368c5732e25104e1ae8409081e0e3475096fe86bb103c4e886a70f3a15cc0228409270e0e34b7f879708260d742d180a88827167c3cb422584de0d2435380b91dca00142098289044a0d763dc87e106061e6a112c411000a189c7628ead1d52) (ReplayFast.packedGroup 6 0x1a4433782790a6d29b62818661040a5594b7d40f585aa03d498193c094c733145f78cf919e62dd4a5592472a19294e20e85b6948b0ecc2884a1f883e568215dc005057526ee2fb89ba8c77106431d426f800a09ba0e4c5ed03910d260028348892b00ec24a49b184b2457237ac6550de9141e25f85068c0b17c43024531808214c24b4c969136109ce278827286f30a141bc45d9897217624fac00521b127a60028ef49387001477e432388420c8a4d5c1b92bc5269e01d93c2933b108c90e498faabe58423bec60b0ef9263622295d885331c4c14c40c78842031a4c4c3ad2819173e00285ce930b10a4a93497f800a454204ac2530129098e00282628ecf0014aab431b86361d9a4bbc54b0a9e3382391c5e719f91446288861687f31ee4aa4438f883e49cc44d920928b62a020baca5d02ea285c32786450f2644d40fa90e90032008c22c8455031a42bc1b38a3e82eb285c00880190046007c2cf81750bce17ac53c41758b3e1104b6e845902ea1c3432586450c7a1c044fa958f05e21b0a0bac175225e11b4173c12f0fc505d6325864505cd04be4a7812f02e90a261cd83112a7104be09785451501070e91990e6825f070c097843f0bf607d40f9801f2aea505c3aa875905fe55ec4ec41c3825e298c39182890fd104be1c79255038626144b983f9017a05d4300812f131e153c1c781f703e632c44c4843d0bca547c166967d11d223bc36f82f101ca2004451872f12ee1c34a818b8d12fd0fe6144812f0f7200440fb81f9003e263420b80db1c9a0fe4804498d930a070c4b9817514ca26224c2c1c302ea261432189b6930b070c0ba80cb135625f620e84470c0239d423181092b35070e3918983134e070c0658a4683871c8c0ba8601025e294c2a789832936278c21e85e90c32239441d81f903e6071c0e18423024a542c50f49798c02289c2a7880487f338cc20a438f8e460e3c4aa8a5c871f29b452e417585122a4a097c72305121ee400881f703f2007c0ba82f501b20fe46588e4d05f204bc21c841508b20e3c2a289ab1312190c523438f83e63fcc0fa8ff51ffa27643ab94de825f07cc008801f01b23fcc7278117025e0f6c3ec412f938e25dc4de89c513865ba420e85e908860c441c7812e87f3004400f80d903e626340578a2513e203247f982f903fa273a0bac1750e460a244ce83f9022e32c44c28979149e263405789f1146e404c512839b2a3925e60fa8ff50a8a3ff43a3900305aa285a1fcc99d022e1c8c1448cb112f226141fc8a0d12fa28242219670930b261453a43f99c9e392c4cb85ed084e543c8fb883b23f2151444d8a4f07f228da4bcccb113e225e44f489e30a8a47d4ad8499d83ee07cc21e86fd05991c8e14487b9002207dc0fc801f08662d4c39182fb295a385418080db19620c0c7268fe7082a24fc23487d9139e26fc522899c9c3b07d40f98ff31fea3f9c7ff900305aa092c4df4e158fb610cc2fd8e1d2ae91c8e70a896908a21c8a531d23f0c9618f453194170e09385639187b905e60bdc008801f01b210cc22892350c8a18f40fa81f31d4e39345b286c32a091c8e5a989b716a61c8c50b94ad01da11b4825472396a652b421987b90c9619140fa92350e46285c7558e6505aa3b3a536ca812ba6265a531d44702e929162a28e3093a710642fe49c9816e02ba4cdc97f019227824c8c43f0bf638fa4c2c9e9148e262450785e923f9258e211936c8513007c2f98289087e258ca17951892c7258c14489691322261422c845512b6119444c889d240a20c44b68a3f136e055492f8a892ada16945364985851239ac4b1845b130a0a224c8d1f105112616835830892c7258c3ee8a5c92c70a249e98a5d12af15dca074955888a285a144ca810b5625543ee817528821ee41448439132e032c4b18a530a8e189c7fe42898022008c0a7898507ba0a244ab8ff6930b1ee40fb81f3022e10f416687cb132e032c4b18ff3200a3fac1958a1e92c707dc0fc80cb2ba63934b64495d883a266a4abc0cb132d25562d58645288218f430385f30c52155c36081750f7200440fb801903f2028c4ab96af073226444e4843d05e2385420a8441130a25744aa8a9712c526164e98a45130a2a5c53149d3810e3e7a4e4c5f30c9618f438281170faa10e41ee49918c9618f498a82fd0e09255e0f981f50022006405186450c7a1b044c889d31392255c35780871f2d2e360fa81f7171938e6234903a96a706e43dc8b529c6b15dc9e94e3388da1fa2718ca2701da48ba0d4c1a907c138b621585e71b320cacb0b4e2b83ea07dc0fc8eab21d23ab49d649ef8856118c44d883b29b248242f389ef0bfe4384b0089e89c530e8c23043438b3e0d0a4adc3bf074e256a430c5ef083a118c4309616927f283c4d580ed127d386e9989534940b07e40f9936a90c31da444d8a0506a10e5e1a6886106950e3e0d988991136223c41d82a32d950d0e4cb83430c9e19143c98aa1072e07d40fc81f307320efc1d9838f12da38a451443978bde07dc0f98e1b14020e5c41d920929b2539c45280bd0dbe38ac5144397883a07d40fc882f113652cc23089b7088250641c7839712da0544859819f129e28a404283c713b1386e2f789b3129d0d0e32786450f26265c20e81f903e62a845448a3f1c5a17bc221878d017e4e241a18e1b11361da43b8883b1452)) (q (ReplayFast.packedGroup 6 0x52e4167822d200e4d3482480ad06f2447c280810927c244b412980d3055244a447b84b109ba121c88942538a02199c408880f120a22acb7d8375225212c447b422d80de094c9a6822c84a713bca79422da092447c116911309ba4fda116c0f320ee1a5c11684f1260e44c2116c08d220e12cc9f888a725264a8c10ed3e1225903ce07982731f3903ce137911f011a441c76c807f0062130411690ad00b203cc86d931306924dcc87c8075226206544b88663011e2024926849109fe14048948267200d03ce11690ad011a441c137911f098201fc12990f9269a41244b8821d095244a40798e712259094e046910709820654129898a845b08b4192d301222508b676c80790692436c13890f90d2e56b4116808d220e09bc88f84c1006201fc0fa805d152625c404890bd10110b663ab916084df45843a99134843b042c046910709820b94896821d01e713fcb1e872901e508b676c8edd04a6436c02690d72b7a0b8419c921e843b12a48944201850a3e72046c575040243e40468e472249080604691250402068e34081a322250806046912520ee3b6476e821d21ce09a416c8f9d045a00b486d80510cf6455c137826320fa086c889807500f2401c15a84bd209242b434e810703220802116c21d21ce09a416c8f9d011a449432d825708d64c848968325045a133c26f9113223e017448f4325811a449413482d91f3a095c83b832506ba20a2116c21d21ce09a416c8f9d08d64c84896808d224a095c1169007272a44a439390770aaa0d7447d446b811a449412b907700fa01e488990ad097a1a64404835da4da134216cc04509ce06bc8a5422d899a08748738269011a449483b92a9109e209c116832505b23e72192c4b104d212f4889924b26ba4a749a790ac845b41dc95488571016087487383251f3a1a644349135215a063c2399382843b02348929077043a436c125835d064a3e7402d822d0096401c2b991312552213c42b880b0d4a4d9488f90490db638fa116c21d21b60d741928f9d045a401c266805b011a449412590772552213c42b880b0d4a447c26f846b1c9108b610e90db011a4494125835d064a3e7402d865b20ee15cc89892a9109e49b442d88fb045a1adc1678725226a11cc43e91290e5a447c313939c86bb087486d835d09c33e7414082d886bb0234892824b0442016c25e84c52226447c28d88ff109e216c1ae822c89a34aa4266c573226111ae76c8edd099a44a423582a10552401c9aa86352b5240bc2b68589095d11ae0469125049641dc01c822111be213c42d822d0a360d7628e893c843b1d7410e42d989623cb210ec08d224a08741288f9d09ce49ba10ec0510cf609d410d8ed9043a25fc2349501225241f4803935722620234892907705b23e74192c4e726350b6632b913505b221a440588fd0d6e1c94396911f0c4e11aa16cc18f03220f841bd90ac83471a0c33f90e7225a01f4134932081eb4ae4873408d834619b483b84e501ea02347ce93492795023683b81a301ea447c824808d267e4f448b54201a29e44b2046c10b005a015c122828304f209b487c90db21ce2b8c192808d1012059493690ad040e4c04315911309760d7207ac4e520921384a7a900721f200cc1bc8f9d15c603d4122827904da436c192820081eb138480387570cda4a6c39f84d10d2e44b488990e7049a03d2100d0e72092015c27090070bbe2024403926d10b608041038205054218ac894822d299a24f20d1c1a300ea439c16c85208b234f5489a41a38346148686d84e524dd068e0d1934d21cd068e76c8edd0346148488f42d985b23e74124802f00e642b42ba857320ee44c40c88579823221520d1c1a3224a0b647ce82490b220a0c87c8579096212ec88992810a5a15d42ca857d225a41dcb3c90ac8af3068c89282d91f3a164414190f915c60924017805b0126202493692af226219842bc90768cc3068c8928591050643e416c8f9d005e016c1248ae30126201c404926d064a081c33091290e964ce4724c6db22252b8e0cb857520ed16460d1912509ca068c89282d91f3a09242c8866d15c604349aa900691ff15cc83b92a92261164633684bb22be444a16cc06b050a41420d1c2d9200e012c058859122521cb447f8f9d00d6068c2588e48834701ac025824b0d06196c35b88fb11f249b442d86db2226134c05280a3050243e49449141034523fe16c900701621644894872d0096092c01784c529da23ec93688df05424b1a16cc0e51dae3b6c7308f9d00b6131408688ff05b1398603584e71cc139c682691349cc30114724c0a5050243e4723c5731c831e9489841a3a0ee068c8564e3f8a3a444a71ece15225938ce29690489c2b146c88f4ceb8a3644b2670c119032621525c6d381220d1dae42b88af27010d1e33f872b048a12fc9d988fb249a196467592c90062436c13b8f9c867709145c6876b226252bca018347067643e435c8ae184b23e723b5c67f0cb211e43b5889303da2b848734b8da6e64fe489883410f4a43e2388c4ff0e5619fc25f8659091a1b3445385990e211fbe9f0912d21f209ac12a90db00860dc489484e709da441c88f84ff0f4a44c49b9913d068e0cec83b86b900760a843f792490de92d4e037804304c52a4e1b28025200e29e64e59076923b179c3b8891d114904ee21f813a94eb003c00581888a6f) (q (ReplayFast.packedGroup 6 0x13fc2ec8e5f116a401c92682bf25e212541a0907680eb023c0469107004a449403a90db04ae3e749f084ed225a1c4488f4075811e01f4122808d220e009489286591db201d4990912d0cfe1c9c3668b5304c63e740249007041a141445388ab115e4a4c2cc890306fa1bcc150833b01e901f6012912521f21fbc5704075848a0094892808d220e3b6476e8015001601d4037807d20923e74889825921f2455c0f682bf056a401c34e8165041907b68ab821704360cd431a863724b608f414f8372834719d4160950104320034005833f066a090492d863f053e0dcc11d40ad811a441c012912506c6011c9dc9076811f023c7ce808d220e00948928f230159060e01291250cfe33aa056c08f1f3a0094892808d220e22d448580ad048a096412882570d621aac87c90e721b603d476c8edd29c6459c16782e5057a0cfc89694570e2a1b34894416780b60164873924b215902b6404808d220e023c7ce8031226a02b40c7809300b6016402e90e7215a204c88940f5a962444a079c02503464492056c8fb101202348838025224a196405686b70d0219fc88980f3225902b64048025224a3b6476e87250d5202b488980f3225a1cac88f86270b621f842fb858c81e70234883808f1f3a00c401291250a5a41242ed8e14815b22d40469107011e52c47ce408f811e439c13290db04d601bc05640d386321592052d3f704d6538c99782e126ba0d5c35193a120924a742be806f03ea0094892871f0b2a41dc856811900be4c6c87c926103260c640b380271052010c936928921b5023e0129125011e093c069408f811e436c05280ab86e244a2052c08f21b6029488982772d3902960469107004a449434186591256023c86d8043004a449404691070e5a447c13b822522260294055924d041a401c15f95a8815701a445a937e811f00948928683011a441c125808f222603cc47d93b3015644a439687271c7902ae055808f222601c4056d37120ee02b4069d31b21f102b60129125011a441c3b592888157009489286830496023c889807101e623ec05591310ce2023488393b30e4a217414090f9202a42b489a969b0f961d82055c08d220e00948928f070f4a41dc87c828126e1029e0469107217a22d204ac6470e09023e0469107007a0094892824b0cb2023c14090f9012a22d445e926d10ca081c1d09326812b0094892806926fd023e034808d220e0094892937f007a092c34188b5117a22ec936886511fa237c9e093b305420b3c3928306804b023c87380a721b602540128f9d011a441c9c088a7252602ac26e818a815702b42c840a7812a02b40128f9d011a441c33780432272444c27880d320ee03d40d780ab014e1b1c898806b0d224fc482481658fe244b207ac0251f3a450c85684f104fe0254056808f21ce43e41c9835b19921b2418083bd1b45034e0128f9d09e202b474d4095812a02b60128200812b12c404a90db0cde02b489b9112815b023488384b3223e00941bc8f9c812b025487c84b1004a3e740469107015a444c2598379223d02b60469107007a023c8738247004a3e74038869526024dc498390ad20ee33848984095804a0a1c7ce4025811a441c01290f9012a1304a7a911e812b009487c808f21ce016c0469107012a436c124828329ea447c1b29007015a44b4069915f22263b9c17682cf22521d2c163830681a7023c8738689049202348838667006207b423c86690cd644a4898840309fe1ca436688a7115622c447889030ff61bcc3b78206815b009487c808f21ce025486d94f5223e0a0c046910709121d0489486c90806136472488a6812b009487c866f04fa457c889802521f24c4c83b827d0cde023c873805b011a441cabb94f5200e447c0868fed225a4ae445b88b50e4a1ca492686c9225244d49f88473252e44c2012c08f21ce016c046910700620934012809510c6202c45d8093032a42b4980818a804b009486d808d220e12c425b84c12226447c34a94fe812b023c873824d00b602348838031012a229c458880d0126065485693011c91025604a9113004a436c04790e7049a016c0469107006201fc056904901a6146c88f8971012203d4856862f02ca124483b84ff04f21bdc89440f5812a0c92056c0952226009486d808d220e147488f82792aee401c280820d091e44a437b9076812b009486d81f3011e439c126805b011a441c01888eb27824c9c85682cf06ae02b445e880d012a024c0489077031e013408d80f50ca2060a07ac02521b6023c873824d00b601fc4b880d309d614da056c08f01e900960568025101203ce92680f283174ae488940f3811a2e32069d0e7225a24f48b74025811e439c02d808d220e02b40129077049a00c42a990ad2602444c04790e721764abc2bb9130815b023c873824d00b602348838031096212dc2609113223e1a54980851d0eae42b4967835b22624abc427885b0452146c49e408f84da023a04ac4b71d11023e16c80f320ee023488380ad1f3a447c260822d031643e404a90db01a600ec9a695772092401c02b8501011e269c404422da69a25c20c5c0ad1f3a09c48568059011a441c26080d301e641dc01d808f101249349f89131045a401c0c5938121b508b604693ab220d034e0568f9d01e641dc0cb819121f209c485640ad811a441c079907700763b644fa806f21b6) (ReplayFast.packedGroup 6 0x3b8420f85e70f661c9407e816502ce0e640ba8a07143a1114146927306b24a620bac01103ee00640fc81f3003e10dc487834d08825a0a0b3c24508ca43ec4508281050623247cf9127005e1a0c32d820724da23ec538855482cb50444ef40fd814a0be44a7811701ea07cc01180a721ba179c07e812fa87e119207ec39b064e5a34504402381ea029c3d98023014a253c52780fd13e202bc08b8a25146e110c1cd83112a22226c09789cf05f2284c76f8128825f07cc62240fd8046293c07a80a7014a253c17f82f5142611140578a25083e273c1d7845d1136482441d81f5002200640f990dd0eca2674050925d132d03d6011812f0fc9008e0978aa10b5625b42cf85ab14ba107c0118a890c1204bc1a185f50c8a193c2be925512aa1e4c231889d106203d40f283fb08ae119c4ad8125033a056c51f40f582a2276c1cc80f50339008e2d5896d0b56004400c80230b52028a011c5ab129e04bc52e8343083e03f40118165088e107c1df883501eb049407a41658b3e26ba011ce230032008c2be81851efe056c0ab89a5022e0efc8ff81cb01e903f604389b7083e567c2d4859f14cd03d62fa8011003e119c4d181ce814b029454d40ad9dbe437477182a5225502ae7288cdd0fb1029605280a7825e2a82052c12f014a1f8c05380a5129e04bc05580ad0686260ca198a46815b03042a78a5d224225840f990dd1dca3b840fa90e90c8a18f432781f9132e0e3c0ba9235056e257c1629009145244ac10280fd1c5a213c1cc844310b61194115889f0d061a24a1240ab825e0294053864b0c7a06dc21d870101560e3c0ba95948157556c52340a7814a04bc18480a701560b3c00881f70032007c05686eb01ea05d4772890c81eb18f4327878113ae44ca056c63d0c961c0c89540ab814a0b9a053c0a5061204bc4a780a7068602aa053c0a70157278ca998982814f265ca9989f10a9e39d40b240a5825e02942178431085a11c4237863d0c961c0c0f9912b0dd6256407e89de814b04bc325863d014e02b40b39235014a1c0c4db85d30b9a253c008920b258e55cc65880ab1cb9029617e89d9014e059c91a80ad05fa26dc09781f5014a060c07a86e91501060e325863d0e01029623980a482cf02b40dc89b682cb49544cf40f593d23c2c1238f20815b04bc31e864b015a0bcc38182f7014e253c08b8165246a3b8476584730dd628e407a8eb082cb18f432582f30e060bdc7728ecd08e61bac51c8eb501eb0eac4de40ad83ae029c4a7812f0c96191431e864f1de202b407680f39cca399c91a40ad8c9618f43808a0f0dd23b347659234814f193c31e864b08a619142288ef108da253c09780a705fa1c0c4db80ad2a5e2772056c0ed20ca02ae3758a00814f193c31e864b08a619142288ef1089e11b44a781f5147e26dc50b89d901da088c82d40a583ea00440dc92350ba63c4c4e181e50492069472240919c32517a047c1f703e610ec166408d8bce288203ece0126da312a033c3870706105202bc1f3004e0a6c14b913b047d010e08c805f0fd900960469107004a449402184b1096a12fc2619113223e3e7402b80a5044a070a02bc025224a0234883804309863e7425f911f096a444c02b822521b5015e02b90f9008612c40469107004a449425f911f096a444c0c184c31f3a019c0d381ab215a41dc944884f10b6450405290e680cf015c87c8043096202348838025224a12fc88f84b52226060c2618f9d00e202948739361014641dc0079289109e216c8a090ad0b2a147497a4057804a449404691070086130c2704043811a441c012912500ce3e7403e911f012243e40218809249a3d5c9999129200e44d4163874f0e0e1f2c7204043812243e4012808d00ce023c03e84f3223e441c7ce80310086449432c85db1362412485680a700b6439c0fa86a305c656b402b8261225a436c33f83470e56140435b900711f6272c936928920ed029e012808f011a019c03e84f31f3a024487c9107224a26c485685950062010c88f85db2092024c352818f032e401c4ed8a7881230094047808d00ce01f4279911f220e3e740188043224a03cc0b380a711f623f4926880b1cf23d5c99980912252401c2a380ad12e1029e0338f9d004a023c046807d09e6059c079911f220e010c89293b30e5644b47a08025011e0234033807d09e6441c7ce803100860244296897080fb023c26a808d220e019c7ce8025224a444c02e937f1e4622d203ac8ad03c9015e02b8e3280cf010c0469107004a449432c8067225201d488f872d09fe217c01291250d0619fc10e90e680eb13b4047406786e2436c033912d27c2439c053808f09b6062a033c08d220e0dc486d8043004a449432c867f1202009489280ab011d010e0478025224a010c8948075225a01f47ce806701571cac276911e80fb01f48738245004a449476c8edd04b2095c87c81a321b5019e021912900fa439c0478245004a4494046910700de02ac86d825521f2136c27681af2226447c48d900706ea397c453904925260b8c9bf837f00ce42b2055c043015501f6012807d224901d6012912500ea439c03ec25104963e741b890da80eb091401291251db23b7403e81a327c2436c12b8f9c80870914047808d220e0094892865900ea439c128824b049e3e7486d90f9008606bc26d84ed122e444c88f90490e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfe23c847f08fa1ecc2f3841f102a0dd475b81930aea39da1bec151135228cc22b905286e310fca3f837103150de62f38e1f11490dd623f847d0a220fcc1fa8814844b10c495f81571372054411293f286e7185c7378508844b08941b8c07708f211ec2ba90fc84fb0d8c4cc827d08f611fc2ff858311ae239c30b85e706e20dcc4da82e514ad0dce23d847f0bfe160c46b88e70c2e17944d68a5f087e0b821b8c3630bfe11ec23f85832a82236a13ec47b08fe17fc2c188db109a06d40ee83f504fa0d962f28a8286c709ec54a435d83064b8a09cc125029204e40ce815103950d263f380c0868f10fc192c45700210b9621882e188a60042116c43108a608b2166c45302ca4fd213dc27b14be0b344cc84790b5625bc1708aa30fba015407185770ae628ac096906e85c317c419285ab12de167c54587b30bde0b944dc94e905c10c9619285ab12dd0c9629d8325117e23144a8835b15050c962d48a6f0a760d1c4a842cd86ba06fc2d4946b28220d8c3ee834915460c944b78a6f14560ee435787710c060b3446c87ae86c717d473692f70bea4fd42ba8577282206dc23c847b0c3e28ac55187711e6646b41b0c513119d0d762cf8a8a86b711e423e80cb0bda14221acd21912dd0d263ef8a9c84fb11fc23d827c84f709ec54142e781721782009c43b23fe035423380d7002509ee17389990bea167c54585a914de16ac4b7827b077e26e430489510a820d1c46188372ada58140a881250c9a0792173c5a914de25442a082e6868f11e423d808709910d0e3b883b30bd6264a1a0c04500e2028a13dc603059a09eca77433f826605b219dc3e713110ce63cb80fc866b1ac404281fb04bd09f613e88d50b050cce49788c70a1d0c964dc822b13310bb62fa862885cf11e423e95b10bda15ba172c1b508fe11f4301889111aa0b32171c5eb0dd22882170ca83085611e454e89510a8e032c66f42d98dd2539a166c47f08f6055c2c142c5810a0ed40d042bd885a4aca15bc7690f5d0a962b081ca853f186ca4a86ee8533569c3bf957e852f2384070427fa48e258a13ec47d08fe224213cc3a7075a0e845c540ad8be61f5a055c0ab015909ce12388b282ef18240bb81e484e32004433881d0d62021437783c128560aa412f426f887e5aca133cadf1b05074e013814f01aa074a132c43b2579098e202923684ab01a428f92b884a7153ca4d42418daa57ca008c011149508fe00889ca847b00444c340138022004a116c011147508ae0088a2c844b00441c8402b802200aa10ec0110531086e0088952841b00444a34201802222a20bbc01102ed05b6008816c83f3004432e41f780221fca0fac0110f3905f6008817c83e700443be41ed80221c4a0e5c0110dc5070e00886d0835f00444d541a580221b120d1c0110ca103de00880f6831700442504179802205e20c1c011082505d6008841082e3004420740278022009a032c0652655059e9a287d282cb171c0f24039807215e208bc0ed1fcd03f63c6802481eb44fc07a918904923f5207ac25704963eaa079c1fd066503662f2865e815b29fc7fc40ab939a29fc46640a7876e4baa052c79509d2451c128916881231a0c164408f877e5442011c6011509007e3b896168033153cb794011803e029400c8301004611c42368011036e48d42e695748023029400c83010022007c06c802308da11c42398303129e38ac04781b9246a24dc75a8e51048e2d92047c94f014a006418081170022007c06c80230eb21d143aa847306060bec32586450c7a193c77880911c3a5a841d5899a8047029400c830105f6253c32586450c7a07d4008864f003e023c7788091022e029c06c80230156266cab594fc8157393405584690fb1008e08b81f5133e26844b980231349029e4a780a500320c0408b808f0c9e18f432582fb0c8a3bc404881f50862029ca2a80ad01da58544d240ad941202b450940a783ea07cc81c903701e6091c71c409186062762047c0a500320c0c4ec894f014a0064180811708a606e418182fb03ea004400f808f01b202ac4cd94fd04463ab491a846f2c1d023e22981b903ea004421896d1246a174c49b8ead03ca09240d28e22804703241118ff48033006401180f5129e023c4e3896122421514523408f8032029c052894f05f20bfc50689e328e6291a00cc0a70046179c07a80a5129e07cc20f90dd01220bfc17a808f132e00644df84452c2e38b46cc8769145204945024019814a024417f80f503e643740fa90e9002200643b2896104964484893874b20aa4144895911505da4422047c1f321ba07d48748ee51dc2107c2f38011003210ec91a844108c6288444f86df103a023c05e89d90eca258412480ad01424484087854501ca28d4a51893e815b07d4874822312c21d0c50740918046029c20f85e701ea253c08b80fd060a0594048844308c62884056889a812307cc86e81f5002200644e289e103fa1d9450e8091014102b636f81f521d2107c00881f3140202b41b08359215e43ec0d2876513b1059608b81f5002200640f9801f132e0364804897d16ca266c064899f0eca110c4f7845902e2028207ec94f022e03d40f98023014e43740fa90e9014a1c94008801f01fa265c06c90091336110c7168a2902ce0e6443040fd814a0be44a7811701ea07cc01180a721ba07d48748ee51dbe) (ReplayFast.packedGroup 6 0x2cdc0ce8501015e37cc61e95911b25140659b830101be024c27884a91ff913c63ac9008833b51ac0894093812603340658bf8812734bc0648c3280a30144704405d8c022014513405182262cdc0ce805128d613c46f994331879014659b84870226063c22987e12242183c90981c30aba482c3cb80290962026c291851d004a3e7c89791150d0a532402e88b5117a49344068093048a0c1ca3387650582014489596eb221113c62b0850102b213c22b0cc0702b22f4a243c54f2a9506766aa8dc928e650cc690925d1841044e7058bbb0226067424345538312263c08d81ce8aa3110c6da41378f7649da089c487022604dc17a8df70a6e107c231889b2412516c7044537888e327a089d255026d004e2fa80128087044c021452d82264c12290c1130ed904ae089812a8a1f044c37240098226002224ac1130fd911e60898892866b044c47941f7822623c209bc46b090e0cd409b819d89122cda09bc137166e37dc1c78d68826f35a409b8df7166e327c2d48494826f37dc6b485eb166e3104939889d1062227c40e889b241217d421d91ff08ce02f406b81250a1e02141df819d02a207dc09b82ff08f1143e087819b01ca05449ed44e1a3fe02f41138de8892b49cc40180ed1bd2021cb014335890e116c2358309166e0cd424a841f0a1e138461f8df5193a359c21d85eb01da585c00f84630ed2365444c889f02965554902881d017a07640878155010a36fc678851f86264552270c4e10a1f111c2228c6e866b2cdc19a8df5071e359a19ac5ef166e116c280943324e65994222889b113e3624b0b8a21077e20ec43384350ed21b7c9c486fb017a0494a968ce7066a54a224ac4950a1e30fc6fa85eb003e50446ca450f892a138620f846311364824a2d8df6892b11142218c071a9610ec0bb4487977613846eb8487188237dc23b84948a131f7c80440ab81562732243c487166d14066b394331abd13c664e9433192513be1468984844f021c11344e9810e58e2270c46b1bae506c23585a908d62cdc9f580bd1c1237dc6f485470dd2021c08a88212ce513663139108899b03b408888171032481446294132b8111ae59b846b099a13646e98e0506920bd427044e58bde4c8a26cc4cd1c0a11ac59b84d91ac9138669a89251be513666e980af1b2611141a18df2899b2eec26684d9081113769398d6889b312a459b44d1888a35a2266c46b1bad1326188836a89431fdc012446b88d6128470282e5176e2cdc61e85ef015e15446c944a19c1611ac59b8453094211f424344a185ca3104250861b095315146fb44a191ca20eca9a8495860234da248c54f0a8a37d2247c4251665121e2438c4084b733cc6da83a90446021412d44879c1250cc6fb447d88620042235ce071c16179c59b96bf193e121c223841f0bfa38247058b3708d611f424382f5091334dc4928df6890f11ac6eb447d966e5afc705847d193d008e20f802288fb375c20f847c88ff25f4321447d9ad22a146eb446b88d6381a23dce05015e364c7018d3507ee0bdc677447588e64332235cb3708d6327c17d84751c1511ae59b8c9f1c1635a42358a2688f3229466044758c02382400c82f31a6d11ae902846a88df319400c8c9c88d7238c7064469a8ce08ec03c93f282ef17d49ec8467008e02c622b817701624d8a0b2d15b2432517c09f85c901aa07e40b28405024605b2209c0d5067d10462fd8e24881f59c437680d12a1e0fc4ada95f6872f10d41058313072d006e304845308661f7400d847488130efcacc440388a6183c137920a87eb0efc28843f391c6338a1f6c14b281d0d8e30895cc86b739a4a8f411386c6044c4a88a830a8a186c737835a87d71da454c43918ac6562a1c7c4452ba507a6306817903d10e1e593861886ff1a4c1bec6c306e719ac334813a84cb17e413243718c1a157c2fc81b703c6482c4e0817908124de21b2ce5b0c2d09ee05e95c4822709ec0898a9486b328c42fd9647027504be0a589bb1461044e1b28113133204bc5518373133211fc23e8359047e26e40da8601102a11e4a3f85751d7508fe30688ed08a648fca3f823f03c90d6652f899906e217ec1be83bf06b10df61c3895086e30dcc4cc837d06e216fc2e0860114560dfc4dc438795061514acc437f883251fca539255024a290450c96cf2bb60c4444d887f02520a24501876920d50df61d98a2a86e7044c545412f825e2a2a0a0c4430a2104be1b1814113721834097822d14bd04be0979411145504be2f383b3025d0cce306822c828318041be41139332044c8f88373028251ac19989510bfe0dfc23c847d070e29242a2861311ba23944f288c5087651dc28443878bfe11fc23d8ce306e2238c47288d3241216043d09688866751ac0a0837306fe09ec4a18a7704f629442fc838706661bc492e89f2866711e423e833310ed0e1e13d80bd019a075421d89f286e7252c53e814104f62a3c2f285ff0a8a11e423e83730c2a23944628509019a27f421d81cc86e709ec54785e50bfe151423c847d017a0dca1bfc27b0bce17ac53b437d836a11f423f85e70f6620521bac453038509f622c80f703c1044e089896e844b0c4cb1b411384fa055c112897502b6260422b811286e311fc23e861706ea238c1f683eb0b89089613e815b02ae0d8c2ff822506fa0dfc4dc815b02a22a8c520837127dd)) (q (ReplayFast.packedGroup 6 0x111c30895ed0c0210ec0db83e90c2e5a5c07688ef02a2228c2af85f9258a545423381d32dae2e5c6a283bf2dc20a5430584ad099a35dc96d859c8a031844af682b90c0206dc6e885450bca18644719205144e356492e8bab250a36a49108d810772133417883e286330c641fc44e18bce179470044d180e2597215cd25d0572323c5b185c11935133621d85f908ce43ec3f487e50aee1bf409d4491a7a604ec37e87e8890f028c9c3806b03c50dae1d5836a85730ae421d831d81fe062a15cd51506e108260498b3704b6014408e82090656560212dc09300a21f74703825b00a2024c08e8b370fb6310415c8e0924aa5afc2a7949b1a6d0ae62f48d37292220e42488c9f08a638242a791f72a86526a12dc09305e6024c02887dd166e047470387db04b60ae41e682fd1c1233cc2a786b12ba2365c1db90ef22c243c215cce091ad211cc6da82fd19e60eac11186b10a01096e3ed87dd0866096c15c831d18810ae624387b92a6e0ae4ad3425b988238246b4854f1b6a2eec30d88e910ce096c266831d07a233ca266c3ad010a158212dc54f1776186c47488671b6a0eb487782fd0b6213b4275825b19e607ec97944879c0e5afc2438589193e18644718491a40a289c6b4431d9c12153c6cb8a8d1775082662080cb1bed0476049946b0411025608e831d027618e404a420980a2024c1048475a8fe1f6c71a420980a217ec04992430866138423a946d27a619c42488c4304120f7c18385fb036e1ee413795750e0a02cc36a8f828923014404985fb08ea51b436f9243017a134459b82f7193e35a422684cc88eb1384028947f01262cdc3ee853709222edc6778d35078202bc9fc84751b25124659b84910126014459b947f0bf6490c29b84e128224fe42a88b9116de2dec2b7c3b708eb07f423a4551817a0a7c679453781260bdc04980510fba17ec92180bd09a22cdc7038c9f1ad238242a78e3089c30144a0b853700a2024c2fd924309a22cdc3ee848705e61384703453785fa024a266cc9f1ad238246fb80ed0a8e29ec2d984cc89c302f467996bf09c2327c4748e31103a1bbc5c144e98322421a270c5bf0c31121e24384911c05134602885fb01261ee4265c453035f4fd40bf80eb8c1e45c40d7409380a2024ca2080ea88f30ec409695de81d738246fb8b3700a2024c6eb80eb08f23104ae992550a6d11e623c91f1177511e66fb83bf08ca227c40e88c11002083c2d48de8841f151c3579673010e13a428284ca823711644b440eb9c1237dc59b8dd70ade024c6eb80511ad247c459b805101d6327c0768bbb077e03de232889f103a083a075ca870a8e25a422b923f1b6a1e5c05e83a7004a11943c587871136227c436881d1002535c07b816901ca03ac23c93db1176128c08d8d370dda521a08dd47f023625a422b841317765674270855722150cae16390088127381c2e28dd706562cdc2bc85cd0b12024c2688c411a6e190c8fd8551193d13466fb8c4109a259c469b45cda3e201422e3c41b0b6d15e60288b370b8e15e459b45c79bee17942a28413193e59f407682f51ad117166eb85c5166d15e617a85788b8b2eec6fb85c18a8a1022195cb37065632ba2ccc0d7004d16063548717121220aa195c58106562cdc6eb85791bee3104ae985370aa3568c2a845819c122cdc19585810b32170469b85911bed1706a528d211b92153c0c780cd0dda547c47288e910da231440e880124aa0abc2858111022a1ccc644924f098603a412b93b08b3338242cc85bf8bca37da2ccc051065616046eb87e9288e166409f82c71461166659b80750a6e5afc2fe84191b2d16061848b3709220cac2c08df71bae179464f967d01da35a22c0c051082751fc09e8413247d0d16358942b2bca1ea2195c32b068a160459b8e090b321244204459996f62ec42c8c41b0a9e179406686ed0b32547c2de850d1196228c43a85908b33106c47288ef10da228c2c8c56507e259122c0c345166e01446908dd50a9e5294a4d8c2128fe1fa471a4565819a1bb41584345966e32bc2c883450b022cdc2b28b3708122d4423f8b5c8b0316446448601068a30842f48b371baa153c5d1858100a21ee430c88e311ca481441d9285295636946bd92211d860bc42d884ed2716335a2c8d2550b0116262f485e5186516066eb8345166e15e66fb856f89a2574c620432b995e2cda162c085076a067a12fc3b9010a1ac4162825f06561eba2b6c6ff0df205c21a2c34500a115962a78c3f08fe327213ec70b20d905a635686e70e6503de38786e10e5d01d622c8295087605b403a827d01ee07e42e8920a80eb05a409980748ac31ac4a1344dd8846071a254d2472b611226513920511c61804534405180a2382a23dcb3701be044e049900880a301442d5811288df151c26640519c0e014420f8b370bce11bcb5f853708f511be92a805108de044a23dc4a921c111be59b848909ba226c41d925d188256c46fb416d887656e20b0d6d107ae0c1a091c0d50b9205b40fc812280a301446eb82fb166e0584179847a833b1534b184161966e0bcc0ce84910226063c59b925502c2180464e8c652a662f4a0b0c5e708de18642b088e50856526c41d92090f8a22944f686fb0ed2342c092897b1a2e112c32f815d02c214b4b784561987e00645fc45238a96526a280d0df281243c2028c0511bae) (q (ReplayFast.packedGroup 6 0x2d8c300861911de228c22286110fd25b5c0718b968013209400445bd91ba511437885bd27fd176616a90e2870b34a461384771ba106ae1c281ab0ba310245c34385800e06ac1c283890b9359d445041aba94e06ac5924501aa1e34a227fd6bb06c511b6376967287131114b2242618dda1cba10fc41b125106ae00381ab04c20e2410f440791ca524c47442618356001c130838981c617ba130c38504c224942048bc4870b10245bf43839a7e1ba46a043059bfe135c700426188122ed205dd20b080e02ec4e0421f9bc6356469494731ba1012610f804d009228c211ec03f0a01086e96a823c8357001c30883090e9e21440038305048a0c243aa87590e8a1d3c0e983dd043606ac06f827921e243cc87a8ff70caa29b41c18261219906ae00381ab0c2209bc3f24383a1e243bc87a8db721bd086e1ee81d3000e0c1412283090eaa1d643a2874f0e4a086c06f827921e243cc87a8ff70cfe29b477990cd25ca43aa10dc1ab0a4e001c18487450eb2176c0edc1b70f8506ae00383090e8a1d6429984ab0c1614d427d939f0e9e18440d5821b0fc906ae00383090e8a1d6429992532a7e074c1ee81db21be43bc87a82d52cee2c0a003c00705e6001c18085a30356174215ac44f1cad06ae0d586430c9a2bb41c28611000e190c3f082b50b421b2215ac5dd294e182c23684730f7210bc97982c1056a3b1c27f8389057a0e0c2ec96a90b9244f43eb464d8c8606ac0038aed08e6168436480a9250d192e3de93288c8f2d042a18b3482cf1ee4a2385fb02cd19167e990c70322425a274c4e9218518fe5f78cfd29b233b40658bee82cf059c2b645c58d1e128a1c2c5a1015106ae2d08007060206ac2e243838bba538c1c283830c7d06ae00382f30355127e3dc849e8c7f17749c6923d26424b549bb449f8bee4342163c5450a9e37fa0d5c5a1035508ee31c86ca8357184400383010aba06ac321800708e60c04236823b2c6602e430887e1164e1b2476190ef222e3e5412c855f0bee14ac88584bd19c908ee30586c9000e548490881e5294e02a411d928712ee43bc88b85970f4600920d5c643000e0c0436484730afa0b1c0548645034e06ac8539071093e4f84b14449fa22e43bc871863f093d19160038301164d0b1e18086c908e610bc15086112d320afc16392f312ee445c88c8f9521a6195443d929110ae22bc3f085f7111a1f5c2b990fe8c870bf400345639c02258c6d042dd8ac60b7218dc4a5272d034e0bd80d285bb1e3c18d424785ba091c127961c848f435412390e48c7f445c877824f21c518f690a87c118761ba462446378c6a1d82317caa505d518ae2f385e5176517769299467286208eca3c95fe8bb7177465080b88bb34a1c97994e3000a0ad4033859c89ff001421782b52759076e0e983dd207505e6188812d2cd1001e00381db1649001e0ed803b02f2001c27f80e303b6186c472883b0697309c6f196b129b101ce0399126843b1c34a7c41db8b46168410e800709fe05e4490843501c6076c18994a72d82185c47788a30bb2082c1e387b10695176623283bd155113fe30880072d7a176210ec4ff05ea05e410e800709fe5aec2ed421d800e13fcb5d817924aa1684b5a861b11ca23bc41d88a3043a1074ad88a431ac5087630d88ef1146087227fc0070c22573430887eb0ba10e362218c84852f153c2a28c36843b302c9398c4a83e7179c2f48c2480e712d488a40078b42001a01dc5451ba1001e0038b2502f200ec003c17900e6248400385a3071901ce00385d903e617dc71b96b50eb2182c37e843d0bee1f5c3bd8775043a12ac2af80730b3a168c3c8827883e718440bc80070fca168c2ed82f1052e0f8c87d4073843a12ac0f6860b03e60bd403992e6807714dc30d88e51076177a003c5d90c22001c317862a800f176439286370f7e1bf42fb843d0fae1dec3ba821d03da12ac2d194a704f20f740e996b50aee15cc87690f321ea41b487586cd096613fc01d80070d1518de308862b8fca168c315462f8bee1d6471b462ba94e17be1ee81d321f5177e6e88d8112c6309a2edc5db08fe326c1c78c74871b2b6c223838c8bb7302c625802317b50e3655b8acf071a2c522ecd00f0ba1174e02293a88ba316842e2c6110b89173622296d68b8b2c9ca4445bf8b7e171425a8cb68b8b44342618f928b7f43f488084bd1f21163e22396d6892310ec01382b9027a075219ec43b08cd09e60e983dd21dd074e0e98279077e0ecc5c441d384f22e641dc8d728317153c2a28dcc82f3074c592818b2a2a2cd43088491025e2c541d984190bca05e4b608adb088e14420bcc12f162a0ecc3b4855f0bf61ee40db860d0bc213ec27e817502f212ac19e859d16161e0c22287ab12465b5a0c5c5a30b42062c0e981db2a0e504459285bf15b5076e5928ab716862cd45968b1d0a7a163a0c5c1db00ee10ec0c541db81ca074cac4855f282209942e281db0f0621622e2cb251686274458a45bf968636ac58a41db83a6054406a81db15b5154639c85071ce646a206ac0d50aa116666c094751bc516263a8855c8af3186ca4a81148ac33f4c8308107204d154606b81788a6f152c6e140bb8b9602ea280c0411461133620c966087d3153c6c642b981aa16620e9c2b90a024974a0886010c22074c2f28bb51b220efc20c84cd150a0f8c1788d6283a7) (ReplayFast.packedGroup 6 0x4be2a180570a222b2409783bf081214ec253829724aa1c745e8953f0c0203946ec451180ae150c097851124aa326a2a1c271000e015c0978b1f1a3e307c2f494911076239492a86cb190d144620e85e90c02111c30b85110af65a5a27acdd11936111c2e4427180ae09c45da425d875a1ac404287ad04ba0d9c0cf42718e06015c6ff84f50a9e186c474800700ae04bc699827105ee33b227ac05716691296092877f12f50fd692a812e80af04bc92a805681e70ee421080f2843b107c5994057843a015c5b1421d87ea180402b85e50c22001c330861911ca23a45e18ab716fe231440e880104390fd602b8703000e2eac55b8b7f0836299215ec925178909862a288dc835731a43788ca6811f1f2c88e4057811e015c379854280af023c00385e50c22239447488c5103a200402b81ab0a8a31b410e8ca883572b6c02bc8e3240a023c003812f0c22180494281ab00ae1fa477083f50bb6098202bc1ab011e015c097800711ca18044719205250a09842a288e91002207446285e50c220af417b84a5043b0334376850d02221cbc27a821c894b32d415bc8e70ffe23a4400942b0d620f0436f82b6857b1514474881d1a7e4e9c17b8cfa84c3151400382cf0c221f84383840702f647842ae84df09d612c425284ed237e47a48e98fdf0cb21a843408255010a22ec8c688fd04661adc67e96f3196905ee1c188dd0dda384a02bc1ab0a8a238c9028601250a23a440e88e51076023c003812f059e184406f83f50fc21ee4219864102f639347fe855d096212947fd82551fea08cc02b950f274e2fba02bc8e70ffe239441d8bff1a7e098402b82bc87eb001c06f870c8357001c2f283f5011e191c09788e91002001c5a08aff0dda50ac17b8aec811f06ac047870315b615142048c8e811f023c0db80070bb61662373c45525650fd63008b2515fe111c1fa45998e06023c00385e5282223bc45188e524121bdc2cc44079b82237468e408f811e06ae37396c10a8a186a047c00711ca20ec20388ef1146239441d88e3240a001c38884470c3a06ac0478bfe8e231c0c472883b000e1402386c64120111c0e17d812e8a87186c2a18ca8856f0adc09d46f7888e14e430083f51a21182e3058da08de71804373c5e50c2d14062808c268dcb03841da92ea8dc7150c376942a8c1751144528d1082f7238c472920510764a143624057878a0c4c2288cb507821ac43d687af0f061da493a88b92b1a57c411b817b00ad178e991950f1a2116ee3b8942c8957150c2558873289512ae2f288c9112e5142199d411172d0c863788e12855b5364a878d40845b543c0688bbc841f1d24113412f841e358c1078bb5045a083c09782ad1bfe2cd436883330a9e16cc64d88452b810ab6097820f045a1b4421885e709562cd42dd85b90b66178c0038d330c163804b11828d089a57043ea8d91108e212490286df07721084094886d1062238c15882ad0642186c08681a08da317a461d460b9936100c70045898a9e251426b422d8b1204bc107860b166a32041168c9a8b13083c0038b351a6630eca48883b11ca186c2d0872089571f6c700420f8b120a842558545041e1794097860b16861b6c23b8931159e2324365822d15b51b2e30086168b1312ac2a285888b7b17942de4589800e2bfa255c589000e083c4a284aa8b1304bc305820f0d9608b430d88e51076001c2f285892d565244a398c4a8d971b4436546db9686511457f46d1825e10c400381b70c1617e42d084672aea02e427e88ce8d97186c472883b000e17942c4805d080d1aa606693748b13001c35444ab9ae25114682446d9956229463f4261aa1e2a34688423fa1de1e8c88b41cb8dd21bb463540d38302034c0e5420f8b421c84107812f0fb608fc097820f0fb616842198611000e037c2fb87d50c821624813423f8bf64f4c2bb93f4841f1684593861b11d22074003820f1bde2d045e18d3f010e593a107c5a1164e186c474880111822074308855d000e04bc107823f0c82037c7fe423f8c1623a44008007047e0d641308b2d08da2bfa107cd5d1616083c5c343598f72076c27e85f7036e192c25584ad02ea0d62362cc1d2a1e3472356c3b91ca9101e636950f17b509862f2805d11d2200456d8ca904c231b2174c6ed019a0ba2130c2610dda033438684068d570394b1d46a9959e29cc57f46a58d4a032c0668bf08d4b533c55f464195f62b3c0688afe8b93380464d86010cb915ee0c9857a825f1684390812e89a71c642e4433f827a0cfa14cc4390531086e320821a82f3108c0bc42558d1e095215ec44f05790e36223838c8413001c104434189a60d02351c06b2019117e20d845e8d3b111c54f4699875a385a345c43d0dfa1f5a33dc6172a8223ba331c445088e31d2330c543178519762f3865c87eb106c1fa465d883e0fd2326c5e9083a14422e4c71b0b9117465ab950f16fd04be326812f0ba119562f485e5180919360978d5886b3060c1ac41ab883a47bc0c994b2825f04bc20481ab0bca37422edc5fb087e48fcaba80b5093d17260ba8737027506ae0d5805d164906ae0d58c8e825f2eac22285db0bd217943158b4f025e2e3c2e496d68bb706ac5d58b6316562f145d581ab16c619542ed864d172d195630086518c3223bc327c8a30b99193630086190c8723bc45183892d762dfa2edcbab0356)))) (q (q (ReplayFast.packedGroup 6 0x5b12158c12f010637dc93c88ef11460ac4a848dd085630ac4156808301662cd464d8c8105f6358a059c7db082202ca158c2ad010604bc6fb8e0106f250446c842ad81061b440978083055a083c6fb42ad81061b4415642af962e032468a42ad81060ab415782b1055e374461d927911ce1ffc41888e5241220ec47188831c021bec90a81250ed225ec6d9815b0f1a0eb40cf836f0f5a09441818cec8563588c6e842afa4f2239441d8c3b26463642156c12f010637da059c43f0bf606dc3dc84532da218b45cd826f2aea48fc1ef93f301664d2a14fc1fd1fe50a66221833b2ddd08ce189823284bf0214b16425d8626052caaa9637078e0a62119d209107655a2112c29b0dcd020e04185c1025e020c2f28b37041f17fc33d41f7876211920a9c40b07fe0d3a041c083025e52940a9822506c6020c6c08b250bca04bc04994a50a8a1854472883b0bbe054c1128de111ce1ffc41886110fd20adc1dc93d3288e336c11987690ce21a646d4845702f634a438280cd08421b6436a9497041e03940fb42259bc2179459285450c2a2394904883b1bc60d2cb2894111b01054e0418b250bca04bca5285450c2a08940a9825d1a520334474881d0c22045403f89c901c5097604182251a5236042108b250a8a17940978093294a1854474881d274e336c0a983b905f2083a119c2ad191d083e2a285e50c2a23a440e8d29274e0334472883b0a02239c3ff886d14b63564146820f05621b7c09d87690f561ebc3c487850a1d08960a9812f0106024c59296bb0dfa1794a5285450c2a239c3ff88e51076177c09d87690d3236a417a817b09e9054e097808302a62c920fbc23305dd054e2a287250c221f940a941a195ea543c562417b88760c920a9d1210b62135426f84ed09d612c488a91091f3e449c340808527762232041c1532822020a0a9c12f01060474112815302f607dc20181a10bca17fc2a2861511ca21b46888d9f18fe0ba453541a18bca15142ff861503420974472886d04be0a7c63680cd08421bb4a2582f718e90a7e2f285ff0a8a1854472886d11c64814aa88a6b07e20f942b282f71a09097e17b857a84bb17942ff85450c2a23944368cfb196a331462d86ed019a10849008a6a83ef020c097811d02a6089423a817b8bca17fc2a2861511ce20c44729209025e18440fb860b04be0ee412e83cb053e1f84383817b23410a7e2f285ff0a8a1854472920911ce20c40fb830304bd09762ff879701fa101a112c15315fe04bc041811d0bfe179414f86471682184c46e86ed11d22d0c400942b15da0abc58a83d1025e089412e42af853e2d040a98aff0dda191c0978083023a17fc2f2861311d22004a158aed11ca21b446e8b43084248fc05e944b05ee2c2a14fc15301061794a088b1515fe04bc08e85ff0c2e0de44728b4310da17ec3ed923f28da0c0c05e86df024e2bb20d7c7b90bf605fc075947e82a7020c2f28153035e10c417e82e108d906be097811d089e0bcc17e847d055d054e0d7808302a615142f2812f023a17fc30b88e9103a581c37741af825e020c08e81530bca0a7c3dc85fb035e1e5c26584090bfe185c47388312dc235dc1dc82adab2657ea0d7c5fb0f72113c0d7811d055a17942ff86170a8a068417e82f3055d0a7e15685e50bfe185c2a2829f0343239c41888e5241202140fb82b70782067c0d0815719510ab62f29411055911b662d96e119a10abe65d83f518b50ab620885ff0c2e239490488e7106207dc14fc2fd04bf33141bc8cfc83ef02141e081a1033e055c23641538bca04bc041811d0bfe185c0fb86471682054c5a182fd056e2bb212ec11d040f0ce458e41f788222d0c0a9c37928222c52041c12f0b32097432085450bca0ab412f831f09563124620899517fe17fc93c86ed053e15e44b388e311ca23a4041808111a621b44628801055e143428581690e66081c27b84f90cfe213c94981f7092a52c43c281530b0d12ae2a28a731a6e34fca86943311c623946a0888310761dfc9b6961b07ca0f9c092898912f61b1212fc5450c22097c6248c1717fe1084376829f0956298c19bc2f718150ab63208545066e0ab414f830317dd0ab65b9962305590cde2a28611053e0c0c531425f8bca2dcc2f1425d8bca166410485450bfe1854473883111d22074472883b11c6220c12e825f066e0bf45f74337a6da0f941f3898905fa334212fc0850782067c0ad85631839097612e83010bca166410485450bfe185447387ff1062239441d812f04be0cdc17e8bef094a586a19bc0852c960f04092819f12f605443b483371171097e2f282090a8a17fc30a88e70ffe20c44748867103a184412f82fd14c5097e04285631892097c60b45638196045212ec3010bca166410485450bfe185447387ff106223a443388e51076238c441842f0c221f842b182fd056a172431f8c4904ba30722e4d36d0d9e0f941f389891b81158e2b18c4b06f2305a2b1c6cf0ac516662f2812f159e2cdca8688e510764824a878aff06022d0416c8b43025e2cdc567950d11ca20ec9918b1506022d0432388e910020bf45768a15285506860d0819f024a0544166457b99520fd46b7454386723212288c79701fa36a227acc8f1ab20fd46eb440981fa32121fac44d14d504be02b812f176909c62218db2825f0fd41388007025e06dc02b85db09e9) (ReplayFast.packedGroup 6 0x17944f5432b888a116c0978011012617fc1708b4f168e17942e3407da82201f45a18445065608242ff841f124216da195cb43083e1114231889b24121b6c59a432380222ada03ec32329e201f2192c57f222901f603e8209064a11142f385ff1d050c962ff844505c2312a177c83b05dd0c8ea08844506461844097846b0bfe312c32e8b5686471074308844508c62284464812f2a1a11aa18cc5e91a0a47ec72c87f92d9d0c2e2f4838f23fa3422182c5e9083a17f2177cc4b1a82527c5a1407d888a2ff4521889b107621b403e82ef17fe574c69942efa93e13bc61d42e18bd2294a094c311089204a444242bd87fa4f9a15bc00f00160632127c2b7057a093c12c8faa857b46241268fd485770a0c1f142b7a33a3ec412891748523319c1488c7a85631e7c01242ad8016053a151c6df2cc50a6637f877b027508b6213822c82eb0c4c0ba4293884e519211ac4430836117444d81b3025a0c4411a429183fa3152147c797094236ea12bc777072108d643f883b038a070419683310b720aa4151832284570efc1e7421f851a0e24a709658806f106c01b4049887e17eca26804883e307f4665414386263dc209ac1350286009a0f7c4f70e1e1b8414886d28013002409840c383de07c444740b5a7d617cc21987b92aea02d406142138426009a01bd44b29c2087a00fc037177e1f2400f40f78be253a200fc03701ee0bd400f41ed83da0e8c93341ed96ce0ebc5c4414ba8222d5a00fcbb517562efc01b80f7170e50bc5e285eb088a08d42fa843b003e119c0a58b9681ef2efc01b8bb517562dfca2082bd156d039e06895f92a1d0386222839b0622250410f4037806e2efa06ac31306a500de0f6803717862ed407080d505e64c5436f87dd0be61ee497b8b57156e17b406582ad16c606e4a4596ed0036145c2c540e18fba39b206acbc3176a03543dc931500aa19c438286d701862e1c5ab8e8d16fd03563dc87dd262a18cc02a86710e0a1b5c06180df01aa2ac45bc8b4f01920bdc3618e8b16d903563dc87dd262a015433887050dae030c06f82992011030ea0781b70c0e233a01bc1ed006e2f0c5d58bb516fe030c06a86ed247e02f44c68b8681ab2eac06a8bb502360b3c5bf8b63156e1bb420d89ff0a8e033444d889f10da231440e88010aca142c08881150e6650ac397828f01d2160206acbb501872dfc2078b56806f2f0c5da803703da2eac12b843d170e2adc2a380c316c605dc5ce91ff074e02f440f80e527b6035419c811c81872adc0768ab701ee0ecc199403797862ed40f682f1006e2eac0db80130be60b3c21e82a10f7225ac5b18ab716ea038490b86b1036a111c2a3889b113e227440087ff28561cc40b483450dc21a1438b890b12220cd43da87870ebe2e749108b9708321fd414980e70186207a01bc0370b5208aa138c43d0dfe19ac3eb422b8456095e5c3823597562d5c1c78ab684570bc4364822b175e1abc3139116806f07b4a0b8036845714fc2a38aae84030a5422a8318806f07b421e85f30faa1be43e982570c0e4bdc2b9832b09b20b0401b90dd0aae0c2c122843d054208ac2459291109e216c10082451dc21ee407185690bde144c1ab8235222a4c9c874425783da16a42f9843d0faa0b0417890dd0d9202a48938f9f04ae1abc5b5422b84562e02070c3bd16e9029e05380e084572abc5cf838f169907b65df8bb503da2f0c5e2822b0e0e1ba45bf8ab70852151c88c92250aae09c214cc299019a032c5a34299954e0344555422b976a2f0c158829904562d8a14cc29917890ac61798bc50dd217ac14c93eb017a0ab65c3846f156d0a6655b943316ad09c63578bae83ef046429641ed83da2efc5d58bb517862f1420f945b1266228c9398b8705c6111c5b18013156e24945bf41ed976a2d5c5e18bc528662ada059c78d12390046041812f016637dc2ff80111ba207b40fb8db304e2056c1d2864d187610fc2fd846708ca0494ac341f7810602cc0978df7002207b40fb8c3b04ba020c0088dd1016637fc6c883b109062cd20fbc083016604bc6fb801103da37442f4950d083a2394477883b114607149919531024a364467684390efe147a0f6cdd10bfe380467188e511de4824451830524e654c46998d6305e233b2008c12f010600446d983391bed0046227812f010602cc00881f7193607b40d78c3a83db020c09780b3002207dc64d81b908661ee42278df70bd25434472883b264607b46c841f79bee07dc61d8dff166a153c30d88e3056e4814676955105ee358a0fbc5e92a1a29ac47283e510764c8c0e284a51b210046227812f010637dc0598e010bce49e4472883b24120c14699842f03ee326c0088c3b0c7a1bec9918769024a25ec6c841f78bce0fd41798d6283db0f1418995372b4e1dfc36c834d0576498a0bac5f706ed04e62a78ad68167020c15682b10bce38040978df70b6a16cc17080b31ba204e46d9815b0f1a161446d88a311160a6209cc083055a0ac42f38e0105c202cc6e883bf0f7206dca0884571b2207dc44d889d114221b443f88310ffe232430d87210c1e05ec09c8d33146202f44c887690ef61dd43d587af065e07b43c186a703fa05d467642e181060ab415885e71c0204bc6fb85b51936055c17482e11b650ba6225878d20790b866fb825d1b2218ec23a8dd082eb15a427d8175046a)) (q (ReplayFast.packedGroup 6 0xc2ea6c96cb15f90b8618f925500af004402b800703ee01f419a830b069e2d8c1a688e305c10d3e1e2844f2c7d0c2e5b1834d11c654345ab825d06150d369029551156d0d2e2f385e916a90c2e2ff86170c36179c18543358022001c0fb807d28222d8c5ab85e9089a5a5c0b18b9c86172f042a78ab485d3497c0b1920511c649e42da82e885c318ac93c42b5885a0ad216bcdbd0a9e2c6a119d0af08e6428a02bc1f7000e015c008823300fa2d8c5088bc505ae17945da42d78bfe190c30b4083a63a0b5a02bc00703ee01f41b1801100ae504404184450bfe28441708b54810711142ff848516c1015e2ff8ba7175250445a5842b16662e82003c057066a0c0402b8007066a020c02894810fb611ea041c335000e015cb11830b066600440418b7a8617001ca088c40810711dc5dc4057841201f40038c9f00ae020c0288e0929021804620835b1a6d015e6fb8007800e168c02b423f964e157411f4007825e07dc1858335000e51ac61d8b350c025704423883b293e34ca1a2c4d718b10cd610a80928107020c5dd433380222ec218cc42b0c0252ecb4b8617248e052a187c54500b90c2e03e8c9a860f179c2f48bd882731864a8f8138854f063c00842158b4604ba0fbc0331a8905362a780fc806701f40a6803303ee31d410a830128d608242f3927911c6481492f88e507a610b460594210626353c58094331a91085603e814d006607dc63a86010bce51ac10a8aef17e210ac680854529324db210acc7507a610b410a84290c0206d42f387b30c2e5274472883b241250840e387c7061e0c4c1538b0108961fd210ad46b18ea180455f8261180907de03e8c7503ee00cc20f8601088e0fcc902861d03be179c0da87b3029a063c30b88e51076090c0a594f1181507de505807d029a00cc63a86010bce063c30b88e510764824a788c01085648543b481f7086a507c6a3844b2d2e052ca5d41f799fe11dc6a9414b80be07dc0e24033829a35c42d195d104150026019800881fb058c32f407d81fa01f40a58d592a420586909820a8297053407ec161000e0c2c0a5820924261e5c07e8d7682c305840a58b1482c30c2c0a583192a420ccc0b0833508660c1c1eb821504b617fc1a5814b06890c1e19983068697153c687949d18250d161a58c16866b014460b833b06950586185861102c2100c3f043338632052c1a283350fb6037c1998c16866b0d1418583192a42052c0288335069615146c8434b8bfe526c6884345863251ac185433b8a8a0fa219acbf3182a51cc6074333a0120cb606580c91a110c660a5807d1b010c2e0a5811e841f13a40cb819520d108367c48fb303263df20b7c3d5063105965fa85891b7d052e0a5807d0c22083c0b7845328d20594185820c854b1e3458e420d88a651a4a90825b07a62bb4b0f8469163a1e5c196416588a651a4a90825b07a6184410687e10632114ca34952104b6484c0b2420d88a60f4ca9083030602587c0b2c797004a17fca4e816482df0a941848007086a082428884570626528c1e4816f11ea55f4106943907150a965928333041e08242f4927911c6239441d82ff19b60cd41528da8866b1e3444181bf06d60f9cb5881c68667083c694949f107623942f492790126186c2a585a71b8d0a9622b94a30792571a107c2a5041d0c2e181830b0fc10cb61d582231bc90a96229946907a6184415283010fc20c663bf95a70582565a152c45328d20a943ed830706170dd43bf8ba4854b114ca3486110fc2183c05b81a703c9083ea788c268297083c0a5423380222eaa0a5c0110295083e03e8011025e17a455b8bb517562eec2a285ff0c32239441d86cf017e588c0088ab7176a04bc5dd85ff0bd2151430c88e9103a032c3078bc30d56535a105c797004a35443c68d6883a7543c5bd41659a6e1e3468e40eb9bee1e346d940bf80222f12046c011176901f603e8d45011a01f4585408d80fa02fc0468209029a520432a927911ca20ec60595b11ac502360469481170e0234a408010811b023460583190a8a358a046c08d00222d2205fc07d01d6082405f8c0b02ca05360088b86817f10d4a8688e511de228c90b80bf1ae232ec6a8820b046503ae0758c0b29e204bc6b88b8700a2179c10740eb8bd202346828d7123f626ccadb84412d9e0ef43b4816f19762e94152408d8bd234144d983bf170d01f6046807d1629023603e808d08b603ac0a6841300222e3c2a29599068e074a0a6c08d00fa03ac21f81d100fa111422d812f012617fc0088b77065a2e3a075c44501d608242ff82e1182d023603e808d04120c2c21d81d1029a23bc451927308ca0efc5ca430b8bfe111417084851829023603e84451b4202346c886f11a2105362ff927919c617946c7411f80222e5a075c30b182d01f6075807d023e0534a40844508b6001c04985ff05c22b3a195c5a301250536222948115fe2cd4b388ace823f5044075844508b604bc04985ff05c2004455340eb865601f40759481088a5aec10485ff2ba21dfc17082972b320e641de83a72b2e082c5f140eb865601f400386112d76183c21c87b9037217dc3bf80e32b4e46c40f2920b24221acc2e7811f06a60534075432b80fa0caca40844508b657442d180e32b4e024c2ff82e10e9e0a5c30d959911de0e9c451838917e90cc62a28c3a86575044195432d8836) (q (ReplayFast.packedGroup 6 0x44216946b004e15f40c78043283e22e439a8b3e80871134b4b816319022c6c021893b0631009e013831f002253c409895a70dbe57443bf8439003a00cc22681b5028a001c2be85b90bd2046402f828d0712106c10f8899111e07ecb05405f85d22fd2013c31f002253c409895d1003a00cc22680070bfe15f40c794bb0c2e5a5c07788e311ca23bc0b192051076228c013838918320dd4b6580cf00bd009e00894f12ba2009c5fa4131863e0044b11946b2ba200740198007026217a44909551240a238c14b861a826311342ff969702c601660b58d1c80871134b4b8c8102c62b0a013c31f003a001c019844d0bd25a5c0b18d1c803b010c008814524aa00740988059004e2f6a02cc14102ba116c02c809302a6010c92a968b0bfe051c30b414182ba116c02c80930bfe04c40a9801d008600440a2925518d62f242f3841f004e59ec0a08c5e82bb010c92a813102ba50445e6415d8022010c92a814ba8d62f6a098c05902a601442f481bf00864954016c02d24f1046660c82e91841017e0ef81dd00be04640988823092a28bc0b18a4c818748143d981b503be030c0a54043803a0be400e81530c0200440a28043004e05740d281a90836016408e92790bce06b40b183a70d3906b616b861a8353054c00e804300220514013815d00b2047493c85e705d2346a0d2c01128d618040d28d2715ea34942f38a1a82bb238c47788a302ba27fc471815d0022010ca35815303510696008946b2d0e06b20aed2050022051400e8043004e054c300815d088e168c08e925f1b7e346c57985e706ed009e21b83d5004e06360028394808700440a98601008616b461c83868087054c47788a30086111c5fe846280872394904815302ba010c0c6415d82a6010c69441538efe00440a2801d07aa0d54a89959702a6101418b8315042205720b5cdbf163a094c60e415d82fa0694af4414791de228c0ae402787aa10dc189816b037a05cc0a38026835b18040d68b1f164227ec59141ad8c02062c30c81a991ca48240c641a1870634ca0c6cde109ae378a0b2d4810021010e17b804282bb0e34b22412f871a118a062c6010c2e23940da87b30856090c18c401d80220074021814501c6569c3bf82b320220d42021d411025e06a400e9255063e00440c78921028a0594300861711ca20ec0c6842d07a61ae418981a112922bf45668b1b06160cd422580c5019e5a5ca5d815d0086584a0d0c31f0022051421683d30d720c4c49086010c2e239490488e3240a063c0d084d70b460bec028925f163106864908abd15e624e42258318831b2484300861711ca20ec0d0416595b22ae4569847715ad04bea0881a9003a49540d6818d0c0204bc6a0949d189504be3008011028a10b41e986b90626179c30b88e3240a04bca4e85a305f6014492f8164825f18042f3861711ca238c9028011028a10b41e986b9062604bc92f81f2825f20ec5fa812f29b1063692a8307002206342ff81f38b4601420d6c1f3044a18040d6823104c2527460f42318c02185c472883b17ee1b3c68f422598c22f34a47949c835b3094a4e8d26835350445fe81a912424bbc92a8ada83532ff40d48c3925dd06a622d92550c22037c0a187e52011063630b802d805a23920a1c6a92d2a318a00ec01d00b3168c008402d90760e2a00ec01d005a038c80895a6805b0c7c008801d07a6024c1e482cf0c221f943cb8f9f004a063c0d481ad215e41e408c80590afe00b488a935d21d20d9c346916d046104d60b1869c816f0c4c0b981bd0269007692a8011028600742d181452b4e1dfc0d88351056e517200ec143016e49540088611044a04fca2f95a9003a06c40c685970b4e0094364823e844b050c05b9255002205142d185ad03620144364834b0bfe1c8c30b88e311ca4814904834524be333c6668cad11a22f8a0a1c0112ba2115405b8611061a10b481840b7a4aa0bec0a18225016e038a112c0110c221f947cf90fb18a208940d881510472093412c90e906c6449a11cc7232d2e112c6684225828a00420a1c2fb002257440a141bd837a08920a1c01102860c4c22a92550c221f947cf90fb028a168c2d6833303625afca31910902a2445425b87790c2e238c90282e1049a0964874912704725534363434ba5e64a1c03c818d2682003c89d43338ae60daa170cc530c3a334a157c5011ba106860d08b1e84bb1f4c3a687d6825f032c1574011863e015c097861100220bccaf692211dc20bd43f441d3804a429c2bf910a802304bc1048011069d04be09782e12d7e004418f81d304ba18ac30b88e524120ccc1c8941100220d2a12ec1d304ba0dba0e9c2e12822074a1b7c12f05c25afc008836f0c2e239441d85d117690d2e1a58bc5175625ac5ab844706310e4631583c5062610b4300861711ca48245e28b7f2d9a50843b492cd16ad0e2e5ed8adb292231b21bbc41f0bf90dd660c83351a250cce5ad8b61288a2d62124c34f1775074e008836f025e5afc30b801111c62394902883b0492074c5da925f0d89074e097833303a62d42124cb5b168a543c5ac422980b60924aae8228868b315c1a28c4c86df17a42f28b4e86d742842ba8350841f35ac47240bf80222dfc0088bb511ba02fa106c20f04190d8e03c927a869f15f43cb92c10049028603780a0869b431c8cd8193212d0cd621385e90389) (ReplayFast.packedGroup 6 0x356a013c01d0032002401386010a4617a458a87fd2461009e0138053003a180400c85231686009c00e86010032148c2f4803b005a002421987db0bee1f4c3b4805901d2185c57281d111cd009e00c801d0c02148c0674019803a180401d946b0032009c56382611851009e00c85e7003a180401d946b0012009c4729209114a305a013c6190a9614f45644019803200eca35802d004e2b1c61485e500b9009e00c802700a70c0c01d4027801200eca358027182a2b345f6854b0c3607f447488670285009e00c803b28d60024013854b00a62f846078089019a15e2029c0270a9617dc01d84330fb61f4c3b4946b003a186c17d88e311ce48143ff8a27035a2f7a013c03b001251ac560814b1575006601d946b186200ec00c801d28d63124a3585490c36238c9028acf144e0cda00cc01d0c0200eca358053004e30b400c8ac680a700eca35802d0012009c0a38be5185a30bc21985f70d92513c0da4027807651ac0048027026a1b240298beb0d5e057486a414b83fa10cc3ed95d6826b00eca35813480a707f435a90d4804f4bc49fc92e5042e086483d8053001618d4a65401d803a009c01d946b005a0c1c0a5815f114a24c48fc949f15b5057e00e802d1955009e01d946b005a00240af401d803a00ec181803b28d600b400e969101be009c3ed81690bee10cc004944f203207f462d4027805a3244013803b06060072013c009005a00eca358c7f004e0c1c0e24027803a00eca35802d001210cc3ed953d01be5a44013901903fa2f1c56896c7293507463ff81ac838b31fc6558c5b0ee2229435a83b7280100762d6801c829700b40a5803a803b00ec016946b192232a42a4861b11ca20ec00e85b3071506d635881fd229a45a2094c5452931030e5ff80c3025106b61db968082d3037c0048ad52d2a31e42ac8545204d01765e782fb1806129c02e4147981a36145868c770c02094a074cad500b22c3a04dc69706f9017e300820f0c2d016630085e501a228f201dc03b00be34a201dc5a301d2051c2f281ad036a0c3c2a2861b11ca21fc43680cd0b7a017c01d80090126026c02c8d7e81371514066843f009217e46c08d5905f2336c0fe809b02d503a60c78147035a06d40748545019a16f401d805f23e2377a074c5450c3623a440088e5118a033437686e30a16525c2bc81692ce603a20dac02d00be051c0d6803b019a15142de91f1191906b602f8b24828f00ec004802d00be47c40a3416b876e07f419740e981d24ec20a3d687190e35e46e7860106c9026e869876904b9017e0d6814700be10642f2809a80bf017c0b541ad80be34ca0a3c14700bf168c02f41a98bfe2912098c44518e5026e223813080bf00b4b5f809b001200b402f89ff11422324538841b14ca16b46f3405f993631fc2f2854500bd026e00480930352026c59a85e524f105163758e0082870edc483409b91de228c22396d7162900ee04d81ad005a323c2f482af0c0220ec472861900762c9208cc44d1ab1026e0a181190c02026c072844703be481444c9620828700b4636802d023200240da8ada8233026c0728009028a180422381df240a22644ff96d717e5026e0168009028606b42f4809b18c22bd468f8d070c02027e2a28118813700b40a181ad01be00246478601164a0324a4d8fe70a6e1514b4f8d79013e026c66a8217053d06b66138143828606b423f802d001206d4636405f80be18620dac47f0bd226cc1d98c7e835b2bfc0d48143088e59c459a41a9805a2b6a0a1c02d159e037c0a18bff083606965328c3a82872f445e481430a8a40247fe85910eb22f5a0aec15d182d05ae0048d1082bf2f2c62e8c7908ee31f20aec1fd17dd054eb3986af0a0a131c2bf849d0a421e9a0a3c02d18d905160168bda828317a42f28c3a826b002460b41318c022912089c39b0269014e02993ed0b7d00b6016813128d6548406f8b3704b6044a098c32b005b00b48f884e103a2105ca359255242601f409885ad0e4104c62ff80592d9e438202cc5ff0902378a016c02d00b2030e57f85451a65016602c85ff293a183c02c81b300122cd458a813108a6484c92a81e5163a05440614131964a543c548883b1616226cad184cd163901660168331159d00b601680590bfe04a62f4800915fe34cc688811984fe186202cc5ff005a526c2f48e8f166900b608c80df00b2002461d802d0c8217dc3ed90270ea251b208cc0090232305a016cc17189600b49098c1c82335b64613410386f22d0a02cc05928d63e9a067cb3516820d6c57f40b38c822cd202cc0b30bfe484c02c40c396162bfc22483110bfe0e843c6812906da170c44440b386ae15f419c409588b206e43dc947f0bf607d421f81332aea0a6c20a87631322025202fc3b317cd010e3c68c1c805b0e8405940278a9614f456b401d95b6094c5ed4009804e0c7c00e800700fa010c00483070059010e18f801d00fa002400895d1000e15f42a14027a9e20042004c01129e200242f485e7004e312a004c01129e20c7c00e80070bfe185c47788a311ca20ec019844d2d2e057c47194bb01e203bc02180270022063c02f8389184e040c06196492d962954004405f889a0c7c008818f17fe040c06181c5038e27e40044043863e0044a358027003a001c01980430bce2484aa882ef108d010e18f801d000e00cc226969702a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00c801d05e6309a011c059000d0076153801d00462d8c92a80068047180400e8011172e008c0038bb50a8a015c5e280bf091e00ca02bc01d00462ed42f286010a8a186447788a311ca21fc4368011172e001c02b8b7f13fe03345d5805f17861f6c9e983030ed205ac5ba405f80222e5c06680070dda049c17b8b7480af17943008b9705e62eac22389d300670bd45e1401d8066001c00c8075193600cc09e85ff000e006403a80230bca151430c88e5241251ac647801d19563a1417a8ca8803b001c00c82f50066001c00c8075027a17942ff80230a8a1864a358c8f11de228c0b28c7f0832007409740338046015c2f28019027a001c270829900660ba46d940338066006202bc057000e0bd400c405780ae04f42ff805f00fa020c0b182c70cbd020e6e08db3043a36fa03ec05f00ae111c0038019087606dc03e8083027e48841e4818c8107367c6c882e31b4101f622381430279017e02b845b027a00640038611003a017c324833b01fa35da02fc4470bfe10644e981131b7d015e00c800705ea015c09e85ff003210ec0038059031637446f08de30c321ba424788e311ca36049029209027e497c94a83eb1b510166179801880af006400382f5027a0064003946b0532062c01980fd1b51007600c82950c2211540198635081a0072019c0fb0bf60a5421d81b708aa014c09b83f9092205f411b810104c500b65928adb0c8e2cd420c8a608047068c55b4007854e00b42be8023000e05845c3402d8046001c104802d170d008e1538022804f00cc5924023800e01f401180270087050410a8b57176a2adc0da809e804f00641048141042a001c0139213000e0064104821500fa1e5c93c802511ca010c41d842326da03aa019cc272d6237442f4812909b9009e90982068047008c003807d042a0de408e4023800e068c03e8215023a17fc5da8ab70bca1514328860f0046114cb1d81af03ca03e45e281f902da0062011cde31756104c00c4007800e008c63a4007800e008c0194007804e008c00c82090f7e001c1bc830101d1009e00c80270046001c56d8bdb1956326c1c795c9191d009e011802700670a9c5b14027804e008c00c82090bfe51ac64d8c8f0bca1514331861924fe23bc45180190046001c6558411191e485c17f8c5a804f2b6c011c02700ae00641048033004600641048057144e4814471848916523802011c0190412015c01181f706f22c22011c02300ae113400c8209031e2d0c0628ace8047015c011805f006707dc1bc8d708047017c01180190012015c0198a27240a238c00480591c1a368202cca27240a238c538884911ae20c4425887901da00642268601028e0fd40ab85b50bce160c1628d4105d20a34041403380ae040c0994023804651ac0198489011900ce0198057054e048a011c057004601640134023891238040118dd080b310ec5a18b2501de389c1748769283e2c7202bc00700ae036407895c900320162078cb0b181611fc6ac40d981b2006401340d980ae001c10495c92d76113430080d9144e481447180f1150a11fc20c8c1681e3543461340d9959e2c9408c8b1480bf085408e405780be009c00c946b0412015c0fb8d631ab217940a1405f80be289c90288990912001c013801928d65aec6c8858f1ba1017e0038027003251ac10496bb166a2c9458a85e50269009e1538bb5170e122455b4007800e32a410a96bf054e009c0038c9b18ea2d8c02f951f11d223bc40088a301b232aca19927317b651ac64740d98032153c0b795a728f6316a02fc2a718fe326c5b185e52a3e017c4728c8f107651ac4b18bda80bf198c4e9402795b6001e02f8027000e03642448dfe81b32d04003c05f004e06ec00880070c0203645a18b35166610ac20f8acf28d62c9206cc0112ba22c7459a864702c60362073c1db0239017e02f80f103ee0a9c3008d631ade2e1ca8f88e511de20ec4518963181607dc073946b1ab103c624480f102b237fa078ca27109620740768489054e38046ff8bb512f2153c00c85e9022210f40d48c3a81df0de458a405f96160c8c0de805f28d6248202fc44d037a085459b927929765a5c47188e511d2239c59a8b15129a191c5a080f101de07bc41d88c110021ffca358acf0846017c0e3812b02a616b459641bd964a2cd42f28b0b042a2cdc93c88ef0c9e2c52099c133155905ce21a83c9037a02dc189839502e6084a0ddca270a9e21120d4c0bd0351068e92e80188263111c098413d84120062091c123155903161bc85e7018904ce56a8b130bce0fd2091c379156902ee0918133067e02ec00a82b8824705b40e184050876073409184668177183c09e8133067e068c05d41b58bfe2eea0d6c28d281506a62fc9608830b47d426e416980da06120b3d40b1131057e20c893482bb1064aed40c3851a030a0a5c78d1b51051e1bc8bc480b30a9c5da8b5700b22dfa0a1c419035104d620c84450351046621185e9035103a663f80e90bfe001a074cc8f1956198c24240e78cc65b5a069c1fd028502de1e480b6819f00bc11440c3884e039a00ec43b0039017622b80d280af111c08c40538376080201dc1f71a8500ce18f8056800f0c7c0034027863e00ca00ec1b702cd006600c803b005a51ac6368601018500662d6802700320074300803b165a526c593949f10724814513854505f6) (ReplayFast.packedGroup 6 0x11c400295e10421001617d811101820bcc11292f128ae11c49fc907b04620014b0c93ed00ce047c064900080cf3e64879825922450016a2b8ecb20f64fe49f68005027e07dc12781b12da60b6c033411185e60894a2b82fb047a08940be811305e6500c83d93f927da515c002824f2da60b6c08891a1213e0ca48f541119d9611c411880670362044211fd411024d07d637594e7125e21c4b3581dc83df04548f981c08283151ca38403b820207d40a081ef010a017c01d812d076a41b47c782df286d082e17b8023018f031c17b8d7105ee082a063c2f705fa031c682419d8d4a032460240c7847e1bac17b8b0b018e24bc400819d0b523572063c8d1018e302ca088d4484873e6480081072085082e21987dd2b0a167c105423f86060bdc6b741a18c82032461d4145834208fc3768144847f0c846ff41cb8396318c3758c98835706ac64b423d95ee4c540ee816b0dda077a050c23d014108e6a0087c0846f03c4016947301dd08c62398197a1e63e640cb9074843f087c0b64229803a08941d9807c844b017c019421f877e0072003c00727b9007e003801e843b001c1c04219800e099a10bc00719e9030600380c0842b001c3184213800e59ba0ffc00703fd08460038df8841f001c8094209800e2462103c00706bd0806003957883f3001cab341f7800e2df20fac007160d07ce0038d0283e3001c63841ef800e2e120efc007167107760038b2e83b7001c6a641d1800e306a0e6c0071ae9071e0038db0838b001c6d641c3800e369a0dec00717a906ee0038c94836b001c64141af800e31ea0d4c007191506960038dca8347001c6e2418d800e34320c5c0071b1505f60038b1082e7001c5c9416f800e35f20b6c007177d05ae0038af882cb001c68c4163800e34ea0b0c00718cd05660038d3082a7001c691414d800e2dc20a3c00719dd050e0038cc28283001c65c413f800e32ca09ec00718a904e60038cca826f001c66c4135800e33da099c00717f504c60038c22825f001c615412b800e30d2094c0071821049e0038aca8247001c67c411f800e2fa208cc00719d1044e0038ae68223001c5594109800e2cea081c0071ac104060038c0881fb001c6ab40fb800e37aa07cc0071c1d03c60038dfc81df001c70840e9800e360a06cc0071a55034e7cf819120f103162f680cb12c902fe03884ae8177001c14740af800e329204fc007188d025600485a3023902360038dec8107001c1484075800e37ea00cc00700310026a08800880b3001c1a440098b56001c6ce946b0011015e0038dba8013001c019801d0012497401683b31bfa012637880cd08be5112016c0071a79006671b80c08013001c004801900ea02547084019800e570c004857d036e00b400c8ddd1c2232946578d3d07661064b37843f0092180c49395111b76226444d889f240a21b4433954f01ca1c7417c8cf903fa034c6f6855921a6000c084810b05563e841458f828033001c016800905ea32ba004c5ab00120064a08803a80335044003801900ae002458880bb1a1a51cc6c54057800e002400c92130afa009c3cb805708a6016409f948107a60b3459d8db907020c0ca2c8bad19ed016600381af1b35015e003857d001200649098797004e015c02c94811b721f941d391a70176593202cc00723e2366a00cd46b00120064003805900fb001c6ce405980b2017e00380ae80b3520459d4019a822001c6be8007083e2c4400c8c7a80af001c6ed94811af900262d5800880a74f6c0f283fb2ae5002600380090afa484c1474043800e32ba016c00723e22cea004c5ab000e32940038603001200b42128033150a35b2019c007167900b62d5946b003900460038010804f001c5af401d800e3772004c0091ae200740048023800e35b2004c0090046009c20c83b319561114a729550804f2d0c011c023003b510400e4023800e0024222841923e22cec0118ca2803b47c46b8801d001210648f88027194e173444d886d24ba31ac14685651931009e00e8009083247c40988023aaa2481444c94f6803b00248f894830832173444d886d017a497457e8b31289500663018a84802307c468c4009a8d6001c8f885ab1bb5001e00392550032001c00482f5003a008c3df80190012004400382f30c2204f42ff87e71dc23b94910802715b632a4647838d0609009e00c80090022001c179861100461efc3f38ee11dca488400e85e7027a009c1c6847f163a287c92f40278032004409e8009000e0bcc5928de1029a36a200ec0230032001c00482f3003a2b3c5ed8c27083e0692011c0190012001c17a80230bd20064008813d0bfe002400382f3004e326c56d8ca9191e12a409c402780460064004800705e6009c5a1847f1bc5009e003801900120bcc27f40238032004409e8009003a001c6258bdb00460ba460e40238f72014c0b940198046006408f40238046006408f8027003204f4a8688e510762c546c095b11b21009e00e8c17003300cc0168043000e006409e85ff2a1a2394477883b11460bcc00e8027099a36ccad88b1c805b00b4021c2a7003a010a016c007006600641798007003204f4a8688e510760bd42ff801d004e00b44b18dff0a9e5b62016c0072b4600b2019c01d00660a9c5ab4033806604f42ff801d0282185a019c033003223bc451801d000e485c1788bee8067)) (q (ReplayFast.packedGroup 6 0x9bc81d40cd80be040201dc07501de015c00380f900be00ec00e80cd025206340e683a5088654740c540cd803a03340e8816501922572066c0f9003a03345ff83b1031e017c06f80e91fee393c72583d905f20382066c01d099a226c41d83b1046a56c40ac403b803a017c080818f00be0ec417f82f507b256ec759803b0442398c3a280bb040e01640da40b78d161da40aa81a9036a0804a3f805f024a06bc14492290a7101d60778057000e03e403a86fd016e39ac09d40b7831e017c1ee805f05fe0bd401d8101017601640da823d027901d60778057000e063c07c818100be08241ee8107031e082402f83dd1d5e3acc06c80871f1e02a417c826b21be02dc0a9818d02ca07cc0fc807508ba0b440b340b7831e082402f83dd1d6602dc0e1813102de03f42248311084e04b406640b7831e082402f83dd1d5e3acc05b810182aa06ba05bc1f901c2074406480b681c3038411a810081b304bc0d18219038a08d406c410783423e3c08380df1fed068607280f90342595c27696a0834312c407282450d7e09dc13590f1219a437c32d891521ea1d1c06f96a0830b018442d80c4830303e40b0ce6b1321055602c80ba81f72bec07d815880af03e40c0805701dd03360d980c9051a210202bc0f92c4603e4ae480cd000e015c172809e80af03e401982fb00ad033607c8033019a07340e38963107a2204096816502aa1da4079824c82ab10cca2440cd805a01f421381bf01f610cc188839f025a070441e88810ee5015e0b081bd035e06d40dd81f1051a0334210944727a651fc188839f0dbe1da4092886e800f03e40c282fb06060554019805f03fe015c0d0807d000e0764188839f06d105560aa8056830b06141128229031e510a0dcc18f037e04b413e41a1806603b40114185830a015c11480bb003a00cc02f807d08320554225846100662274418956d0b4202320c2c0f903031f6c077417985ca010a0b9c7710aee43da0b8c4332bc104ae31c8678824f01f41db812281ff03fc1dc83b7029903fe0a183c102e503ee07481dd01a2049a074c0cd019204aa059c2a1034202ca062c689270903062ad92c325f1017600e84450045016606281b90bf2016421f849f06b213f402e80c101d205240f491b10aee134c12e853281d30314a3f80588183031402c843f063901760dc8059093e13f406280331c5e030202cc0c50bf2157c2d1801f05ca08942d0817909fa016425685270306541c0c083dd03c21f9410683fb05d6075202cc0c505ca1f9406282e5044a168c2af85f9006601642d0817900ba145ca8383dd0a2a007c10f857d232a468c82e868700c6128c45e886501d215cc0469191096a1d5c8cf40e9a346469407480871f6602a4122938504d645e202ec0c505ca157c2fc803300b216840bc84fd0372192c2d1801f044a18340c0859d0fca03eca83878f0f2203fc2948171030656fc02e849724a103ee3f2821f07ba08ec8cd919525be46940748087097212cc7d9919f279e4642074c0e90ee203ea0c0c0c505ca08942d1818107ba087cb2f41798c1a06e417340c5a94e027c2d1801f030a085c06284e5107a22043b88178842f168c00f80c5030a42cc0e840c5818a03c20ccc89b1076085a062c0c5030a06640728033013e06b64b180cb107e2074a6b80f883330314019860d2c76010a062c225018a01f20c2c22500f90316118809f047e529c077803301be168c00f842326da20fc40e88390bda032c0d980c5044e06140729255035a1f6c0468559063654fc39d946c818b495401980df0b46007c211936d107a20c441c80cb025a06cc0d68453018a039408581e102a206641cf83b5049b0c0c09c41ad838603f40a98e4f0359031601985a3003e0c0c0628247810a048a11fc231003a572407742318b46007c0199255294e07e4118809e847b17741ce423187622a5a10bc09f041756c407841fd83fa0742103c39b0832133475790df21ea2264169940a82bb48b40ae41fdab62071a0fdc4c9110e057a0fbd0c91fb2064484e41f5a1a61b747e58fa881ab10d406a41df83da4bb45c541b18be609c2089c1130aa2141c2b8417da1563e640c8907482eb1e34668416b8b5249ba04dc797013600920a5c35306260f82099c6770159044e2a88113098212cc7e241139f7212ec8d541118b964f5a05bc41d08f102862218e288137052c6eb4005804600cc00282fb0439001601180330416026c09180a1022604cc08882fb018211c43dc8005076e02dc03e41338226028408882f3076e05d40b9411385f6044400282f30266007c08896d505f616b436440a185f6044400282f30182017c05083b7031a15bc1d581cc81434334050802c8137008c019820b02220014179809b022600b2099c05f042e4332089c18f0246081c02f90cd014307f403e409b804600cc105811105e6026c0918085037e063c1e08f8f2cae3fdc06480cb02b1026e10580230066044c0c782fb0182044400282f30246026c094856f0265026e05089f701364bca050d47f014214c4123837f0725044e08882f302e902de05b839482230bec084c47300cf0304019400585f60bcc228800508e649a406081df0226019c2ea810928ae19d43b3829d0e0904260b581fb0fa2042408881f5047d04460b5811307ee05f2033c6df0479001617d82f3044a515ca0181110182) (q (ReplayFast.packedGroup 6 0xc040478101820241ea047c0830076008418081c1038e2bec06f8f6b011e030e17d83032c5e16bcb19408f80420c040e380df01064efc2ad90d28107008418081c1038e2bec06f82fb0606001404182251fe64f7c9f6907b1fea3ffc1288f688107047c061813e8043008418181230ab6020c18081c1038e2bec06f85a903563db404380268107008418081c1038e2bec17d830300fe023c07480830b5e58ba041c02106060c040e381c115f601fc0478083022203b45e38c4d051a08b436f93150de23162088c1c7027503a61818301038e070457d807f011e1f7c06f81ab204d020e1818301038e070457d802100fe023c06f8fe9010606aa047c005023e04fc0de813c81071f7c0414021804216ac010803b060207040e38afb01be0c0c2d480a9035603a2041c11109b64ab201dc085011216bc00f4021860207040e38afb01be0bec18180050106007c1808303038e0084047803a8107063c04282251ed2020cb178116838f0714a0d800503820c0c0e380ed0392091c13d810e83930014180881910da11d401684ef01dd071ea0d82e5015d0716a35801e83831f2407841bd884e03b40878965102e16cc729413b8602037c17d813b0a1200120d7c12f02be1cca0a3c1471cfe04f20c5c9f728124bca0b7c41b1cfd058e0af8b408253058c0af8c56804306f49098399037a0f241e6809500b600cc010816f035e04a4223845d113620ecad8818a804306f41e6801d0066048c0e082130042070e44d883b0415070604a809e837b00cc0de946b00ad06f602f83da836b12c435b41b3896212320d6c4b1256d006e261801a8113022400d41ab8a82006a0d4c54d00350696260801a834712fc00d41a1897a006a0cec4bb0035063625c801a830312dc00d4177896a006a0b3c4b300350596262801a82c71ad400d415f8d5e006a059c641016503160c786e480c3018406240fb81f6572a0aec3bb07620e9465e415983da077c5b44017802e0ab20aacf97222e042c8204087810e006a0a9c1cb035504ee0ce8afb1a0104063e4805e816702cc69940fd81fa0402099c045024d04be29f801a824f4ea4099849881f717cc1124073803601cc88440f3825e044c211812d037e03ec0e08843126620f444080df01e648c40938162825f04bc08981bf026303ec06f83b91fed04be0df80df01f6044c09683cb027e04640e48135024f1f6c804411380be01f2083c2a5166d022e045801a82071efc392817b000d033627981130035031e3df8725068e001a047c05f024d02363df8433217e001a03cc08f223101261e38396804f16ac00f401b8036167c046401b80f22ebc0248c310036371c1df8b2d08ca226c41d95b11bcd006e0248c311bd201e45d7808d018e361c09684230772006c64881572cce1ab43ad83ef105e37c443f849300a9006e03c8baf018e361c1dc8049186204b4046801b2dda009c6f840c7965a01246188079175e023421680c71922006cb7680cd056a37c40a88313078a1f7ca108def105e54cc12f8d2d05fa3392063cb2d009230c46f48079175e055c0638ce504be20b441792051076551c1f2936d1bcd031e08182f71aba5544423883b018e038c6f840c7aa6a031a081c08d0fbe1f746f78df12a66031e17e8d2c80f301e40248c311bd20334596808d28de37c4a0c8c91018e37bca198de6818f0c0417d8d2d165a386c6ae4079965a02340248c31019a50646488dc7088e574c6f34049819a02342fa8de906ae01246e382e527ea10c400480c71be201e43ee9584818f02342fa93f505ca32449f580bd06ae37a4596807905fa0c0c69680c71bde10a4aa886eb2bd6512a03ccb2d1bd22ebc6488157024a339405483c1010a599c7bf844d25ae01ec03c8f9304aa3e32024cde9020637c4083808d077e27546488177087634b459680491bcd040e6f4808d087e05dc648812f02062eba097c0091bd1041e0048bae8207564c115410195822bec60740fd865a2bc2074c55b1ed903861d48d7281b303641dd83b502dd036609b83b1028503363cb80251bd21e346d740b784960814154885312061bd203ac79b1e51015e0aa809f015e015c019805f00fa028400380752461028639281ad01e1015e01980ed00ae001c39280050085015e02f805700eb24c48fc86cf01e1015e918807c804f05443ad40118bea073c23382eb00d6079a003c00702da03bc01980f900ae0044180803301f203bc02b805f00224974013805b80b605bc20e812880b710642118130804f015c07c803301de017c10a801124ba016c17a8075038e06940c5810303f6168c01340758066015c07c80ef00be004492e805b00ea07340b781292b6248b4050407581f200cc07780570022017c92e805b05ea02dc03a809e816f070c0fe81db1076226c0af4075a6da20ec44d80a10039016e10a81430272046408f813702ba4db2008c12300be0254008821507b600ea008c05f012a03ec06f87db08660bec002953d1fe6016c0088ff480b711a4a3381170105004611180110399015e07c8007006603bc02b91f1048a01d406f80fb050609d414082691ffe3fcc7b48ff500b61a0c05b84c509e23ff205bc02f261a155203ac2ff01f1015e077803301f20c0c11491f105fe00ee06f80fb1fed001e01980ef00ae001c07c8075007617ec05b801d019a0ec402f818f07ba) (ReplayFast.packedGroup 6 0x7a062c08904221c1c0619042816b0224084403d807a0712058c0190112087200cc0b10112006405a8066803302c42fd84310fa6255c00c40b18fba17ec2188e6b0fae41ac058407d877201f2058c089044a17ec92182cb02fe019c3e580c5258e02c2062c2e50066030e00280ed015d02c681b904708e640ec193807c815b50f4a6c406b825e079a034c22921f5017656e80d1157500b602e802d05fa00b417280332426007c089805d079604c202ed2130066017401682e5013e03e400f8113084603c4123814080bb0224016c033000f001c016801d00d6089403e84190452119444d883b00ba027c0188b0480bb00cc02180c70066001c016801d01de2494078400780d600cc00e8043015a017405880ef00d20bfc00340b1806602b402180b10206027a058c06b00660074112807d00ba070c29c40ad80660bd4021406b845200cc00f801d012a06642324069813e279c0894065a686005485c40538be216a42ba85670ae659fa01dc797020e009201cc3ed0065004e01980a900763e3a003c0952822007c0098069000e00e401ec5a9010d00e601c860905ca02f401e845726c607940728151021e206c4188053033d00f61ec8f8f02ba0382003c2e5002601a400f80d9007a0f6400380851f1e1a8c806806d03c6183405d4007802600f40a1811905ca04dc09c844302f21c941a18006807b007c17280d9002601a401e8065048e3e3a032c6a32942403201ec2e507c5004e034801301ae0192009c033007201a417280b107b2004cad4803d258e0dc42a9401380662bb400982bf031501a6132806585ca590a029c2e5018900f62fa860900a500e601c806d0a6240340e740398c124f6c0f2806b07f640ca018c12d013d00be0d481ab1bfd005601c8015015a0a0c337866d0cd61aec35e8245050a09b40188fc1238645f48ac802f255e213c42d9293189e471401e91af0a3a146c2cd8065238100f631a8639264e4c940f840318cd619bc336803103fa07ec06d8fa51f9200f495780690185036e0e080668187213c42d929304e64c9c0f88fe506ae15f43cc40318cd619bc336851d0a360374018912f0a3a19ac337863501b6030c87440dba0b2499406d40c380c2030c86e40dd9eee07e47d640db8186019487440c390ba49b4957913280cb1a240309141206900e635e8015015a0a0c337866d0cd219ac3298245234a454c8c891a1007a0a141368fb322f206048ca851d0a36417406191a2802b077405686690d764784033866d0cd619bc0ee90d305061af43298245002a465c8c781ff007a0a141368faf22e64c0486080392106036c427885b00ca46642c9812a81b73c6478d820525224074150804701be56a496380dd0bea4a0427e948c802b19b430380ad0cd619bc0ee90d30ca60914142826d0366005410292af2522409415082ed01bd005633781dd0cda06cc05686bd048a213c42b885b10163f4c08b91872602313c86391e30786065493e801f002a002c03b809501b61582067c07126bd02b6104866903ba02b43139118815b0a0c0ee866f0cda19a433586bb0d7a194c10690d302e202b43f180fb06e606c406f820b050a09b418482cf040e0c9c07e81c91eda406c1d380ce840f463c103901c83930724683420ba36a081c81240ad815a1aec335817100aa10bc0a240ad8cd21aec3358171015a082c3f141718cd619a40b8420d8c4e1572105c2fd02890826334866b0d7605c63f081710fd1081e28282a91a6508060f490fe83ff463c8c9828503fd07b60f68fa8822f045c8dc41ff83023eba0e0c1c109b107ee0fd8fe283fb46040c08fac83f7470c0c091d483f33ecc7f08fe31f823e94030803d1445069e0d381f3812e4e1a0f8c0690b8907b68bd818122fd07ae29288ce8073064401c41e99f2a060488541dd8d761af40ee81e79bfe06ac5a041e19f22067487e41df834a3e620eec6bd03b704bc0d48b3483b314ac066414b82960f8a0e8c1d11f66466c0ce8165232a4cfc8cf41d59f22068c7cb41d19f6646440d2919a839b0694880416f877e05ba0e5c3bf2bce53ba0e4cd9f0dda35e2079c0f323963f3c0c091b4838f3e7c88481c1830244520decfdf23a606048df41b3a1a621ec01e8fb681e703cc8d6819d1f7903ce0d280f281d303a470441ad83423e520acc4cf0b3e12ba07bc0f71f2905368e4969b218904fe89081a51f3d04f6884912102ce445209dd109224e068c890411f823e04ec8808167221904ee0d1818d21f904b60968112823f442c87f8177222d045e7e98181239d023e047822e8223021c7cf40e182b20384663839f197d038697680e08013002408e4101a36e47340c08fd081ef445c00d90fe81e73f1c0b38fce81d31e346df40c383d61a2403086cd10ba21942909056811f216c47c81b480034e4c00081ac811b1a0432c88b51176493447e81b50a8e06ca044c0210f9200ca041cf8b021640da01dc089010e0532010c03b0042001418082368077008418081c70e4a1efc21987db011a17dc003801f0fa61da4079809e804300842ad80f680430c041818021010600ec04780c3022203a42d28101000504462ad8082811f020c2ad8021060207040e38afb01be0c0c04780ab21423fca047c021060207040e382fb06062bec06f96992d5251747f9403b81060c040e081c715f6037c01d8f690606)))) (q (q (ReplayFast.packedGroup 6 0x334334923b001a1b2408086370f9603cc06682830f4207fa032c74f005200cc36f801500ca5a6c980859b00f218da032c03300521d3c00a805900ca174c03b80a880cb442c02c8f9503d2068487f911700ea15cca68800d0d2e434c00b911d054219f4871866514ea0d5c1644031a1de43c40d190ea80531d3c019802900ca174c00a8031214d0196014803300ca534408f4065805200cc03286c9019a024602c80a880cb0b04150824500ca00a40198077850a047a032c033002a00a402f91ed019a19a491d8065001a1a5c38081010a5e19f47c081ed0f96175c079859d00ee096c427885b0f1a08ba03bc1b310d6434a018c1e91f2a43fc2ba90710322009a014c029002a18dc01986950d3e1b7c03c402980be00c401980b900521c1c3e6807680f301e4158911680ef1c1c03b81b708ce09bcaba81eb276901de00a800d01be445c7fe815f1bfe2bec5a0402980b2007c00a80290542003401986df0fc61f2c2b68077012202fc869807501ed02460198079222e429c32b807704b64a7405f815b21c602447ca40778b26095c16e8278805300a400b80be8053005c17e801500864fec006805f0066096c94e84af0f26002c03b93a905e600a410d85350dae1c0433a81f502ea11cc1c9408f8242147428c92f4811b0084006400182b20002042c7cf0001014e0298000804f009c000408382660002040c12700010046008800080fb0304000407582d60002035c11b000101a626c800080cf510400040638c0a000202ac0550001017e310800080b7187c00040598b56000202bc5a50001013e3038000809b17c400040478c120002021c7dd000100fe2ab8000807b18a400040338c4e0002018c625000100be3118000805b17cc0004029805200b47e881a31fad00b600d81a523b500a68dd8fbf02ca46da011c5a9000100862ad8000803b00042d480b880334bdc00040178b3e000200ac02f00d62cd2009c6e915d5003636480150d8100060008032800b4a0400593cc800300140108000800f0034005803f06b90006009801d0502004c00e8017045201d40118099000215f407384fd2cbe060ca3f40018026007401180990002005c00c800702da08a4049815721464b5ca3f965e804700642d88229004643bc0d580f0804708a403a8013048a007400b80190051000611480750026091400e8017003200042d8802321de00a62be85f9036e039c2c684fd0a2a145c87690f520761a1c03184a3117a219403090df00de0bac1ae4023800e06ac0dd40018026091400e8229000a1c942ac86bf21de43c426d84e721da43ac340808d0cb206d492080008027001c114801902da007402f83e3002602bc16f85a1005a024a00ec019000e017c0b68229003a0f8c0098f8f010a050c09b84190b42051a00ec2450032017c0b680050e4a007404080870d7e008c03483dd04d209d41ab90dd21d2449c32d8683011d008e002801702c21f9200ec023000a001c00c801d05f2091402f82291f1e3e5415d826904ea3e5c7c68f8b0cb63e7c3a2874f1f363e649468a6d1f264ff47b44023800a00640b685590eb2044200ec01d0032017c0b68229000a1c9404080870ab21afc0aa82f9004600a4018810b21de446c13485d88063091481d903f208a0f741348275010619fc1ab90390cb6023a014c0050e8a412c002801902da021c2ac952a803b08a40028f8f1ee609a417c8f8d00460b547cd87451f3d005e00c805f02da001404f805b0062005c1f1801d005200f4021804705fe4e6a023c3e32d3214ec2ac82bb04d209d43a88747010e07bc7cb8f8b04863e6c7c680cb016d010e00c805f003a00140b680070062005c1f18029029e0be49b7403d8032005c02f828107c500a6021855920e200f4085810d205a3fac17f92e0803b006402f801707c605b4018809f000e0014006800b0052011c2ac809d20e23de4085801d2059011e002801902da001c04f805f002e0f8c01480310087021c01ec2811ef100a60148245008e0104027804d007a15640438f691f223e2c06580c90cce52d477f403d8082011c005800d2d32007617c8104802f00640b68031045200148368017008e01047fb8f8f010e04342ac90ee802f006402f8007045205b4018906d002e1c2c851801d0b4200f4049401d810e296200cc05f003a025404f805b045200640e1845c805b05a40ab90a28033084c016820e800b010c002946b0086044c07c809f00ae00b406180a0800b007c0218019000a02ec01680ae803300240eb8067000a096c0ab805f022601f40c7809f046602d404b81b8800b016405780190226027c03387e9000a03e407680a08033019c06b87e880130224004801901624faca0780bd024a51ac00f80c5018e01440688157033620cc40e802f0229034606280b128d6007c00c80c727d60224004843105ca034417e80d92b0a00bc3db86271f2903660288089030e036406d815b1909036e3cb8f891f0e189c07481a91f09036617e87b681a317d4a07800905ca06dc05486c9025202e47ec86270aea15ac0ec8154818f167c05840c58b5202c201ec157015d002601e80c70012007c042812305ca034401e801905ee5714ad780c481a30bf406840d780321f82068c03d018e0024a0885f9003e021400c843101fe050c09a80d102e6119a068c03d0169031ea3585a1010e) (ReplayFast.packedGroup 6 0x602780b90002018200ec021008e4c6c018400b8046005c002805904921e5c01280eb0356001404380211f2a0efc0054005800a003e00b803a800b001402c80130606003c00f8b2515b6275400dc01701250016027800f00420164026803d003605ec57f802300222cd437880048037529c02c801f00260c0c59283bf08ae003c56790b300462c5402f83c7005e43b2007c0671685003601081ab1f2a002e98d90ee800b00a40074003804e00140c782c3031e006c0068003000a002c02084d100e5002e00590ae803701b4002400d80b2007c0028003215e04f409d8071050e4d84005d0fb032641e2001c059000a02a4140800b00c615d40028045014601bcb73834124de002c00690af000615cc02a801f069a056c00d9091031a00d200dc193232a469404e9178801b0914048400b800a138c0108045215e01642b9805b01520d042ba808500ee005c00f93cd00aa007404f815705fa054a002c059001a016400f80050042002c8938099038d002e002800b00b602e4353801b00ea390c1b0401b803601a2006c575003e002e06990ae800b00147cf86a7003605948dc805900c90016857800b1fb2001434b86950d263eb47e4808f0afe0d9c0098245112900160058fd9001a022c7e48005027e3f02005c00b2241022e031805e8017022c00581a52211002e0ce8059215e15d49e6801f0016018c0c892812121022e0d280590116019600f857500c90016031800480f701fc03e401d80b201ec03e8093003a069c02296e7002a12640e98639271e14ca03dc07d0066024c04b81a7008a01eca62812b004901f608f803300e5017e02f80890125017e24d805f00fa008408f806d80b201fa02fc49b00fa4f3c02c8021008a126409580250afe028c036805e80fb028424d807c80ab024c02a80508143126c010801c813b02bc99340979f3e449c0d09114811b00ac04c80468023004402087092dce4f1a03ec7550e8201f200ec01d011900ae0158200811f475c8f1819d1fc9007600e819d02ca4432023c0f7008e0752046d10b035a445a045cfc102ca46f203fc285015101ee19290ae80ef0114243405fa14a42a40c690a6805f0c4c94e94632af9004e02c8023005e004a023c0f702ca0732009c02300b202a4009804f1f22011c3648f97034603dc02ec0331f3d011e02c80230152004c7c880471f2e068c01080f6808f016401180a9008e00847ca40478046013429d93d5007900be017801e8027008c02c801f002600be045808715d9004e02c8023015238842b385750026017c01180b9009600bc011801300ee2cd402c80a9008e1d3c007805d0a063da203bc5670aea004c02f80230172012c02c803301520174030818d27aa3e5a025c04d036e4b8c19e85e1009640ba030c567009a38847c9852b2d3200be025802e80bb016401180a90026014e0198f94808f008c009803300b202a400f80151f2a1b240438163222d00be2b3804d27ca1782009c013009a006200ecf97031a3e4a009c02100460164054801d0ae6015402d8017003e00bc1798013001e531c339863700161c0425786d70482534c03f401381523e7c045808715d2004c59a402f8e0e0514007401d8aea15cc02c8023005e0074937804707c60f840a596a3062600842009336808f016402980a721f500be01780170aea15cc02c80230152007c937804707c60f840a580e301aa10dc06f806100ba3dbc03b8bdc80bb007c03080df01522cd402e8077814a3f647e9929d031a027202ec05d1edd0186045808715d62cd457f84771575011e02c80230152011a017c0170aea15cc02c8023015219b436393c90d2e49bc9e6802f008f014c05381d0805f01341f0814b057a025c023803c805707840b381a51f25003e015800f1f32067488c402b8056443a007c02b005e003c01991e90342474a007c00f005600cc0de400f80b215d43368ecb298a003c005802702fa065c03f80170312025c1bd851725d100be0198fde805700ac046806101423b2c71d802f00b6144c46780b4805f00bc03d802700ee063c04740a18036448a046c695011a0186015806103be3f32030c02b034a4462015c0a100c23d44798866d00550186881804f00c23b2c02685670bc1018693780a10a4e149400b929d000a03d42b9857522c6418c8f2918923ce426403080afa41e4aa2050c0a11f7602bc05840b582fa009a058c6a7253a3eac71d8ecb24de15d47d180f51ef601342b98567009e14ac7ee85e11eea4aa4292884f030a3f6a050cecb02ca0284013808b015e4a749378575009a15cc2b38077212a06440584077809e144c03b40b182ca126c7658f49230a434c8ef814d0a564aa434d905f109e477442d92a4815f009c2ca857502f902860b291b3006646fa04fd07502fa008c8558193263643ca000c071008a000201ac49b01520914142826b04ee0a0483f90932102421404f868f0ae601149c3909b20ce1994193914110ba49b49578203006a0a843db8ff0813f027c0c681a32111027e8478167211502768e881651f91026634a800c80ff013402d856700ed01e6348800c80eb01d48e891af00363f2203ac07502ee06847e04077803a178203acfd9030246f2032c07f0c8a05940fb4001a78a0002014c06527521d3c0148033002a4e1c03a930101ed01d60328029270e1d3c00a93a90066)) (q (ReplayFast.packedGroup 5 0x1040048001001615f40018053279e01ea001c00303e63e7a005c005002e0472002c0070026009c00b8023000a01040ed8603039600fc613801b05e6302a004c15f224e00cc01440078026001c00f80950069001e00980350012001c02b811d0072002cacf40078082063c0068007004a028cb73800300e200ac21f808100fa00cc007400d81720074006402982be076c88b40138026008c0df801b81be02cc00cc015201200cc7fe40138046009c00d8019002600a401680130032006c6f1402d8026006c01e8dd08053010400a802f006200ec022401385fa004a00cc0230032016400f80410086005c7cf805903ae07cc001401980b2006c21e8023003200b40df8dd10076008601980208033005401681bf00b2007c02080191f2a00a431780830156374200dc059003e107422d959f0035003e000800f0a6500060008098801f000403c40098012003a022c0ad001d005600080148083021c007403f9a72003a01ed433001d00ee065800e807300046f04037800232a201ac001189100c60008dfe805f00046ef402b80021f8a012c095000e4a3a010c04f001e007c01e9009007e18bc088400d80ba0032007c001166a00940078043168617ac5a086e900b2007c0108b150ee20ee401582388043004c0008b41004a003c0218b43166a00e456782d9125e21c417b8b0b05260bf457f400f804a00bc5a184330042003a017c00116822cd40178b1d00622b3c16c892d0ffe016400f83ad0046005c0af81070f5900c659a85eb004a514c01c81250b762c52017c0011682009459a802f159e0b644978801004600045a08b350dd206ba017c431004100960128b248057008c0af4025804a2d0c000802316822cd43748e85122606ba012c001002e2cdc5a0802302be016400f83bf166a119444f889d004a20043ff8aff035e1ebc21e82a2804b000402c801f16822cd4207816f159e2b6c0008b3516821bb400f83bf247e01ac05e803716150086ac28012801b00040464005823a3102000c0050002009c011808700410006000808900b22eac0008089184e022403380011bc60004044800d002642cc6c080490709003600b809a8003009c1df80050046009c04380210002003461d4021809e0084011801700be02e4026803d00b2007401281490056047c7c9873d2dce14ca015c04f004200f402c80cf00421d5402340258042016419e92e32b521edc0159281008d007602785670aea012a005c22b082e594a000c023002e001402f8059003e0efc04380011f264c6c8764001809e002c010841d00ce014402c801f2b3e001404383bf00be06fc000800d003a326c94084572421) (q (ReplayFast.packedGroup 2 0x60118015008200040c780110009000e0018007006900060008023000d00060008036800f076c020818f001201fc00240038046000c0ed8041000a063c001807f001100160298f9e800700c401d8023031e01340df8021002a01040df818f1f2a18bc00c40018046001404a801f000e076c002809503ae) (ReplayFast.packedGroup 0 0x9c00080230005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34518 : (runProg 6 (evenMask 217) (s34518,get4 s34518 0) p34518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h72 h80 h88 h102 h103 h106 h108 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R (R Z6941 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z904,(R (R Z4366 u63 63) u127 127),Z904,Z904⟩,⟨(R u93 Z1487 93),Z5104,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z146,Z3566,Z7221,Z146⟩,⟨(R u88 Z1032 88),(R (R (R Z4618 u63 63) u102 102) u127 127),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6192,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3801,(R (R Z7447 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R u88 Z1242 88),(R Z4814 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1937,(R Z5422 u102 102),Z1937,Z1937⟩,⟨(R Z2781 u102 102),Z6408,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z557,Z4143,(R Z7604 u64 64),Z557⟩,⟨Z1395,Z4969,Z1395,Z1395⟩,⟨(R Z2210 u44 44),(R (R Z5607 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2994 u124 124),Z6766,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z7010,(R u65 Z30 65)⟩,⟨Z936,Z4428,Z936,Z936⟩,⟨(R u29 Z1505 29),Z5142,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2467 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3618,(R (R Z7293 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1095,(R (R Z4730 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6272,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1315,(R Z4855 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2012 103),Z5458,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2832 103),Z6516,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4198,(R Z7726 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1417 60),(R Z5003 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5652 u63 63) u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u60 Z3056 60),Z6795,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R (R Z7076 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4511 u63 63) u127 127),Z986,Z986⟩,⟨Z1553,(R (R Z5182 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6024,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z250,Z3656,Z7345,Z250⟩,⟨(R u88 Z1134 88),(R Z4755 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1831,Z5346,Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R (R Z6316 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4016 u72 72) u102 102),Z7497,(R u106 Z498 106)⟩,⟨Z1347,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1347,Z1347⟩,⟨Z2043,(R (R Z5508 u63 63) u127 127),Z2043,Z2043⟩,⟨(R u88 Z2873 88),Z6592,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z692 u16 16),Z4260,(R Z7765 u64 64),(R Z692 u16 16)⟩,⟨(R u60 Z1433 60),Z5052,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2305 45),(R (R Z5707 u63 63) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3179 u64 64),(R Z6847 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7151 u64 64),(R u1 Z100 1)⟩,⟨(R u88 Z1016 88),(R (R Z4552 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5211,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6096,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3756,(R (R Z7414 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u88 Z1179 88),(R Z4788 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1856,Z5378,Z1856,Z1856⟩,⟨Z2737,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z529,Z4084,Z7537,Z529⟩,⟨Z1374,Z4935,Z1374,Z1374⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5554 u102 102),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2921 113),Z6692,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4322,(R Z7811 u64 64),(R Z771 u80 80)⟩,⟨(R Z1464 u124 124),Z5075,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z5749 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6880 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z908,Z4374,Z908,Z908⟩,⟨(R u93 Z1492 93),Z5110,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z160,Z3578,Z7248,Z160⟩,⟨Z1039,(R (R Z4690 u63 63) u127 127),Z1039,Z1039⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6212,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z3818,(R (R (R Z7452 u16 16) u64 64) u80 80),Z357⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4824 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1946,(R Z5434 u102 102),Z1946,Z1946⟩,⟨(R Z2785 u102 102),Z6428,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z562,(R Z4154 u102 102),Z7618,Z562⟩,⟨Z1404,Z4979,Z1404,Z1404⟩,⟨(R u108 Z2217 108),(R Z5619 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3007 60),(R Z6778 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨Z35,Z3424,(R Z7026 u64 64),Z35⟩,⟨Z957,(R (R Z4466 u63 63) u127 127),Z957,Z957⟩,⟨(R u29 Z1509 29),(R Z5148 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),Z5978,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z192 u72 72),Z3633,(R (R Z7301 u16 16) u80 80),(R Z192 u72 72)⟩,⟨Z1114,(R Z4735 u72 72),Z1114,Z1114⟩,⟨Z1799,(R (R Z5309 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u60 Z2633 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z462,Z3874,(R (R Z7481 u16 16) u80 80),Z462⟩,⟨Z1323,(R Z4863 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2019 103),(R (R Z5463 u63 63) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2843,(R Z6532 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u108 Z601 108),Z4211,Z7733,(R u108 Z601 108)⟩,⟨Z1421,Z5010,Z1421,Z1421⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5662 u63 63) u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6810,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R Z7080 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z992,(R Z4519 u102 102),Z992,Z992⟩,⟨(R u29 Z1564 29),(R (R Z5189 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6036,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z3677,(R Z7387 u64 64),Z261⟩,⟨Z1139,(R (R Z4759 u72 72) u102 102),Z1139,Z1139⟩,⟨(R Z1840 u44 44),Z5353,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2679 u124 124),(R (R Z6328 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4041 u72 72),Z7512,(R u106 Z503 106)⟩,⟨Z1353,Z4907,Z1353,Z1353⟩,⟨Z2047,(R Z5523 u102 102),Z2047,Z2047⟩,⟨Z2877,Z6612,Z2877,Z2877⟩⟩,⟨⟨Z696,Z4274,Z7771,Z696⟩,⟨Z1442,Z5058,Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R Z5719 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,(R Z6855 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R Z7187 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1020 88),Z4576,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1637 88),Z5218,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2549 113),Z6120,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z305,Z3761,(R (R (R Z7422 u16 16) u64 64) u80 80),Z305⟩,⟨(R u88 Z1184 88),(R Z4795 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1860,(R Z5385 u102 102),Z1860,Z1860⟩,⟨Z2748,Z6352,Z2748,Z2748⟩⟩,⟨⟨Z539,Z4114,(R Z7556 u64 64),Z539⟩,⟨Z1381,Z4941,Z1381,Z1381⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5576 u63 63) u127 127),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2946,(R (R Z6716 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4334 u102 102),(R Z7836 u64 64),Z776⟩,⟨(R u29 Z1470 29),Z5083,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6893,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6950,(R u65 Z22 65)⟩,⟨Z924,Z4400,Z924,Z924⟩,⟨(R u93 Z1497 93),Z5122,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z5868 u63 63) u127 127),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3591,(R Z7264 u64 64),Z164⟩,⟨(R u29 Z1057 29),(R (R Z4705 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1735,(R (R Z5276 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6232 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3825,(R (R Z7458 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),(R Z4833 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,(R (R Z5442 u63 63) u127 127),Z1950,Z1950⟩,⟨(R (R Z2808 u39 39) u63 63),Z6444,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z567,Z4182,(R Z7696 u64 64),Z567⟩,⟨Z1409,Z4985,Z1409,Z1409⟩,⟨(R u108 Z2222 108),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3045,(R (R Z6783 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7057,(R u1 Z39 1)⟩,⟨Z962,Z4470,Z962,Z962⟩,⟨(R u93 Z1529 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z5992,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7307,(R u65 Z221 65)⟩,⟨(R Z1119 u24 24),(R (R Z4742 u72 72) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,(R Z5318 u102 102),Z1818,Z1818⟩,⟨(R u60 Z2646 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z483 u42 42),Z3878,(R (R Z7486 u16 16) u80 80),(R Z483 u42 42)⟩,⟨Z1330,(R (R Z4872 u72 72) u102 102),Z1330,Z1330⟩,⟨(R u103 Z2025 103),(R Z5476 u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6552,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4232,Z7742,(R Z612 u80 80)⟩,⟨Z1425,(R Z5023 u102 102),Z1425,Z1425⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z5675 u102 102),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3105,Z6834,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7085,(R u65 Z71 65)⟩,⟨Z999,Z4535,Z999,Z999⟩,⟨(R u93 Z1581 93),Z5197,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3691,(R (R Z7402 u16 16) u80 80),Z267⟩,⟨Z1160,(R Z4768 u72 72),Z1160,Z1160⟩,⟨Z1847,(R (R Z5362 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2694 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,(R (R (R Z4047 u63 63) u72 72) u127 127),Z7520,Z512⟩,⟨Z1357,Z4915,Z1357,Z1357⟩,⟨(R Z2051 u39 39),(R (R Z5531 u63 63) u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2882 88),Z6656,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z720 u80 80),Z4296,(R Z7786 u64 64),(R Z720 u80 80)⟩,⟨Z1450,(R Z5064 u102 102),Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3206,Z6861,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R (R Z7194 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1024,(R (R Z4588 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u88 Z1647 88),Z5230,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2553 113),Z6148,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z317,Z3765,(R (R Z7438 u16 16) u80 80),Z317⟩,⟨(R u88 Z1228 88),(R Z4800 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z1864 108),Z5404,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,Z6378,Z2754,Z2754⟩⟩,⟨⟨Z545,(R (R Z4120 u63 63) u127 127),(R Z7566 u64 64),Z545⟩,⟨Z1385,Z4947,Z1385,Z1385⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5586 u63 63) u127 127),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u60 Z2959 60),Z6732,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1474 29),Z5088,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z5788 u63 63) u127 127),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3319,Z6911,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z6958 u64 64),(R u65 Z26 65)⟩,⟨Z931,(R (R Z4419 u63 63) u127 127),Z931,Z931⟩,⟨(R u29 Z1501 29),Z5127,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5956,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3614,Z7278,Z177⟩,⟨(R u93 Z1077 93),Z4716,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u102 102),(R Z5283 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2612 113),Z6252,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R (R Z7463 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R Z4845 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2008 103),Z5449,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2816 103),Z6502,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4187 u63 63) u127 127),Z7710,(R Z586 u16 16)⟩,⟨Z1413,Z4991,Z1413,Z1413⟩,⟨Z2230,Z5643,Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R (R Z6788 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R (R Z7069 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z980,Z4498,Z980,Z980⟩,⟨(R u93 Z1533 93),(R Z5163 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,Z7314,(R u65 Z233 65)⟩,⟨(R u88 Z1125 88),(R Z4751 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1824,Z5335,Z1824,Z1824⟩,⟨Z2666,(R (R Z6310 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u106 Z492 106),(R Z3989 u72 72),Z7491,(R u106 Z492 106)⟩,⟨Z1341,(R Z4894 u72 72),Z1341,Z1341⟩,⟨(R u103 Z2029 103),Z5499,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2869,Z6572,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4251 u63 63) u127 127),(R Z7747 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1429 60),Z5045,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2300 45),Z5700,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6842,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R Z7094 u64 64),(R u1 Z90 1)⟩,⟨Z1009,Z4548,Z1009,Z1009⟩,⟨(R u93 Z1593 93),Z5206,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6072,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3722,(R (R Z7408 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R Z1172 u24 24),(R Z4782 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1852 108),Z5368,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2714 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z521,Z4070,(R Z7530 u64 64),Z521⟩,⟨Z1362,Z4922,Z1362,Z1362⟩,⟨(R u103 Z2062 103),(R (R Z5541 u63 63) u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u88 Z2886 88),(R Z6672 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4310 u63 63) u127 127),Z7803,(R Z745 u16 16)⟩,⟨Z1460,Z5071,Z1460,Z1460⟩,⟨(R u109 Z2323 109),Z5743,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3304,(R Z6873 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1028 88),(R Z4604 u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3793,(R (R Z7442 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R u88 Z1234 88),(R Z4808 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z1880 45),(R (R Z5411 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2769,Z6392,Z2769,Z2769⟩⟩,⟨⟨Z551,Z4130,(R Z7587 u64 64),Z551⟩,⟨Z1391,(R Z4957 u102 102),Z1391,Z1391⟩,⟨(R u106 Z2182 106),(R Z5599 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2982 106),(R (R Z6749 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4361,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1483 29),Z5096,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5807 u102 102),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3327,(R (R Z6936 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R (R Z6942 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z905,(R (R Z4367 u63 63) u127 127),Z905,Z905⟩,⟨(R u93 Z1488 93),Z5105,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z5853,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z152,Z3572,Z7240,Z152⟩,⟨(R u88 Z1033 88),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6196,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R (R Z7448 u16 16) u80 80),(R u103 Z346 103)⟩,⟨(R u88 Z1245 88),(R Z4816 u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1940,Z5426,Z1940,Z1940⟩,⟨Z2782,Z6412,Z2782,Z2782⟩⟩,⟨⟨Z559,Z4146,Z7606,Z559⟩,⟨Z1400,Z4973,Z1400,Z1400⟩,⟨(R Z2211 u44 44),Z5612,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7011,(R u65 Z31 65)⟩,⟨Z941,(R Z4436 u102 102),Z941,Z941⟩,⟨(R u29 Z1506 29),Z5143,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2472 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3619,(R (R Z7296 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1101,(R (R Z4731 u63 63) u127 127),Z1101,Z1101⟩,⟨(R Z1791 u39 39),Z5305,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6284,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3864,(R (R Z7474 u16 16) u80 80),Z455⟩,⟨Z1316,(R Z4857 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2013 103),Z5459,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2835 u127 127),Z6520,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z593,Z4202,(R Z7729 u64 64),Z593⟩,⟨Z1418,Z5006,Z1418,Z1418⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5653,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u60 Z3061 60),Z6801,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R (R Z7077 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z988,(R (R Z4512 u63 63) u127 127),Z988,Z988⟩,⟨(R u29 Z1554 29),Z5183,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6026 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z251,Z3660,(R Z7352 u64 64),Z251⟩,⟨(R u88 Z1135 88),(R Z4756 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1834,Z5347,Z1834,Z1834⟩,⟨(R Z2676 u124 124),(R (R Z6318 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z499,(R Z4031 u72 72),Z7498,Z499⟩,⟨Z1348,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1348,Z1348⟩,⟨Z2044,Z5516,Z2044,Z2044⟩,⟨Z2874,Z6596,Z2874,Z2874⟩⟩,⟨⟨(R Z693 u16 16),Z4262,(R Z7767 u64 64),(R Z693 u16 16)⟩,⟨Z1434,(R (R Z5053 u63 63) u127 127),Z1434,Z1434⟩,⟨(R u45 Z2307 45),(R Z5708 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3180 u64 64),Z6848,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z7158,(R u1 Z101 1)⟩,⟨Z1017,(R Z4554 u102 102),Z1017,Z1017⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5213 u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6100 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3758,(R (R Z7415 u16 16) u80 80),(R (R Z299 u72 72) u102 102)⟩,⟨(R u88 Z1180 88),(R Z4789 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1857,Z5380,Z1857,Z1857⟩,⟨Z2743,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z531,(R Z4086 u102 102),Z7552,Z531⟩,⟨Z1375,(R (R Z4936 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u109 Z2121 109),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6704,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4326,(R Z7817 u64 64),(R Z772 u80 80)⟩,⟨(R Z1465 u124 124),Z5076,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R (R Z5752 u63 63) u127 127),Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6882 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z6946,(R u65 Z19 65)⟩,⟨Z920,Z4377,Z920,Z920⟩,⟨(R u93 Z1493 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5862 u63 63) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z161,Z3579,Z7251,Z161⟩,⟨Z1042,(R (R Z4691 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1724,Z5263,Z1724,Z1724⟩,⟨(R u49 Z2589 49),Z6216,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z3820,(R (R Z7453 u16 16) u80 80),Z360⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1947,Z5437,Z1947,Z1947⟩,⟨(R Z2786 u102 102),Z6432,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z563,(R Z4156 u102 102),(R Z7622 u64 64),Z563⟩,⟨Z1406,Z4980,Z1406,Z1406⟩,⟨(R u108 Z2219 108),(R Z5620 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3008 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R Z7030 u64 64),(R u1 Z36 1)⟩,⟨Z958,(R (R Z4467 u63 63) u127 127),Z958,Z958⟩,⟨(R u29 Z1510 29),Z5152,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3635,(R (R Z7302 u16 16) u80 80),(R Z193 u72 72)⟩,⟨(R Z1116 u24 24),(R Z4736 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z5312 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2637 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z465,Z3875,(R (R (R Z7482 u16 16) u64 64) u80 80),Z465⟩,⟨Z1327,(R Z4864 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2021 103),Z5468,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z6536,Z2846,Z2846⟩⟩,⟨⟨(R u108 Z606 108),(R Z4218 u102 102),Z7735,(R u108 Z606 108)⟩,⟨(R u60 Z1422 60),(R (R Z5011 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5663 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6813,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z993,(R Z4520 u102 102),Z993,Z993⟩,⟨(R u29 Z1565 29),(R (R Z5192 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R (R Z6041 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z3679,(R (R Z7398 u16 16) u80 80),Z262⟩,⟨Z1140,(R Z4763 u72 72),Z1140,Z1140⟩,⟨(R Z1844 u44 44),Z5358,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2680 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4043 u72 72),Z7513,(R u106 Z504 106)⟩,⟨Z1354,Z4910,Z1354,Z1354⟩,⟨Z2048,Z5526,Z2048,Z2048⟩,⟨(R u88 Z2879 88),Z6620,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z714,Z4276,Z7773,Z714⟩,⟨Z1444,Z5060,Z1444,Z1444⟩,⟨(R u109 Z2315 109),(R Z5720 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,Z6857,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R (R Z7188 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u88 Z1021 88),Z4584,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1639,Z5220,Z1639,Z1639⟩,⟨(R u113 Z2550 113),Z6128,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z306,Z3762,(R (R Z7434 u16 16) u80 80),Z306⟩,⟨Z1186,(R Z4797 u72 72),Z1186,Z1186⟩,⟨(R u108 Z1861 108),(R Z5386 u102 102),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2749,Z6358,Z2749,Z2749⟩⟩,⟨⟨Z541,(R (R Z4117 u63 63) u127 127),Z7559,Z541⟩,⟨Z1382,Z4942,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5577,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u60 Z2947 60),Z6717,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4336 u102 102),(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1471 29),Z5084,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z5781,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3316 u124 124),(R (R Z6902 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z6953,(R u65 Z23 65)⟩,⟨Z926,Z4402,Z926,Z926⟩,⟨(R u93 Z1498 93),Z5123,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5871 u63 63) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3594,Z7266,Z165⟩,⟨Z1065,(R (R Z4706 u63 63) u127 127),Z1065,Z1065⟩,⟨(R Z1736 u42 42),(R Z5279 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2603 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3827,(R (R Z7459 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2004 103),Z5443,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2809 u63 63),(R Z6448 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z568,Z4184,Z7697,Z568⟩,⟨Z1410,Z4986,Z1410,Z1410⟩,⟨(R u108 Z2223 108),Z5638,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,Z7062,(R u1 Z40 1)⟩,⟨Z967,Z4471,Z967,Z967⟩,⟨(R u93 Z1530 93),(R Z5159 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z5996,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,Z7309,(R u65 Z226 65)⟩,⟨(R Z1121 u24 24),(R Z4746 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1819,Z5322,Z1819,Z1819⟩,⟨Z2647,(R (R Z6307 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z486,Z3879,(R (R (R Z7487 u16 16) u64 64) u80 80),Z486⟩,⟨Z1333,(R (R Z4874 u72 72) u102 102),Z1333,Z1333⟩,⟨(R u103 Z2026 103),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6560,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4240,Z7743,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1426 60),(R Z5027 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6838 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z7086,Z87⟩,⟨Z1003,Z4538,Z1003,Z1003⟩,⟨(R u93 Z1582 93),Z5198,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6052,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3716,(R (R Z7403 u16 16) u80 80),Z270⟩,⟨Z1161,(R Z4769 u72 72),Z1161,Z1161⟩,⟨Z1848,Z5363,Z1848,Z1848⟩,⟨Z2705,(R (R Z6338 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z516,(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7521 u64 64),Z516⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨(R Z2052 u39 39),(R Z5533 u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2883,Z6660,Z2883,Z2883⟩⟩,⟨⟨(R Z721 u80 80),Z4298,(R Z7790 u64 64),(R Z721 u80 80)⟩,⟨Z1451,Z5067,Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3207,(R Z6862 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3533,(R (R Z7196 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1025,(R Z4600 u102 102),Z1025,Z1025⟩,⟨(R u88 Z1650 88),Z5233,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2554 113),Z6152,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3767,(R (R Z7439 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u88 Z1229 88),(R Z4801 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1867,(R (R Z5407 u63 63) u127 127),Z1867,Z1867⟩,⟨Z2755,Z6380,Z2755,Z2755⟩⟩,⟨⟨Z546,Z4122,Z7580,Z546⟩,⟨Z1388,Z4948,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5587,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u60 Z2961 60),(R (R Z6733 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1475 29),Z5089,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R Z5802 u102 102),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R (R Z6932 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z6963,(R u65 Z27 65)⟩,⟨Z932,(R (R Z4420 u63 63) u127 127),Z932,Z932⟩,⟨(R u29 Z1502 29),Z5133,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5960,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z182,Z3615,Z7280,Z182⟩,⟨(R u93 Z1082 93),(R (R Z4718 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6256,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R (R Z7464 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R Z4847 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),Z5452,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2819 103),Z6504,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4188 u63 63) u127 127),(R Z7711 u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨Z1414,Z4997,Z1414,Z1414⟩,⟨Z2235,Z5645,Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6789 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R (R Z7071 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z983,Z4500,Z983,Z983⟩,⟨(R u93 Z1534 93),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6012,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3649,Z7316,Z244⟩,⟨Z1128,(R Z4752 u72 72),Z1128,Z1128⟩,⟨Z1825,(R (R Z5339 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2667,(R (R Z6311 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u106 Z495 106),(R Z4001 u72 72),Z7492,(R u106 Z495 106)⟩,⟨Z1342,(R Z4896 u72 72),Z1342,Z1342⟩,⟨Z2030,Z5501,Z2030,Z2030⟩,⟨(R u88 Z2870 88),Z6580,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4252 u63 63) u127 127),Z7757,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1430,(R (R Z5046 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6843,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7106 u64 64),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),(R (R Z4549 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1606,(R (R Z5207 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3724,(R (R Z7409 u16 16) u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨(R u88 Z1175 88),(R (R (R Z4783 u63 63) u72 72) u127 127),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1853 108),(R (R Z5372 u63 63) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2719 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z522,Z4074,Z7533,Z522⟩,⟨Z1368,(R Z4928 u102 102),Z1368,Z1368⟩,⟨(R u103 Z2064 103),(R Z5542 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2887,Z6676,Z2887,Z2887⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4312 u63 63) u127 127),Z7806,(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5072 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z5745,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3305,Z6874,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7205,(R u65 Z129 65)⟩,⟨Z1029,(R Z4608 u102 102),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3794,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z342 103)⟩,⟨(R u88 Z1236 88),(R Z4809 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5414 u63 63) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,Z6396,Z2773,Z2773⟩⟩,⟨⟨Z554,Z4132,Z7589,Z554⟩,⟨Z1392,Z4960,Z1392,Z1392⟩,⟨(R u106 Z2187 106),Z5602,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2989 106),Z6759,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z883,Z4362,Z883,Z883⟩,⟨(R u93 Z1484 93),Z5097,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z5809 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R (R Z6937 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z6943 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z906,(R (R Z4368 u63 63) u127 127),Z906,Z906⟩,⟨(R u93 Z1489 93),(R Z5106 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z5855,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z158,Z3574,Z7242,Z158⟩,⟨(R u88 Z1034 88),(R (R (R Z4620 u63 63) u102 102) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5257 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6200,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3816,(R (R Z7450 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4817 u72 72) u102 102),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1943,(R (R Z5430 u63 63) u127 127),Z1943,Z1943⟩,⟨(R Z2783 u102 102),Z6416,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z560,Z4150,Z7607,Z560⟩,⟨Z1401,Z4974,Z1401,Z1401⟩,⟨(R Z2212 u44 44),Z5613,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3002 60),Z6771,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z7013,(R u65 Z32 65)⟩,⟨Z953,Z4450,Z953,Z953⟩,⟨(R u29 Z1507 29),Z5146,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2473 108),Z5974,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3620,(R (R Z7298 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1102,(R (R Z4732 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u103 Z1796 103),(R (R Z5306 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6288,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3866,(R (R Z7477 u16 16) u80 80),Z459⟩,⟨Z1321,(R (R (R Z4858 u63 63) u72 72) u127 127),Z1321,Z1321⟩,⟨(R u103 Z2015 103),Z5460,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2840,Z6524,Z2840,Z2840⟩⟩,⟨⟨Z599,Z4206,(R Z7731 u64 64),Z599⟩,⟨Z1419,Z5007,Z1419,Z1419⟩,⟨(R u108 Z2273 108),Z5657,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u60 Z3067 60),(R Z6805 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R (R Z7078 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z989,Z4514,Z989,Z989⟩,⟨(R u29 Z1555 29),Z5185,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6028 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3672,Z7372,Z255⟩,⟨(R u88 Z1136 88),(R Z4757 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1837,(R (R Z5351 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2677,(R (R Z6320 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u106 Z501 106),(R Z4032 u72 72),Z7499,(R u106 Z501 106)⟩,⟨Z1349,Z4904,Z1349,Z1349⟩,⟨Z2045,(R (R Z5520 u63 63) u127 127),Z2045,Z2045⟩,⟨(R u88 Z2875 88),(R Z6600 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z694 u16 16),Z4266,(R Z7768 u64 64),(R Z694 u16 16)⟩,⟨Z1440,(R (R Z5056 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z5712,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3181 u64 64),Z6850,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7166 u64 64),(R u1 Z102 1)⟩,⟨Z1018,(R Z4556 u102 102),Z1018,Z1018⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5216,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3759,(R (R Z7417 u16 16) u80 80),Z300⟩,⟨(R u88 Z1181 88),(R (R Z4790 u72 72) u102 102),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z1858 108),(R (R Z5381 u63 63) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2744,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z533,(R Z4088 u102 102),Z7553,Z533⟩,⟨Z1378,Z4939,Z1378,Z1378⟩,⟨(R u109 Z2122 109),Z5572,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R Z6708 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4327,Z7833,(R Z773 u80 80)⟩,⟨(R u29 Z1468 29),Z5078,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z5757 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6883 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z6948,(R u65 Z20 65)⟩,⟨Z922,Z4378,Z922,Z922⟩,⟨(R u93 Z1494 93),Z5117,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z5864,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z162,Z3585,Z7254,Z162⟩,⟨(R u29 Z1044 29),(R (R Z4692 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1733 u42 42),Z5266,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2590 49),Z6224,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z366,Z3821,(R (R Z7455 u16 16) u80 80),Z366⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z4828 u72 72),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨Z2787,Z6436,Z2787,Z2787⟩⟩,⟨⟨Z564,Z4170,(R Z7626 u64 64),Z564⟩,⟨Z1407,Z4981,Z1407,Z1407⟩,⟨(R u108 Z2220 108),(R Z5621 u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3009 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R (R Z7038 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z959,(R (R Z4468 u63 63) u127 127),Z959,Z959⟩,⟨(R u93 Z1527 93),Z5153,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z5986,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R (R Z7305 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1117 u24 24),(R Z4738 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),Z5315,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2639 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z471,Z3876,(R (R Z7484 u16 16) u80 80),Z471⟩,⟨Z1328,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1328,Z1328⟩,⟨(R u103 Z2022 103),(R (R Z5472 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,Z6540,Z2852,Z2852⟩⟩,⟨⟨(R u108 Z607 108),(R Z4219 u102 102),Z7738,(R u108 Z607 108)⟩,⟨(R u60 Z1423 60),Z5017,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5667,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6817 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,Z7082,(R u65 Z69 65)⟩,⟨Z997,Z4529,Z997,Z997⟩,⟨(R u29 Z1567 29),Z5193,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3689,(R (R Z7400 u16 16) u80 80),Z263⟩,⟨Z1146,(R Z4766 u72 72),Z1146,Z1146⟩,⟨Z1845,Z5359,Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4045 u63 63) u72 72) u127 127),Z7516,(R u106 Z505 106)⟩,⟨Z1355,Z4911,Z1355,Z1355⟩,⟨Z2049,Z5527,Z2049,Z2049⟩,⟨Z2880,Z6624,Z2880,Z2880⟩⟩,⟨⟨(R Z718 u80 80),(R Z4280 u102 102),Z7774,(R Z718 u80 80)⟩,⟨Z1445,Z5062,Z1445,Z1445⟩,⟨(R u109 Z2316 109),(R Z5721 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z6858,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R (R Z7191 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1022 88),(R (R Z4586 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1641 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2551 113),Z6132,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3763,(R (R Z7435 u16 16) u80 80),Z308⟩,⟨Z1193,(R (R (R Z4798 u63 63) u72 72) u127 127),Z1193,Z1193⟩,⟨(R u108 Z1862 108),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2750,Z6360,Z2750,Z2750⟩⟩,⟨⟨Z543,(R (R Z4118 u63 63) u127 127),Z7562,Z543⟩,⟨Z1383,(R Z4943 u102 102),Z1383,Z1383⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5580 u63 63) u127 127),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u60 Z2950 60),Z6723,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4345,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1472 29),Z5086,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,Z6903,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z6955,(R u65 Z24 65)⟩,⟨Z927,Z4408,Z927,Z927⟩,⟨(R u93 Z1499 93),Z5125,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5874,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z166,Z3595,Z7267,Z166⟩,⟨(R u93 Z1070 93),(R (R Z4707 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u42 42),(R Z5280 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2604 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3829,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2006 103),(R Z5445 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2810 u39 39),Z6496,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z573,(R (R Z4185 u63 63) u127 127),(R Z7704 u64 64),Z573⟩,⟨Z1411,Z4989,Z1411,Z1411⟩,⟨(R u108 Z2224 108),Z5639,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6785 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R Z7067 u64 64),(R u1 Z41 1)⟩,⟨Z971,(R Z4478 u102 102),Z971,Z971⟩,⟨(R u93 Z1531 93),(R Z5160 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6000,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z7310,(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),(R Z4749 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1821,(R (R Z5326 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u60 Z2648 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z488,Z3881,(R (R (R Z7488 u16 16) u64 64) u80 80),Z488⟩,⟨Z1335,(R (R (R (R Z4875 u63 63) u72 72) u102 102) u127 127),Z1335,Z1335⟩,⟨(R u103 Z2027 103),Z5494,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2867,Z6564,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4247,Z7745,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2298 45),(R (R Z5697 u63 63) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6839,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7089,Z88⟩,⟨Z1004,Z4545,Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z5203,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6060,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3718,(R (R Z7405 u16 16) u80 80),Z281⟩,⟨Z1167,(R Z4771 u72 72),Z1167,Z1167⟩,⟨(R u108 Z1849 108),(R Z5364 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z518,Z4050,Z7522,Z518⟩,⟨Z1359,Z4919,Z1359,Z1359⟩,⟨(R Z2053 u39 39),Z5536,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2884 88),Z6664,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z722,Z4300,(R Z7795 u64 64),Z722⟩,⟨Z1453,Z5068,Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z5739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3208,Z6869,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3534,(R (R Z7197 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u88 Z1026 88),(R Z4602 u102 102),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1655 u80 80),(R (R Z5234 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6168 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3773,(R (R Z7440 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1231 88),(R Z4802 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1871,Z5408,Z1871,Z1871⟩,⟨Z2757,Z6384,Z2757,Z2757⟩⟩,⟨⟨Z548,Z4123,Z7583,Z548⟩,⟨Z1389,(R (R Z4951 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5593,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z2978 106),Z6743,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1476 29),Z5090,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R Z5803 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3323,(R (R Z6933 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z6984,(R u65 Z28 65)⟩,⟨Z933,Z4422,Z933,Z933⟩,⟨(R u29 Z1503 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5964,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z183,Z3616,(R Z7282 u64 64),Z183⟩,⟨(R u93 Z1083 93),(R (R Z4719 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1773,Z5299,Z1773,Z1773⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R (R Z7465 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z4848 u63 63) u72 72) u127 127),Z1304,Z1304⟩,⟨(R u103 Z2010 103),(R (R Z5453 u63 63) u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),Z6510,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4190,Z7718,(R (R Z588 u16 16) u44 44)⟩,⟨Z1415,(R (R Z5001 u63 63) u127 127),Z1415,Z1415⟩,⟨Z2241,(R (R Z5646 u63 63) u127 127),Z2241,Z2241⟩,⟨(R Z3051 u127 127),(R (R Z6791 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R (R Z7073 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z984,Z4506,Z984,Z984⟩,⟨(R u93 Z1535 93),Z5178,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3651,Z7318,Z247⟩,⟨(R u88 Z1132 88),(R Z4753 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1828,Z5340,Z1828,Z1828⟩,⟨Z2670,(R (R Z6312 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z496,(R Z4012 u72 72),Z7495,Z496⟩,⟨Z1343,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1343,Z1343⟩,⟨Z2041,(R (R Z5502 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2871,Z6584,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R Z7758 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1431 60),Z5049,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2303 45),Z5703,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6845,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7127 u64 64),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),(R (R Z4550 u63 63) u127 127),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5209,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2527 49),Z6084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3733,(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z296 u72 72) u102 102)⟩,⟨(R u88 Z1177 88),(R Z4784 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1854,(R Z5373 u102 102),Z1854,Z1854⟩,⟨Z2731,(R (R Z6344 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z524,Z4078,Z7535,Z524⟩,⟨Z1369,Z4931,Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5550 u63 63) u127 127),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u49 Z2895 49),Z6680,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4314,Z7808,(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z5073,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,Z6875,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7206,(R u65 Z130 65)⟩,⟨Z1030,(R Z4615 u102 102),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5245,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6180,Z2575,Z2575⟩⟩,⟨⟨Z343,Z3799,(R (R Z7444 u16 16) u80 80),Z343⟩,⟨(R u88 Z1238 88),(R Z4811 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5417 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R Z6400 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z555,Z4134,(R Z7596 u64 64),Z555⟩,⟨Z1393,Z4961,Z1393,Z1393⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z2990,(R Z6763 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z894,Z4363,Z894,Z894⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2382,Z2382⟩,⟨Z3331,(R (R Z6938 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R (R Z6944 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z907,Z4370,Z907,Z907⟩,⟨(R u93 Z1490 93),Z5109,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5856 u63 63) u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z159,Z3575,(R Z7247 u64 64),Z159⟩,⟨Z1035,(R (R Z4689 u63 63) u127 127),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6204,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z354,Z3817,(R (R Z7451 u16 16) u80 80),Z354⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z4821 u72 72),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1945,Z5432,Z1945,Z1945⟩,⟨(R Z2784 u102 102),Z6426,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z561,Z4152,(R Z7611 u64 64),Z561⟩,⟨Z1403,(R (R Z4978 u63 63) u127 127),Z1403,Z1403⟩,⟨(R Z2214 u44 44),(R (R Z5616 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u60 Z3003 60),Z6777,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R Z7015 u64 64),(R u65 Z34 65)⟩,⟨Z954,Z4452,Z954,Z954⟩,⟨(R u29 Z1508 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),Z5976,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z191,Z3632,(R (R Z7299 u16 16) u80 80),Z191⟩,⟨Z1105,(R Z4733 u72 72),Z1105,Z1105⟩,⟨(R u103 Z1797 103),Z5308,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R (R Z6294 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z460,Z3868,(R (R (R Z7478 u16 16) u64 64) u80 80),Z460⟩,⟨Z1322,(R (R Z4859 u72 72) u102 102),Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z5462,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2841,Z6528,Z2841,Z2841⟩⟩,⟨⟨(R u108 Z600 108),Z4210,(R Z7732 u64 64),(R u108 Z600 108)⟩,⟨(R u60 Z1420 60),Z5008,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2277 108),Z5658,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6809,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R (R Z7079 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z991,(R Z4518 u102 102),Z991,Z991⟩,⟨(R u29 Z1556 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6032,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z259,Z3675,(R Z7376 u64 64),Z259⟩,⟨(R u88 Z1137 88),(R Z4758 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1839 u44 44),Z5352,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2678 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z502,(R Z4036 u72 72),(R Z7500 u64 64),Z502⟩,⟨Z1351,Z4906,Z1351,Z1351⟩,⟨Z2046,Z5521,Z2046,Z2046⟩,⟨(R u88 Z2876 88),Z6608,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z695 u16 16),Z4270,Z7770,(R Z695 u16 16)⟩,⟨Z1441,Z5057,Z1441,Z1441⟩,⟨(R u109 Z2313 109),(R (R Z5716 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3182 u64 64),Z6853,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3512,Z7182,(R u1 Z103 1)⟩,⟨Z1019,Z4566,Z1019,Z1019⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5217,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z302,Z3760,(R (R Z7421 u16 16) u80 80),Z302⟩,⟨(R u88 Z1183 88),(R Z4794 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u108 Z1859 108),(R Z5384 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2746,Z6350,Z2746,Z2746⟩⟩,⟨⟨Z536,Z4104,Z7555,Z536⟩,⟨Z1380,Z4940,Z1380,Z1380⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5573,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2942,(R Z6712 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z774 u80 80),Z4332,Z7834,(R Z774 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5079 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5760 u63 63) u102 102) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),(R (R Z6886 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z6949,(R u65 Z21 65)⟩,⟨Z923,(R Z4386 u102 102),Z923,Z923⟩,⟨(R u93 Z1495 93),(R Z5118 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5865 u63 63) u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z163,Z3589,Z7259,Z163⟩,⟨(R u29 Z1051 29),Z4703,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1734 u42 42),(R (R Z5267 u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2591 49),Z6228,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3823,(R (R Z7456 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1254,(R (R Z4829 u72 72) u102 102),Z1254,Z1254⟩,⟨Z1949,Z5439,Z1949,Z1949⟩,⟨Z2791,Z6440,Z2791,Z2791⟩⟩,⟨⟨Z565,Z4174,Z7689,Z565⟩,⟨Z1408,(R Z4982 u102 102),Z1408,Z1408⟩,⟨(R u108 Z2221 108),(R Z5623 u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3041,(R (R Z6782 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R (R Z7053 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z960,Z4469,Z960,Z960⟩,⟨(R u93 Z1528 93),Z5155,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),Z5988,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z200 1)⟩,⟨(R Z1118 u24 24),(R Z4741 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,Z5317,Z1815,Z1815⟩,⟨(R u60 Z2645 60),(R (R Z6305 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z476,Z3877,(R (R (R Z7485 u16 16) u64 64) u80 80),Z476⟩,⟨Z1329,(R (R Z4871 u72 72) u102 102),Z1329,Z1329⟩,⟨(R u103 Z2024 103),(R Z5475 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6548,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),Z4230,(R Z7740 u64 64),(R u108 Z611 108)⟩,⟨Z1424,(R (R Z5020 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u108 Z2286 108),(R (R Z5671 u63 63) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6831,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7084,(R u65 Z70 65)⟩,⟨Z998,Z4534,Z998,Z998⟩,⟨(R u93 Z1580 93),Z5196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z264,Z3690,(R (R Z7401 u16 16) u80 80),Z264⟩,⟨Z1148,(R (R (R Z4767 u63 63) u72 72) u127 127),Z1148,Z1148⟩,⟨(R u108 Z1846 108),Z5361,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2688 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z506,(R (R (R Z4046 u63 63) u72 72) u127 127),Z7517,Z506⟩,⟨Z1356,(R Z4912 u102 102),Z1356,Z1356⟩,⟨Z2050,Z5528,Z2050,Z2050⟩,⟨(R u88 Z2881 88),(R Z6628 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z719 u80 80),Z4294,(R Z7775 u64 64),(R Z719 u80 80)⟩,⟨Z1447,Z5063,Z1447,Z1447⟩,⟨(R u109 Z2317 109),(R Z5723 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z6860,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3530,(R (R Z7192 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z4587 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u88 Z1643 88),Z5229,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2552 113),Z6136,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3764,(R (R Z7436 u16 16) u80 80),Z314⟩,⟨Z1200,(R Z4799 u72 72),Z1200,Z1200⟩,⟨Z1863,Z5403,Z1863,Z1863⟩,⟨Z2753,Z6368,Z2753,Z2753⟩⟩,⟨⟨Z544,(R (R Z4119 u63 63) u127 127),Z7564,Z544⟩,⟨Z1384,Z4946,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5583 u63 63) u127 127),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2953,(R Z6730 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4346,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1473 29),(R (R Z5087 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6907,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z6957,(R u65 Z25 65)⟩,⟨Z930,(R (R Z4418 u63 63) u127 127),Z930,Z930⟩,⟨Z1500,(R (R Z5126 u63 63) u127 127),Z1500,Z1500⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5938,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z167,Z3613,(R Z7271 u64 64),Z167⟩,⟨(R u93 Z1076 93),(R (R Z4708 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z1758 106),(R Z5281 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3830,(R (R Z7462 u16 16) u80 80),Z406⟩,⟨(R u93 Z1287 93),(R (R Z4840 u72 72) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2007 103),Z5448,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6500,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z579,(R (R Z4186 u63 63) u127 127),Z7709,Z579⟩,⟨Z1412,(R (R Z4990 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u108 Z2225 108),(R (R Z5642 u63 63) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6787 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R (R Z7068 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z979,Z4494,Z979,Z979⟩,⟨(R u93 Z1532 93),(R Z5161 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,Z7311,(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4750 u63 63) u72 72) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1822,Z5328,Z1822,Z1822⟩,⟨Z2651,(R (R Z6309 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z491,(R Z3938 u102 102),Z7490,Z491⟩,⟨Z1336,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1336,Z1336⟩,⟨(R u103 Z2028 103),(R (R Z5498 u63 63) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2868,(R Z6568 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4250 u63 63) u127 127),Z7746,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1428 60),Z5042,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),Z5698,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6840,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z7092,(R u1 Z89 1)⟩,⟨Z1005,Z4547,Z1005,Z1005⟩,⟨(R u93 Z1591 93),Z5204,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3719,(R (R Z7406 u16 16) u80 80),Z290⟩,⟨(R Z1169 u24 24),(R (R Z4775 u72 72) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1851,Z5367,Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z519,Z4058,Z7529,Z519⟩,⟨Z1360,(R (R Z4920 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z5537,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u88 Z2885 88),Z6668,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z724,Z4306,(R Z7796 u64 64),Z724⟩,⟨Z1456,Z5069,Z1456,Z1456⟩,⟨(R u109 Z2322 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3209,Z6872,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1027 88),(R Z4603 u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1659,Z5237,Z1659,Z1659⟩,⟨(R u113 Z2556 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3774,(R (R Z7441 u16 16) u80 80),Z340⟩,⟨(R u88 Z1232 88),(R (R Z4804 u72 72) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z1879 45),Z5410,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2764,Z6388,Z2764,Z2764⟩⟩,⟨⟨Z550,Z4126,Z7586,Z550⟩,⟨Z1390,Z4953,Z1390,Z1390⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5597 u63 63) u127 127),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2979,(R Z6747 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1477 29),Z5091,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3325,(R (R Z6935 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7000 u64 64),(R u65 Z29 65)⟩,⟨Z934,Z4426,Z934,Z934⟩,⟨(R u29 Z1504 29),(R Z5139 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2466 108),Z5968,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z187,Z3617,(R Z7286 u64 64),Z187⟩,⟨Z1091,(R (R Z4720 u63 63) u127 127),Z1091,Z1091⟩,⟨(R Z1788 u39 39),(R (R Z5302 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z6264,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R (R Z7466 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z4850 u72 72) u102 102),Z1307,Z1307⟩,⟨(R u103 Z2011 103),(R Z5455 u102 102),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2829 103),Z6512,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4194,(R Z7722 u64 64),(R (R Z590 u16 16) u44 44)⟩,⟨Z1416,Z5002,Z1416,Z1416⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5649 u63 63) u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u60 Z3054 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R (R Z7074 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z985,(R (R Z4510 u63 63) u127 127),Z985,Z985⟩,⟨(R u93 Z1536 93),Z5179,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6020,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3653,Z7323,Z249⟩,⟨(R u88 Z1133 88),(R Z4754 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,Z5341,Z1830,Z1830⟩,⟨Z2673,(R (R Z6314 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z497,(R (R Z4014 u72 72) u102 102),Z7496,Z497⟩,⟨Z1344,(R Z4899 u72 72),Z1344,Z1344⟩,⟨Z2042,(R (R Z5505 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2872,Z6588,Z2872,Z2872⟩⟩,⟨⟨Z671,Z4258,(R Z7762 u64 64),Z671⟩,⟨(R u60 Z1432 60),(R (R Z5050 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2304 45),(R (R Z5704 u63 63) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3158,Z6846,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,Z7147,(R u1 Z99 1)⟩,⟨(R Z1015 u24 24),(R (R Z4551 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5210,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3735,(R (R Z7412 u16 16) u80 80),(R (R Z297 u72 72) u102 102)⟩,⟨(R u88 Z1178 88),(R Z4787 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u108 Z1855 108),Z5377,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z525,Z4080,Z7536,Z525⟩,⟨Z1370,Z4932,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5553 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u49 Z2908 49),(R Z6688 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4318,Z7809,(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),Z5074,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),Z5748,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3310,(R Z6877 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7209,Z141⟩,⟨Z1031,(R Z4616 u102 102),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5246 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6184,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,(R (R Z7445 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R u88 Z1240 88),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1936,Z5420,Z1936,Z1936⟩,⟨Z2778,Z6406,Z2778,Z2778⟩⟩,⟨⟨Z556,Z4142,Z7597,Z556⟩,⟨Z1394,(R (R Z4965 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2209,Z5606,Z2209,Z2209⟩,⟨(R u106 Z2991 106),(R (R Z6764 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z901,Z4364,Z901,Z901⟩,⟨(R u93 Z1486 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R Z6940 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34518 ok34518)
