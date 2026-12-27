import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 108864805060676) (lf 57349)) (node (lf 1288081172555022350) (lf 963864884028997667) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 864792845495992472) (lf 7896071241543333707806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715))) (node (node (lf 1122313) (lf 3522875) (lf 1153030367264423972) (lf 1122313)) (node (lf 10920940896786378440740) (lf 963880277192015907) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 11953832472922519257092) (lf 7379562415175108132908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 140754334679156) (lf 1876069) (lf 1876069))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131404458746023) (lf 7084333429808762830864) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663115) (lf 8265105215404137693238) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 78074720927756) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327059) (lf 878307490654584856) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 7895990173451506008088) (lf 1499191) (lf 1499191)) (node (lf 1098999269854691524) (lf 10403037198) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 135805928128694) (lf 8707908115977032499214) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1204363) (lf 3375389) (lf 127557308317776) (lf 1204363)) (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 2056363) (lf 6715398561528040243240) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1130512370469748792) (lf 794719) (lf 794719))) (node (node (lf 110512261111943) (lf 3211591) (lf 1153029267886997542) (lf 110512261111943)) (node (lf 12416524425) (lf 1008923970718318659) (lf 12416524425) (lf 12416524425)) (node (lf 15503909063) (lf 7084360467899201519662) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 1153002877594271752) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581225) (lf 7896026197850478526480) (lf 1581225) (lf 1581225)) (node (lf 14966907023) (lf 9298122893429356281928) (lf 14966907023) (lf 14966907023)) (node (lf 1958121) (lf 130851279847436) (lf 1958121) (lf 1958121))) (node (node (lf 118208171532435) (lf 810734798842003486) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 864774696439644184) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 1130517865612050452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338862694456) (lf 108861718052886) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 130857722298476) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091061) (lf 864783492532666408) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1138699) (lf 3490135) (lf 7969930296323065118788) (lf 1138699)) (node (lf 59926403915789) (lf 7379382255796850196496) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 878297594512916496) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 9298122862643030704144) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513262256791027728) (lf 1130504670667014152) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986896947) (lf 1153022669072302092) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945346057) (lf 1008913529518686238) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 7379454321087469649950) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348761) (lf 1130538756467507222) (lf 53332287348761) (lf 53332287348761)) (node (lf 25636552814) (lf 91270471270436) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1543626759) (lf 3506479) (lf 7305739405685070168100) (lf 1543626759)) (node (lf 8486322024707362447522) (lf 900827140743299136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559295) (lf 7379481350381815316524) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 1130538760359821392) (lf 843877) (lf 843877))) (node (node (lf 42334217674757) (lf 3195235) (lf 1153040265822011472) (lf 42334217674757)) (node (lf 8707709974640019669132) (lf 6715371526736136437776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 8265042163909842763828) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 8707745983091911983112) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516071190675) (lf 1008895936393117712) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 7379454317788934766616) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728659) (lf 747682759690207244) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 135249460641806) (lf 16980549813) (lf 16980549813))) (node (node (lf 119309428007049) (lf 1008913530189774888) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543145) (lf 7379481342685233922078) (lf 4362543145) (lf 4362543145)) (node (lf 123709622395033) (lf 16846225512) (lf 123709622395033) (lf 123709622395033)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3522833) (lf 129755526299716) (lf 548875)) (node (lf 855771350710796430) (lf 1008900885470511148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499763) (lf 7896107270340352737310) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525))) (node (node (lf 22541666230281) (lf 3440961) (lf 9002983975657512042532) (lf 22541666230281)) (node (lf 101716168335525) (lf 1008916280780783688) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369576645) (lf 9298023798844391161900) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 6789032397843495747592) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433773) (lf 8264925050528321617936) (lf 1433773) (lf 1433773)) (node (lf 59928820162573) (lf 7896107289032050409536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 81373255860236) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 107212584878104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 7084360455804573614104) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269451923604) (lf 1130511268139532302) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913385) (lf 114359142055956) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597587) (lf 3490077) (lf 135253889826896) (lf 1597587)) (node (lf 55528894308389) (lf 819754099167117364) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575917) (lf 7084360464600666636328) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1130531062167699512) (lf 778271) (lf 778271))) (node (node (lf 110511187370117) (lf 3342663) (lf 8707908129171172032550) (lf 110511187370117)) (node (lf 1400875) (lf 1135024762163740739) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9297969756748374245422) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 864770298393133072) (lf 1466419) (lf 1466419)) (node (lf 1071971074081079438) (lf 1135030259721961548) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941737) (lf 6125057699778824273932) (lf 1941737) (lf 1941737))) (node (node (lf 118209782145159) (lf 864780749256523806) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669479) (lf 900803493458673688) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1130534358286712852) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056435) (lf 135249997512726) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 17181818990) (lf 13221568645)) (node (lf 1368103) (lf 963870386754863158) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 900812289551695912) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 1130522267014070342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476787339) (lf 3473755) (lf 8560262135479863541828) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 9297843639466133225488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570224147) (lf 864770297587589136) (lf 5570224147) (lf 5570224147)) (node (lf 64324987412517) (lf 6420178589958019465240) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 1130522262853320712) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 8707836057283482812428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846089) (lf 878296496611885096) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 6420241643651337650206) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 16845684774) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050849) (lf 114360215797796) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 8781478931584518651940) (lf 4764917767)) (node (lf 1384489) (lf 107215269232704) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 9297942734051098345516) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1130538760896692312) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3342691) (lf 9003074071839315427408) (lf 774698310208405636)) (node (lf 61026049810447) (lf 7895963147455695224848) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 8560181037701221892104) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876933) (lf 1135014318145765392) (lf 10268876933) (lf 10268876933)) (node (lf 134702859493557) (lf 6420241640352802766872) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443449555) (lf 1130511268005314572) (lf 16443449555) (lf 16443449555)) (node (lf 974963) (lf 7231862345302922264590) (lf 974963) (lf 974963))) (node (node (lf 972878684850667656) (lf 810742501865848876) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719541) (lf 9297942726354516951070) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 16846323828) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 135251071254566) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 114362497499206) (lf 1138821)) (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 1134993975838081054) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1044926383417786406) (lf 8389369933) (lf 8389369933))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 9003056033251550101540) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 117653516156995) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 9298059827641410191404) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 78074452492296) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 1581231) (lf 7379508356586416799760) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114897932) (lf 1008911876090331200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960495) (lf 91268860657676) (lf 7449960495) (lf 7449960495))) (node (node (lf 118207768879251) (lf 1008889885857701912) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 8264952076524132401176) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130537656418992142) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815033) (lf 17181081620) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 130856380121176) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 963869287243235380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499765) (lf 9297969753449839362088) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 140754334187576) (lf 1827031) (lf 1827031))) (node (node (lf 110512261177481) (lf 3211601) (lf 1153049060304551992) (lf 110512261177481)) (node (lf 15772000427) (lf 1135030264486920288) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956873) (lf 878285499884830736) (lf 9731956873) (lf 9731956873)) (node (lf 7717969971) (lf 900799095412162576) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 7969732107153134878732) (lf 17248886993) (lf 17248886993))) (node (node (lf 7896026202252887867526) (lf 900806791725080606) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 1008889885857775640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585126035516) (lf 7231862349700968775702) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 1008906383028650038) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864796144030826654) (lf 963862685006004264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474257) (lf 1130537660177088582) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1140957195) (lf 3375457) (lf 1153049061109858372) (lf 1140957195)) (node (lf 15906218155) (lf 7084261372214724771856) (lf 15906218155) (lf 15906218155)) (node (lf 57730333745161) (lf 8264961099116549947444) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 900827137522073616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7379409281792660979736) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206729) (lf 1130534357481406472) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 90169483231246) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330573028832560971784) (lf 864783498371137576) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655833) (lf 7379472335485979164702) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 16845930564) (lf 14564384969) (lf 14564384969)) (node (lf 141304157438144) (lf 130852890460196) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 7305793448880598712356) (lf 11208302727)) (node (lf 31338833174537) (lf 1008911876090232867) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 7896017206044386557996) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130537662458789992) (lf 1990887) (lf 1990887))) (node (node (lf 94567463469188) (lf 3342697) (lf 8781713156148537688168) (lf 94567463469188)) (node (lf 1360147563759878158) (lf 6715389541134645952528) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 128107668906121) (lf 7896071254737473241142) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1153035862943596552) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 774708756306296856) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 7379472332187444281368) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443482329) (lf 1130522263121756172) (lf 16443482329) (lf 16443482329)) (node (lf 7986667575) (lf 9002749776382260445198) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 864785697394393132) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 8264952079822667284510) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 2097403) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 114361557975096) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 134153707094086) (lf 1138823)) (node (lf 352291) (lf 864786796906020910) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 7084324435803647606824) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869320014209030) (lf 3260741) (lf 1153052357497307172) (lf 79791760605869320014209030)) (node (lf 11342749833) (lf 123151745384515) (lf 11342749833) (lf 11342749833)) (node (lf 14430052551) (lf 8265105209906579554348) (lf 14430052551) (lf 14430052551)) (node (lf 15638241477) (lf 8559928836122088685576) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745353871) (lf 3506557) (lf 11745353871) (lf 11745353871)) (node (lf 12953428113) (lf 9297969740255699828752) (lf 12953428113) (lf 12953428113)) (node (lf 14027382927) (lf 9298167925027583557696) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 114358605185036) (lf 1958119) (lf 1958119))) (node (node (lf 100615582834823) (lf 756694358199435294) (lf 100615582834823) (lf 100615582834823)) (node (lf 11437512781245968597014) (lf 819738700165857304) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 103366625961301253300994070) (lf 1130494775867523092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 8707800032884510294036) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 129757942218856) (lf 2483134469)) (node (lf 99517145063557) (lf 1008905279020490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 1024061) (lf 7896026211044618059816) (lf 1024061) (lf 1024061)) (node (lf 53332690018385) (lf 1130522266879852612) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379454313395251101828) (lf 3342675) (lf 7674737355146901635140) (lf 7379454313395251101828)) (node (lf 1417261) (lf 6420151563962208682000) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 9298023799943902789678) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 129751499767816) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697043081) (lf 878294295977984016) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 963849490866470928) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 1130493675550572552) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153052362330144976) (lf 9076545758776975998988) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 13745439023113) (lf 107212987531294) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 9298167903037351002136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 1130517865746268182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 9076536757075279380502) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 100617059377319) (lf 1135014320695902262) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223011896) (lf 9298167911833444024360) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214564942040) (lf 1130522267685158992) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5167521805) (lf 3490145) (lf 1153035867104346182) (lf 5167521805)) (node (lf 15906218149) (lf 8264852992934283558928) (lf 15906218149) (lf 15906218149)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258153) (lf 7305793433487435923464) (lf 7047258153) (lf 7047258153))) (node (node (lf 1677893637) (lf 963849490866135056) (lf 1677893637) (lf 1677893637)) (node (lf 93091568025198314593337364) (lf 9297870665461944008728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1130481581190922252) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 114358739402766) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007063) (lf 107213658619944) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 9297933719155262193694) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441666201) (lf 16846028880) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 57728185999397) (lf 1135012670153392192) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 819749695282135084) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226311) (lf 3162479) (lf 25839664226311) (lf 25839664226311)) (node (lf 11745419407) (lf 7895981161854204739600) (lf 11745419407) (lf 11745419407)) (node (lf 8560262142083443769480) (lf 7896107283534492270646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 8707908112678497615880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650343447) (lf 878300893584719896) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 9297933715856727310360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449493) (lf 1130538755796418572) (lf 16443449493) (lf 16443449493)) (node (lf 135805995245751) (lf 8560117990604973473806) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651212) (lf 900814488306475052) (lf 156136825651212) (lf 156136825651212)) (node (lf 101716973658265) (lf 8264961087021922041886) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 130854232637496) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 114362363281476) (lf 90117)) (node (lf 157236471259158) (lf 963864889196724268) (lf 157236471259158) (lf 157236471259158)) (node (lf 833265998702641304) (lf 8265006123018195828766) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056403) (lf 140748495478820) (lf 2056403) (lf 2056403))) (node (node (lf 13745036271623) (lf 3350935) (lf 8560262117887677497380) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 963880277192015939) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681079912863791333380) (lf 864785691555921964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 140754334695542) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3252619) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7379481334988652527632) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710733) (lf 9298122883533751631926) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 6124958620587021942796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836371475) (lf 900803493190197272) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796967) (lf 8264925054926368129048) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679371776148) (lf 16845488142) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1112522164304265398) (lf 90169885884436) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335435) (lf 3391773) (lf 129756331606096) (lf 1335435)) (node (lf 1466531) (lf 1008901980485607470) (lf 1466531) (lf 1466531)) (node (lf 2056347) (lf 8264925063722461151272) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130517868027969592) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432581) (lf 3227975) (lf 8707800042780114944038) (lf 84122371432581)) (node (lf 15637881001) (lf 1008923977362178134) (lf 15637881001) (lf 15637881001)) (node (lf 14430036103) (lf 810743595539005486) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 82472499068936) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 1384593) (lf 8264961079325340647440) (lf 1384593) (lf 1384593)) (node (lf 16040648847) (lf 9298167929425630068808) (lf 16040648847) (lf 16040648847)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583))) (node (node (lf 100615985488007) (lf 878300893987373086) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 7896071238244798824472) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1130522263658627092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338057388088) (lf 114359276273686) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 135255768875116) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 864791188510081078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 7896071247040891846696) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 1130538759554515012) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1006739467) (lf 3359067) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 684626313297985552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 963865983540887598) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 9298167898639304491024) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632368042000) (lf 1130511267736879112) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 1134993975838007326) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 756691603917439006) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 11007123492) (lf 5973401673) (lf 5973401673)) (node (lf 25636552798) (lf 101166076067876) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 7969822192339821985828) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 105558217064483) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 783720898263105580) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 1130531064315183192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167751181) (lf 3228003) (lf 8707908152260916215888) (lf 5167751181)) (node (lf 1433647) (lf 7084306408210998558736) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 9298059832039456702516) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 1153029265873731592) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268876947) (lf 1008885487811190800) (lf 10268876947) (lf 10268876947)) (node (lf 134702322573461) (lf 756688305382555672) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 17181032462) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 1134999476013858856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 783713201681711134) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 15838961772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 134153572876356) (lf 548883)) (node (lf 999886538786652302) (lf 1008900880973979692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499755) (lf 9298059819944828796958) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133852274697) (lf 3473729) (lf 9076770951952484466724) (lf 40133852274697)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495621) (lf 900814488574951468) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 7674476113383164837896) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 12953444521) (lf 9297942718657935556624) (lf 12953444521) (lf 12953444521)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 6051198665889813790732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517438318590189256710) (lf 963853888912646168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 7379508360984463310872) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854576788) (lf 1130512367651176462) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986913369) (lf 127553281785876) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 17181573200) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 864790095440904244) (lf 29140078338053) (lf 29140078338053)) (node (lf 532541) (lf 7379508369780556333096) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 1130533261190987832) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261111941) (lf 3457357) (lf 1153049059096592422) (lf 110512261111941)) (node (lf 3154485291) (lf 1135024766928781398) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 7084369475098456277038) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250851340) (lf 92369916026920) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3691421747) (lf 7896071233846752313360) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159822) (lf 9298167937122211463254) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17248919761) (lf 6789140486433576091660) (lf 17248919761) (lf 17248919761))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 8265042148516679974936) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1130537656821645332) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 17181098006) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 135256305746036) (lf 10000375941)) (node (lf 30239724216359) (lf 963870381587324982) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 7896107275837910876200) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 1130531063107223622) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624270987) (lf 3490139) (lf 8707836088069808390212) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 6198817656675055681552) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 9298167915131978907694) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 6641539518842936737816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843409) (lf 1044920334828765192) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 1153056753933271052) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 783718705078321192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 6641602572536254922782) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 12349300792) (lf 6510288921) (lf 6510288921)) (node (lf 17249050817) (lf 118758262374436) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 9002839860469435924516) (lf 4765048839)) (node (lf 31338833174565) (lf 963875884313002048) (lf 31338833174565) (lf 31338833174565)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 140754334449752) (lf 1876163) (lf 1876163))) (node (node (lf 79174300680324) (lf 3178857) (lf 8707908156658962727000) (lf 79174300680324)) (node (lf 61026049777679) (lf 8264898028930557345808) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 1153030365385375752) (lf 7449960491) (lf 7449960491))) (node (node (lf 12147957909) (lf 878288798956634136) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 6641602569237720039448) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130512367516958732) (lf 14564352149) (lf 14564352149)) (node (lf 974951) (lf 7305649321597894688782) (lf 974951) (lf 974951))) (node (node (lf 972878684850651272) (lf 878300894926897196) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974313) (lf 7084360459103108497438) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 16510050422) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 17181229094) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 118760544075846) (lf 1204357)) (node (lf 1335331) (lf 810743593928343587) (lf 1335331) (lf 1335331)) (node (lf 1548467) (lf 8265105202209998159902) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1130531060959739942) (lf 761933) (lf 761933))) (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 9076843009546522525732) (lf 79791760533807327459983364)) (node (lf 15637749927) (lf 117660831105100) (lf 15637749927) (lf 15637749927)) (node (lf 12027736550504451858498) (lf 963864884029259820) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 6051171642093026263048) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 1433745) (lf 810727102864588816) (lf 1433745) (lf 1433745)) (node (lf 14027415751) (lf 1135012667535753280) (lf 14027415751) (lf 14027415751)) (node (lf 7449927727) (lf 101164465455116) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421443301511) (lf 1008913529116033048) (lf 87421443301511) (lf 87421443301511)) (node (lf 11437233557518980268054) (lf 9297969744653746339864) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 65426915254295) (lf 140754333843470) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 7231862348601457147924) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 134154915053656) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 963869282075697204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107765) (lf 7084369471799921393704) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1130512371275055172) (lf 14967038111) (lf 14967038111))) (node (node (lf 110512261243017) (lf 3244369) (lf 1153051259327840312) (lf 110512261243017)) (node (lf 11745452171) (lf 5829855753602429288464) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 864786791067549742) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 114358336749576) (lf 7986864231) (lf 7986864231))) (node (node (lf 114908697059465) (lf 711647910458277904) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031301390908245950482) (lf 7896107262643771342864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105577) (lf 8560027917512914272268) (lf 2105577) (lf 2105577))) (node (node (lf 7896026205551489900678) (lf 900827138461597726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1134990677303197720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1130504671606538262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088509751603462204) (lf 7305649325995941199894) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 7231871364596804927524) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1008906378532118582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1008898681950797864) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 1130538759688732742) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020005387) (lf 3408225) (lf 1153051260133146692) (lf 3020005387)) (node (lf 130303739125925) (lf 7379409277394614468624) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 7379562419573154644020) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1153012773199069192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 79169937760272) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 711652309108768792) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 1130537656016338952) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566517) (lf 91268994875406) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122774184073) (lf 900812295390167080) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 774706002426953758) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384921) (lf 13288824902) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 7969876235535350530084) (lf 13355786375)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130538761970434152) (lf 1892547) (lf 1892547))) (node (node (lf 94567664820356) (lf 3178861) (lf 9003074085033454960744) (lf 94567664820356)) (node (lf 11745452199) (lf 7084324422609508073488) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443769540) (lf 8265006136212335362102) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478797) (lf 8560262102494514708488) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 17044108140563) (lf 878296495538143256) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 774702703892070424) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836757) (lf 1130531059214909452) (lf 14832836757) (lf 14832836757)) (node (lf 7986896983) (lf 6789149494732342476814) (lf 7986896983) (lf 7986896983))) (node (node (lf 156134677839884) (lf 864785690951942188) (lf 156134677839884) (lf 156134677839884)) (node (lf 101717107875993) (lf 9297969747952281223198) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810635) (lf 1130494776941264932) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 118759604551736) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 135253218738246) (lf 1204359)) (node (lf 417827) (lf 95668450983982) (lf 417827) (lf 417827)) (node (lf 2056383) (lf 7379472340983537303592) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 1130538757541249062) (lf 2072797) (lf 2072797))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 8560118003799113007142) (lf 79791760605869320014209028)) (node (lf 15637749925) (lf 123158389325900) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 9298122878036193493036) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1581229) (lf 7084369458605781860368) (lf 1581229) (lf 1581229)) (node (lf 16040730767) (lf 963880277192048712) (lf 16040730767) (lf 16040730767)) (node (lf 1958063) (lf 118756651761676) (lf 1958063) (lf 1958063))) (node (node (lf 118207768879239) (lf 774708756708950046) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 8707908119275567382548) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 130857453863016) (lf 4630618117)) (node (lf 99517413499013) (lf 1008913530995081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7969885260326791331908) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 6641512492847125954576) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 900815588086579246) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 130851011411976) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026940557) (lf 774708755769425936) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1008885487811264528) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791060552) (lf 747682759421771784) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986913395) (lf 1153012773467504652) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 963857187447791646) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 6346436652957855711262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1130522263792844822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 7305658333195195957270) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 8707610890496253411364) (lf 1543577607)) (node (lf 100617059360903) (lf 900825483422728227) (lf 100617059360903) (lf 100617059360903)) (node (lf 21475369020) (lf 6641611587432091074604) (lf 21475369020) (lf 21475369020)) (node (lf 1153045214564942032) (lf 1130531063778312272) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 3514795) (lf 8560262136579375169606) (lf 42334217707533)) (node (lf 12684992653) (lf 9297870661063897497616) (lf 12684992653) (lf 12684992653)) (node (lf 119311039013063) (lf 9298023803242437673012) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731139051561) (lf 7674728314962298044424) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3556974613) (lf 963849490866397200) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025196665124454420) (lf 6641584554839210524696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12470512451469747699730) (lf 1130484879725854732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662517) (lf 118756785979406) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094446217) (lf 963862690173468712) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639465) (lf 6641611579735509680158) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 14496784472) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 7896026213243641315372) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 140754334613612) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3211631) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452263) (lf 8264916043329066860560) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443753096) (lf 8265042165009354391606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590604) (lf 1153049057083326472) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 47830836387863) (lf 864774695634100248) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 6641611576436974796824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482309) (lf 140747891376140) (lf 16443482309) (lf 16443482309)) (node (lf 135805189939383) (lf 9076626824669780443150) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1279072875734794252) (lf 900827139401121836) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115288604825) (lf 9297978755151535980574) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 134152767569976) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 118760409858116) (lf 155653)) (node (lf 157236471259150) (lf 963864884029186092) (lf 157236471259150) (lf 157236471259150)) (node (lf 864792845495894168) (lf 9298023791147809767454) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 140754334023716) (lf 2056395) (lf 2056395))) (node (node (lf 22541129293831) (lf 3375425) (lf 8707836070477622345764) (lf 22541129293831)) (node (lf 10920940896786378424328) (lf 963880284506996808) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 11953940559313576148996) (lf 7896071249239915102252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3408249) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959233624260750) (lf 783705505100316688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9298167919530025418806) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 6789041407241773760524) (lf 16980484325) (lf 16980484325))) (node (node (lf 47830836371463) (lf 900827138058944536) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 9297942723055982067736) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854691476) (lf 1130494775464869902) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805122822326) (lf 101165002326036) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1597579) (lf 3440925) (lf 130855843250256) (lf 1597579)) (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 9224227824150015983770) (lf 9297942731852075089960) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 1130522266074546232) (lf 778327) (lf 778327))) (node (node (lf 110510650499205) (lf 3260743) (lf 1153035864956862502) (lf 110510650499205)) (node (lf 15637749897) (lf 1135024762163740707) (lf 15637749897) (lf 15637749897)) (node (lf 15503777927) (lf 7896017207143898185774) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 6124994647185017716744) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3473791) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581201) (lf 9297978747454954586128) (lf 1581201) (lf 1581201)) (node (lf 1071978771065159878) (lf 1008923970718318668) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958097) (lf 135249326424076) (lf 1958097) (lf 1958097))) (node (node (lf 118208171532423) (lf 819744752982736926) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505339063) (lf 8265006119719660945432) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653084887) (lf 1130531059751780372) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693417238545760312) (lf 127553416003606) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 17181802604) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 878307492667850806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 140754334285892) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9597722763) (lf 3391835) (lf 8707800059272789360708) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 7895891089861657165840) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 1008901980485681198) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 6198817661073102192664) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 1130512367248523272) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 1153029266142167052) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 1135014319085289502) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 8264898036627138740254) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 16845668388) (lf 5973401625) (lf 5973401625)) (node (lf 25636487262) (lf 107763145932836) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 105564055633984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 7895990184446622285868) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 1130533263338471512) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 3260771) (lf 1153049061915164752) (lf 95117487743115)) (node (lf 25841409253391) (lf 7379454313390888255504) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 963869282075770932) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 7674737322161552801800) (lf 15638012073) (lf 15638012073))) (node (node (lf 12147925139) (lf 1008913528579162128) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 7895963151853741735960) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130504670935449612) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 6125057700878335901710) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972861642219094152) (lf 1135014319756378152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825541145) (lf 7895990176750040891422) (lf 3825541145) (lf 3825541145)) (node (lf 778333) (lf 16846258284) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 135253084520516) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 1008913530458210348) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 417835) (lf 963857187447865374) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1130512369261789222) (lf 8389402717) (lf 8389402717))) (node (node (lf 40134926016521) (lf 3506497) (lf 1153040262869221412) (lf 40134926016521)) (node (lf 128104447402149) (lf 117653516156963) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 7896107278036934131756) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 8559919828922833928200) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433769) (lf 6715425569931664982032) (lf 1433769) (lf 1433769)) (node (lf 100344237589254090412032012) (lf 9298059838636526469184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 7231790286609372577804) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 810731500911099928) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 129752305074196) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1089541) (lf 3359007) (lf 127557845188696) (lf 1089541)) (node (lf 55528894341157) (lf 878307492533633076) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389140541) (lf 7896017203845363302440) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1130537659237564472) (lf 1843423) (lf 1843423))) (node (node (lf 92919001391241) (lf 3490125) (lf 1153051258119880742) (lf 92919001391241)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 101164197019656) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250834952) (lf 98966985793588) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3557187603) (lf 8265006115321614434320) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065127054) (lf 1130480481410842632) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105581) (lf 7231862344203410636812) (lf 2105581) (lf 2105581))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 9298059816646293913624) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 1130538756333289492) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 6125057705276382412822) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3375401) (lf 17181868148) (lf 11074117765)) (node (lf 30239724199943) (lf 963877534855512118) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 1130533262130511942) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 1153040265016705092) (lf 7453250302387237781643)) (node (lf 11611234469) (lf 6346391609265000529936) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 7084369478396991160372) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 864770297789153296) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 6715326495137909162008) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 1130531058946473992) (lf 15101206673) (lf 15101206673)) (node (lf 8389566579) (lf 81373390077966) (lf 8389566579) (lf 8389566579))) (node (node (lf 10330573028832560988180) (lf 810740302842593320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772715033) (lf 6715389548831227346974) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973286937) (lf 16845832248) (lf 5973286937) (lf 5973286937)) (node (lf 141304224555201) (lf 127554355527716) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9076626836764408348708) (lf 9597689991)) (node (lf 22542605918217) (lf 963875879145463872) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130533264412213352) (lf 1876131) (lf 1876131))) (node (node (lf 774698310208405636) (lf 3211625) (lf 8781713147352444665944) (lf 774698310208405636)) (node (lf 1360112928808026126) (lf 6420241635954756255760) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 7969930263337716285448) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925125) (lf 756694357796782104) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025317) (lf 6715389545532692463640) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 936833944040112140) (lf 16443400389) (lf 16443400389)) (node (lf 974935) (lf 7969732108252646506510) (lf 974935) (lf 974935))) (node (node (lf 1302683) (lf 819749701120606252) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 7379508364282998194206) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154291384394) (lf 16846340214) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 127556637229126) (lf 1335429)) (node (lf 303139) (lf 810743601377476654) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 9298122870339612098590) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 1130533259983028262) (lf 1024093) (lf 1024093))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 1153049058962374692) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 123151745384483) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 1008900880974053420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 6124958618387998687240) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 12953428137) (lf 7896017190651223769104) (lf 12953428137) (lf 12953428137)) (node (lf 14027415695) (lf 8265105220901695832128) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 107761535320076) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 100615985504407) (lf 1134996726496591896) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512781245968695334) (lf 7084369463003828371480) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 65426780905495) (lf 16845537300) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 7969732111551181389844) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 135254426697816) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 499757) (lf 7379517376979811090472) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 936856485035114564) (lf 1826975) (lf 1826975))) (node (node (lf 6198790635083801870468) (lf 3342673) (lf 1153055657374416952) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 6198790635077291409424) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 7896071250339426730030) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 118756383326216) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026940559) (lf 878288798419763216) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 8265042144118633463824) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 10402988040) (lf 44535388905489) (lf 44535388905489)) (node (lf 1908945) (lf 1153011673955860492) (lf 1908945) (lf 1908945))) (node (node (lf 7896026205551422750854) (lf 89620801486878) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8265105198911463276568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1130511268676403222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 7969732112650693017622) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 7305658340891777351716) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 8265105207707556298792) (lf 175926223011896) (lf 175926223011896)) (node (lf 9445746397716005191888) (lf 140754334302278) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167489035) (lf 3440993) (lf 7969930297422576746566) (lf 5167489035)) (node (lf 12684992677) (lf 711647911062257680) (lf 12684992677) (lf 12684992677)) (node (lf 119310502125765) (lf 864790089602433076) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 1677893651) (lf 89619861962768) (lf 1677893651) (lf 1677893651)) (node (lf 93089501971846011145191444) (lf 7895918115857467949080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 1130538755527983112) (lf 14027399313) (lf 14027399313)) (node (lf 68727329300533) (lf 101164599672846) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101715094462601) (lf 900827139132686376) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953542169) (lf 7895981169550786134046) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509769) (lf 16845946950) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 8560172045895129923620) (lf 10134610055)) (node (lf 57727112241161) (lf 1008911876090257472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 140754334580840) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 11745452175) (lf 7379472327789397770256) (lf 11745452175) (lf 11745452175)) (node (lf 7969930299079227113608) (lf 9298023804341949300790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478765) (lf 8707836055084459556872) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830433718291) (lf 783709901133471768) (lf 47830433718291) (lf 47830433718291)) (node (lf 6936804533563976614036) (lf 7895981166252251250712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449541) (lf 1130533258238197772) (lf 16443449541) (lf 16443449541)) (node (lf 7986896951) (lf 7674593210272011567118) (lf 7986896951) (lf 7986896951))) (node (node (lf 156136825323532) (lf 878307491996762156) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115288703145) (lf 7084369466302363254814) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 1130504672546062372) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 17181491270) (lf 1335431)) (node (lf 1351843) (lf 107214061273134) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 774711499985092648) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432583) (lf 3342661) (lf 9076626837863919976486) (lf 84122371432583)) (node (lf 101716168319113) (lf 138549404860492) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 9298167914032467279916) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 81372987424776) (lf 16443613413) (lf 16443613413))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1417361) (lf 7379517363785671557136) (lf 1417361) (lf 1417361)) (node (lf 16040681671) (lf 1008916274136842312) (lf 16040681671) (lf 16040681671)) (node (lf 1958125) (lf 127552744914956) (lf 1958125) (lf 1958125))) (node (node (lf 118209782161559) (lf 783715955963707422) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8264961083723387158552) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 1130511268542185492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338862825560) (lf 90170020102166) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 135255500439656) (lf 2483200005)) (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980123837) (lf 9297978760649094119464) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 1130533261996294212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3408215) (lf 8560181070686570725444) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 6715299469142098378768) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 7896107279136445759534) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 135249057988616) (lf 6912794663) (lf 6912794663))) (node (node (lf 14026940553) (lf 878296495001272336) (lf 14026940553) (lf 14026940553)) (node (lf 8929043885775664726162) (lf 1134986279256686608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513254010118275088) (lf 1130494775062216712) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852679219) (lf 8781478918390379118604) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945346069) (lf 963877533244899358) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 6715371534432717832222) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1130531059885998102) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 8707800033984021921814) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3440943) (lf 9002758795676143108132) (lf 2617319431)) (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 21475369016) (lf 6715398563727063498796) (lf 21475369016) (lf 21475369016)) (node (lf 1153045214564909264) (lf 1130533262801600592) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 3020005381) (lf 3539297) (lf 1153040265150922822) (lf 3020005381)) (node (lf 15906218125) (lf 6346436645261274316816) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035271) (lf 900818886621462580) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 7969876220142187741192) (lf 7047028777) (lf 7047028777))) (node (node (lf 3556941829) (lf 963877532305375248) (lf 3556941829) (lf 3556941829)) (node (lf 93091568025198314593222676) (lf 6715371531134182948888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 10403020812) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 127552879132686) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307280490633) (lf 963877533915988008) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639449) (lf 6715398556030482104350) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 16846094424) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 114360350015526) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3473723) (lf 9002902910864219226148) (lf 13355901063)) (node (lf 57728185999369) (lf 109956263641155) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1130537662861443182) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 9297933711458680799248) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 963870381587398710) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 8781713103371979554824) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 47830433718279) (lf 864780748853870616) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857884217955877012) (lf 7084333434206809341976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832672917) (lf 140754333827084) (lf 14832672917) (lf 14832672917)) (node (lf 135805928259798) (lf 8707800029585975410702) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302559) (lf 94568939356204) (lf 1302559) (lf 1302559)) (node (lf 7084382990303170461848) (lf 7379562407478526738462) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 135252279214136) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548871) (lf 3490065) (lf 127556503011396) (lf 548871)) (node (lf 105014031999119) (lf 1008900880973791267) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845361676440) (lf 900806791993557022) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 828753601303609382) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40133315338247) (lf 3408193) (lf 8781623046772594769956) (lf 40133315338247)) (node (lf 11342766245) (lf 1008916274136809539) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512599404548) (lf 8265006130714777223212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 6051162634893771505672) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 12953444525) (lf 7895990169053459496976) (lf 12953444525) (lf 12953444525)) (node (lf 44535388872717) (lf 900825483691229248) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 89620398833688) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 6715425574329711493144) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070428668052) (lf 1130504671069667342) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1112522164304265398) (lf 107762072190996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335443) (lf 3473693) (lf 134154378182736) (lf 1335443)) (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 6715425583125804515368) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1044936279022436408) (lf 6376054815) (lf 6376054815))) (node (node (lf 92919001325701) (lf 3293511) (lf 8707836071577133973542) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 1135024764781297750) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 7305586267904576503816) (lf 15369543845) (lf 15369543845))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 864786797510852752) (lf 7379562399781945344016) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 999913480043151502) (lf 1135024762163740748) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17248919785) (lf 17181016076) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782210711) (lf 819741998096760862) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 9298023787849274884120) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1130533258775068692) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 129752439291926) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 135255903092846) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 900827140072210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9298023796645367906344) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 1130517868967493702) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3440987) (lf 1153035866970128452) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 8264825971336519286800) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 8265105211006091182126) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422740499) (lf 878301992559493136) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 6346391613663047041048) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712329) (lf 1130517864806744072) (lf 1712329) (lf 1712329)) (node (lf 16577880243) (lf 1153035863212032012) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 774711505823563816) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 9297915704756752678942) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 11141341222) (lf 6510288969) (lf 6510288969)) (node (lf 210014640652382) (lf 108862657576996) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 2617434119) (lf 3326259) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 105558217089088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559289) (lf 8264925065921484406828) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1130537661385048152) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3309923) (lf 8781713142954398154832) (lf 95117487743109)) (node (lf 61026049810471) (lf 756683907336044560) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035269) (lf 1008905279020564532) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 7969885227341442498568) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190661) (lf 1134996725959720976) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 8264898033328603856920) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352197) (lf 882790748511567884) (lf 14564352197) (lf 14564352197)) (node (lf 2023543) (lf 6789140487533087719438) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 783720904101576748) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94298575369917379513745432) (lf 8264925058224903012382) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761939) (lf 16846274670) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 17181474884) (lf 1106053)) (node (lf 999903581552459918) (lf 1135001675037114412) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 172627352502314) (lf 1008893184392658974) (lf 172627352502314) (lf 172627352502314)) (node (lf 794717) (lf 1130522264866586662) (lf 794717) (lf 794717))) (node (node (lf 40134926082057) (lf 3522881) (lf 8707908128071660404772) (lf 40134926082057)) (node (lf 12416524455) (lf 117658683621452) (lf 12416524455) (lf 12416524455)) (node (lf 1026930679425286276) (lf 8265042159511796252716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 1152998479547695112) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671497359) (lf 3375485) (lf 10671497359) (lf 10671497359)) (node (lf 12953444497) (lf 7084360451406527102992) (lf 12953444497) (lf 12953444497)) (node (lf 100344827885064449117683724) (lf 963875879145537600) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 963877532842246168) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258007) (lf 7896017195049270280216) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254343) (lf 1130533258372415502) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815065) (lf 135249863294996) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 872488965) (lf 3408159) (lf 129756868477016) (lf 872488965)) (node (lf 88255274414894044227608610) (lf 107214463926324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375))) (node (node (lf 110511187435657) (lf 3178833) (lf 1153035866164822072) (lf 110511187435657)) (node (lf 11611234443) (lf 1135030259721961539) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956877) (lf 13086851107) (lf 9731956877) (lf 9731956877)) (node (lf 7717953587) (lf 9298023783451228373008) (lf 7717953587) (lf 7717953587)) (node (lf 1071978770662473870) (lf 1130481580922486792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941713) (lf 7305649320498383061004) (lf 1941713) (lf 1941713))) (node (node (lf 7896026205551489900690) (lf 900806791724818462) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 963853888912982040) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585662906428) (lf 6789140491931134230550) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 17181884534) (lf 13221601413)) (node (lf 56628540203047) (lf 1008906378532012067) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 1130534361642156102) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 3318163) (lf 8707908145663846449220) (lf 1155085)) (node (lf 11611234445) (lf 6641539514444890226704) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 7896026217641687826484) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 878307490117713936) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 7084261376612771282968) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712273) (lf 1130533257969762312) (lf 1712273) (lf 1712273)) (node (lf 68727329415221) (lf 82472901722126) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10330573028832560988168) (lf 819747502097350696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655849) (lf 7084324430306089467934) (lf 3825655849) (lf 3825655849)) (node (lf 15101272279) (lf 13154607172) (lf 15101272279) (lf 15101272279)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 1153022670682914852) (lf 10134560903)) (node (lf 57727112241189) (lf 963877535526600768) (lf 57727112241189) (lf 57727112241189)) (node (lf 581699) (lf 810742496027377708) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130534363923857512) (lf 1925351) (lf 1925351))) (node (node (lf 94567664820362) (lf 3309929) (lf 1153056759033544792) (lf 94567664820362)) (node (lf 1360147563759878182) (lf 6641602564839673528336) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 119311039013001) (lf 864791189114060854) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 8707800026287440527368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810731505810817156) (lf 774702701744513048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 7084324427007554584600) (lf 134702859460773) (lf 134702859460773)) (node (lf 14161584277) (lf 972862741059141644) (lf 14161584277) (lf 14161584277)) (node (lf 974903) (lf 8560027918612425900046) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 864785690750451747) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 810734799445983262) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 2097307) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 129755660517446) (lf 1597573)) (node (lf 319523) (lf 864786790262095907) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 9298167906335885885470) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 1130534359494672422) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 1153051257985663012) (lf 79791760605869319544422404)) (node (lf 12416524453) (lf 123156241842252) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1135001672419475500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 6789041405042750504968) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3473789) (lf 10671480967) (lf 10671480967)) (node (lf 1417385) (lf 8264952072126085890064) (lf 1417385) (lf 1417385)) (node (lf 16040730823) (lf 9298122889031309770816) (lf 16040730823) (lf 16040730823)) (node (lf 1958123) (lf 108861046964236) (lf 1958123) (lf 1958123))) (node (node (lf 118208171548823) (lf 1135014318682636312) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512781245968695318) (lf 7379517368183718068248) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 8560027921910960783380) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 17181638744) (lf 1409392645)) (node (lf 99517413531813) (lf 1008905283517022260) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 819747496258879528) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3277139) (lf 1153056756886061112) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 6346364587667236257808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 8265006131814288850990) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 127552476479496) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940489) (lf 756694357259911184) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 9298059812248247402512) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 16845438984) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105553) (lf 6789149493632830849036) (lf 2105553) (lf 2105553))) (node (node (lf 1253401) (lf 86866519416862) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 9298122867041077215256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1130512368188047382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 8560027923010472411158) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3506477) (lf 7969741127546529169444) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 1135007172595253302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223011896) (lf 9298122875837170237480) (lf 175926223011896) (lf 175926223011896)) (node (lf 1013431976714764496) (lf 972891879123910736) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 3020038157) (lf 3473761) (lf 8707800060372300988486) (lf 3020038157)) (node (lf 11611185293) (lf 7895918111459421437968) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147973) (lf 7896071253637961613364) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 1153022668803866632) (lf 7047274537) (lf 7047274537))) (node (node (lf 3556941843) (lf 107212048007184) (lf 3556941843) (lf 3556941843)) (node (lf 93091568025198314593337380) (lf 8264852997332330070040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 140754333794312) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 108861181181966) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307280507017) (lf 92369916100648) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543157) (lf 8264916051025648255006) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 13959913552) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 17181212708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 1153029267752779812) (lf 11208351879)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204107) (lf 3309933) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226791) (lf 774698305845559312) (lf 12819226791) (lf 12819226791)) (node (lf 8560226109437932765320) (lf 900819986133090358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792429645) (lf 1153040260990173192) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 17044108140551) (lf 810737553325326360) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759972) (lf 8264916047727113371672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564237461) (lf 1130537656284774412) (lf 14564237461) (lf 14564237461)) (node (lf 7986667575) (lf 8560036925811680657422) (lf 7986667575) (lf 7986667575))) (node (node (lf 156136825651220) (lf 900814488306286627) (lf 156136825651220) (lf 156136825651220)) (node (lf 106115288703129) (lf 7379517371482252951582) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 891802896575283236) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 129754720993336) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 118761215164496) (lf 1597575)) (node (lf 1368227) (lf 963877534318641198) (lf 1368227) (lf 1368227)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370119) (lf 3162439) (lf 1153022670817132582) (lf 110511187370119)) (node (lf 128104447385737) (lf 138551552344140) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023060679) (lf 6715425586424339398702) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 8707529810309797806088) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953395345) (lf 819734302119346192) (lf 12953395345) (lf 12953395345)) (node (lf 13624729743) (lf 1135017065582264392) (lf 13624729743) (lf 13624729743)) (node (lf 17248936169) (lf 129751768203276) (lf 17248936169) (lf 17248936169))) (node (node (lf 100615985488019) (lf 810737553727979550) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 7379562404179991855128) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1693418338862825528) (lf 101165136543766) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 17181769832) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 1135014320561684532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 7379562412976084877352) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 1130534361507938372) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 1153030369411907652) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 7084234350616960499728) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852101) (lf 8265042160611307880494) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 17180983304) (lf 16040927463) (lf 16040927463))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 8265105194513416765456) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060496) (lf 828747552714588168) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986896979) (lf 9076626823570268815372) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301641) (lf 1008893184392585246) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 7084306415907579953182) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 1130537656955863062) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 1153056754604359702) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 1153012775078117412) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 900825483422752832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575609) (lf 7084333445201925619756) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214430691536) (lf 1130537660848177232) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5167489029) (lf 3162467) (lf 8707836094666878156880) (lf 5167489029)) (node (lf 130303739076749) (lf 6641584550441164013584) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 8560172030501967134728) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10182836929063844724740) (lf 1008885487810928656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 7084306412609045069848) (lf 101716973740197) (lf 101716973740197)) (node (lf 1990867) (lf 16845471756) (lf 1990867) (lf 1990867)) (node (lf 139104664461493) (lf 129751902421006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007061) (lf 1008898686447255592) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953443865) (lf 7084333437505344225310) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 15570526312) (lf 14564270233) (lf 14564270233)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 9076689887159191650340) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 109964249628744) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940561512800755778) (lf 9297978762848117375020) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 1130538762775740532) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750407) (lf 3342703) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971431) (lf 6641611572038928285712) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925323) (lf 1008906378532192310) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 9003074032256896827400) (lf 16980484331) (lf 16980484331))) (node (node (lf 47832447000599) (lf 864774695835664408) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 783709903146827800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443285653) (lf 1130484879860072462) (lf 16443285653) (lf 16443285653)) (node (lf 135805928259766) (lf 8707836058382994440206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 157232243326990) (lf 107213927055404) (lf 157232243326990) (lf 157232243326990)) (node (lf 864792845495992488) (lf 864777994974527518) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 17181376568) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p35107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486e36184d70d321b9a90cc8a1234546a610b805d01371aec8d440998132000404d52178752099290ac46d241d484e411882ea32b465444a5211806a16e2907c0350909483610b86bd04a9482e45387d504a548263fc9207910622a48d1520588de1ae42c7849685b7078415080bc859f0b6c1678424a407457c45047d5919e21222d3c7d51125168e2d385a30c0d48068c488ea8b7311b434884848b6f16dc2fc85b8a3ff174c8c0400580b606340028096a3e70e448f951fd8d72165424b51fb91de025c3fbc8cf0fed47e60eb806f01750ee63668073094d0ede1db8417077147de34b86e6a2eb08548ba51f3842e47ca8fac1b1035e004c08780b68fff240c3ff41ab8026003c0d551f38d62019c12a4817842e050c0dd838504aa0634423841391fa205a1bfc54d22ed0dee1bf841306f547c631091ef8f8647b68838202a3d718c424c85b0a3d3185c8f3c62b0cad457603f915ca3cb065c31985b4a3c7152c8f0c62d0cb5477e2168427085231d20d9c043016a006407641af8366006c0d751dd87a647528edd1db23ba3f3413b8ff4a3bb09ec13e8fc2a3b73adc75682791d51476610e804d047d475e31185e8a3ab0f941f08b88a3a7052c0b751d18c2e176c32b51cf8f92196a8e6c61101b63d5c8e5c6f90592472648b8855920221528e3c52d0a4a032c08d51c58d4e091a2b7c56f0c0d470e089802aa383185c32b51bf88960ec28dec14b035923c644188f0a3771f544754231842a00e41608230a373031408d51b78c62181a3c2c0c501d91e063d387d08ce31e04338878484cf1b3c13351b58bde17cc292465f8c2e45da32ec65f0bde19728d9c9291103103c4488880a3630e5c4918875921221d2107c44f041d46be3bf877d075e16ca8d6c3ab0b6546ae3178656a31f017c8c751a9870e095244fc7f30fab1f5444f8494a34f157c3a451a5803a19fa8d1c6bd092b11bc24a51a188de01ac24b519f866a10928cec21f0d9619fa8cdc8430fe546663168526a32f0a54365807104c5465648687f4a327210c4755191a31222ba8c7c46f092a02548c6c89f12161fca6d5c4cf096a3512488ce2d069a36aa3a2c67f0f521d1430347e792221f9c469863ea31710ac22c49078f421fa63f48906890711b42414f0d80720104786449388de124a8c4c90b113d461e1c38c34a30b0854118518380de02da2b4c5690c0d45ee23686870982120a8bbc62d0cad45d61a68689007a08ca156c2ad0192046a079c7610f7103be077801101e5448622691208bd317a431f516d82f2080a7edc75d0eae19fa3dfc76d0f7d3d5e21b86f90f613d3e32085e988b6144646c88db111908360f6820c8a1f143c2f48510853b455441840bf843a011c352836d053a091205ec0bf001e02f240fc06f01791f6628c85b28faf00343ec87d6901f190426ec7c50527247446840879212207a041c05b00ba017c02c805701063d5c7d08fdb05f2087c8bf9015010e1b3c80d87911fde0a3c1d3825e810f45fc80a821f101e099c7f783af0f22406a042c6890461020e092805b00b2020c7d185191e9d020e092805d00b2015c0418f591fba0be4368917f22c6203c81083af1fe21e448144083810a020c043805d00b2015c8ba86d109ba203c149851922fe45b47ae42938da2203c26e82f9052645b67ad879b1ea9203e10f917689bb11dc8b64293843e1b4417c8f5d09ba0a4c407917aa2ef0a3c1d38264901f45dc13247e18fc2203a8c0c55d0b6915ee2d484a68adb15b42bd8606a2ff087c362829304c545f61d7917085fb032417e811aa2f711dc26e86c3094d45e6216845aa2ef06745b0487791fa21da8bac5191ea5202e486880a91f3242c47c51738d4e0154247489b919e226a41dc90d107545c63a18782a2df0cfc200516d8b56136c25348418b521e0a3f2c7e5108145ae01580cd83e203328b4c2f705e610923f7c8370c821fbc46e51658c2a183c64e482da2ca20b28b3c21f04cd459648f88d082d3058c0b4802a841f18d40f68119041d458e10f86d104cd22660af8899101b23f44065161800e0004346848322b61bea47ac90311e91eee3d387baa2bf243444a515d8da209928adc8f51206225a45dc91f1175456641188d290a7244c4295157a222234a460c8db118145563f488bea2a721ac4848824a2a3225448688eca29f1d4c21987aea29b21ac4848914a29719943bf5149a1fe24628a3c6c70efd451648e890ea28724848a0d111226f10c489b513f87761074182513d8442088c212513b833a079289cc26f1fa944de30a87530f5d1fae3f58805025544d644388239226208a403d12708ad1fb6446812b0fda201a899c42d08523242898c88710d3244c434512f88f211ec303512d866a44ae156843f084944a630a81f6a24f444444347f18fe222ec2cd51258c2a1eba891c16b03d544860f681950419447e41c88439216210a88ed10308b9446e494911988ae223e3f7888e91bf1f5446f866290bf240442f4859923e216288bc14b005544560f6820ea22715742c2511192262442887c45b221b0814885c8852213247c4165107924e20d646d8834923b247c48e510588b6440e48e891f11094406215845b01ae22340fc90ff8fda20a287ec0d703f243ee09590f99046244c40150f78c1e10ac0fb46458c46080a321c6450bca190a87ac3c908b9) (ReplayFast.packedGroup 6 0x4a1628384828cc31984241409b813601bc9428913253d4a8e3e98892a543141c7875285a50a026e037809b00264732942d285253f026c024804503ae4a6a94ecf5102423c3a94dd12d24e6160a942c09b002601bc8e685af03aa075c93fd27f25094a668a89292a0eb132c25f9074a52f4a4c343803f11da4a568af8484a5271a1c36f52918d92129a947d065096a4182946cfcd09823f12945d1910a81026e04d806f251602ec0ea8fc2a5170a847e152899f9a3f2c3c78fd4a50f3f342658fcaa50b418c941d06d0f1e41922bdc57b2419052e283917a813701bc04d91f924fe244c294871f1fad026e152809b00de49fc0eb80b72506052a34fc69f091d052e0378291026e3d448e68fc71f823c3c0328141029611bc10b91a301863e0c45080370fad4a0e2d792819f9a1e447ea50938f261e6c849527f9f961e6c7e6527582964732939c5f90c02149a04dc09b00de075c934c323016d49967e684b51f8d026e04d8fc8a4a73f2c2598fc6813709a4152829121fa16bc04d84cb1f9948ce22692318c5e445287ed0fd20f212d4841520b8a5247f617d91f58d96098a8eed1dd20f212ac83951dd897e12cc838490b901a003204dcf6d2106415c84580631216026a8e6c1ad036211348d7c6352229242e35880631092229c4859079096a125287ec4cb096641ea48fc6d1094d244e36184a6921716bc3c8908a921306f491849038d9e46ba480c28f24a523f603a91f491d310d487e48e78d6a482a472c4372399238e03b927491b7010c93948d980da49a23eac06b0fa9233e23791fc919b01ac91948cb88a64772042c215010903ce3d380f28f7f18943df422f842a08ba11ac215046908ce10a823288ff11b423f448188da1202243c46d090d095e10b8256892f11bc24b4253842e094a128c21704a122462629264906f224441b482b912220aa404c891101121fe46d887e915b236c46c488391b622b2431c88310c51f8e44187e28ff3220c3fc47df919e1f7a453c8cf114d22ae48088aa909f2404427480592022012435c90910d521f6489887c90cb244c43248b7923e22da438c91f10e121ee47e887a8fbb23f43ee48b3920622ca3e9c90b0fa5198e47486629193239c33148c591ca198a461c8e30cc517b646685ec917323242f648b7918617b243fc8cb0bd921f646285ec8ab722e42ad487b916e156a207c87f081d219e43e840e90cb21ec207433390ca0cca431c86706651f764318332801b1f7400647db8fb600323e9c7d300191f7e3ef800c8fc71f8c006522180ca48828f4c5cf23d14836035920c877311dc1dc51c5843a47128d3c7a9234d08c63478230a34701ac8d14f0d807a3c328bac27922e90bf603b82fc82a307bc0a847498f521d2215bc221056d098e10f826284c3087c1304247843a091a122c21d0489090610e824084870874121425f843e097a377c7ab0ddd1ee63d387b88f6f1e9c3db47b58f4e1ed2253c477094d0cf6111833c847f087411f420b83da082a108c1ed042108260f682088f7b1e9c3de512588724492247c475091d16be36685aea43f088490f522380ee488a8b1c07f22c545ce23a9172a4fb01940358f64a4f700ac3398262a4f315742d8481f852204c440f5277831e00aa93ac291026202e2939c2a124e304dc05a526f83aa0a8440f515d852a4572936c071043e0a4417c8262a4d717cc2955269854204c405a5243898a490a933c13105b5499601f9242a45b05bc01080e8a32f138c23b85a9077144b62f785f30a4d20a634f922c8603112c89642ff9052103c46d887e84cb0a54038821f232e1b2c17f830104c9485e0388295242d212e441884aa45f09cc917526381860402132c26507370e6c212526182360c9c8dc80c90e5a0b8292fc6c70ef9464e8c986dea4bb012427591f8a4b71abc8dd480f8c42203a900d2010dbd49663eb88a0a4af18042dd5255843e0ea43678260a4a7087c1328263073645a290bc21f242d4946147915ca48b44d422a457d88de49122b7c57d0add493e10b82eb04a512162368484a41f11b4343920e84ab085c12a522f842e1ac4917521f8dda487a926c4410849492e14783a70809482e10b922105d6482a44fc6af113d099e03d821f075e099a924c6af0929457610f915ca48f00c40e28096a48b164424b524388da1a1c24248c78b2e22fe2f688bf1212231a8aec3a722b9485e367921691e31fe447886dea483050c0de818ca477076c91d456b8ad6181a290c5210c0d16be23b807d0b5e129a40bc067102d14b639085298a5217ec296523f83fa06b23fdc90b0ff548f60ee923b808a02ea91cc84b110623fa43cc91f10f2103a91bc43f06f90e7e10b8381073e0fa412b82e3064d48d63a1877c9033220c40c46618cc21252919c385241948660ee8045016d481e0359207241917c610f915c8b17074c05d45878b0e17c42c5520580d64812903d2071095243630085fb0b61225644a890d00d64862918c03f028612140c688931023242c408522f870a0952916c475009e123a915c2e30e294816902857b013548a602f9209a412025a04dc21701350e9637486fc873f0e7c1d282cea44f1634338522582860632911c2f922fd1f56237839123fa48342bdc7d5114d138623b86c109c215ea910c6b50929487e17a82d101920ada470c90d11c2198a90ec21f04c9)) (q (ReplayFast.packedGroup 6 0x3f3c16e81b2873f10141cf84068283457c031821703fa06b40d791bd02820e0412b80fd0fae3e4c796803f1e153e4e0a580371f253cbe0c48f2e9f2b01bc0ea88db1e62030c08081fd035a46f40a08fb11f293e5e03787fb1e66030c08081fd035a46f40a08f971f6300dc3f14faf9faa26bc7e9439d873a06c27d6c067245d062623680c3029600ec0c488928ff7010c93841898ff61f4c0808141247d03de07b81889ed73f0c9178f9c81430a940504f6989d641c27b2d07d135e14a23eac6cd246902c62e585bf1589028604d826909520a8405080b120b24194941907b09c6420c84987990d9a48d484840b181420a84134809b09521f547b28f67070a481c0588f6a8fab0284150809b0faa41447b486af20aa138c7dc4f69854241447b490530d0e018413484a90f36415c27190551ee3480424a4f6989d63ee23eac2a104d212a47b48f711f5a41843ea920720da0e043384fad89c6418c84987950d9a48d48354f718d62018413484a9245e0e144248843114e23ac8d1879b1ee2138c94990709ee33dc48394f6980c20a8413484a909b213ac7b4906120c61f54473920720da41a41c086c70f2a45c48354f6980c248bc42488a723461e6c83c40a18542026c13484a901423d947b78f670d6202c47b5927d23763da27b6c8eb2312468a058c4e3257d02861508269013612a40508fb71f5a3ebc3588f6d1f66468c8c488eb01624a4c7d840b189d602c27b6cfb705423ebc27180b18f363ed2050cf6d0136028405980b10156473401080ea9f731e6c82b4f718d620954421927e9edb0a8404d80a1016609a42548fc91eda43f4932928125423dc482a91dd20a53dc610b8fb91ee211b483852a19e5e3ca479692918d5e4a268d1918924ff23ac9494f718186018c93f8fb920e200ec7b85281895209a405990fd09d61e6c9055265a0c241447dc8f2aa41741e482b8fb91e6143f683d90591e663ee603180c30242468c90388a307021ffc0d781fd02013db6150809b014202cc0588fc909c613647b64f718296224c42187d304aa05041c081b09edb3db493a8f831f86071c7e54f6da53a3f149508ac29ed31b7c94986850f363da47b885751ed9026e04d80711f72247c9054fb98522026a5fbc16502a1052e01d814a935f1d0c92f409ba55e026a3fec7fd181205e467c47fd82fe05ec5fb4175a2a211fa04dcf511f823ee40ba809b017a047409b8fc721fa3f248d188a311663c3c294853d0a121c747e7409b82ea43f404d82a104d23e747e38fc125063f0a0bad0fd1f72026c7e480732522499405e80bb023a00b40248043008a4a3c7ce80610ffa4a0460489b102ea26bc0618f0ea50301847e68fc102e605ec7878fc5042e2a0c06192a28ffb01844c18fc11e1e3f4495e80c305d61ff4081526585420ee494047db8fb6040a87ecfb924ca43f42f1861725114a3638d8528a5131ccc8f152878bf6196a93fc6b10d7a41ea932cfc924ca01cc48984a70cca3f249468049091d494e36086e6a1fb3f24929807312264a1a7dcd28924fe43f47dc809b0a5a010c9588137257301c414880b8a563078495852b7889208222dcc03f0b714a267a8927f21fa3ee404d81370a524a3c95c928901f64adc38d8cbca57f1e6c7b652a9889a0822944d2b718114a0e1c29206a4ff01cc1dc891324fe0784940d2811f85031e06380eaa4ff01cc4899288a1fb3f2487e92a9257e3f2283ac6c124693ee67878fc901364a0c83a81e125864a747dc8fc524fe141c7e481dd253a14a489692730d7e2cc405691f70b1149fe7878fc9250641d494e809b03c24b0c7dc8fc50a0e49fa951d2a3029549fe7e4929d0a522cc4056809d1f863f3462491fd04e63f027dcc0730772244c48f83b71f723f0c7e6927f1f8126be08089af0fb54b0e95492bf9f8e12ac7e252a980e6244c94647db8ffe1f6a83acf51255e41d22d3c03b02961abc2d3529b852201c48fe51dd8d5e019401d85a7029541d694d81db1f924a748ee928320ea026c29492b91f8602b404e91fd25523f0294dd28323ba4a6a95ac8b3112d4776941809b00e60ee448f91dca4ff0e141398c35015a2c727dccfb71f5e1e447dc51dda3ba076c93f51dd9f3a3f2c0308fcd1f063f147878fc11122050c01b846d0186085c9515075a3ba01cc489907520e6130484152839ea24a0c957d2af0a594a0e95a9282a2d7082c2fc916aa56b07842ba8fcd1f861e5c7e95283a5064ad40ed92bea58318bc10552bf9f924a7487e809b257202b404e8529257e47f47e052bf9f8e11bc8d188a1257b018c10b8f831e1e3e740a180372577030c3eb52b59f924a7494190fd256a01c495d80ad24154aee04d92b996664ade7e38fcb0b223e7295ad28321fa026c958cfc11f864aa695892a9240e3f1a959cfcd0f363f0a958c3851f394a9e831908304e6415a941c04900e64a9a849d09325054a261dc9288a55f01cc48950fda1fa4ab602492ab8d32123a8b5c2090416105c20c85fb02a245aa87ecfc921fa01cc93250fd9f9243f493252a58826003287ed0fd01363f241dc891f254a0784943513f889644fa952c3b71f863f0495292a918721db47ea52a984e63f3287ecfc921fa1244932528f8c6a082a87ecfc905424aa487e907b251e15d43cb907ca5530124953c4a70cca123a952c385070e3ee294fd15f0901) (ReplayFast.packedGroup 6 0x185c8f15311a5fe45240fd530f8c2e48d2986c40d06ad4c2e2de81eaa6130cac1e28356a60f215c87f81faa60b090435286a10f794c0e15582c8a603186c3dc52ff8df218443d952fd8c223d5a97dc62b0cb54be63e491e2a5d31404974425b84b646fa383c7df11911c0638387010cfd4bde31292d0a5eb1d2c89252f38a961972978c91d25df188492152ed82620332969c44325a5039607380e4a5d708dc1ba40e581ca00aa974c10701994b9e19a8378a5cb201c3d752e38ece05c41db52e18c52490a96fc45725bb449c3d852db8c2e0dfa969c61925a54b663658260a5af18b42a58656a5ab24743e252d38f924a8a968c76d0f854b3e487914ea59b08dc1bb52cb8aba16ca964c4a10cfd4b1e3a58378a58b0f3c961c24b07294afe195876f04960e5443a8923248533e63b78cf8a57b15348f052b582d60de2959c6170bba0dfa958c62d0cb14abe316854d254f185c32d52a38e121eea950c919115a18ea94cc62f22414a168e482c4a473113c91c52838b7e190a940c7c3220e081293fc91d0f8549f60ad81f6a4e32484888914ea4cb45143d752638f4249663f48922a49b21fc49352478eee1f0a921c76f0f8548fe1958878a46b18ac91a48ab9156143291cc10d246148d62e786588d8b1b1413048ab9156209a460c8c1124d220e4418918a45f1a94120521d80a208fa90bc1710ece0ed2905c69b0481480e120823f0cca003c1314fbb888a0fc42344ecd900a20ca753c44b07360c12752cfbb1d4e01ac0348ea49d4f3eec76680671d4d3eee02d805d00be3eea8c6c05d09761af404b918d092d480634d80470485445e03a9116a3eb0cd492651dd812e020c04c51bd8062491c8ca9242860701dc18151bb90f2214416451b7809a090a8cdc461084937de34a8df6a30718cc88a4f978d4e01547cb517d80a21a941b98244a2e30adc21250fd806a025a849c29706da0912848c02f0d5a0494845c8f10129370e1758dc2a11306e404b4f718d5a3dc245cc8ab1171148628f8520a10f0dac12250838d2a120a839c6b7005e047c839507f8d2a4a1283ec335076920360af880d108d30d61c28c34a0f701fc48050798d6e0174091907385d602548cd8252a0e3025c94a87f4a0db41a44808665048a090c1af82cd22d210941d0825ea0d30b541b2823ea0c71b441315057859a109282ac05924424634049505380e202ea7e9c1d723053f1e24191510dbd3f1601f834d04653ee6033838504a93ede35282449f6b05ac8894fb3832205427d8c06f03aa02ea796c691007e3cb27d7c55d236d3db67b686de9f3b15840a84f97a43a098c122830104853e5635382449f271a9c1214f8385ae090a7b5c06f03aa02d27b4c46f24b215f27b2c047047d3cbe03882910169139603984e501713cb644a84849e5318d41064f0b809213b405c4df7808212126e1c6b104ea094a4d7c7f50fe620ec4218233230a094c12a842f068e0aac43287d790e60e5a3eac05d04ea491a181c30323e91ae6015819f023515ce94c814a8ad715cc2b5457d80d215f2330c6cf22f9000e0018f508b4f00ec283839e8a5b215443344658c7e21f4469439f8a7a22c4457915f2312198215ac33506e90626367826282830ad433f409b8bf2180429540038006026c0a0839f03121ccc7eb418980ca12a490b8fd50d721254450915f1f9a06243c48fcb1fa613ac7e286870af2121401f8f82873f0504248800301363f0c1cf84f11f961e643c98f64873f3f0c7e687910f2e3f542968fd284cb480c91041418006026c1cf8f0b0b4e11f436a81411bee37e427987d503c20a5490b907f0f1241f4840852904ca0da61b48465080d1f5683087910f2e41fc83e852d8d9e48d21cfc39f0a5a3f1a2d3c5a720f613c483c45a789c6139484141418282026a0c4c1891f9914b604d84e51f990e7e00186d503134acc3c792171fa905062718fca80073d4404d800309ca14b2050d23904ad000e050809b0faa000c0a081891f823f2c7e6809b09d612a47e491a31152212c45086bd00ca11bc2d3811d02423f147ce87d7245e0e7c7e145a7813613ac2548fc9234622848af8fc50296169c09b8f0e8b4f026c2548fc9234622848af80651152212c2758fc502961af423785a71f8626bc1cfc5791b8637147878fd30f123f547eb8467073d26be7e487d7a2be4af47c1803f22f614143eb48a38a0a45ea2d3c273240e0f4455a41899f82019425491a31152212c7e581e11ed63f320a0c09b0282138c7e341418faa3f2a080d2b50a79000e3ea80a1013612a47e4806f135e1fec94e818900ca3cb400190590b4e3ca2001c09b08fa01947e4846f00de1fec94e84a9042e1af48d188a1114622a48af87ff10963e5c0a086870202000c2424f2d9e5a415c27590529e5b0194248846f00de1fec25482170d7a468c45088a311521ffc4258f971e5e13ac796814124c53cbe9058f95254d06260c4905509c6415a0c4cf0b135e01bc10b80630312138c797907a8313018c10b908303123cc2785cf0b09c63da2785d07909b241ca4d7c4a903ae07548419057254e418c3cb86b100c61e44844908b135e421c47382eb20f2094c26c884324fe41ca3eacf931e16026c2de847d09e63f343ca878f1faa1f547e94f9389223f343c787951ecb3ebc2944f0b9f8a026c26c907b0f1e1e547b2907e8faf))) (q (q (ReplayFast.packedGroup 6 0xde402882428ddf13fc377438b866e00aa0ffc2ed071607faa27c88710465032a26c74b06f9512e3008524a89340847e4826f1fb9511e7a98f5104de3d720a0d13d02821092a22d40d288744d422e5441885a117444388232832503464a543f81b23c42a1ec24b1ea550ee7a88f5d04f609bc74894291ea550e619c8424a86f03ec10246a989121d8c3545435a8120df2a19c8f5107950c6212913d056219fa9cec479273950be9e58c52a85b10fc1af9056a85700840d8542980e2097aa13c0c9056d50961af8424a8470d7c170542187c63ffaa02c6f9280904ae06d812aa83f054c3a58586a83b08cc88f8254a837221ca0cc8232795505e21692fd282b246c447845aa82711342124f83809a3e0aa08c1870c4e080aa07c88f1ae1503630a9358a8170f7c22e5409883a0b82a03c225058d501606d82c8a8071c5c38c867ea12318c4295506d899e42422d3c4ab0b4d0a26144906ca78f015407453c5896a4f129d7c6b1275d4e5e02e9396a37b13148de507b8da241ea7b8c4b51ee115ce2608572a0e7018c839538b8d264f1a24ac05f09294b36313938aa4fb10c493e51dd805e477283fc43f25991f5626887d49b8701746e1439d807241fa0a7c14f073921ee239887a8ab711cc2ad433384360cca431c21b10c51f7610d87dca70f10d49c354018c521f0a9e8c43927a1420e0209082a7131a949c45211898e484297fc43725fd19862d68660a0d30a5c83448cf80d2233a9ffc44924614c8631a93e69f2701547c95201887a4c8214fc29f24014ab627692ac923f01fc48f51c580aa47129fdd109123a4fea9fec44926e14fee31487c304061d9c0b885b4a61b4c3416153878c264e1a99dc62f26754fe63098459226a4e1a9fbc60f0862172c31f915927014fd648d93f3911e45e2963c4390c2a208c88881f7258e44929f8c44102d61d841bc53ef84b246fa923c625248d4fb6312876d268e35c29f5c42908a94fa63149109123a080c1c487c2a797184c9e553e7889e046410853e58c4218fa9f1c61f0c1e18fa6b8c3e308b935be6b88d6f0c0d4aa60d392a8871b24743e0838d10f1242e061803712154f86313817b04054f7e087813ea7bb18bc3e7865aa7b718d49ecc10f22294f5e31f93d585261f0a9e9c195089a0ec29e8c61503f14f3e06c8d06a79b1fbc10253cb81b207e2207c60b0c810e0e1558455081e0e0c17653c9808e0a649df53c786a608ca9e2c06b1ee14f0614b8378a52b010494a5193a326094a6edcdcf1bb612b46e948e780d6239a8c2c0410d2a4612146c28d05bd469600f91a49f8b1a547e2516f836e45ba9d6c6870905389e3ad874885bf013416f4e1180aa4efa703d3ad1bc5352e02885869a7f01dc9e04d3b9c0e352c69d82731a7d381e7088e2704ea381a708c27d04e238429e1c19d03cd4f060f881ed05f2046a16fc6a105be090a9dfc2d92645424e3529092a77b1c8429753bb81ae279a24ac4b109294ee609c804301714ede07a8526983b09b404a4add983a2b729dad093048a4ece1b58584983b035c60e53b18c5208129d7c68304ea1b7a9d6c72d1bdd4eae21593a98c1e475a9d3c61508721ec29d2d10b08b1418e03f9062a747133c344827b21214e8642a888aa73f18a4970910722d9242e485815ea31b07042c8918c9bbf377c6e7539d88ee14929cdcb3101c62bd256ecae701c62b72940c767231f18a494046b58d6a463a6b6cd6d107d1c160288704a733017c24b539784e2072404b53958cde1c321c3c387184d4e4e3528588a7232bd406c8c8aa71f012402285829bbf374c2578dde82030404241538d8a16132424153618c464d82912c58d0702016c0dc92249c6b16a41da4d6d9136121a6b3cd6d0a1214146b34d6d9ada142c71a538b82f60802079c61b088203ca7cbc6d100fe3e5a9c4c36d04814e1e07181f8a70b11ec23b85b2a51b151c24c811925194e0e43a8888a703183c93e537f83420694015537d8c42183c43e52a18aba17442c1470586e64a8237fc7050dfe19fa3afc7590ebe19fa9bdc62125de0a4c31f5379811204b29bbc44d0c66069c1065375889a065410453738c66065c10553718c66065c106536f889a068c104536d8c1e4d629b5c60f26b2456431f53698c1e4d649b3d1590c814d96321812b1013202446e5363811a04b224fc6e1093e13ca2fdc6010bf616d29b0c205059720b431f42c78596102c163535f923a442499582050e1e03d429752578c62495c297535d8aba18c424c85d123d616cc9adc76702e247c29acc43501ae07e29abc4c309823bea868d0c71dc6133c868410b8216128c2945355910e115a9a9c4292605416e763908f04ea416a950c6a5048d3d5e30592a11ead4d4644785eca69f1f24958534d8ede33b29a5c61925f14d2622b9347a2061f0a979c5dd25e54c8630c9320a68b216417653438d9e09829a0c60d229d239615588e4a67f15940a8533d887a1f347dd533b8bba196299cc43d0f754cde21d83f708d14cd603b825ea667038c16453318556092c177532f8b5e247c1d9532d8a9a47a2995c6290f894ca61a08878a64f10bc11383db06b94c9628080cca6471a8412152c782a64b1a990c7cd0f7546ce3b7832b23661f0a98fc6190f9a4af298ed2590f854c6e43c885105894c663508240a62f217c98ac24b05d945368a68356a627) (ReplayFast.packedGroup 6 0xf3c3b78f7a9b0350bc0c78cb7180603ec6c08cf3066a4a041d954e1887e4b1a6c0d42f062e311465b824b29bd063e18b8d81031e0cd482bc19520ae4f4a0c7c31729c2063aa59d09f1da609dc82f418fa85e0c5c65b8d81285e33cc622824b14e629dc7f58733296608ec31a820d031e4452a59cfd91fc209e47e04f2f8fa20f3c84f4d81a85e0c5c622811d174a02246c094e1066a3cbc82bc3b50d9e098c03b82089e5f0cd479781ed087e068c8bf8d3720ae476a797c43f1e5e08eca594d81a85e538c21f8d81066a0ecc1d88767034e345431294838f864b1c4904d81a85e0c5c65b8c45174a520c6794d3f9a7e3602a74c06f0361539e1e88ba48f8f1d9c3e354e5802606c2a71d42f06363462a70c25f266a01ec10454df879e3f62a17c453285d44ae227912aa9bb05c410854db82f20e5aa6cc1710419535e04585cd03a1531e96c94c6a9ab18a48b654d38c2214243d854d180f6495aa67d2730b6553361948374a98f458c99a8528a96b3b241378efaa95f0f2422c542f861203e4a5a942f1772332c6b893ed110a34ac8849377289b515c60b542fa98e52d43e883eb077a047407c842d08aa37bc44288872212247441194cd285e022475f80bd289a151c81594cf295e4ec2a67d3cb181d51361de842d08aa221c88888231be20cd421f844d285a44a48928153289953365c1945725ee2d5ca65d377176952d6a5a94c6a99305fc3bb8398a96b03e4a5a54c78fa203e47ff831728b552d618b8404a96701141ba5497a92e0f7c1e48c3aa92f2e741e38b66a8e710ac22d46e38dc63412a38c42d0f5d50bea598c58a8131e046f8483390aa20ca26bcbd728ae319a07cc0f90856135c1de83ed23162214443891d104652d43b787c30bca3d4e9e5935919291b663b3940089af03e421584d708b6221c0b58f528317105c19b91c3222903e6a0484d706121c241f683f9077a11040db816b08ba221444388892212247443888230fd210aca39942f28e2491c3b7824b292e515c96187c1073203e4194821b028e0cc438887130316204ca63837d0e961e7c36c88e127962a62a63c44106da531630d87bca81305aca04543ba48a07caa04c4d728765022a54d21328ad50261848317281151d6a4487c0a8135024a34845d110e208ca5a946908ba221c4118885123a10ac3b794a903f15026a34845d281222148848fff0e6e3fc409093b129022fe45f3824b1789502626b946908ba221c41180cf0e125024a3a94b5885651caa3ac45d110e208ca3a842b28e151d6215845d044a221448e924728ea065c319949701ea084420b93f0a92f221c4118885296a50baa3ac88b109e221462a876f0496525ca3a54c38c62247aa04c43f28120dd2a60c3ed2785135e26b842b08b6221c41193cb1a51063e0c791c2a97f117422d83cb085231f2a5ed44b0b6552ee24c84f4a97303ec0ff54aba8ce4f2aa20c3ed28770cd49f84f539046186c21593cb10a6110464a876101ae3d4aa03c61b088251027a9c7bd06f61bc4a0346c5a8761b147a9549982ce0dd2a49c42b279551063b087bc8dc731641258cca89af1b8c3d687d109ae0ef42168459110e208c442891d07da0c24a4692f725c252aca4944d7885a0ef422c8885110e44441f692f502d6208c43883f909ae52cca39944128e2092c3b7843f072a51d4194837d044a45cca4c85d30b0d135e1fc842d077a1164442888722220fb497a816b104652cc2a3891d085a1854a3994710f621bc43b787c128ea177c2c3870f01ea1ce426b8528a96f048481554b58ede51d2a59c42d285d52c661180fb178952be09093d0a95b076410654a98bca1f0aa50c4990a51526ea4d8c7ca8cb245c97f46e3a9421b8c21694a9066a116c2258885110e442448e882328ca52443149217a802485c10154a9a9421b8c216845b110a221c48e8823291a491ca4994a90c5252aea4f9490a95310b422d88871046221448e92432919529e16194a5844a0deaa51c3e108b90e2e111838aa9430c24371549f832e4c8293bd14927a11b8e93b949f085a116c4438823291e10b422d88852212515c4438823292210b422d8885123a0cd422693d3032a09241da87670f86187410880f50dc5527e93b843f066a10b4a4ec45b258e221a0ffd10910b207fc43c549ba5c22f5aa2bc629286d50661c682eea4ef5064216845b110e208ca4687ad0fa2515a0c9c19324ed52668bc888b109e221c4118885123a491c62a93d1078e092ca4bc11f04fd506618b9418a92b01b405c54198f5a1f44a348ffe8dc710b43719179110e506464a47eb8fd620caa49d40d19315246a068bd6a91f5034633548da81a31f27cec18f1f39470e08b91c2a8eb21c442c824b078e51d2a45c32910f1522620682e7072907be0f783372255521e0a994858c2a10e4a3e81f6a9070f34a3f54819eaa4cd47ec547f84963f62a3ed149224951ee9a9947990aa209aa3bc16b06e951a61f09468a8eb4b0c20682eca8e74f2c67f5471a7963312a37d2c7105d4d1603d82628dc745e4155934511091aa6371823d0d5151b68ad86fca8d70f8c1e58b9ca8d30f2c61d5467a26a116aa32c1952641518e885845aa8c30f8c9d293e0a8bf0dec7c98586a8bb2ddc1f18f12a8b70f841f18b66a8b305ac1bd545787963ffaa2ac3e31705514e15484248e930ce43a4545186ee)) (q (ReplayFast.packedGroup 6 0x1b1401c9165298a03ec8e480f51e7a18d488a844d0fa2526ca068bb928423462a4dc74b0072208c4438f5d297e34628e4cf5d182d45966438c9d0856116c893d12722493cf63a5803901f234647ae8c868d8b1d843624e898a0a420a433c4492229200e1f281ce8dc710dc97f91c928091b1637186c508764594155843501ae0c847448f3d177231640448127100a200c413886710a607cc19494f705853cf63a58f5c9d130c8436286e322ca035c3a58039023a03d43b1875b1eba2ab45588bb918b2500c04483e501de3a2479e80bd05d6151c79b946fa0c614a2940c633034e08428b8c6cd0efd459601c8c9d22ca10e401c874b224a246487f8f528d8b1d843624f7b8c6a4482362c3210d893dd687f89269ebb51f4a064f5180723274a3784d69e0752e44104ecfa8f20b0a69dc4d7106a249ca4d46e38e963c0a362cd3b08761d2c01c8f730d8a11249fe91af298a1b8c0ca8f748dc703d433893350dc6307c61d8c5501ae1ddc79246e388d21ccc8ed8ecf01021b8c1258c7d1d47035ca7746c59a7610ec01c86c5066a11141ba8f5101ea3a8c7ba81d308d21ccc8ed8f5c9eeb0cd4a7f94fb07693d4636284451a7610ec3a580391e063dd47a88f5d98b2307c5e294a928193d462348f511eaa1ccc13c8f5c9eeb00e43a580fb182e51f4a484f0380725312362cd3b007210ec78186c501ea4cd475195211eea092c76740cb8c0a032c27f91709d9f11a4a408fc10e663dea765c69d0d2e1ce2760c0d719393a5e7658ec104f23b3a362cd3b007210ec74b8ea32a421b147bacc59183e2f1421b82ab03ff07fca064f73823a00e40774e9780723a5c07d8c1717ae524421c82ab104221e40b594cc9e0734ec21d841728ed1b1612586c49d47332c5f3948f1d33484c9d84e978072332c6578be72a22523a69dc03908761a94121837306c2004c00780472a3e34ec9fe846903c61ccc0ca825f235e03d474a8e9718b13a569408ff5290209d47564d3b9d2a0474352803904860044007811b06e6004c023951f06c2089421d874b298a3dd469d82630cde0adca7c4d878c0617d42c14d3b807253fc1d9819d0e861df483a866f056e3a8c69d8e991b0e109274ccd3b1d3236142124e9984e609c474c4e95823a1a9401c82430022003c08d8047009a08943a5825f1a7e53147ba952104963dcc78187351d295486682948d29522fe27bbd10928ad07fe0ff88209d2b092c7bb827d1d293dd607d8c1729222f5c21c882701ae0aac42a82c29e073c0c7ba81251d29547e222844903d606d60f185d3036954769408ead1fb209d47fa54c59996319ca47882b12364bfc662490782e2073201cc0390e125312444c9071111546e87c812caa33017412a54c5807210fc3b094c4a92f525ca718c44aa2f442ca2b551584de3f62a7bc22529ed544e07d84ecaa23208412dc91d25c106660cc825aa8b7516c62283e517490b4e21f835f05a5543e2248468a9c70f3c1f28b9ca9c318a419a83b329fe47be3b3817123dd50be3e580f283eb03640fa4039861200e283fc43927953cbe3b391fe807300e418d8f2f20fe0e84228828f285d41fe01c841729c610fca70823720fe53f61ba94878e96521aa70cf2f00725384226942fa66a097c03d928e9e5f0c5c797942f063632dc01c8c4529fa1134679824b0fa23faaa7eccb7023a300c22880fb07da2e943e880891d7e53f47b14f2f862e0c6ca17803929c211346798cb7188a092c797550da3864a3aa70d42f063632dc601945729c220baa85c76d231d54260a99507887244a2a70c039082e5384a715505893614a2a81ccaf17ce4e7c5c146ef8e021bbc33f550184963faaa1ec0fb287900e61848038a3db18a48f6932a9a031db468054ff866a0ec2169c2d3084952f60448d34a96b083403a9114a963470c1044ea38ece52c48c78bc49d2f31549638d8392424bda69fcc3b29622f14276c76f231d0bf624c82d18c6214920c7c7d1206d00e60c78039051e418c92a942f087e047418d8cb7188a0b4419a83ed074e2e9404484ed1d7a3ac469a8d371d4616542128d1526ee300c17e80fb1d2113b608e8cb71e52300ca7e80fb0fa23d8a168c28f188a32dc124811d04be4cd403d8209180603ec6c18d3f285a1b12167d4b51da500e6a17818f1d2e0fac1f48c4507da2e940448335087e0ae419f84ed1d5634d469b82cf285a10947428ea905a200e41378eb91d6e1a3c39a8721046a3acc75d883d0a121ba447a86fc89db50bc0c78e9707d20fac622811d07da0cd405e87d11bde37c47f582cf285a3c9c7eb826f207e1cd4276902b201e141c688543f8c6252f274bc3171d2e063ca17831b196e33cc1258dc91b8e50b47e0943f1d5609ec7f087331fd550fe2028cb719e6092c08e94ff180603ec362806d237250fc68854ff99e64dc468a87710ce23fa2a7ec06d0236004446c4e97a85e0c6c6224e939d263a5c13c8e98a9f71b3c03b8262a9f334fc6c18424a9e701b4a7980b4a9ef054c1ba54f580da02e4a79c011023553c62e981e6a9df4f4487c8126a9db249ca0041878c4e491c0c391eca9d753ac13b82711f8153ae755826b1d514a06940827304e23ada940cfe104fa3aaa7bdc2791fc136064388820831f0c6c18b94e3285e10fc65b818f180636047bd833528de515a7bdccb701f631146799343266a) (q (ReplayFast.packedGroup 6 0x321c06b94cf1e461e5c78e87331e4d068e01c8c8701ae093c6228d11270e20844139109100a1c6c0d18f1919e61dbc9d88f250246523c33841b586ce501ca6783f700720d9c7828441049e111c18594f90f4e51747b98d5d256a0cdc0b5837b1f264efc0238587001e06d2a67c76106cd531621482c4a7834f041be54998c6a44ba076d49929ca03b2a5bc37900a20ddaa4cc019001e03b2a4bc671216d5246012801701d108e611c9498a8d718a4101545d98fa0f3c60f52b980864ae21b3c24f041e0d9a69fc11d01de3c1469f4ecda8d653ba1b3c36729c6346407c8bb9182e00e464e842928ba0ef422a888522124f84695891d29220fac766824f023a1f4431493b10e363afca00820301ea02f43b381710932495aa2ec24f2922112c19a836729c6346407c8bb9182e485ca2e549186ce538c68c80f91772305c01c8c9d085234141e4910a9d8351f4023837486cf00e4a719497299e1f44a488def281200e41f583ed049e112c19a811d0c523b04a6294e7221224749d88203280205c43b383bb22d20d9c7c881b9037a3afc81b80bd036613bca5b8f269d8304746438ec1085a116c75f8885017a06cc88485471e4e52dc9d854cfa9c6093ca4b844b066a00e4a67949197ae300ca48843728cd533ea6792172989533e643842d08b6485c44241a38a62151c0d15497a92e538ca67824f29f70c3420254e7886e2e94a27d44f08b5533e01c94cea8d751aca73488387924faa287c50f11064bf2a7cc11d01de3c1478954efa8d633caa4bd497061a093a885c45922165352a4bd4ef29c6525ca7bc7d11ffd53be01c94cf29c70c4412754cf81f2321c6798c032a225032769c2731da51a5e34d869706f5533621c912912164f42a62c821281952fe31894cea973446c3e2532585664c92a53c4ff1f5d5296a718c3b07a22d9aa3ec3752832090a9b1cb7717ae4e7c63e41a3a6c6342a0cfc1a3033e00aa1c7c62928020e3c10154398f5250e269dd47d27a1093e01c811d049e34ec1f483eb064d522e75b8eab04de3aa292acf111e3a3a1413a948a9a77093c01c833f1a7609a414782a305420a5c7b992550e6e1cb4782948b9e223c747428f0f1e323c7c01986890466133c41d88ed275d495601c8f271e0b035c06c8c949a77093c7828f731a7600e412783f707ea34fc92a80d71d8149562248d3f023a119c75f80bd1e523dac024900f0a8e40ac06b8507192934fe2338f269a7700e469f80d71a753c16a4584049d9b3c145dc4ec196ee022460f4d3f849e0fdc1fa95031a7e3b047668bf90ede092c233904f24aa3faaa47c12d024e14d407a94a11a15522e1278039023a0fdc1fc8326a91323042cb54798852116aa2ec8851ae151564189453810e0732964c52b0a5213fc964544d952e2a6c01551b7a83246dc1ba52178c52442448e9216a8330dd43528378a8271d9c2dd51c9889a0eca0c5c6350315459643186629eef0cd4a094f5181b61be41634f0581123162766c0fb1eee34fc4008089024d3b065ce951316ad1b167668126849f3b04362824f1ea2110478291c89ea33b0401c811d01de4592782c43501ae0aac7a8948b1e094ad6a298f04a503249c41a93e09ea72474a004ec1a85e093a383d4790591135e42c94188663069ca7f424f8d8a00e43838ec1049e135c229842b007232741558f5122120cfca2b8879182e0ca431a8f050822445407a8331270e34a2383c24f00721854215845b110e208c7a944d7807210ac6659467291d093e3628039067e093c68c8cb7190e10e406b82ab281a3d44a458f0508220cc407a80fb235e300a127d2b509ad0936127824d0e0d135ea26843b0d8a00e426b8c9d1d8210d41558f0506523d4464e82ab10f13d4621a882110a207cca2a82c29e0b10d41bb8379044a054ca2e44d7a89a10ec362843909ae035c155940d1042209c42a82c3044a522c1bb44d788761b147828335088a0ddc1bc80510872054c8948821123a442401c8a09141a135c97b8c99250205948e14f0580722ddca26843b0d8a31f47a8844907a200e430a84391e0a3d4aa3ac91d10e251d443c4f058ede28245038a0b141a185421c811d104220ac48e887112361f0489287b10e261c44a4487510e9a237c43c88f306521bf41bb837901b201440b280ef294a470c1758f04a94b2824506887107320e540b883292962526e0b283789ea310ec7a8548d81ae520e15582c2a8bb3b3c0f9545582a65292a26c0391996319ca47882b12364bf466252b58d8a00e495a8d19196e321c21b940d01ae0aac413885529054ad621d86c528aa51349fe832128ba10d415592b5065221e406b843510a2520e0b594a6a8bb00e464e8c99183e1db497b86251242248ca41882310ea0ca419a92c5291951363628f51256a0ca4155843510f22194410882f281a51327a8c0391ea20cd469d545588761b1401c8ccb291e208448e816b06f20cd465792e1248e2f9c9fe8cc68d8b1d8436251c9823a00e40778c87192a03e406c945ca2cb00e465b8c6701f2035ca2a8f128b3718942cd4f3da372003c3c246c58d8a3cf43a5803922ca53148e480d7086a0cfc198940d177234643e8942086630aac4108827104643fc42c8879100a215444382f105da086c09382c905861c4c388805d04da1a3c01982331072210c12a8331070629d446f51c98e96) (ReplayFast.packedGroup 6 0x1f44ae1c72d280d3dde0f68f76ab831f44adfc709280d56f6abf8eb320423fc426881c916c156ee4ab853312a156e623d867b0ce61dfc2d855b7a58e234aadac6210c8156c623d867b0ce61dfc2dd50db885607e2864d5b1219212c486d55b3895e3b9aad8c4bd099242eaad7c6a10e1956b62e38c8aab334cd40c4907ca9c35384565544ba89616eaabfd5992afe2b92ad5d37b163d56a629b85390b962ea2ad3c6211ead565e02a9596a7f310d49fc55a588821d7c3de5587a6f62b829ebc62127ad30deac3937b186d040690d8101006a4012080c727243640bc80285050d1a04027d9c5611f655686ad08accab4745cc1bd55a1a70e2b52100c6230fde0802acfc5c71a1156765ff957da70e2f3a5fbc33717ed3ece19b8fb2a72b19949ca54318c1a182c59e40f981f23f0a92ac4fb09323e4c077925520da50c4abe94492b3a14247f1903904de3f3aacec5bf167150c6a189449024a522aa28c75b28a115c6008800f023515a62b88568a6cb4d94a18c0d915b9509629b8d06a32b46549cb51a5887e50c284dc823270d41b68168eb520da09d47ef4bf597ea0f841e58bbc9eab3d547f881211e253a4674890591e32047c75950598242048c7424f5980e6011c05c482d905a080a748cf591e02049474842cb8c460b2c101505181ae038c56a4ed586ca50925aecb5d07962d7a762cf93234a13ea74bcec520a23b54137827b1d2d4146762827d04e63a5a76acec304ea4142762cec51daa09ac13b8e969dab426c1368ed49d8b419482c82711d89566e0b381612385566629c853315cd565e21f804f00a650d2836cf1b205a407c8188fdf205e3ad4341805d20d956560cb85d90b6553fe03a807729fd564e306860b182156463069470ab1f171c581558d8c1a182c689558b8a72347a444c88908b95056216941528e1562636e87a4ab0f14dc9b253cd8c464f32ac2c5c717f92fd65df83cf17e9560e4728bceab0314e429b8cbaaaff14dc624557d8b7e2ba2abdc5bf180155e62df8b74aaef1804297557587be0f24570542b803250aaab9c10f26e555c60879374aadf4e1c89a9478a237446c97b5529889a4f6a2fbc5f72a52381a85ad22f216951562e2817b28aa4f829ecc63508924f62ab6c32b2aa555ae113906aaad31a943b24f6faa963dbc33f4447888e30ec61783bf1889559e2008ffea34b011c05a4f798042006c08d4f6fa34a009408d4e939d2609f47b74f679ece3de413d8e92aacb148c28d84f28e8f48bc98c87b4867b1d1c19e5563844e3112aabc25f285201ec0f154d98c361602967d557259d4afe88d92468f4749643d1452d8c6a53621e0c3c1257d0d061a0852d03f551fe1e0947eaac3089c7eb5427a45e4c643db46ed8dda509aaafcf1323b23f0aaaec42706b1556e31893faaab3109c2148c72a643069c99047c18d6e1aec3e05557886654da3a2c6cd0e89555629a812caaa35544a6a53ef906221d49f75551906221d4aa85553855610bc43255518ede4fbaa6dc611229d4fbe19583c329b51ece21987b2a5034a0497b51ef87860d6212cc44b04b218a49f791ef0765553e22283ef08d10d26429886506920b1295ac3d5288649f21cac32b08aa4e0c1ca5129a56a44a2aa6c43129c64f2aaa5c023003a046a1cbc3c3072d454e8a9927caa93012c0b754a582e25292aa3c3bf08a9551688192e0aa8745149705523aa86548c66c554387ae0f14679526b8bde49aa88cd1190f8955069b88670aa671854a99553f8042004c075553d8c361eeaa9dc3c306a954e62139502aa3f1c243e5951e86b71d2c1ad5537865651d2a0dc4312836540aa55c42b295554d63d3861b0aba174c29085b2a28310ac8a0511988724462a99c3d5248a49f288cc9211252523c88c4043808603aaa98c17f236151d63b79474aa5f18541b3552d82e23cbaa73d4e71109241e2de8906aa57247497b4305a21224749d8932b01ea1c3c18247438e861dfaa90d52106b154a63789338aa4f454c0f9552592425002361c6c30cfd548e1e58cd08a5b0d341a1852d05850d062178340aa431d2c980551f8c364ce2a8ad0ff26b10d1e1a382c2aa27096489f544f8872513aa29d453104945068a09511910e540e1eb8458a45b012c916548f8872523a17fc2ff03e50d06410882710f221542068341058546c63bb91b1248d53ee0ab815d0fc51f1e38787c6a9f31c3c3df54ef8d360912a73d1092761539689b914525ed3dbe13b8f6ea9c720ac48d9136a91b089ca4654cf833a529631891fe86cf0d9c89b548f9046444489483512249517634c8586a6c74e0c22a52b586a64492938c32b1242248c43488750fd20d641cb81bd0f413e56022816e9ee718547a9d27125c13c1602a8f94888f111c66883d319e5111e1e083c719b10d9e48c90ff24f90bd6009801b0169093e011801501d503e6a8a8ff4814311ec23a85808073093c07c844b066a0e041b384410f4e00e42238f731e0a0b8c6ae84250e5a1ccc391916905ea3c7c78e8f211e223c0435886e900c6028438a4d3fa03e3ad40918f5a9a0309bc78e444780723c1408e80ef1e4d03e6127820f01f1068e3b78d0081f303e40d18ecd049e00e4a7d94f8836b3d4c44241a3834600e469f41a39ee6093c07c8039061652949b180d71e2503e601c8f73036a03e46438c0301ae068c1fc8f130072))))) (q (q (q (ReplayFast.packedGroup 6 0x579cb0887872be2163446684bd099238ca466c2992c363512002cea50f5200143bf8d54800b23340028d9e919b1ea43bf8dc0800b0e140df8005119a3eb472540058f52211c42484130fee001404b858d006a1e1c7214d9f8f5257f240bc2991d4a0a6c20f841b076209a435588171c2634f46d88e0d1c3612f46cf87f32312489c24b4d9f837e12f48ee80971ac600c416b8d990e0a57ca40bc2991d4a0a6c13488170d8e39cc6aa8dc11ca612f47d681bf10921fdc453d1dd012e1e5c6bc80311cfe0b5c3828dac902f0a64752829b083e106c1d886d3102e0e146998dbd0ce236dc25e86ab0bfa180c2c685b3092e22848af87971b7e15d49078db4902f1aac14d829904d217f43018255108e212420987f7114e19c42c685b32c3a392c6db8d45102e06fc6cf8005099215dc719561d853209a424b961b097a36f4af388170aee3692b0dc29904d2353469984af102e350c2bb8d30ac331db465656179c8a12c46ab56159aaa394c2588e42ac2734f470684b11c1529363b68a4cac2358446a48e49096238e2b08d6111a8612ec7195611895a131c6a2560bac1638e42608e58ac1f389425c8e20abd757ac717960d8f2e39faaf5c7912bd5582e26284cb1c6d582673096078f22388ab02c7911c3d580e71887911d055806b0084b5098238cab00ce47095e38daaffd5ff095e12e471c55ff9c92131471955f58bea180cafa55fd8efe386a035ce2100d63822afdc6570f0157e63c8878f1c4923f627185ab03ae23f2afbc7ab0f52087423a86a70cfd57d63528580abe71e5c70c55f18d5e1ac470655ef8f361e3c71755ed8aea57ae3c48e2cabd339442ba8e48abcf392c71d84b11a99579634386851c8150d621e9434851701c4023828b0171578e35191128dfb1ba416086fcabc30dac8ec51938d62464aaefd48b04f609d47e055dda7ca14462888454ab7b1834ade440b88b6102c17855db8c463d3aa59c3cb08a942fe317844904193bae01a868d0909162e03780450b153b8e77190bf1dd543761c0920ca1b352cc86c90dd096e438286cc4bb099a4362a59cef71de212cc77550cda96609c41358ec8a17f42fc26390dc9dc73b8c77b84b121993b8e25684bb1dc546861c08843241930760198c1c8d7b1af48d055d99f863f641368eacabaf010411a55d5a8ce43da9a3c625268e45e2ae9c6170b015256a4a852ea7ab18849ea50ada166425c13590acaba310f43db55c98b96190aae3c179059550d63e687b8a227185c2e79112a84710fc11b9434883b10fc20e9422ab8b15148bb55c1a9ce1172adec42d27ca4f5c46988dd2222223ca38878d08b156ce2e38642ab47190c2889502ab33109c1eb911aaaf3187c2df863ea71710c40fb53818eda167a7b3d5990a513a4e7498f66a573223c22e41f58c2607d208cc42b02313e7609b92b882c7058c7ce533b8c2e4cea992c03d271526be2189380822b04549924861807a26ba1c1c86107054c36217930ca6bf18a49af4f6980d23da21cfc4ab073d1ae603a86b8921311b4484532f80fa4cba230c42b08c1137631084dd0c7d3b162d58ec481931cb4a03863701920c943e8551d8b9655e2a70c4370f5d49ee21a81f8823310d408c4fb3843e49ea433d38718ed118692281f8820305847d940c9ab8a032439187370a521ccc08085bd10ce0c6c23383110642118430780ef20c6547474894e0ab0f15d41bc5149a2924bf2abbc7b1123222b49f24e278672389a19bd2fd15e5040619b8100a3e317f4302852aa0e718dcae050318e621c7c2944fcb8c6216ca080d5c7224604027adc5f92aed3b1603e84a69a7f1b4433f41018e461cdc06495c7020234fc76295cc9a7f219c0648d3f1d6a3fcc80f8733205a133c5698ac10f2206fc8f841018a8e14a424c849d020202c4762c0ef1d2104062548d3f1d6a3d6c7f9901f20620164080902d04fa03bc78d93a320e63f2c7ef82871d89040625486e50201538683194e12b0d566684884a68ddf2b8c1f18ab4856319fc15886eea9ff18842158f4e9de73b74ad98ef290cf032431a88672b89526ead18588a8fb18042f98584a8a3083c19353d5a7aa19029b2c6210f8549562808526a0db18842148f4e9e7b18847a74e958c8630de288845c81931c8c0644add8a163c621c5c5df09f1032606483378c6e57220c5c0772b31032e2fe86050a49032639b863701921cb418895ce81931cb439980cb2b8e18dca0387d108c20c8421d860f031616f479e80f50716032419b438b9bb237346f28d371bc2357c13e850915b9062e79e80f5067e448c0c580c9266a41b492a84f881930cd4a7f811b03e20324212418b9bba37343cd8de082db10fc1c5837706f6088c0b6818a871710fc08b8113043a08ec8e1838b2935046621c8c888197046431a95c701ea571421d84490c1e083439687330e6e0c8418d93650b7a032cae88337a66a3a5461b95868197059408b85df0ba2032c0d8416580260cdc0b2947c8197046431a81ed066a032c292906309360ecc3be866928a14d96077811901ea448c9b295d1266a41b674a95bd20d9574631a820d022e04640f6833526ee032c9978524a6cb046419f84f920c6495261bd365186e14dc56e55cfa80e1f425e6d37b179957362e395cc97ef15845fb55cd8b962b02ae5c49b0da55726adf831b0fa1571e23395c58c6e) (ReplayFast.packedGroup 6 0x12cc71c407d895200142108605083e180c10e847700fa1aac0238f5900e645c409e8137026203348b9802b2c1605468fc923d02a13a0e2ba847c80fb01f487e84a91d0645cc71d4e8380fa133c26888a791fe3a0c3c88789114e0a6c72f87371d013a0e2fe8477043a17d43d5860508461a9c3a28e611b631cdc74148ff8f5238e439d8db11c851cee3c887891c3e0a6c72046ab80fa350c252c4a922e501f623b87ab0f52087403e867f094a08743d487ab08ee01f433f86c90d5617f42fa860508461d1469f917109821314264868708da12a49028d471a7a35546a885191a5e0bac03182170e5e353c374871511f623fc470884b0e76094c6a9827305363502902c21d08ee0014210841f0c06011c7ac8243240a47e491e8151005603949745205827a396223ed23d03c20de203ed17109821314264847d0952001435280571a8e582c72f804700e602ec0f087971c45015e35286a10d0e11b428c920500ae01f403f80731a6634f46a48d4f1aa634bc35885171aa21ba417592091ca63552904c2170e760e44331884b04ad481633284a70d4a48146a48d530b521e246aa5205800a463609e8f58a2e3378487ec21d0d360262420c7a90d9a210271ac5f11c6a247a0dfc05b037e367a844cde90f2e3732838ce2d0f2a38927b8c035114534fe3d587a908ee34fa002c28700093db62d68e1a9cfb1fd472ad15f148d386e3d486cf0ef937066e08e0f0536386472987891c35394e3d48db09b8311dc3d58605084617f42fa821d0f1e386c3a286a50f2a38626dfc7a922e1001614b80049b7b0a6c6a94db18d9a16a43be4a478d0e291a6bfc4c91c6d291e264921485371ea43d3829a8d871fcc8c492270d790a6e1b6956882771ea43be877f0b1a0e0409d4005800a0a6c6f0457b8e6239521b9c76f148d04ee2bd86bc81331eac3d484770d8500166e680050532026409d8d3d06e6350a473c04d05ae1c16097878486e70a641b98d450f3635242d58db10f521c121b9c6b104d212bc944413b8132373400282690f521e9c10e879b0f221e5c09d86a52ad20dcc6c38d7f11ce36a426492151126227442187f91b7a16b4338877d07021aac36695191c1936f670d8dad00ba070c6cf4da98f56181421185fd0bea390c71984770e8935fe34386831c8a1cb471e48e7897a017c1348005013237343cd87910f2e04ec3d487a72ad20dcc4738d991c1600c40e1907091cf12f435782691ed904ee3d495e51cce39fc7408e190b5a497c02e877d1cfa1b347288f710e6e397a04ccdcd013236fc6de813b0f3620a63cb8e66827715fc09d879b1c1d04ee84484bd00be1244afb86d5053209a409d84f9241212f40188dc11b46368441492051b4e36b434186c7278a36a209dd089097a57dc02a8e53006237046d1813b05ae48143c28dad1afe1b1c4738da8a11307240e18da29b7b15d420a841f0aee36f2729c4bd2451370601780311ab536fe6e68dbf0aea0a643cb8d529b7f0a643cd8d4881331a9c23a82991b9a1eac30284230bfa17d410e80991a8a1d146d8c7911aa9026604c8db11c9a1cb472a4db18132373435384750f56181421185fd0bea08743a28db10e5a580a6d8c791208502666e68415083e02646d885770aea36f69e08317238936c62fe86a7043a11d42fa87ab0c0a108c3a287912bde39a204cc2691b9a57dc35580051c1a01743c88e530d8e393c6d888eb11de210c3fb82551b860e046c58dbd1c9213440e491dd013235ac08e82d7018a4f1a6dec5ad0ce136c69d784d10f2e57a2453c7892bf215d47164787805e049404a47058d9a1df2002c29904d21ea420d841f07620a6c0028d411c1238a46d9805d0d62229c7178db10e0a387c94988ef1b7a1fdc7108d9f0d9a07043c385a91c4936f6358805d11d623bc42191890fee483424b817f1b3d1c1614c8d41053638a46d8805d0f56181421185fd0bea087423a86a70e8a388492d82991a820a6c7148db104d21ea43d38dbd1c5a1c1411b95689b7b1ac434286de8e0b17f410e84750bea1eac30284230d4e1d1471087051b3600c48c685751c4936c626484bd1c3e388436695f6914f0a640028d411c1201746d9829b1c5209a420a841f23e621243fb88a71b6213442648e251c3e15dcac391c49b631e2471687051b3600c484448a7853600147148e0904d236cc8f9884522be0a646a082d905ae38ac6b288a71c3e36c426895ed1c4936c63418e091b6647cc42188eb119b1ac436f48a7805e1a0c9c648178a16120a002c29b04d2001440b88a71c2636f402e91a9037e21243fb88cd1c7600d404b84c31cb61cdc73a48cd85361e343c98e710aea398a453c7910009205e14d82990f223532002c29b083e106c1d8829904d21ea4002881722e2355240bc4770f5618143d484230bfa17d410e88171c2636c470d805b037e1b343a295f70f0e1a9470585a91c32367c70788cd0fe9205e02e88170d9a39cc6e08fad037e21243fb8d9f1c86229c2688e690aea58326cfc4c921f9205e02e84770f561ea410e95f70cfe1a9440b960d0f0e16a43d485fd0c061dfc2da4817902e1ea46de8e731c7639c40df8787006a025c2d487f51cc623368af9210902f1ea440b8e731c761e1c26385a91cc5205e3d484d10992390c4208e38800b0a6c20f841b07620a6413487a9102e57dc00296152c26)) (q (ReplayFast.packedGroup 6 0x374434386af00d6124401080051b261afc610406580ca04842d34bbd892201ac06548cf8a12048429e470d8f561e9c350870c8d7f011c036813111b202e40f084f2890312046e846ab80ca4922340c3030a4d13c635f80ca8903008400287ab0f52087435586810d36368c340869b0d561a34240803f02a601ac0108005177a361c242829b1126227471191890ff230e46a3804709e247e49298db9119e398261cc05f18792ef60a98daa8d0312040a985f50c064e4c34049d5914645446d646818902008434086ab0d1a120401f806b0922008400287a9043a396c2828c4913b2120c27b8897008e23d412182b9074a500c73746ab8902054c6c3848102a601ac01085f50c061624340821d0bfa1ea430287ab000a008424886a50d5617444ea867f0e321492355c29b0d4a124400287ab0c0a1ea42fe841b083e1aac3b3876d13ba1dbc61c83b3233a1492355c6a50f561e9c355870d85b21c32355ce6d20ea410a340c6af252d120601080050bea180c340917d0b023674355803b0a0e31244ec84810ba2224c62888430eda362c5de86af0ae5362e3d587a9043a1a6c6d04bbd9ce6386c33890dd1c251aae6ce80050d0245f430185f50b0201ac2488021177a36943558505189211fc27b85df22be23b46d68d8b1ae536b635792928d570014355887706d61a8490e82d71ae91aae002917d1b5a2ef46d982df0d5635926d9ce2b0f2e39b26d6c0051cf20b7c6bb4da58d0e1a447384bbd80a2369434d80051f062ef26d2c69b004200143d587a9043a368e2828c4913b23686370867e9b3b01ac6ec4d8b85ae04dc0d948178076205a5dec005277e35d2355c7971ae51a060358da1177a008400285f50c0616246c386a50d561a046d24bbd800a14142838da705be356a355cc490ba2314483a876d1b591a0635786810ae6356a340c0051f05100e3ca840280d701ac2de838500d616f4330c5f50c061602201c79b1c5901ae6c5806b0806125e39b87971c6101ae39a8de100d61a1c3418e3d0e563912035c49711da23ac477915f0fee1aac6f4918908062ef40108005043a1a948be806b0cc2390c70f8d9d0d0213bc6a18d6f80be00c461ec1c3012d1a068c487ab0f52275433f86cf2346382a330c021090a0004924407d800a18142fe85f50c061cbc03e44978d561abc20180210d021b7c035c00522fa1abc2018bbd0042240c7178e1f1b3600fc2428893231201ac3308e1b1b661634034849680d71abc2488021000a106c20f806b1c12125c13a858d1a8219c461e83b0920709f41398dc9000a45f435280210f561ea410e8d6f1aaa34c433086cf1c3634cc33f85d10ba606ec4c24681804238b436f827d04e6354c6b78e1888072ef46f6840312050ea63d486cf07521dfa201c737053617d430185890e6a008400287a910ee0dac0ef921d0d02199435084030efa0ea42c68db51b4638ec6a68e6d1c2600d435e88a122be0b5c241850b1ae536d6277847c9b47355c70e82750275308661086de92072ef42488021000a1ea42fe86031c7239a414d8e671206368c43b86650efa46b43bf490389221ea430185fd12063cb47074dab8bea180c2c4407d9cca3e0c03e4bbd977a362a3bac77511c1362e39a8de0977b1cd439b8bbc9adf13bc09e828a987b011c27791f89843355c13a8e1c977b1d9c2bd829b2c0521de0289086908f1e24355c3851ccd15ee73a87891d010f9e13891a8870b00148be8d8680fb142c6b74021895200841c2917300fa0f9c398961687cf0f9c25b84b11c6d0f9e6a384ab1a8501f601084a922e601f41c28d451c66130c2bd8e46870b378403e80211baa12f469b40e59b56351c25e8e46804301f42548005008e00841f394ef1e0a039472596012bfe11f4038806f1b6e38340368d8b0c0a17f420d841f013a07841c28e2081cb01f400283e71e0a011ca7780e5004201b40378071027a1aac2578de08d5712a430285fd0836107c71d8e0b1b1236d4aff82db070a387a1f3c02100da17f403e860507ce149a072d60101c90f9e254800507ce11f609e80bc87cf008403685fd003e01f43d586050f5208741f386ab1c961a6c23e867e8d570084037807d1b6e01c4706806d1b16027400286050bfa106c20f83851c4207848fb438584220ef4139838507622b845de80fb18421c6c29743e7804206dc19f841b00da17f4037821100e200143d3841f0d5612e42579205077a0ec443b83e7082a107c6dd88471b6921de20a841f1c1e382c423c1dd2b0d0f9e1c282731f5a30f45de88470f2221dca0083e727e624a2902c415083e47dc0f081dd2b0e387a8fbc07d0bea180cb0780bf27651aae3558de09d0717f4302852e8d570084036807d0c0a17f49de447d8d7e14ba010c04700fa12a400280bb0172008423a866b0ce6091409e84a9082a107c355960108fa47dc099ce4b01cb38ec2558e5a804312a40028047017202ec2108605082a107c9028133004248247418f048043181421080050952011c05c92050266008405d807d082a107c10e86ab247a078490780e5236e08fa907c005008e12a4302842101724bb49024133a77204cc0665205800a011c25480b9083e180c10e802b02a24812904c4a9000a011c05c807d0d560c747c9520580fa12a409e91730d571aac9028e4909563962902c4bf095a391a355ce331c6e) (q (ReplayFast.packedGroup 6 0x8743a284d509b2352414d95ef1a9901ae378853100ae57dc0028f930bfa17d4040806b22e60c6c37084f90d920a7eafd87388537015c3538055000a17d430193b480d7015c03586a708ea1ea410e940282a30c6ca04406b80ae01ac26a8531019501ae8b98057800a015c2988d9300d6418c03f866080fb172cade406b80fa364c87e806b00ae00840a88e3b006a1a342828483112e22cc29e8d9321fa01ac02b8123024a36344738d7282a301f40358057004205447058275275e23ac421829b0a1235a44738d891b8638fc3918e448537364c87e806b0102015c2988021000a312427d85bd11fd054602b807d1b2601ac0108f7122be23b49d7815104fa37047044151804201ac03e80571ee2457c47693af25261ab470e87231c2d01f66c990fd08ee01ac02b8021000a1eac3d4821d00fa1c3471e8e6d006a141c6ba804d02a239dc364867f0d4a39e414d8e1504ea017447382d71b1e08fc09180950fea457c2dc87971b4e0dac715429b8e1a364c0a88e77000a01fc8fe41518e1a015c6c981511c2a0014831870f0a6215ea0a8c70d00ae01f471e85071aea364c87e8e6d00d600d4010827520f2239c6c7407d80fa1c3471e407d9b2643f40a8806b006a02046c990fd00ae14c403e84fb22f6224c421870d0536364c035829f1c2a1ac402e825507021dbc4209042853f364c10e8d3f0d4a359214dcd9300d609f43868e2b0536359203ecd9321fa01ac02b8531004200143028c490e1a39b413a8e1520c61b4403f91fd05f23d9a035c07d00d643f46a2829f057238cc34d8057004200143868f831c9a35ac3468505102e225c47a83a50e42393a03ec06b1baa01f421082df0e1a353a16fc06b043a30e416f84770f5208741c284810f2a1e3c73c8e7f177a1b34380448188ee1eac30284230bfa17d410e8e651cce1a843c487451cd10b7e02380570042001420d841f09c6465c24b82df23f217c42838daf19ee37241c88dec85bf00146f282df1abd108603e81518e1a39b203ec07d084237846e88047000a106c20f81510be2125c2404661a3fa15ee17c91f0892f01cc2719197017647e40f083b4890308740a895f51a7d05466f380570a0a372410e87a90f5611dc364867f0d4a008400285f50c06120413981511891120610e87a90f5611dc364867f0d4a01cc02380050cc2138c05d81e11b99108603e84770f561ea410e8d4d1aa21b2433f86a50753354c3c487951aaa394c6a4407d80ae008400286e900fa35346a186830d5a14141d48d2d0ae6052c449889711ea22cc37d88cf1a5e108469e82f920c510866a1846d042e09cc46f8d410e9a36f21d4c0570e1e14c447391f080fb015c387853100fa19941d48073000a18147ac84a7026242421d4c07d0d4a180c2fa815189c6160203ec07d008e001412182d700d6087439d8047000a090c15c85fd08ee08742fa87ab0c0a108c3a2868300e6015c28283a511ee226c0a588a31af200fc3c788471ab6138c91e407d808e015c3748021000a38ec346850500fa090c7c182b9090235ca03ec073008e11dc0028421083e180c10e86a50cc2138c0a88f59005604dc974405780ae3084035807d0e6a392a03ed17100af015c6108d930a2e379a02bcc210752364c6c586ad1ab21a0c01080050f4e015c2bd915f092e01f42de84db1b9a09f46278737114e00d440b93ad0df2306c16b8d7c80fb3564341806b00420874481827d0dbe23ac47788430fee01f472086a51a7e36a41f38e0a80fb1a0c0108035102e4eb46988e670d4a01f2698c021006a09f40e48891272e367c02c8d311aee239c6c84d31800a0874352917d1b0d240e0028e1f1c4a38b4448917d1b35125e61083a9092d15ee35686e90d06008400288ed11f61b7c9d7827d1ac6382202bcd590d0600846a0805711da1b7c3cb87910f36354c4818d4880af350c6ac8683004200148af88171a5a3e0c3cd80568753364c6c586ad1ab21ba43418021000a0ea447688eb22be210c47c829b1b3215ec6a18d53102e16e46968d851a6136660028d63a456418a2bdc29b22be35643418021000a15ec6e18e0b1c32205c2dc8d631b32361616b95e08af71ab46c2827500ba09541c0915f1ab200842bd8dbf1dd6390a1d4c29b08ee356401087ab0c0a108c2fe85f5043a15ec6ce87951b621d1472983a91c1e4ebc02b88fe9b3b354c73f93af075238622bdc29b0daa1cdc2bd4d9380d637526c5c06b1b1604f46c984ef1c9236743cd8e209b3b01ac05f87951ca1364e023870f000a18142fe94949b17001461e40579a92136c02b4d858a3236126c3cd3f1b31359673c87891ca6410a6acc72f0e6e39ea61ec4df231930e671e86a10e771cec6d44c2180d6391c87e8e5b0d7e01ac72390fd1cb611dc3d58605084617f42fa821d0d4a1d1414d9608977b1eac3d395ae8d7f397c3c487951cc2394c72c4481a8da205a035cd9d177a1c846108bbd090201ac24880050c0a17f43408c39187a35644738d6304ea09cc69686bf1ac935666c28d5904ea0b5c697813701dd30f624886050bfa4eda61cc4910c0a17f46b9804d05ae1c142934c21977a374403584910042001430285fd0e1a1c8c3408c211cda384c3468895102d30862fe8605000a12440358bbd0d023744032814b1126457c8c488ed00421ea470e86bd0b1a308492f96029843) (ReplayFast.packedGroup 6 0x180c36984a9204212b481684b11d6e1cec7fa903f0052007c00b80251e3a00ec395874524323f4c05b8f8b1f4a06dc0a1869111a6190ca264691a91e226434847458142180c36981c9095e12c475b813d20411a4688891250d22121a395c50b0e5640e239dc01f002e1cea0e4c0a10c061b4c2548477003e005c808901509921314758901303923fbc39dc1e103a304f405b41c9814211dc30186d3202a13148098dd508ea377c23c81c90ad21e4480d85a503a1072623b86030da6072480a46d38e661cd4815468d897e12ac80946038142180c39985b88c0711dc23a8603200212d480346038956130480a45b988ee11d480784ab20390e861d0847708ea16e476c84b31db516e625f84ad1dc90e8626383a089e30cd421f92ea89cf45249c344d58f3e41fa24bc21904362192240c58f1bae3764386902a82fb18b489740a189ce02842ed84f08143020c05084810e75028604180a10052007c00b8025289a12043a2817d1242020c27392f71546152430144818e8a005c0148025003e020ca26817d1242139c2e886d28143028404184e70ba2176c3128aa28143020c27384f10e76028455185490d19028630e80a10c522702235c0af09e902869c28477034e56e2041c0830e8a0284469817d904644449e8850b274d028605086152b6903462a485ee810702842738615092e1d14273861508ea234446988d52212208c88880872a0e4f4489293a7007e0b7c3a586f1090216e444985bd0bbe17448a78989152628bc041895708ee152426a4083aa0e05549e880cf02a624bc235940d01a227fc3e99423010605f440189d88f3f03644554745814211d43a29002892f190430e84968e8b151c273449788ee11ec32186412506172c3118a93131256544dc44838906125c23a864b0ca237446e7912e8e7718543d6866b0cf611d44b286cf0072453c3b289190b0e43fca84448388ea400a0e8c6730cf61df2050c4e703a2120c0508a9a8e1b193c324912e8143028424186c10ba224842ed86d3a5ee2a8a2f7c47708f218d42f7468d88ee11e430e86270bde2702241c0a10b7a185424186c111a64f922f7c10f0a4d120e05086150bde234c24145ef814214c430a8477090623442e885b9123a2a4ca7c91b489ab44b407a810f259a26e2241c5bd27c907462ed80a189e214c423a847709e61b943468483120a207436a84f501021eb43358029003e005c33d802513c2513426a80a1132602bc4b286cf01d6036401c87530eca3d0a050c3e50da6054ca8381cb03a220ac0b885c512362a8c89293850e9617bc05046d388ee11d423d85870b061d2c2f7879f0f4a1d9c2e285b115451b3e4b2803914751a6e28490088d1b11d4310868d0d36185431f853108ee11d427a86c38b7e172c549898f0a6e02bc4ae46c188721a96411911129a64f4234dc53108ea120449086028d0324d429b89b88c0711e423d91eb0f8e0bf2273c6811512180c4a884e70a6e29fa273c6811512139c30a84770d36190c320861d0c46187c4d98a852596065c2e589848d37139c23a868d91a6120641191110901180e3408a8909ce185423a847b090620bc46986210c8214c434686030b011a3623b912d01ea043c9d889b289ab141c28284d48d03139c278c47508f6185c2788603a90e160a278c47508f6574a273c439002e11d401285bd14fe180c278895101d603649e588231056234c48d93e3274e2a2427386530c9e19246b386619abe44ba273c4751e8a35ec28284e71e8d13c627886030c2e360c2dcc47508f6208c8889507224a054c3a5858889e316f453f84f10c2a2a2431f88d310464e1c2dc46038b7a29fc27884390c2a2a142e78a890c7e234c41193cb270e25442dcc31d13f513c63128a850b9e13c22c7c6531bde139a278c6211511139e32986470c9a37c489744d5a4ee4e9a24bc475201d120e888882308ea1206892941f2a0d0e8623b8475099a12ec85c439b87420e6a211c0712475024608f80908843016409184cf0129100e34486de86db4a64aa042df8d1a205a0a8c151205a407c25a901285370a6c7d0859320350a6e2c8858f1f5107263cb901882a3054481084b92021054626584b3202901ae25588951d11015e298852880431864a1a400582a201ac0108e5900ae57dc0028f050536388c1b68e5f0f2a1e2c0e4429b8f261e6c0e4ce610d82396a010c05722e6015c0e482df000a3c141b6917d2bee008427484e709a60a6c02b84e705be1cdc201429b9b3638a46a08e212bde1b3c70487d504ea0a6a201c79b1ce90b7e0a887371cd50726002805702a2072435388770bea180c2c241c982a2015c0e484e705be41c471442df80ae072427381510806054416f44038f2e100c73342df85be39c20e4c00500ae3c1420a841f06f205ac0a887350842108c002847d02a200840e487371aad072613e8b61039220a2211c7371c6110867388e2905bf1e647314151800a015c7c991730bb6054214fc439100e4e9a035c00500ae38440358de485371fcc8d086c280d714c402b95f700d643f4278406b80ae45cc035829b09d634da14dc00500ae3e4c18d829b0a621bc430285fd0bea0b7c340829e85bf14c402b829b2bee0b7c36380ca870b17f42fa95fa85bf015c14d95f70d4e11d43d4821d28061b4a14dc05722e601ac35384750f56181421185fd0bea)))) (q (q (ReplayFast.packedGroup 6 0x4cac26e89270b7a20d44568205040603d40b894bf2af22a120e4c40b0e1e1a044dc860b09ba16f40e485cb12d51a0620586210e4a1c3c23b84792656249c41a820501ea149c31889fb0b7a072444a440b8c421c943878477003e11e4012840b12ae182c38d87c5124e22b4340811b0a4e18c4abc895c8d031c3c310840b12ae1f1449388ad0c161c949f28a2f08ee007c00b847508f616f427984f50dca02d43e386c288171884392870f08ee11e429b871b143a1f1449289271252217c41a888f28ae1a0431a852701ea28ec2058a68947714dc38d8a1d0e1e18843e28927106a515c3408635145e1c94224820d08ee007c00b84750e420c8427b84f303ae02d2517d5bb0a6e14e453f46918d2226ba512c5070a0a3c7a508c9f5270e29a2041c083151528368018add204527ee30784dc93d71dbc52649e1a6ae43424ecd367270d270606c8f26932f11dc23a854909ed264e050899692cb183c21595da8e1b11d4386900e925f25a49b68a10920b426c469490381c63c9a47fc4430e1254f247bca2f270e27aa473c60f11d1233e0508a7a915718f48ac89ae914f0fa42344899a21250da44ac5cb0b7e263a43bc44d032a41f240bc4770c66065c9bb95b08f4b110c38487b68e63110c95146cfa48a07da2d2c8232a21091e2d28a770856091c00b8029004a007ca26861328ce07da327c16b074116961888a250b4a28ec218824706420c9418d89e112ca283454d948d01ae184c98345a5867e1b3c327847508f605ac4c980a115621e9c30d94070ec216043788e070b4a4f644e045a588f211ec303939f25022954551833507d211142d185a50769091e123899302a6056c51d864f8742193a2c4c43b0e610e8623a847b0ec2186c2c442478742091c53b87a510ee205c2ef8a88902f225423b8475102e0f5c1e58a3b14aa0cd49f8864e912b19cc33580af015a2a244f086e70dba0f847fa48778f4a177c0f086730cd611dc23a8a890ba622541f989e10dce1b74803901509623ada1d0c7a50742078443b83f30bbe2a242e9889594aa19cc23b867b08ea2a8c3c187711d7a4034258901a90ef1e944b283a103c2177c4f086730cd62a24373808d0dba3ada1d0c6cf048e29dc1eb8dcd1b9621dc30d83a1225d21de19f866b0cf62ac43b287531ff5205e7568fed09623fba1d0c6312b322a8a123c1530cd6005c1d0887707e2091c21d833506ea0c6c1908242848f0e8443b83f1156219ac00b867b14761d943a9831b06422834123881713c121de1928965156219ac33d803914761d943a98a3b14aa19cc335801f002e0c4418d8321144a459c506824713c2089c125905c908f0f3c414c24b213920763b691432801205e1ed956a874319cc00f843d0f960c447dd8a2522ce0c9452a8a9b0f4a19cc00b867b004a259407580d90d9e0f142e98aa30f061dc479c8f3f04960e82401c42d25c91e960e88a8903921e923e3c6332b291e964b281530cd619ec23a80390f3f161c39d87648e8b02bc0f5473b88ea11ec2c1c61b0b051cc619a83e906f11cae21694ae8e1b11dc80e86d3095e40fa348d1590c851a3675f826d1fd517fe0b887670b6d12fea7595d8895b14dc320446b852618ea0e4c47708ea1554235417d895a15440be81c90cb912b60e8854b0cba1f2425644bb8c321e9c23c847b097512ce30c84ac82fb074425984bf14c211dc23c817d03da17fc4d9842b08b64d7c442417d8d1a18643d3817c8d1b074425684bf88ee11d42a284f2897707b425d44b383a211dc23a854b09e619743e684ad81422a2a241c449230507460e884bf096612b434686d309051a360e884bf097212b434684750e62401a25fc475095a11dc80044ad83a212b426284bf08ee1b4c80a468d83a211dc23a901d095a403a327c0a11561120e23b8475090642f426590b8890712e425990c287f71864315865483a30fec0e882a5090640b225dc62f0c0d120e24184af08ea4012241c47720250fee23b9013095219cc33586e708ea40b4257900483a311d423b83fb03a2120c3988ee28907432425d84d1098e42f21fdc1d109061cc41fd864e890711d423b8ee287f711dc23a8483095a12e476f43a187f627820e8c3a103a1193e23b84751de5192e23a847b29b1180e06c89fe89073b642628ee883a311dc23a81d11dba3b9c2558eec83a311dc23a81d1096e130c85d41d188ee11d486084b121a9072638f81518c5a4e7209cc47708ea0542050c47708ea028409c8151839207440a88ddb1ba612ac24041d188ee375425784ab0da637820a8c1d1039211e423d848302a21924327860682a311dc34686d302a1120e23c847b0c96194430341d1839211dc80e85b9095a120481b41c9890611dc23a8dd1201e40046e784b30e1a401209cc0a1095211dc23a86030da604e48009003200e12f425c8eaf200a072432188d3222244940e881e10f2e3fb20e8c01f002e07420e4c13908ea11dc80080a10c061b4c80384bd1d5e400c0e4813d0d9d072609c847508ee400405086030da6401c25c9005097a3abc3d6833f0d223e1c0ad81c9132607847f646918052005c0ee816e83930cfc335867b08ea0d443b2900a8273028430186d30952007c0e484b1095a12bc810902d1d6e1cec7fa8691019e04e49e89219104620ac7c588d31236190c89283510d9d1a4605081c9095e) (ReplayFast.packedGroup 6 0x2845af83d716b502861ee83e31851020e6888ce700af5664692401f87a6117200bc58f048e028400f84770c42034409c80570b7a07444d982d11042005c335815321ed015e0e48056802f04e4068858f048e005c2e9816b03a21cec04140578742463c07a8056839304e406880170ece07242e981d106e5072609c801708ee11ec0e443a18272034405080171366174c0e841c9833a24d20bec4272b4504e6068858f048e028400f8017027226cc4de85c72b3256f44d1864f138904e609c918f01ea05f402b858f0b7e091a02bc58f048e18843e18927115a072423b80570c8505f62c7824701a22a142e3893d27ad04e6339867b0efa034400f858f048e072423b847913d61db454285c70272257429c864311a24d7c88486452762515c0b880f5128e544c4ee83e1186d04e63b6858f048e034454285c7127a4d8407a860281a3072423b85470a5203d409c950b0272072423c854705fa163c12380d1127a05462df93d6827311dc0e485470a5203d423c82fd002e217c00f80a1137a27741f095c081a302843b689bc8143005c259801f014210ac3078139002e149446888dd123a223c06886770b4e4d94a81844d032a0ef43b3907d147d04e62de81d103da007c21580a10b7e04e43d3861b0c961cec897876102a618cc51a85a521ed04e600b847708f62aac3e3808281a307b43d3861b293100a64478025885652ca00fc01f002e0094057847708ea152444a4025803e072401280d1048d0096012801714c207442e98a6f0eda183c2de93d6803f00a400f82468053005c012817d0bc204e4530401f804a253c00b860f0c42007c32088d1123a00a44d6881714de491c7bd8a4480530094310860f003e1904468891d2212072423b8479276203d4297863125ee29ba00fc0250a6e29a200bc017048e05f42408017048e07240a840178c1e007c01280170bfe234c4119359005216e44c085a721ee0e844a845b9804a26bc2dc89f52b7e28b2014c025002e02844c985b914f5005e2de80170b96264a00bc029002e1cec325876102dd17fe3078525839211dc23c8524803f009400f894f1262178e2e585b987c6169e30785a68a4b18fc321861d0a621492146c42705190b46884891d0c8a17fc3e1428d87aa11620a8c53102a1007e00f8025051a091c1688a61130a172c1f18a7f0c16169e61b93e485a30b442dc870c85a3007c14681d10bc600943e882d10f02169a168c1c908ee11e429882d08b4f186c23b847908ea1b4c6ef8fae851b0724068c55702a1007e00f8555039211dc0988528803f007c23b847512ae0344807901d1d7e00d402f81c9209212a408e847708ea155427b902b0d6a169c1cf827104ee3c9c2828feb1fae0a3482240d1803e233c4ab80d112a1255e08e847708ea3fb47f78ead1ffe00d402f855509ee3fc43938ff70a0a0e7a4a8c951004a0f8c1ee8a2c92a300944c083d712f1233e0e4855302a1007e01281c912a2101c2aa801f02a203460648246803f15540e4847905fa00944a884070aaa11d423b80d1077a04740e486730052007c0d681510c060444123826301e6403c80e902b1d4a233c30785a708c125461518996928f18c450f4941a95a543a49ec58f0c1e091a47bc445127922ae2e586908f3f3fa482382eb1ec1009618d80248c07072423b8602895b188425646818b964dea235c46b25dd19de9778a588c07153c29440258b1e091c3078025128219dc29889470f3e180c32088d310464d6434046038b1e091c33b85311282180c012860f128e1e7c31e88d310464d644b988ab285e23da4a3c621048d0e860a983a08c07163c12389410cee14c430149418a9e19da49ec3e920f924d631885ba925f0b3c136827b21551a363468fd6829f053c212479f927a27644ab466b8cd619ec23a879e804b0c942c782470cee14c401286038c4224ba012c325126a52441908029003e005c012843d06221f2c7d98fbb128224e43018f2692832504a8089469273035c7934935864a524419089c91272035c0508f270f962792497c60f01424d9c49748958bbe13d242fc47708ea1b9405984f68f7f172c31f46c38c424daa340c5cb12e5180e301893c8cef0c9423b81c90a5211e429286350cee19cc335867b06223dba2c7c17d0b1e07240a8464da28a4bf2323c62f0bdf113410644b38bde091a0e4c1c9048e12cc25dc7cf262512ce0e482470966182425d861525f22a7a25dc61309670724123817d002e00942598a69097603ac4a780d90c8e14d42ed8a608bdf17740be44bb896612ec4d681c9048e155c2f78a1125a6233a2f7c1c9048e208488493b101ea11dc23c91988977072412385570bdd12ce25d81c9048e155c3268681027212cc8f046818392091c2ed817c8c9b0724123817d0f9204e405085db151512ee0e482470d021934215817d014204e44b48951097617842ea8935126251844ae464d8392091c0be870f0c9a175c2f086c3027229fa361c42b0a6a4f2c54288210c4a4b52326c1c9048e10ac0be870f0c9a262429a93cb130a20842ea891d0f7e263a326c66101421932330c3e308c119360e4824701b22a7c06b92d313fd191e0be8f190c9a191c6ae866083930724340c7250e4640aa205c10d25510726392840b0bde1c3c0e4868114fe07442de89fa8d03072431087250e1e11dc30585331366)) (q (ReplayFast.packedGroup 6 0x22563b08fb490bf1dbc591484180722cd2416c03915d5205e41081f48f53006400780ea829f112431794b5217e4ffc0f687a7087a48043e68469243e053a3c0d3a504051dd60b591128ebf0cd41f683788e77184c06c84608e1b20cc1644705a8c650da380c10f251d0436227810d04111bfe38785288dd71be435f440f8a6e103a369d4bf0a5205c438791ec8d9f02dc75645c18b8205ec16546cba23a4bda363c623286d1afe21692dd08b51af624c8fca8d7310ac36746b582a6208ca83469d8aba47aa33fc4272a6519ee1de845c8cef0e9ca1446738152027c01540c5896a14ec8c89248802f031402580168cd7510c9ac464f82b60f54a1d409180b200bc048464ba0523d840918ebc8c7b049c87c81f88bff243c48c910921fe533410245fd8c5649e22fac623105a18f22dcc6cb05f60e6c13045a98d0e1ab42858fc6802f005c88b458f802e4692158c017056115ee00b95a482db005c0b644b3802e566a0cfc017033d064e00b819288f3005ca86441f802e4b2220dc0172805105600b94b08753005c8e14141802e05021d0c0170e010e1e00b937e82d3005c0b44385802e1bfa1a8c0170ebd0b7600b916a84a3005c7ed413b802e19fa015c017005504ce16e870481cb12d494586aa80db0a1c7cb4067853230f2000cdf100020ea4259858f00ce1cdc23c86d5000a181420a85fd0836107c03680e50b5e3b142d583b30d9214ac47e82a70af615dc1ba857506a2309c1c38c2d099e1ddc73040e580da106c20f83b1108203942ba81331cc21304721413382661304b0341338aea5812072c06d0836107c1d888412bd501b620f80e50daa04cc2ba8049083609441d895eb0ce201b409d8781064a174c05e425183ae0942036d1e90ce1019e2c784b307521b540008df1000a01b4153806702770c843c0406788f200143298dd91b9237146e686890f2237b48cb8dd5278a019c09d406d80da00041d4858f08f217f420d841f1b92373488a83a11782249c3148835040605c41c243a180020ea42c7847900da17f420d8dc91b9a44541d09401178101b600083a90b1e11e425985bd0daa00143d3806d054e313c2d48c4d0c1a37246e683a127ad16a600083a90b1e11e436a800500da0a9c07a84b30836372469b8dcd0742463c6f68bc106da2d843cb81c31bd215e46ca45a58c1a55da036c06d010203d400083a90b1e11e42598005082a1e9c20f813124320dd42d28dc51b9a36541a68ce319a618543cb94148b4b001420f841506ea1e9c6e28dcd1b2a0d346718c2b16220c547518c6c8b1f16a400084b30b4a106c20f85b900e20a4494d858f1d06075c40f45b9800217d42dc8df1075212cc2ff83510c963db4af5464b800a107c20a837503c636bc5c58d37037236522ffc005083e10541ba85a50daa1ea43d387370eca15d434e91db0bfd180e2bc83768bff00146ea8dc51a6e37446ec8de5006627522fbc071052248f22fac001075212cc2bc90888b7316a46f88001075212cc2d286d50b721cdc07245b98836107c03882910b1e075c92e847d026516a600084b30b4a0bec17c8e828b4b107c48f85a908361b4476283b522c60c3471a458f83120ed412f4479800a163c23c8df48b1f001413c82731be512ce1d480011bba1e6c6e6447984f209bc70443879aaa001469c8d410836107c69e83b304d60e1a1a8c00508f237d46ff83511b2d11e6488834f06a6366a1c2c3b1186909460379269017503b6148905280f3017460e40678d8e379a000cdf10e6e37c400283a900021a243418250800300046f884b3070a0ea403c80671b9201741c0800501da233447688eb11de20ec8c487f708ce163c23c8e008b1f01740028dbf0ce2163435e8df908f300cc119916f012d03b625983a9000201e43b7806680f3001413a827b1be5019e00083a9070a37c42598723000a01e46fe8e170d620174033407980020ea41c28df1000a1ab4076805d04aa01e442188eb275e09463968dfa81db12cc6e440798d5a019e12a884311d6100a000c01708f20ea41c28df109661c8c1de80051a8e34f46a88d3908ce085c358868904de100c9e288ed11d635148af883b108614bc69780790b1e033c062812f01da001c000806704660214699842f0b5e35542d2825105ce16e417191b9034e1cb42538d4f0cea3a2435c804f1a8516e6676871108ae2384442874110f116962178007042e0cac3ba86eb0dd246ea076c0051a7209bc358840311da20ec2c7812f018a23ac4218255070236fc6aa91f31a66119c2fe85f50f02195c0ec85ab080a0c5c076458f800a34e469682310e5a353a23cc3a9070a37c425987230c0a17f423c852a8a5f0bac031919288f3001420a85fd083601b423c813108ce0a846d7820d1b92371403392610d1209bc171919288f304c493743a988f237821c2c4791bc237c41d4846707090ea6391852f075215d42bdc57b099e13046a1457b9afe351a1d4c0e50752133c35f452f8c0a17f4933852a8a4b04dc16d44b39be21c8c2594133ac0204ca259c28f019615ec83144818c2a11820bac1750dbd11ee949929511d911e63998df088ef0a8423e44758cca1df21d0c41b083e1d9c1d9918686e710ac30782d1a8ce07e2163c55d0b9e1602123d51722f107463d387cb0bee10920e4c4a124ad04e621c80e32621034611382c68143) (q (ReplayFast.packedGroup 6 0x221c539838314a11b2e4708a0913fa27c429b90fb29250f9e110821d08861c2417040eba69604743d380150442088c011843d07ce0c44aa5831b01d623841908d5d1e021094365845f09ca277c4e587eb133126ce10f821d1e1e3c447808f1d1e420bac13789ca935b10acaea47eb8a6e1faa4d1c0d713d9267e4fe8a65132f183c8804995a95627c24c9c4312795263e4ef89d1138e275c214860b1e7925e61e589ce8c9f10ac32743e783da1e9c1f347eb8d8e03ec3f5493d83b2101249ac21f043a3f947e8826f207524c6215861303ed009e9478675003a009c09f8529126206c405784a69263005400e8197093202ea496c3e12235242e1d98aac86a710e430695d506a6505241fc21f0442088c6e38feb1b92466a3aac4671fd51d3e21c845b110e208c9e891110c1a280c30f8f4f29a627f233dc3f7127917fe3aa874f0cc50eee1e38458860b0ecc51b830514520ec601292f111090c161d98a37147a17fc10f82230cf6113441f8305032a0eec3b389310762221448e9364907f0ecc51b807d147919ee1d98a37147a17fc307867b076628dc51e85ff107e188c307892d0856084c4bc84612baa475c49a81430b960184485467b8f1a1e649eb45ff8c1e24b42158213290a5644487891912364424456888f2af252cc5188a290762267c311896b040a191403081430bfd0ec610f8223089a069c33d83b08663113419843b393120eca4abc74b12ad26262a591e8930f117435c891111090ede30a842b08b60edca0a477d8bba4702365ca1b136a03ec4aa46b58446087491b43b78e96221c35a837a86ef53f41bb43b3930e19f433a877d043e088c36583bd07ae0edc1d9817106e21044226893d133e28c497b910728d524f6111821d28ed1b2e49e86cb154d24f621584530446087430a86cb12e21ae43a5875302a628c41bd837d07da10fc50193f91279261e2158223043a261c22e8885110e2474411911125ee2a9c4b8950727a244dc3a5815314620df421f8a8f01c6280a4c3c3cb14ae29244c2c76d268d260610f821d069d25e6311878092ef183421683d7100e453a4b9d1572af125c6893845892d7188c2e589698c1a18fa4abc1532225254631087c4929f035c0f949118bca49fa475c60d28292336307937a907f1d4c4cf46c58ede295a349c5510bb61972270c4c11f8d12164b3875312850f9e224843d22790dc610f801d004e088c0d691c903610d3eaef948b1fc209b47e6434d82e246c2153c21f043a3f5c7f5826f0e6a40fa0e9c777072d071e31685450ca90506432935480d7047400a802311c201ac0a081c703a603a478982a50f2e3c720f5c6c528ad074e0a0806b023a087c11181d3076246fc226954b0699074e10e806b043e050415381c704d2238400e8381129e3c3c7888f131d0a1a4c1a78033046620e441f88430fee48341f38f171e4a13842d78f1b09524e5a0e3c14100d6238447581c7089a112c08e954b0822074c2bc811d043e005410e802303d6005401180e91e26244478d434d823a087c00a821d004607ae153873501d23a420e9c11d2a960054111821d00460dd40748f0f1e263c04784834d1199071e475814100d609a4470811d043e0054111821d00460e041d983b101d23c3c7888f13038e15e42ba8f091e2a3c3434a8fc5107220fc421889b241a121478b84a90b5d071e470811d002a008c47580e91aba08846af806b0282088c10f83b1084a3c4c788821d1e1e3c6c0e98f09069a071c1b881eb12231e6c1528f1c86e325dc4b887611eba26520e9c3710afe474c78a81d300821a5474284c7232a4852475c11d002a008c47080e91e4523364cf80fb1429050608e801500460e04470806b07d60fcc0748140860b25dc3a989948283087c788821d1e1e09a400a802702de3c2401e814106a63c8c15182a11e3a3a14358805d04aa2114424915f0fee291c3ea8f150aea3c6a0a0c21f1e220874787826905460a8478e8e850d121ac402e941c80d7238408e821f002a007410e802300d6271c0a083bd01d23c3c788826d11d63a144cd83050169050646689c680d7238411082231222253c6af8d5d00d627442228425087a10ec4a8406b91c201ac4a78f131aba357c488811d0cea19b433e822308a60c9c225814112ae1104a2789e292bb221c8bc495787ae2732488c06b11c20474466c015004603a427240f981f21ccc7ff44e5843e08747878f1104d63c4a035c8e1023a087c00a801d043a253c7878f11119a09bc1368f1d1d0a139478587350e523c5c78a8f1900d63c7a466c8e1129e35746af8911077a19d4336867d0446272c2258141119a10f44e88f270cd61f2430789de919b24444e5844b11c2253c6af83bd12ae0fa446689d092af23844a78951939a278c336867d0eca1d4c791494f823a005401180e89223238408e801500460b8c0748d5f1aba24441934947823e3afa49ec987151e4fb45324935a21a1172498c6750cfa1df2488c44511fb118c89e4305823a087c11083ed07e227a419389f10896109c22a8305110923ae22693770cea087c33e822311d606543be83ba91d707b4134811d002a007405a8971011234dc89e846328a1238606b80d913f9233e06b89c6919b008c00e8015023a03a410f821d1e263c3c7888d5d07d60fb489e80b508823a1413689e3288a271a1cbc32b072d) (ReplayFast.packedGroup 6 0x40f412982731ffa02fc82585250181094e0de8fd504a609569e4904284a706f47ea8a19207a1ac4002900d0d0e1b7c476915f05be3c94129901b053204dc7ac4253800a403450c9291207906f650c903d0d620014806826f037a23b4949423584ca411a0ded15f000a124a05cd29b208d00160028a1920790016002857f209602e4060c795206902e62bb8005807a00147fe8a190f2e40f2002ca19207a001402ac6af046a406a002c03d143240f47c78deb1bda02e47f4828f037a3af406080311faa01543539069000a0a247c18243203601dc03d8f25059a12f47b08fa90b72047c0dc8a1c818302e47f48255143240f401e828f037a3af413d8f8f0182094c409425581723fa4147803d037a3af450c903d04f63e3c20188ed04a720ec12a41bd809213ac0f09052818312a414784bd203649442f8891f244a3ea205cc0b91faa286481e826f01821a247c781bd20964c9441d88ed0dbd06f62ba803c818302e47ea803d143240f40de8ebd00920a8406041bd943240f4137824900ba12f4267901b2052145c14d8839108606f4129429b942a00f212ad3250aea412a0dec5190f3d02e625280b8818312a40f080bb08fa01cc81484b5203502e601e8a19207a02e413a8ebd09d645ca05cc0550d4e0a5c1218deb048a26e422f8f831e4a424c825803d143240f47c780b91d7a13ac18e82da81731a1405c88f123b902e60db81b9080a0e8c7d4403d943240f481a81bd1ffa030450c903d0172406c0de8ffd046a40d401e8ebd1f1e00c4344827b05363fa402e87d510c21fd43f981711076210c0f2823304aa0cfc1c0840108ce413a14dca19207a00f475e827b0d1202e480d81bd1ffa08d47c79035038a13440189251051e3ea40f28b6120c6016c26982f90c96422a11ac6b10d5a3fa4823807f051e47f20deca1909be40f205ccf8f206a00f475e8a19207a134402f80b91ffa09f444f8d6e8173286481e8f8f206a00f475e80b901833f5402a9093143d02e61de805f0d5e12440e284d100621a2413d80970fea1fcc827883b2312119c11993990afa0cfc14d88611fd20a3c1d383fe807b40d450c903d1f1e01244ff8fd50d1202e425c901b0d5e1e6c7fe904f05421a8c23388a1114a22a441d8413109606f401e8fa903aa492c2028fe9070209bc906403d807a08540a180690b2249047b48381018210141ff80af067e08d415c80d301d23c920ded03513fe3f5405c84b92036286481e879b1ffa0a8435188a508262284405904f08ce3e3c01e80491f623ea414d85b7028601a40de92411a12312c0af826f07291a8e50c903d0d5e01242be8fa91f623dac274813109b340a43558f60897340d450c903d009213643ca904b0d46123a05cc049143240f425484b90996406c8148073027a280c05c49ff943240f481a89ff017e287e3ca904a943b41548234a198e66413a50ac5751f1e4c9482547978aea1e5c82548a38a463d8229dc5172051138628b9046892737dc806436f8d5a09a4260929311da457c34384e1210600d47ea82991d790d8613484930a76412c9c4922f06de0d847fe8ec1102309f475e453b8d5a1a1c236874d1192085c6b18fe8892745f490e904b06d61e5c7fe447f8a0a1ab4260868708fe1ba44498897231223d445984930df614ec30681508a834a6c8238ffd052209e47ea80472792410c26f84eb09de403481485050f2e412c8be8fb706de0d847c78ec1007e0ae4451915b0d05137e3cd903481ef01c4023828880834034343846d206a09a436a84a91bd637b43cd8795209e3ff482580bf1faa0854020826f1fd228647b08a1509be45742f8907b20523ea41c0836900c206dc0ed8f8f1bee24240a18893112e22742df87e3102222cc07b8540942b1b5450a4a19a4da1b4450ac73709e5284639b904e94070a844ffc79b1ff927ee00b8f8e8a1f1be428746fd87e219c20d8c013001e06c21c4c143071206ec0c6468f8a121a3c11894330df927d6310911893db10ac2f449eb8c4a4e021cac427072922562f992bc80db174c44a4005800a01b209cc613027127a631092d093cb07b48954487807e121a0dfc27d037d1a0e34183a48bfb185c97d44238b9e17f2163c617058d0a5614a84228d5712d435549dd8d2a575a4eac0051c090d262178348868310d41a049cd878a49c2126c217049927263189534872b0efc1ca49c5886244a220fc631083d0ac620d82b085a7001416949bd886e50124dcc00528590a260028288936b001476a423987f208e24cfc55d0ba21af20bec5c702f92656941898faa562342288c5110c7d23a62e585a4826b087c7f5821d1fae0bac7b1831d064604c409781351d7e3c9c815826d00ba4e8c4e3903f05821ca482248e18c2611823f5c3bf065655721c1d1391fd10afe215862312ca116c090910c81d703ac9a5811d002a008c15f830901d20e0c470830d0fd614dc1b98a648fd70874787821f1e223c644c787351a011b2e3098537292618849b34383823a005401180e9043a00e451b8a0901ae3c3c186822713bd0afe08e824f01d64d2c1f3838300d623843f582bf14e600e45048a51146e0efc9fc42bf843e3c4410e8f0f0a6e182c4ca8f190e4a1cbc7908f1f05d60afc79e8a1887070f9c03580eb26961b2c3f583832ade28623f5c99f152d0e0e3098435270e23a441190ff0a6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e03280b9127e0c2418689371276252c4b383e108ba221c88880968173252c171806512ce10b422d88871046444405c83272a0e44940a9874b0d6a121205cc31700ca259c216845b110e444449d8097a5fa255204ac21f043a3f3c7f18f5f04de0bac81c8721208101fe30686be80cb03ac0328321062e24ec075894b2ade2552038d109123a51ac971940080cf15742e785b480cb01c403380eb126e087c00a801d043a019405a84be80e3019c0758937002a008c18d893b01d2255407184e480cf08841118067087a117c0e84067a696019a034c34f0e661a32033c0eb12960ef407589610c1e10ac22e8887104607e406783e712764e1c4aa406581d6252c0758937043a087c075822327e2250c1e980f880b3172c8eb40559ec6251c793404d9f26352a023cf5d181501062ea91e680771db497b85c50f4500d60a180610fa5006603080c30fb50016002900d143240f400c84a9095e130426484c5203640a475e9035006a03040338382806b286481e8005201a00642648ebd098240a4257901b006a019c7ea4035806a3ff400c84a9000a403450c903d098240a4257901b042a131481a84c91d7a00ec0eb81dd1f523e3c8ba883910863ee40608fe8807700d47fe8019095200148068a19207a130481484af203608542648ebd00e6131481a80c1027a3fa490c80b71f1e004c8ba883910863ee47d485ab0a32473201aca19207a0014806801909923af42609029098a40d425481e108ed0066002900d143240f40208ebd009a40a400c87f522be3dc40a6401980aa3ff450c8005008200ec02684f72052403475e8035003240f43438421037e3d847d4805900ba3fa410f86d105f24d140238287208e3f54356836f0a0e1b7c79288ed002e20ec8ba8f8e80b3286401d80050082013427b84fb1d7a01547fe900d207a06fc7d485ab006a006481484211ec2025c3c381b703863c941b889fa80ab286401d80050082013427b9029201a3af401a8019207a01540de805911da23bc8af87f71ee2052c04a90431e4a02fc32540599432001402a900d00324a4c81e404d80823af4002900d143240f473e80411d7a006401d8a19207a0014806804d09b6146424c849d206a3d8402c91bd1b3e3e3c0db81c124ea3ea2026c005201a010475e8a19207a406c02f92491caa2282023c0591145010600c8005201a286481e86870082410c50890290a0a05d450c903d0d621ab405c8fe88083010438e90468083001480693c91faa006450c903d0d0e1ab423d40198032410c02380411d79011e0238fe904d2286481e8deb1bda09f413d8ffd02663f52020c0192086011c7f4803b04d2286481e8005201a01c40268fd504f23ff402084e309de078480d902911b63c941ce806511263d848c482f9249219dc0348fa8809b006412a4047943240f413a826f1d7a4f247ea401984d200ec002900d143240f434380191fd209d413782731d7a3f547fe8041008e078427184ef11b2406c8148f610a0a1aac03288a11e4a457c16b91d9090e0dac7c74019807600148068a19207a00647ea827b1d7a010494d84e309de411c80d847f2051006601d807f04d200148068a19207a1a1c6f5801923fa411c35686e901ee0a2475e804d1e4a0b7c2858893112e226c8c488f911ea0e9437d82b906c203b203fca19207a3ff42a08810803309a450c903d000a40346f58ded0032003c03b807100fe3d8475e901b04fa3ff4834824105ae0b3479285b9046a0b7a120d069047e090c1af86650cce45a413082b7073504ce35082d9277e0904008800f06ca0d7c48091690cde0adc1cd825e817f00148068a19207a04cc02592971f1d00ee01d8ebd000a403450c903d1caa02fa10aca19207a1ab427040bf80763af450c903d000a403445088fb017e09a413e827504f61b5c7fe8fe91faa03b46f58ded20c641ec17182fb05aa0d9482393190e2a1ba482141bd80ba016c7f492511f5103b624a901a80ab286402a903c817f23b43fa8005201a286481e86870dbe1abc356901b208e0014806803b1d7a00d450c903d0a463d84210853a807703b450c903d017e3fa4002900d25363e748238f25007616a40a6d0430e5a413a076c0ed203602fc7f48a19207a00148068269037a3f5413c8ffd1f3a3c9410a903503c2499c23e814c842b02fc7f48a19207a06f47ea82791ffa0a547c7929b208e03b480d86af000a40344488893231215f49108fa91ec2075440f41bd81da406c05f8fe90516011c002900d1f3a238c09e8f25029b3d84032902881db02fc7f4891f0b1a1b44a618071043e00148068a19207a1a1c1488f9d24da17c48318f61070204540609035029a3e3c448889d0fca03b40238fd522ea3ff48ae8fa900c22422076c071043e03b4015819d06764cfa0a6c0450b1600ac0a685b481833e741489063022a0bdc17185f107021b449368f61123e1634038821f143240f42fb85ab1f1e3ea40a1806101823ff471a81bb067606340158813008e20ec8ba8fd481833e7479280c3000a403401d846d1bd603dc16d8fd5023a08543ed40bf943240f40de8fd5008e094c13482731ffa02fc8258265203601cc05d81e101810996002900d037a3f5450c903d04a64f2482182651e4a0b7c449918904d2011c1398ffd1f623ea4358857d206a0b6c933813d09b109960de8fd51432) (ReplayFast.packedGroup 6 0x52fc2b185650e3e5594109848d03a10d46216833b87c6446a182c42d0d72255c4b842fb849e22f42cc42f78aa60bda17cc82320fd0bde31791d085bf11cc237876d0b410b7645c850c85b311cc23787770b410b5e23984710bda20dc10142d58932243417e42cf885a1162090c47308e217b441b882b040a04840fc42cd8a0200aa158c4990da50a9e30b85db2b89090e121915512464bda14dc47308de05ec2cc42958c664b2a145c03916850a262e58e94850f2fdc0ff427b8c8620249bc4141855610a40a04273a1623bec13890aa84cb562c6944261846a09568ac899284a718442564251a4fa36041cb424f88e211cc43e42438bce17943b6859681730f2c1e883c51711008e01180b8848310b4ade860d08b21e4c3cc926526c908d630584ac802f21046704015802a005a119c0150ce5026600a8098844700541584221802a15ea10fc0150965067e00a819e832700540c9421d802a11e210ac015083d084e00a841a83ff005420a41d1802a0ea20e1c0150741070600a838682d300540b441bf802a0e120dec01506a105d600a82dc829b0054128413b802a04ea015c0150055052e113930c826b154432e413381f63c0207cc771000903de31786190aae473a074d05b01d242a41368ef881d309ec1378ed0817f089c1ae40b9944a3c5204ac0e328f64e1a032cf41215e14248594027a1a2278487284c91de1008e5068a250d350076866909f20de09b476b40158046007418e801501e2009c0328f26804f007418e8313004e279c0718a1a804f0194013801d043e08747f58fd7026a09bc8248721207d01960138065003a153c192831d06460c4c10f821d0e461cb439980b9026e26cc49a9449288e02fc074809505d614247e082c113f903a64f3956f143502fe4f880e314c902e63998981004f0074192831d0646271c4e884290172009c44284572a5225e2013c0b90c6a0074191831313960c744e382ab064a274421480650a9e247401380bf139e135c923870f13b614a429584992ae6275c44a89d312da277c2e483c90c16577205fc0b92a520072013c0b9003a0c8c19289d10626272c18e89c700ca153c39189d7017e278c97e86f9122e21549a99529019e009a05fc7c913be4bdc97789db2552273a05cc0bf0172221205fc01d06460c944e8831d28f2271a05cc01d01721ccc19189990626272c18e89c705560c944e884292212247443c86290f8a1c44a0087410d6624ac10f8213043a02fca35838f01fe0bac07e81471f823f8434488c9118a1f7c11587dc817300741918999064a274418989cb063a271c09a9479110a247499540658172007408780f5063a0c8c03289c7133202fea73947881730074192832300ca274204bc43700d74bf437c928480d324bc167905f04ea4252032c01d0262087c10e8068807b185c2a885db0ca9007600e831b0622025c03286790cea19b410f80150cfa008c05c8f6f01ee01ac074803d017e268ca1e93ba817f357405f845f09c900f6035821f1336267401e89a481ef0c6c190831113c6272c4cc89c7055610dc07d806b03fe273a05cc01d06360c8404b86750cfa01ac05c89cf0efe03b63b780048173025c00e831b00d611240f68311043e005401180e9017e268c9dd824b1b9244f423194de807b035c1258f10803b007401e80f7012e02e44e882a7205614dc53240b981ee007404b831713e2005401180b8803b03b401e860d01ee019410e842d1fae0074a0a83532baa1d2c18281530d6902d629b8f3c803b00f407680f7012e03e4193821f002a007410e802301d23c9c15f88cf01ae266c346874f089e4dc405a40f9812e03dc10e803d01da3f5c10f8feb00ca0d4c18280f9077a0eda07cc26908ba3ffc44682a1054622b475f903f00661ac43448233107623b420185392b6500f607b803d012e29cc07c8a09007201ac51b8a51077e0cac9f588870266277c1869553144104ce10e956081f300f453980f701da025c18b8039146e10b44ef83d308aa221c8888823043a27147eb40f7807a01943e840ed812e019401e8aad01f203dc076902a81ef025c03282a713c60c5c03580f681f32ab453c87370e5a1c8c399821f043a03b47ee90231f924094a2489e3061a0c5c5138a0f05d60b043f6947881db14dc54e403d80ca00f40768a7881ef19d433e877f0d8a0012076c637121501063b68004807b01941d9803d12fa025c30b80ed01ee154402091ab14d64a044d440f792fa005400e80b714ba022c2e68eb481db185c4be80970cea005400e85db0b9e02dc52e84a701163ac48f1854b0e663acc25a8eb6807b03b403283b3007a10e4892891921fe01941d980972796299201ec74b0cea19f410e945902d61dd42ee83ed0b0e29ac52087830ee200f2076c0650766025c336867d00ca1d945158753049e299406c8f2281d7185c317933b0bba1cdc32b40c182e2504a05fcd5f11fa139205cc0e91271025e032809706420c6c49b893b017202fc4a18227128619b433e821d0eca12141ed906a817f02e404b8321126e087c00a801d043a10ec05f87330cf602d474b40bf812e10ec05c8321126e0c4449f8469088a2514125883e8173025c18d8015004603a449d8321126e0c4449f821f08be118c23380b9044e250c1f48945049602fc70e913c817f381c1608d60817308744ea8e032279)) (q (ReplayFast.packedGroup 6 0x5c447b40e78de2501c5a086f906362be2005d2a52481002641088d1121e4f44a698640800f090c307800b0012001c23984710c424df41278465124220bc469864101ce0b640db836105f64cac1ce93b128d650040b8876706e24bbc525818d088a0fc4a2083b5102a28cc19487ff0862220409082e902050dc6239847104864df449082fb28021d9c417946b02e24cac310860f11a619049d880f50e1e14c423283658b7a11da17dc3610c360b6407382430c1e11cc238862108ca16f4127882b26fa234c49082fb27fa01b44d085c725de4e2c4d889a702a60fc43a289b7046a24ca17dc0e704861884307847308e24df446986412af226ec17d8a9086c30b6407382430c42183c239847126fa234c320846510fe2464127882b06ca0d849fe846d08724f44a69957915210d9612186210c1e11cc238937d11a6190429884650b7a21fc48c882f12424cac9d8946b28021c3c07a81710ece11dc16f846c86c3090c310860f08e611c49be88d30c8221fc48c824f1056270c21c93d129a626da16fc78b22490b6616f82430c1e11cc238862108ca171c4c1937d11a655e416c898c85bf090c310860f08e611c42e5846485b3190429885bd0841039e12186210c1e11cc238846501ce0b642e5897e81cf039c16c82430c42183c239847126fa234c320853108ca16f4417892113564cac1ce93b128d650043878a6d01ea05c43b3847681cf039ca9482430c42183c239847126fa234c320841f05b3090c310860f08e611c49be8465110e248416f40e781ce090c310860f08e611c49be8465110e248416c82df88564d943c9845885b3090c310860f08e611c49be88d30c8214c423285bd1242290c4a683710a7229b416a8a5e81cf090c310860f08e611c49be88d30c8214c4127882b124218d4380810f0f8a1c3c29585010326028c9ef80cf01ce436c93d89f2849f090c307847308e218842f6424384862a64121824f14ea0b644c882df155e139c33f8a0b147200e418e896285bf184c121824f14ea0b644c882df1046221c1b08a0b01c619821b0c243049e29d416c89912b7e0a3451c42df8c26090c16c899124fa4e1c20a42dd8aba556a16cc243049e29d416c86290c4a26fc550957312c652ac54c42d984860b64121824f14ea10ac1b242d7a23a1f0a127c24305b2090c1278a5308e211cc16b899105ba4ff44df86290909093e12182d713220b741278361121e174c1f893c302d628e489b8aaf087a1f2c7dd42dd849e0b741218aa105ae26441db82df0b7a170c0b88a87015e07a41f8837114a50b7612182d885af090c16c8243049e4f644df862908e611c41b0887f05ae2084493817102f249f452982dd1471093e1218963049e0b663098a98849f090c2468aa108e211cc24388b7104211f44c8824f117a124c4df8243089218d4106912102e20b64529449388e211cc1218487116e20849ac8a0b0bda20dca2b830714451236121847108e6121c45b882108fa26442f6883727fa26fca2b935914460c1c505447d848600e423e4487848618743148625137e2a849fe855d132200e451c927d02b6209404383dd29ae2a1c2e8849923d64b2c3b38171034e0944529436184860d849ec89be890b1dbc43f94ec88ff158c3a4447da4fa28e223dc78b0f5d0d86239847106c111e689887ea88ef17ec848446f89463f2a236c5bf15510e762398471249a0e7222fc78b0f85108649082d58f861f143b3870f05a9107e4a6853714cd0bee29b82fa88371d2c2c4418f8ba6063a20aca392b7e282a1f3c80725f90426084810500550ece084936e8753113479443998c1a25cc8a7429b8eda0a6a153c24b07310a6e1ee87a084870ea42378243054e0a6c53e42438b86090c1db43a985360ea217dd3d912b50b7636c88f68537184c14d83b307ce105417d831905b90bee309829b0c2e18bc17d87cf0cb1105623984710c4a21f46c143e793120a9c50283e713f10a6e4c4829b054e297c53683e78b860eda1d9c0e30c26262423683e7076618bc85f835d02e20b7c55491c10a62143a16fc47308e2189445f82de87670f9c309847308e2105431283b2882b4b6c16e43e78c26262423984710b7a0bec1db89bb0c520ece1d985ec876f11cc23784710c4a1db446342dd93120a9c54189bb05ba256a17dc5bd0c26262415390bf02e20bec54193d90bba256c0a78535076e2aa217dc62505f50b7629a86290c260b721dbc46d08e2135216ec46d08e611c406c82dc876720ac9c343a78ece019a1aec6190f9a196217dc47308de0bea14dc3a705360d741d4c98915210e9e153829b14f90e8e88888232a0e255c89243a18f9203ca033c62b00cd0e7616b839b8b2650021cbc0010c0d0c1630a8304872b123c163429b8a960a6c32f435d8b860d721c3d373032e15743ec43858ea60f5c1c1c61110050d8631488b6853716f414d83950b9e0e141c18361089a0e1a1b0c3e306c21cec9ed895a81f30e0407c43958b7a175c1c2862f22420e1e338800506ba1dbc525438586ba26ea14dc6290b7a17742e7838305360f8c1c2934b15510e1623984710c224d44167438386ba263214dc62705360a749f0437188e611c4312924d248d0dbe0cb89c886cb11cc238935108b50d862e2835c86bf122c95040f98ce203e21aec47308de1db497b862529110d4e24c8fcb287e) (q (ReplayFast.packedGroup 6 0x91c94c80ec85b332d420f803500160b6460094571a1e0be441742d9a5320b64678441f89ca107c00594ab1a49139620f8421885a116c442891d084223aa1b9c3730749137e8a08ce4883f107c18884de89c30a1c24e44df883e002c68a8d0f0a6e0c2464284db0c46083c60044db8c1a19048ab92fc85bf183416f44d98ede31ea26bc53926d11356a1b921326d9131613e8ed2883f002c20f84c50c2a13546638d250912304a26ac00b04a6330c60682df8d8e03ec8c7882f26c2444416f44d38ede5862262c0350016131401c8d252a9a33a2262c00b063603bc24384c51e3214dc7bd80ed8ce203b467e44c58e6e3c9a25fc76f19f9121e06c80d71925107e687800b04a634521b3c6230fde1b1a129d07f1046234c1294035806a002c69383672956345a1b3c0351a4e121c03e4035806a002c20f8366833f0b645cd4035833e0d9c01a800a894b0f2439d419f8612067a1b9c8f50949067e1b3800b00fa067c01ac37310462572003c0070069006600380188973001ca6644b3800e53ea126c00704990036003800c894f001c3f144a5800e230a24ec007119112560038662891b001c46242af800e237a143c0070fbd067e0cf800b048e1254005419f801607b430a84530a9612541f19141282a1ae4672874b02a610fc18b848d089a0cd4973837d047626d414382af033d12366288cc30ce2123467e4495a926208c249c8871ae1117e22f848b0b0d1236a6384050ede20a2123ccc3048e30321b3c36717460c441b38ba300162e045d7831b11ca2dd2244d4a920fd0d9e1b3807d0622002c2438cc30912303424694a927a1123606b831b1925122600593ff01ea0c6c6498ea301120c8462844878016036418d80ef090b1f3c7934023804628321b3c36700f911f615589bc86cf002c1b38d0f20fe139c4108c85221211f41848cb488fb515c60043678c5e002c687907f01b2209c402854b06ce11ce045955486cf4744684407d80fa0d9a238c61524f9117e2c385850912157c2b0822304260744a8244218c42117cade42db885a183479e407d85b6002c03e8ba3083f52ac5d7407d883e0b6c005807d084241fc68744219046234c1298d0e883f0b6c20ecd17001652ac69343b586564b0a16dc2db06cf34ac5da800b0c2a00e41b38ce886e750341b943778c4202c216dc2db00160ddc16d800b0c4218341da8253175d0ed646888d3123a208c88892432a0e453c8928b9b02a6106c5c7437786ee14dc18d86210162324a1bbc31b0c1a188432088d310464da41b9d07f19250b6e16d831b19350d8616c8d0285b72edc2e5862126d6002a169c30919090afe15f8372849f10ac38240b18b964daa03dc3e9083d019699a825f00f64ada01ed3ef22d9002e058800b15ae188459f8065016200f45a0800b15ae1e9c2398b2b0bca18740f692b507c62c5435c844102a6501c3b0820f06c2113419a92e71eee44541be82d30dd900f60588621167e002c56b803d00cb2b1494c8360807b2ce40588621167e11cc595842115f210b42f2861d00162b5c33f824f162a25c414f86b908c21d2c37885090a16054c06783170c2e152c574803d00ca176c7f88b3305b6023c75940658b0e1614a3e95970ac20744391852a807b10fc03290c7007a10748b9837c849f0ef42398b2b08422be433f83df07922c545748b2102ab10fc11b833506ed02c60aa80b1167e4b4c57c800b15ae093c0a7c62f089210f43e6814f12820d720aacb41076a2cac0588b3f00162b5c0aa8ac5253210545904155800e108457c8309160e10e430a8959167235c41f18661110e25c414f86b929721d443a686f30a06055438988c510f621f21dac31b08e22d02144c3e305110bee9f280e7a81e2372058c0e7076a1f2c595847d0c1e18fc058800b15ae18d417d8af92b7e2c54a9c8885123a4bbc8908b2088fb10ac0058ad711a2237448e888f25de1f0c22c8d712a722c843b383bd158a21dc58a40e7876a18dc59c87d11682183c0058ad701ce190431f86c1016224847bd92ef1641039e4699111226e4e9c0738b14876b11f45a088ff076911f621c860f08fa2cac79e847d16562ce43608887048111f618d83b488ef19041dbc8dd111e54e21dac3b715f10e7621d833507d256da121c88511a2243c22c89690f325642005c00708e62cac1da839d16824b4c59f8243160e18a44ac860f085626b42f4845b110a221c884891d104651ac9d887c503f2050c07f80fd05d200dc1c7800a873b090c583862912b211cc595917927ea10b4442888722122474a3593b10f861f1407f86b305d21c441c78865028e1d040039125274e0e74345916488e70c6c1dacaf9049e11c45a08b390f960ed457c447188422be21c7d109123a0e3c43c446d86423e4a210c4e71671107e21d8335258e040a026c23f245e013212cc33507d6096220ac42d2486440ca5943b796720ed60778902824351ac09093b0873b001c218845b110e208c30a94150d7e4f44a8386e9018653ec2ff4371a84e55821b0cb2105b319c4076424384860b6457c42fbaade2ce216cc311049f2ce4ab78b2a8487001c1718959060e2cac215845b110a221c884882328d64ec41218b391262037c0a180188487436c3098b388243001c3a980612a5e44dca4289190286057487f818d27a24aec4094103905e2484a00946b0ece) (ReplayFast.packedGroup 6 0x12642d886bd0a8e12a418487c7034e099c33985b7080202e47ec83530a6e3fbc8d1802d0916228494f8fec807f00fc05a839f0c1e2b4458786790c464fdc31f8abf11a20f1e2e982dc873f02d401f839f0c361cc42b28562873f0e7c05a803f0c1e159432188d30b7244441848cb9229e32821cfc0b5007e561431185bd0c1e159428740b5816a183c1cf803f0aba18c42c887090c36110c3de86210eba1d5c31f822311ba12844478589005213943bd94cf0b7605c4a9c83c68053183c310863f005223722c8c60f0c6e1f4431090370c7e174c46e888f2b7a164205ac39f007e02d430d87310cda158e39b86310e12110c30d87bd0eba1d5c10982230942157410a80751bae16ec4e4877b0b6d02d61cf86370fa240dc2e9860f062e02d21cfc39f0e12110c30d87bd0eba1d5c11184a10b7a18c49658731007e1cdc03ac2230942084c3188215061201d48e3439f8b7a00fc307839f0c4219942e38977166d0e7e01f855d0c620e7c30785bd0b8e17ea1cfc6370a6e14e4132897719b90dbe31c85372b0214e4325403f807e0e7c2b187090c36110c33d87bd0eba1d5c1118213094214a41b793770bae17fc20080b90aea15947fb8fed0a0a2ca21cfc03f0aba18c42de86790aca0e7c384861b08861ef4398875d0eae088c10984a10b621dec39b85ff8a520dbc2db439f8cf216f431b87d10bfe0e7c33945ff8c1e15949ea403f8bfe00fc33d8562873f1d9c8f2403f8bfe19d43d687090c36110c3de875d0eae088c10984a10a520dbc9bb85b70bae100405c866d0af215d47f78ff71ff23e147f686e90956141401f9161073d0dbe0f6836e8ceb17fc2b1c55d0c6e1f4430786730ba6158c8f245ff8bfe19d433dc61b0e6e1cc233ac5ff0a6216f42ae86370fa2183c33991e50caf1d9c9ea45ff8b7a07b4000855d0c62195cae681972596128425185ff0c6216f432b95cd032e4b2c25184a10aba479431b87d10cf6195c2de95cd0aba47943b3831705ad195e2de86570e12186c22187bd0eba1d5c11184a1052a069c0cb84010ce9195e31b87d10cae19ca33dd2a90ef2044c2918223038605a439c8ecb28b9195e2ae91e50ece195a33cc5c7164d19de29b82648ceb56a405c8ff08ce74ddc337c40101723ffa336c5370a7233741eb85a689f7176427d44ad8c8212b42b28667a6ba2ffa332cb1316222b3c299850e878f2aec56785c905950b5e1e3862105ad195e30786210f86249c49488ad111e195c3204663a9263042330cd0704a6343232bc6370a6e45e413243538a8e126431883530382044c92a464b8e0a301a2ffc61b0c0e053630d84ff0a0205340b485848bf7188432088d127f617de5f68261180d17b63d4807500de0152272cb1b2a722c321e3c3c709ca2b7a1e3c3d3078e2c322ebc40101723fca2dbc0b908023fc205cc0b90b6d13ee2a3849909f516e646888d3221244443638beb229e301205cc0b907c60f5c5c345b781722e541ee8ccc8b530f4461945a18b962aca2ccc5cb1585165e1e38abc8b232b241468b188b1f5734a18858e8a4b51ac99581710a49163e310863f11ba223c9bd8b1b04822c922c5d5bd15b5162659395391621131626282728afb0cd43bd858e8af71d0c1be40b58c4218fcade85e911ba109c44780b5281630c22b2c5392849154e2b28f5b0aa649ca2b2cfcb0b7616f42b1c76727ad158629085ba8abf23744478bf508b9066e21395468323066c0c845538e1e14c44074541833616cc03981e48a7718c47e5935b0b61149638792568a1f1904286c2dd11a1142e04080c88a0f174416a40b5971a2e4c21680b48323064401544fba38e066ca1f44eb8a8e0b52272c3bf15c1058e9b88417032e058c10e43538a8e0d4a26fc0352a3e062a25fc0350f96062a149d2ef052657220c5c0352696062a243c3e307ae2e3a0c5c18b1a4a002c01c8ce92836345222fc823110e54e2227c83328ad093e21582d08317062c005824f0c1e1b2c8808c92849f062c01a800b0612183c127862129fe14c429b85391a3610ac4d6845b0bd2054c4428887111616f448e8823109e4d943e281f90c36117c3b387930f1e1c3c09287570eba088c37095cb062e09241418c50883f1cbc815424f883e14dc606824f1985062e687844f006a1e9c00585370c4208d4130936911a2234c66b8c8522122474411844103ea054c9778cf107da0cd43af941906ea1d64111823703163004a2b807104ba32d20c5c33507da27949ba8195089a062c9e9444f80162e8c310844f01623212227c621174600d49fb8347ab7e335a116c853084e0aac1a39552845708ac11684e0883f2594a558c0c88270634207c41300190dce310936882771c2c381813a804b06d401243618ede33c2076c68b06e500d600580ed083e326c2078035182a0d841888cc886c303ec9d8882f10464e1c693403581da0d84227803486c303b420f8035001634ac207831119364db4410910919921b1c60a8f7b06c1113e94c8360883f0c6c207441d886207e2207c0ed0839093e311824e86db1b1c88488d10c46103a076c41f01da1f3c18d82d980160b4e0778247890e3c9a076c41f006a002c07682470c2a0b4ca5594152202137c606874b192605ac314843f082a1d7c67e42d3889e4a641b68005295612fa123c0ed1a1e139c16940ed883e00d400582d92956)))) (q (q (ReplayFast.packedGroup 6 0x4444101817702e606ec65c8a1705131da49e893a701be035437986f709c106ee01f8cb316fa1884305864111a6208c9c388ab18be56fc650409b885643dc0dd8458807f026c144860f007d11461d68450842b153c10a90a4807f00fc310864111a244241018171279a03d41b388d31046203c9ea870f05d61d9c2af83ad0ac32ca49c38af28abf495c2a78fdd042b0c8c83141498426085201fc29317fe188432088d3104600fcabe409b81360a4c4b28b530c16188432088dd111e51e401f8b4681370a4c2c6862117422d3c318860b101e4f5432093cd06ce1c3c46888d301ea03fc55f854f2212026c848820327f613f443e873f029216f416d818d1032156a228c451165115062a494a088d72bb42358b04898b563468984c5191113ce55e83e7156d0a4e149860f29fd13965b8956f17510a4e279937705262c6c2728b288a1f038c57944f3821e4aa4279803f0b96183c32188d111a62474411850f0a4b4dec677450fa5de219a279c03f17422dbc30584c58c42276201fc31d007d11ae31084da80ff1be403f4451965e136c57943e787964bbc88193ea86a710b41f340798932153c0878353206201e216dc62108d50a4e1d6845105b60a4c262860b09e61dbc9ea429385b633bc1498ba085b711441d682db098b03cc33744ada5de2db216dc4ad20da0b6c26244fb97422df44728ba689e731dc67a8cef11ca32aa272c76f0c164f52256c60d0c1612b2262c28916f112b61448bb2893f2b2455b95a7158511fe8b191670e3214a2228c6370e5a573c20080b9075a0c9c13487330e6e1c8c39680ef0b6e3fd47fb8ff91e261ab434785731f8647147f643ad863600fa1cfd5cd26ba16821bacadb15924e7c592436f8e1e528219cc6010ac10cc622288a685af1eaca5341918b7a137205ac19101690b363d3861b1f5d0ab62ae858284e719a48a541298c86202409442678aba4e3c03980b684bf1a7c2bf87bc80e701bc03992ca844718c47e585b509421de4111423d893244b2117c273098a3b5c13a909e838718343058bb2834b458c99a92d904be4d0ca6841898c0a0bf400040b58bb21af203ad14d0f65010e195815b23dd00fe03a8043016a2b44311822f1be237bc594860f007e03cc9ae8b270a66190481593cd11a203d4884891d05ba50042e987670a4a163c19a823c816b01d43078043007e4ddc58d937b0b7a172c0e18abe80eb08bc01f80f30c1e010c03a8621095a23448848309016a30143638cb8816b094c5ff82df196501d601f860f00864ddc05a85370aca33bc2e8937b00ea172c5d040b5807e08bc9bb80f30c1e010c81585470cc2171c9bd8cf504a633ba036c61b00d901e6279804909f1010e18480790ba601e42e88043007e01e411785bd0c1e10fc079858f066a188431f88dd111e02d411b83eb0c060dd205ac45d07c21bba03cc03f00f205aca6080b5062e15743b3822f206e37bc021860f087e18c42a081c303123fac22881a50932151c27d8719228e1d0ca1c8585055a44b20d2d58f27aa0694125957e83874ddc03a40b5845e00fc0029037016a1d8c3c5904c80f3010c01f8637281208bc81b95cd059a12a46f7855d09321af480e82671fd6468c45088a910761fe403c82d70ef61de41d6857d03861aa216bc4051ffe55d42cb86ee859b010c11790370d3a5732117d073007d01e619f82b904d208dc7eb89dd045e01e480786891d7e4ab481f426587da0cc20d2cb1d0a662c7a0b6c499287d010e1848042816b18c42ae85b10942389c11140438c6e010c01f95bf0fa237bc31894090c1e157405a85bd0ba24f5c9f2816d0ece234c46e902b1046223c0d28335047a16ec0b885f50482198a11ec631087e1284289856b0ad211fc1be823d0445069601f95bf0086183c31b80b50b7a4f943e885d102da40ac9eb876709ba18c42ae81a50b7605c42fa83170abd06962d5851922c63eac7b18feb07220bac15f8bdc816b56fc31086370fa202d42a3935d20560b5429b892927e6304205ac6370fa240dc31086310c1e1574132864111a224749b28767016a46042d8819d034a458c7f5426588560dba0d2d0370c4240ac40786410a3223447b182dd05d6171c5f040b58c6e1f4481b86210c1e56a432088dd111e1e4c8c54043807e56fc1079377008616f42e880b502db18dc29b95bd04c902d632188dd111e51ca021c6372b7e1f44319855d206e01d4021854709321af48f581a1034a02d43b1875b0e86084c10a849f0916074205ac547087e41343ca903f0dc21b943bf8405067205b4a5b82cd0a4d01d62ae843f02d604040cb937123ca087414a841704761b342bd40438c6e1f4481b860f2b52195c81b95a9205600142d891630a2e14647f590491ec60bac3c985c70e7632ea01fc03f016a010c03a935d15a101d631b803f0ba202d402185470aba1af403a87d10c6212642d88309203a1d9c25482671fd60b5c1c0819d0756481c4658ffe85af19bc16b80b30dca0e2a021c5470ba2157435e84990f8e069c33985b7080202e42eb83530b32004424594bb09e63fb40218727144902d601f85470ba2157435e8637016a01d43e8839f205614dc33340758e12186c22187bd0eba1d5c03a439f807e174405a86370a8e157435e84990fa240ac2f68537061218c48e3853b0e1e2fbc4fa8c10816b00fc2e8855d0c62) (ReplayFast.packedGroup 6 0x2b6c0948b248313188421b92fd0df2243c2d2891d0b7a13acae6412b818214dc29985310c16097c1d68af5156e18c424c83ad0b960e249eb81bb26f61c3c3b38acd15e204a60c494a105fa46d40f681a706710306060825f075a00fc30580290c42190446888d3222204ac09484db0b962e12094c03f04be0eb406081290c4200a4305864111a2234c888812b01b63d5c5c2827b06423092095c91d25de31a462e9341088a316c1f48335242e4ddc5e4412988d62c2a060c25f075a00fc3058029025203040d081a90c1608d49ea88d111a6235c3b3891d1046201409593590b9612b20d4c6312b9a12642ae86570b61068609482d48183097c1d6860b01de03041cf836701b20adc2a38f188183097c1d680ef0252030406c8f1a825300a412f803f0b7a04a41d681a10c86235c40288d31046182c9eb876702564d640d4412b834e4aa447b80f502560be41308c748353182c129937b18fd068632188d310460eb4305849f27ae1d9c16d81a1034e23dc9c3869115dd068657884e7164904a62de864311a64444014825f075a00fc30580ef01820d9c0d093d7101e1d9c38781a905260364793850b02510a4e175829306420692149cfdd0e6e3faa0d4c43b0c62111447b83e9035216ac2348737238d030612f864311a6208c468910900520eb401f860b0c42568424f84dd01824ec48b682eb05260dd42738af085270c84831875505250b5680f8737206d097e19280288343068497e825e856f171c2e58b508527234403890630181097e5e588ab168d06865ac869117e500fe014803f04be068429b83252b99097e014803f0c1606842998537064a0eb457a86210383241431f41a180521f2c21e861b083e1eea01fc499005210f43e58547034207042de861b0f761ee419083250e5200fca7984f8834300a49ec83ad034207062a3860b0c42141a0d0c5bd0341030648e91090c624d7ca3594010c0203020d0c55d23d6267c30d843d0f4e07b422481a1034e0b3416b8501056e0704212848b04be0cf41b1858084bf186c1af41d3885210b464b41bd837a56a20a4c05304bd010e218804281f3163407c40a5875a137a04dc42b12e101fe0bf81d28053026c2f1802880f3110c38487bc807f1d5c3ae8148805300a404d807900fe2ea45a985c7275500a601f809b00f201fc2f18ba90a72171c561810f255200a45cc407f8136178c03c807f26ba2d4a03fc09b00f200fc298807f075a2dcc1f3855f173101fe30780a480f301e404d85cb0c160bea03cc60b007e14cc318809b00f201fc5a8862305262eb421682430aba4fec2de95bc85272d4414985bd05ba221427295392b7e2e2a149c42b23ad01fe01f8531013601e403f862126ba2d6421695bd048616f40dec91d05a901fe01f85370c1601e403f935d156501fe04d803f0a624d7403f81bd0c42126431885bd05aa157449485b1111e1de43bd9539037e501c5a541bd8c4218fc46e888f29460c8c5a2407f87622d3203cc60b007e14dc299809b0a6201e4310807f021e02949548bad082a2e5a03fc3ad159201fc55b40a5893218c408794a10a4e154c38785010382137405285bd0e4213e203cc03f0a6e14cc04d80791582043c95483b1172d01e6305803f0a6e026c2988079075a157c27940798c42043c954823d29421c3c38b871900f21f14149892901724ae20c8c60f0856144204dc03f0a62064404d856506de06f46598bff16522e8468385c90c46344c53186312b1a16349b0863f059603d407f80fd11a605c40b99111268233541c493d70e1e1da4085852b09fa14042328bf70ab600ac01684a6837b0dbc01f809b032214cc0de8bfc86cb188c490882f11a65004995946b276218fc3b3870f02e203d41b241bd8a662e7c68681bd12d50dbe01f809b0aca06441b78ba11652341c2e4958d021e4aa4292436f807e026c2b281912b1a14cc593810f255233b43408b9e839314dc5978af3086e1be4474409b832218dc0e487d10ba2026a0e4c191007e2e845d38537157e1b04490836f021e4aa49778b94837b10e435288d28323064401f81c909fe2ffc31085310c1e2e8468385c927ae571c26e936105964fdc3b38cef0e1e03d40b881bd19a913fe0c881c90ccd08864109386839300fc29881910a66182c310856917fa2e7c2e5939f07124fdc9eb9361059633b43878cd30ece03d40b881bd866a424493581c909fe06f411091a7037d15a6310836f0b96141e31f88d1123a141a2b1c171133d0dbe9ae8b4e83774d8426e80f506dd06460c886211742172c0dd83ad16524dac641455f834e267a0ddc10f255223346774191807e14c429985370322182c31981bb164e172c9bd849907124f5c58d870f0ece069ca2541bb807e14c429985370322182c08792a90376043c01f85310a6614dc0c8860b29421c3c1c4c5cb09b90a4e22081bd0f7106ee3408cec8323182c55f8b9f021e4aa411e94a1172a1c3c03c873116de4e1c978882080f3064403c409b8b9640da01fc60f0b1a00fc0dd82930712188c32088d111a623748848823111e026c10143898c462dfc4ba860b27aa19049e688d111a623748848823111e080c87b90db08ba050c0308389006e03542074293837600fc1498be31692182c31080e70c8106ee01f82930c4232cc5be8bdf0c16203c9ea86410d66234446991091046)) (q (ReplayFast.packedGroup 6 0xf8461743418432086c43c43398c561e9c30c833906c60d7219cc6190f9a196a11dc23b00550c1632692f685f7025c994890e842b51d4442409586de12ec04a41478eda2eda088c61727b90386314811127f502561b7809501c24b4c5d9854b028d03861b78095042a0c7455f92d3174e152c83f8821123a4bdc07042f38dba0234746421586de025410a831705e652ac2168ab507c2446c182818a85e74b4c1794215863a025207bc3e10c26238406f80d508ba1ae44429109123a028697b8338812b0dbc04a80a1061a2d8c5d08b7306262b0c1f094a3110e208c07780d7281a2ecc3e480f3080e3d02050c0a116de4d2c2738ba681430c4c1a3409586de028404a8ba126962ecc8bc8885123a152c07b4095812a2df4ab78b68812b02545b78abf269613ea04ac095282e085204ac095042b52ac55b409585f652ac1558ac90c321f24309809527f21bc41a087bb08822aea070d1e9031502861b78557014203840a3cba122f2221448e80f7a5ee47a45d740e186de02842ab80e109ce03dc8f48b7481ef03e4a948b6c81c318440708b7d0dd62da2070c61101c22dbc5a393f528e226145ba830507461e34a9240e1886e1be4155941712f62d3c97e890f122e442448e838f10f22154a3593b125ee0b240a380ff01fa038420940a186de028407b8ba7031b2de4ab78bb281430dbc2ab811d01422ecc5d08b7316fe2d4c3e48429055618a4a3c8885221224741c7887928d64ec497b87c5028e03d407f870f05d614a40c68215102a22cc29f40a181420f9c5d3956f16f10f9e3e480f3171255bc5b540a181422d3cab78b4681430cfc19183e707b602821f3c3e716fa4fe45b443e787ce2dbc4b7837487cf10c415593f9079a089c5af436f86de0c6c1b7831117062ddc1b78bb107ce2ee420f8b910072105220fcb770ea64bfc48b885508fa10561928ac687cf0dbc5d883e7285e2e421f3cb83085e0aac1908b67044e0f360718ecf270d0e9e831839d81ea1bfa1c4c3bf02830cac0a0436f87122ec41b7839d17490e7eaa29538873b0c24563803917220f5c5d893f916ed0e265d8836f158e00e45c88ba5084e2e0c1eb8455110a0e24a9b8b9c87132e945d8836f158e00e45c8842717060f5c22a88852212515c5ab891d25ee532a1bbcf7525ed0dbe1b7831d16ed0dd630983d72b3254e447086b9110a037c06a9109123a0ce21b7d56f17490da621891b286c714542d1435f8556030621a80c0868f51cc17d888710460cf630990da867351ac9d89401028603fc3b78412866f05c41d342fd82e20e9c0c540258ede009217dc0d901c62ada17cc14309710bcea558ac885af0f249b1803e85ab217443a803e84bf097c93e42d38bce1fc215bc1291a4d06262f1860f03110ace58f80d718f10a2664b9359167906260c482888527570c0794289834200a46878029034218842e5937b27ee18fc67e8ce511a60cd41f4843b258e50bc693427b879a20c443a82a684bf056ca294235844e3c3a0d4c2b3035106862f181a0825704ac79341a1834208d430581888483263c31d42358052002c25f80a505a50106338804083430c4c0d0860b005218842e5863f11a2234c48e882325ee4e1c305927d064a0d1c64241bd864a33c20d0c029063a06842e5860b0c4218fc46888d3123a208c9c392f727b232120d0c6210c16172c31f88d111a62474411911125ee4e1c2e5860b17aa326c6328a0126c20b2ca0080ff02e61dac14441898b8a1db49eb402981ce06840148ba103120eb4561899716e504a621686212b7a09041218887123a444423d936480b310a42138c6e8053039c0c4812900520164107860f075a2b548808bd2825306840c483ad01ce00a45948c830c1e4d6441188d3041e04a45ff40598856183c02c41298c461efa090d137121e442409041118ab222da073c029041e039a05fc3dd085e02fa073c0e7037a04a45a7860b02220eb45598b470a6e41b2088c1bd01ce00a409481110c422d3c305864111ba223c1849479168d04a60de80e70c4204a41d68ab3168e072629b9368822314cc0888b50837b039c0d08189075a06f4299853726ba2b020dec6230c1619044698823270e2adc15f8b6e83770cdc59741a98896467a073c18901ce1884305863f0c8214dc1cf40e783120eb407788d31046039cad0853713820364095c7371e31039e07381890c6e0684a0488d12212188c8b688d3104624741d6860b0052219c995940128d64ec422585cb0e1e1d9c0b880f5061a44fc0d482f302561cdc0dd85330a6e141c593412b9bde47d409541bb861a1cdc3998dd720421e443c48ff1204e0da475341a9875a0724228825309890686188802883130c4c014412b880e3ffc05083d923a90446088871b0a81002621c860b001104a6187802881834e1c0718706816314cc29b8af4807f0f3415340298c4200fc12f83ad0052318c58280b116fd00a6307803f04be0eb40148ac316e618849ac936b26d220842de8531037900a6014825f007e030409483770c420eb464b843d0f96172c9bd93f718f20cc46374129967a18849fb942f162503061d680c106ee172c9bd82df2a5e4f5c63c8bd318de1d9c0d388f68183166431095ab2a5e18fc1ce8b12807f097c09580c10a6e14cc298803f0c1606245648b37093218c42e5838927ae06ec9bd870f0ece) (q (ReplayFast.packedGroup 6 0x314c611835308664bf437c82ab121e4ca484b401d863a0c8c017920b0e421ca43998735004e0c4c192805700be097c04b809504d6007409b92ad013a45fc85690a521423cec28282c11929007600e922328dd017e1a6906f00ee01a2017c31306460c9418e8057005e316460f8c2f18a6308c0728352805f0c9418e805f005e31cc1e98c86805f0c94191805f00ae0c74189802f06b1017e02f8323063a3d940138313064a015c1a6806901263f0a02fc31306460c9418e805700be031462c8c1f185e314c61180e58866058497e40c5812e09e413b87d11df5025e13183d319d631cc6738097194d017e013831306460c9418e8057069a0d4c034809300be1cdc117920320dd017e013831d06460c4c02b8325069a0d4c034809300be480c3e8822e8127015c03bc22700ed017e19183131d2e418c08e906f20ca3b0c7e480e520c21cb4749805f025e3cac1b780c4805f089c21783d31a2232dc68c82ab0df24c6c162834510aa5192013c3bd06260c8c192831d00ae0d341a9806900ee0c7419283230626009c09e8057077a0d341a9806923be115c445884f1eca02041138fc9050a1f4420380af03c20d7c265908c804f0ef41898323064a0c7402b80270daa1cd439987290e42482c1a6835300d2477c22b88871116214c42783ff0702101c0db8077044e3f247648281049200bc25b84c32102486c83b4077993a0e1464a402f823a089c84b8ec92132417c1b1805d0d6e22bc45a88430ff2095c049802f2905009e1de831306460c9418e805700ee009c124906324060d341a9806923be115c445884f0606155439b835f06aa089c17d4355850209fc25e90808607015c1de834d06a601a48ef8457110e214c442891d20c61f44203873906060e2c1af90d90ba604fc06783df06aa4bdc64c435587821112034cc87044e098a013c07706460c9418e8069238a47642a7802684c7321c1aa8d10804f015c3e880270e72098c1af406980ae0c741928323077a1f44034436380ae04741138fc90a8614241e0426386c613da03bc31306460c7402b871d0e5e4e5424e906304c601dc294449d80ae0c7419193190e5a0ef41928068888b4c0c0688ca680d301a41a9cc59183e31141a98c52878310bc11386f91a320f0466543df992a34440e98cc5044e0f069f593a129050dd61518406838b40bc75c81c51f190b4e77a90eb04ea429a12fc25f05a631121afcd23191e3474a0b8d0a86b333641a3834c81cb03947e44355996e346404bc2ab012d0d366758c7319ce0d4c66c42fb993a450464342eb97ae0d545f8425f87b20f7c66c40e5a0ca0394830424f801e05ba02bc31d00ad08b630d875700f10506250874282134dcc0808108821b028c0c940f786461012056c1e3015a3b0202bc293064a015c12f81b7190e03dc64a40578c36015c08687cb06224ce46738ca70de20d7a086c05719b2097c0db80f719cd015e192825f00ae08b40868cf306b2093c1e084a6821b097c11680572a4606dc17d80f706560504222949f021a0d34692422d862608b402b8c03196e0aac679842f093908b6189825f00ae548c1168057195e0e7c5f3422d885e115c4438497110a442488d81b70282554c5fc832d0459015e12f957100ae0c4c175405780ae0f6c1eb84a680af097c02b825f1806344407182ab085e0dd442882c3044e129e1918c4486eb247497b940108a2345202bc1b706ea4fac02b8884845b10bc9d8822d28d603fc07e80dd0825015e0db8057078e303a24fc86510e64b120dac1b508b9015e07b8056888b32dc2228cc485f733cc07b8cfe85d732dc1758cc484bf0c9412f82fb190e2ddc63e8c73069354e43b7888512224ad217dc25f05f633645c88cd107924fe467342fb86920bea1acc313196d0d2612f834906b20f5415d435987aa0d621a4c31306910d669fc8cfe84bf0c94189825f190e336417dc323188a2e941ec840706b10b4e1ea8c2e84bf0c8ca2d842b05a64ddc24f825e85a70c8c203945b023a02542158455110a0bec1698bd685f710ac22a888505f60b4ea1087330e6e3fd41698ff085f72f141ac8bf085a7570403880e505f5097e6399599193107360ad81cd05a6097a24fc459110a247497b937727f2349224ec629236511ee4e687c285a70b4c40d42bb88520aea1acc15b044e11ec7c242bb82b60a3419582ba86ab089c5e242bb8576221a116c823045a07ca1a4cb9d17060e245c842bb90d2208c0f9835506b20b0415d834888f748747e1434787ae0d1a235c2ab28f24e84a62422380f21d7411144658eda498c97b44518ece533a212c6710346001207bc31301ee1092222d56f18cd109663393f907c20c8c61142eb87ce319a07bc09501ee55bc63e842b0ede0f2c88d8457110a2474a0082eb17ad107e0b481e4882b089c61d40f7812a55bc20a8a0701ee0c8c60f4105820a02b401581e286eb0f9c1ba8415aae22f5a1baca0706e90f9e1eb93f886df3f24284906685d755cc64c4287866a51da127c6252ae63452114c42b12590036309824e800f10ac314845b28ce2214443888b067a24c4884891d109e035406f946b040a4caca00814300c2001c389871105d20bac143800d0fe621941c78741093a1f7411483d3050209fc36d809286c7148c09f42fba0c63fba0b0c2ab05f500ae0b0816700550d760718c86868f) (ReplayFast.packedGroup 6 0x2d427385c7190108762e9821c820b01b40b081f70ba602d4082821d8c46143431f41f7875a2cbc2738af2830700a4036958d0ba606dc6898a63030607642e380b51a0d076621c862326c20b2c31f91590219060e31183ad1652135464141618a6e0d9a097c069025e058403b95930251058603b8c112b2600a4a558adb0ba605842e380b5181505869eb937b0ece533c5fd412f80d22ffc014805f00ee301409785d30c6e153c05a87d117fa171c29990e0825f0eb4ac18ad0820f0aac98a41058b8e3432076c189174502d62ae86310932152405784f5091602d428081070a4d01de036802880bf041402f8319025d017e02f8ca102c2017c650806917b6041408e8a130c1e10ac03b85bf2af24d8416588d30306208c0fc80ed03ed01de02f8ca1025e01dc0348bdb194a186c2e9855d004a327c0ce8222825f017c62d860f01ca01a402f8bdb00ee32942e98ca3270e0b74410410580be2bfc082819118b5041602f806917b601dc307936d1042208c48e88d32af23294977940108a2327a067c0af0191017e082832500be1834097806900ee017c08280cf0c4618340ec8aed0872318c29b93672795076606783f70876139c0ec85bd160a07fe0b583f71eba1d2ca2c846d0b0d076621b86230c1a18fc469882322224b1c0fc87b106520af443240cf819e139c5f1410580be1834094805f020a16fc65984e718be070e18e80a4820b285c034807700be0414311860d036e18fc469882308720b2c9b0810d80c20be40fb41058c1a04a45ef405f80ee01a402f8105021a0c940ec8b0b0c46183c9b580e5014a31a20c6c237050d04360369441031904165f4806d0209017e03b806900be04340e181d98b7e171c664935d1981070e03681950b7e51040128cac8303188c88493e90c8a081423086b9030203b2086cbe90b7e01b45f2405f80d2017c08293ab196a54ac46895790c1632ca082cbe501ca182c5f1405f80ee01a40828623021a017c65c41958b7e32d2086c06d00ed04160368be881db00dc00c40cf86362f22062c60b01c901a603480c5019e03b40ca93d9063a04146558c5f25de2484888810d19724bf4659410d820a32ac3079573196a16fc16d85310ce24bbc49088230ede317c21a84411966038c29981fb19624f6c380810d02a602bc1918417019246dc0ec90ee81db031403480cf01da4ff47bd818c81db18845808cb30a6e182c0e183ad01da062a0e1c621160232cc29b936918bd06569ec8ca081db16fc12040cf81da4f6406740ed818a03b40c48b7a81db06245bf8ab90a6e094c5c2862126d256fc5b440cf818a01a40c48b7c818b033c18e80cf27b2033c07680c500d231ac307843519aa038cab98cd70eda4bdc490882303f6054cab88323199a19c461483ff2aae211a067c0cf014a03b41d681679ef60102067c0cf01da03140348b0f27fa002c577876d02ce2c643e5843d162603bca8780e30dfa3d2a0b3caef27fa002c1828b12819f059c06280cf0f9603bc0ca40cf81da059c9fe80ce832b3c9c06c80d718dd059e062806918d618840e48cd481db059c062c06901da03149ec8194837716fcacf4195820a55cc0a3c671000a1db41b040c581da01a40628449266e4ff404984be818b183c0a383ad0189051e0a38af3086a0aac0ca818b25ee2484888886506520c9c1fc93f103762ca20cacaf3055604040cb937126e64ddc10e8417082203d458d823925de2b8c98b8924828f051c0c8c0930149051e0a380930315051e3078101032e0c9c1fc8147089a4dd443b81ff043e1d9c053930b27ad051e0a3899f0ac9051e310860f26d24f543b78c7681db0a4c0768069031200a49ec8ba717422e8c182831d16dd03b6034818901da051ca178abe828f18840148093014a2ebc0e48b7481db1884014803501da2b0c564952b001103b62df80290c1e13749eb87110e261dcc0a386210c1e18fc469882326d641fc310860f0c7e234c88884dd087216943d7849701d9033e0498034815b171c0c8406980d202b430780ce815b02b40b3c60f005206240728b8e819f10ac2a7810d019e0b42086d3db08321c049ef92e9021901de014818902ce01dc5c0418d8ce2134c00241678b9616fc5c040ad815a01a2084d38716e902b60c68105015a19c4002876f0eda33f4ab7831d09b102b618e80ac820b113419a937507da065482b83b3020902b60849371032e08bc0b38417082202b42de83bd0b4d06360c695bf0312070c01485bf2a3a55bc5d741c38c42017a0c6c31d031905460148129176e051c0a8418d8312070c094818c84bf10a4a41400d8856183c00686bf0a123d3a117c10902ce04240cb80a303c905862108ca8818b03940c540938b7e01de06293e280d301a403b860f01262bbc097c0e50149024eab78b1280d301dc049806881cb55e4062c8d1123a27a203ec4530b7e062a03bc077018a114c036807c818b114c014807d80fa062a04bc7d1292d01de03b842101262bf4ab78b3c80ef01dc215845b110a247404b89e90069025e31a81970856116c442891d1e5e4d9203bc0770127029403ec61f0856183c2df85e880ef10ac307863708b6440444688ad005201f4a8e93e280d3183ca55910118dd017e30789ec805f0cacaa987d6804f174c9e1401d86260c8c192831d00ae00bc39987292416007462c8c1f185e))))) (q (q (q (ReplayFast.packedGroup 6 0x63e5e58bef09ce2fca056c3d70159011e8848341008d0066442888702ba055c88488230c8a081486d84970031059e884891d073651aa036c06d0856183c311947928ce22144d681f9221224741a0815d02ae034c32282050f86164c07f840f248101b61c4842b033601b4442416182c214242354163831e059c0b193fd01de002c25f824682c7059c0c7818b0ba615740cb846f00624dcc089816926ee07940f38163014e0ffa0a6c55d0ba6053416641c384aa19020ded3690c1e2c4c58780e326ce0cf20ddd59915e506a60188c8304c231aa0b3c58d02cd063eab9818f035206eca9481bc837755cc0d4818f2a5200c467e8ccf07ce31ea0d4c18f0352083ca9480690c1e06ec2df93d9086231dc65592f701c60aac4908865104607ec1a5834308c906ee9ec8cee8353083cacc8068831f55cc07c86210762083c03493d9190a063c65a41a1a48e440c0cd419fa6ee062a0c7c2ab06d1060e29c853315a9060646988dd1046223ca3c959c82cb4dac56d4031867e00c40064161a8f24e8412f41298b8e18fa08ac90f1232442487f811480630c4c0184119910a221c4118108822b080c084d109040a0d040864031861a00c2064c6230c8214c415880b080fb0394642406d8c1e0afc0c08219071d016e086946a80ab188c31f88d30872125c0ec4031852600c2023d46b00324ec2018c04700b600c40678109006a040402a85c700fa2cda02ac0cf02d6015402d8047021200d40c783f70b7a517c3a5820f019201b430794e105ba243a036c06d15b504262df805a808f033c0b5805b0b7a00c431b80c9008e188c084843b07ee0594a2f874b1eba01f433b9368821318dc3e880ef1271011e06480cf02d6016c2de80550062083c084843b07ee0594a2f874b0b8e01f4023410982c23012064c05b00aa00c418880cf0b7e171c01a8c81020201f611980ef0229016e02d8055041e01f4188860f067e033c0db8b2f1292076203ecadb159a01b62738ad480b7033c0b580550062083c02d843b07ee3b0419a806d0c4601f49b588cd18fd01f6311860d0c7e234c4689109019e05ac21d83f71d820cd403e9411059600d40b894f080fb208c08493d080db1b0c107860f0062033c0b5805500b610ec1fb8ec1066a2f3202dc60f00da188c02d936b067e033c0db89ef03b101b63618bce80b74dac644405580b60154036807d0856116c2e38885110e442432281711046183c86d899f273501b602a860f041e04a456d4055857e015202dc42b00b6183c8eb820f0b15016e21593a900ab114c107863701de01543e88f2680ab036406b8bd28063033c018806d00b616f401880cf01920fdc1de81190c4605ac0f28171030601540c7c1f71651015630780cf02d607940b886370fa203bc75f80551e4e03d40928200830710ac3c04119819e03241fb820f023230145e7816189ce2ffa08cc0cf041e03241de83f70c1e18dc215845d110e208c3e880ef2b423afc79381251e79016e01880cf01920fdc31b818e80630a4c19f80cf01920fdc0c583ed05c618dc3e886711d7e00142df81b7206e24f40ef8fab1f22050c02d8595006240742f88feb07221aec406825680570cd40cc81510055032606791230b7a083c188811902c203240794161819e18dc3e88fff17ea05840f181710c1e0b2a0b0c16b019d046618880cf288204620a8c1f1035104660678335089616f410786370fa23afc7ff816b0ba6177c08c81e30c424cbc8078171203a12c4307863f11a244240a8827104fa3fac81f825d0d2e1b9a08cc575023105463228bc0825f1cdc39787b68213036415940cf819e0cfc184800c819f04242df8293019d0106020819e8213183c310863f03122344469891d10464bdc0148109020904667c9857706f5033e01480ce8083163402040e788760cc2006c093001901de0628ba0801b003418d8077001a039c192803481cf0c943e582d8819f04140c48b7509ce2eda03bc00d00ee0c94034805f019e50bc1d686230c1605840738afd08720024884891d040a080ca00895105d205c43b3838f0231039e318862301ce0884884891d040654b4a00411991ee2bc2067c325285e0eb431080cf159a094c5ec40cf89ce072456d4077801a0c9401481b700be01dc00683ad285e183c0678b3d12a607642e3935d1661033e3119437105e208c16f828880ef00340348029064a0eb456a8bd30c424dac2de942f03fe3042006c0770316017c0348119019e04bc0a88623023a060c0d0800d036e2a94003831718ad06860c1860b2ade04a464d4183ab7e55bc012944118f505463058151025230520a8d56f2b7e2f52097c60b034255bc5ba95bf02a1033e03b811900d2300409780cf1a2e062c2738182819f188c305818b019e234c411938703070c7464240cf831618fc0dd80cf01e504be0d08ba2823301dc0c58069181a343c30782b70856183c08291d70b8e03cc0678d1a820b06245d740e18c62182c1b28823222204649c381f919124e9c004850301c101de097810500be00a403b806d038600a410e81830b7a182c2e380b52ade04a4648421d8856182c0b0863701de475c2e387d11e4e4d749cd41838856182c8eb4077825e041403b81c30052174c215862305ba2214a3c8243192d0416014806d2b1a04bc02f818302c207dc18e810500da05840fb85d3043a) (ReplayFast.packedGroup 6 0x2a02fc0ed02c5003608e81610316566403b4009803200240b1800d00be027c5a982611695017e04f8ab28013058c00481650012058c1b680b102a200260b1862300be058c0b681670012058401a40098c1e17040048ac282cf027c56441638322001a004c4390c4600241a084390c460024884891d02ce51ac9d887c50f864f8c2d281d9030a03f438987110ee6234c37b81630929017e02f93f7157105b60c8809302da1f2c0b082d882db05840c540c5813e03145614165813e017c1308b7e82c7208c218938b092e12ca0a8c6c7106a249c97b402b887e0fb40a8802b066a0ad40cc823a82c300a41d680068297001c9b58b6e819f033c55d4149844e034416186f1081a0d6cae8414381b2320a094c2ab1d9d0416155923e81cb43ec20e40dda47e2212064c42708a9028615580c88083064c1054019864a0c4c076809f00322e8406280dc8033010407680cf0052027c00c8b81171e02c44c584270c16576c18e8b7528f20aac0b088852212247443c864527624d94995832f065a0184050401981da033c04f80192b322e3200cc04101da00a404f860b00320c7408280cf00322daa020c0ed0082027c5a9860b005203945aa41218556089c0644105ab322dd2020c0ed0052027ca94804080e3442448e807127620e9c99540ff8c3616140a4858081db0c74003402b87da00aa06ec02901d9032621a83cc80d718cc03540b180520412056c05f194d003619f800c813f06dc0c4406b8ba60e1a003c0070c1e058c018814b00d602b404f80b115ee14e4645409fa6ba039404f40ad800e052c0b1806b0c46183c018864111a20f1c4ca809f828631c2035c03117962f4c1308acc80ab3dcc090400780d6188c02a814b000e027c9b585bf0159027e003814b00d601540b18031015a16fc06480dd07322cf2003c14b000e01ac21a860f00aa177c0b1843d0c361f2c2a387b926721d5c18887290e3a06fca82849b01ea13e4040809f238e18c407f80d70c7903fe307800b0b7e4d82056d35d006901560a5805500d6188c00380ad26d24db441091090d8e14dc1888cba81bf139c59840ad966203249c385bd0b7e208416e800a80ab01ac06f86230c1e06dc056860f0b8e015206fc16500d6188c26b814b01be171c0648b3c81bf01ac31184d70c1e052c0038163006210f43e5861b0f721d2c2e380c901ba18fc573812911a901ae00383210296037c07f842f02c6183c0b68753229e245448c886b21fe4db456583db044e0d5c206806b15a905b60a580df01fe058c56d8261182103fe0b18031031d037e00383210296001c0b1905101de037c3e580ff0c3610f401893051e6a089c56582611785037e0a581630062037c2fb8ad281bf037c0b2c321000d037e2e3803102c6052c06f817d0c1e18840b2914f02da24620bec14b000e058c018843d0f96509c077905103063cd41138373159505b60b1860f115a18840c1864081bf037c5f6414b864a001a094c7e90251037e2e380de8287002c1308c9282530f6cac440ff81de00c456780d717de151c29b8f4681c3089c1ed906e81bf1b0c56740dd959e2c4c064c6230c16070203ec3db029501b623c9546803310a4a3c91d702ce2212003c01901ea001c03e816300da183c74c856103524d642b040b58ba644ea059c5d9033a05b2003c01901ea10ac0038623221d001e0b18007003203d401880b317a62f2c56680d9132614dc87d40b382c6001c3078019006202d4411888701ea02ca05ad3592b4102cea9c8acf17de14dc473401982c600c403e80190c1e02cc5e78af3190631ac3118537038502ce0b1807d003203bc018806d0c4602d406b93691e02159429b905919aa02cc0548c41047e08d205ac6230c1e15844108823123a234c320863f0a6216f433c92f70562062a036c03117d62b441308bfe8033058c0188019057e265c5e9826117950066307807d016a188c018801915de0edc31f85bd15ee03240dd800a803301f405a80310032188c3078b13037a4e1c29886231042208c884891d11a60d9432293650c7e164c00540198c4610ac30791d7135a116c0368018816b058c03e8031159e117cad040ada682171c3f3407d800e00c431083130a9e02b430780dd01be01f42e9855d016a14ec0708c810942128c0a685330b8e395a06fc60f086a4e1c4108823221224741a088d306ca4ec4a359401265618fc0ca80ff01fa1acc17487110b2621e41e68cd7065a072206ec0e51a1e174c05a82dd1a0e234409440ad82c618845e7860f17fe0604320863f0a6616f45fe80b52af5028607e86b30e2208aa003c313036e001c2ef80b5015a0374305842b0286519c87b90db01be035422d8885221224741a080a08287017c0f1959918c9037605685df016a12a408e81b70856183c0be91d701ba16fc64940dd8c1e51e44b289ad110a221c29e9109104622c432290db1016050c06e806d02bd05f602f9599198502b62ef80b502c600c4056956f179656645ea40ad82c600c45f795991819001e18981df015a05f4ab7842b0c1604740db83232bb614cc60d89f7000d05f602f81e318c214cc0be41e387ce017a056c0310856183c05691d703c601b4ad641e38b8e3372056c62300be02b465d41df82c600c430781df2ade2f2c5e886210a6611da0efc1630c1e301c5e981810c4204a20e4c32f0455)) (q (ReplayFast.packedGroup 6 0x221487a4197865221c4a3a92c5085206f418b8220822f1cac21682148203029c04982bd065a0ad4080840502270af49fc8221046e56fc1be81a30e960e0a080c3790e962222053c5d3014e01ae319806b0ef9029e9b98113022e05a49b8841726ee4dcc10f8101032e4ff40f3933f07fe029c0e8421f822e044c0cb841e820304040cb9373043e0792080d37301020404ab9949f0226074411980a727fa0cfc0038031002e0cbc15e82d929461b74445884f05060924125826505b50dce1298241077e0a6a173c3bf084e066c7ec8ff9110a0b9c91f40c9a26a03221b7d49305350db61da9383003d0d2e15e8313063a065402b80ed0872094c0ff83310556472c1a5436987d613c21b3c03f03c50d961f185a886c73e9c75c81b91f1904c609e813123550d865e1822918190d7e2f9928686bb0f74a2a435b8746124a1aac81d00a90d3646089ea83bb54c4204911a83af1f340794131813a028c0eb81dd026e04c40ba41158c2a17e430e8585022a4bd2199c0310633086402b822080730c4401c42c9886a4c1c1644039864a0b6401882d906320c6c16880d70642077c056822707b6557c2318039058a509c0778f0e80730f6c168822705b21d4c01c8198814b056ca9380a486330c6418d82d0825b04b487c81f285970b640ef82cb011200c4056815b07b20bd67c28ead05ea3e5218cc7cb058a0b640188f5d0ea602b2181d0f908e5063675c8f1f023e3d7a052c32b02b654ea049c3030646001a013c7e10665001e052800706320f2c01882da800f02941a6800703520f5c018823a800f02941de818d0126001c1eb8027062e090a013c42b01ae51e44428887123a208c97b81f30316054c013418d814a00c41f081bd077a06341a9c2212ade0ad20c6c43f0319029615e8353006202921a9c35506a60c621aac30d057a00c411a8355069a0d667bd825c86ab065421882bd04c2515c41788232796094a1a6c3e307ba08d41a6835380620af21a6c1b706460c0a1a5d2fd04a50d1e10c81ff0e56087202dc921124e463c411883500b50d161e782868687065412582868683144c303433d885a4b7a19cc3e103b10cde1d18886800f001c1a34057800e015a04ac00701290cc6003835c8517001c1454017800e005a197c00710590cb6003885e8107001c0414327800e111a18cc0072a450c3e0038ecc8607001ca2d42fb800e51a217cc007149d0bae0038a0685d3001c5bb42df800e257a16dc00716450b660038b0885a3001c63342cd800e2f9a165c00717050b160038cca857f001c69442bd800e2cb215bc00715290ad60038b3a8567001c65742b1800e334214dc00719fd0a260038cfa850f001c6794285800e3412140c007193109f60038d2484f3001c68a4277800e34aa138c007181d09ae0038bf884c7001c5f84261800e300a12fc00715b109760038ba484af001c5384255800e3462129c0071a21091e0038d0a8487001c6394241800e339a11fc007162d08ee0038b908473001c6744235800e3362117c00719d508ae0038bb88447001c5d54221800e2bea10ec00718f908660038c9c8417001c5eb4201800e32520ffc007190d07e60038b6683ef001c62a41e3800e30ba0efc007184507660038c1e839b001c5e241c9800e30ea0e1c007188907060038c58837f001c62941bd800e2baa0ddc007189906a60038ac68347001c5a14199800e33120cac007196d064e0038c168323001c691418f800e34720c4c007166906160038ce08307001c65f4181800e323a0b6c435129d059631483a3124220bca0083370405053e0f6814f217e0ce49ff40ed800e34640b680ed0b9e345a076c00702ca30140768ba71a3248e465c876d25ee248c380952910ea05c467a803f0646311a0b2c16525022e9a0bec3dd039905b600392db1a31059e30980d90c79059600392b31a3103b600380ed1a31058e003842482c3177432f41518bba052e30b92d682331854215918b02321e0209ad2b3003b001c00e40ed8aae18bc3be40cf800e2c5c56c839f164503160038c872ac6336205cc00705d502c60039558814b001c1a38cd907b6311204fc007190e2cb466c8c451a22089c29a8fc88127001c58b83d7165901d60038d0b07ae3382034c007162e2c245a192cf1645017e0038cd91a3234446018cf30c223d4a023c5e1026900e621986110df21b8c20680748063001c01c4029878a54da006c0070019006600381a2801b105463e4009a63a0a6a003c00700d200c2003c0190c4201a402f80070012027c5b593690a6e2e32004c05f000e027c0674007800e0c4400440078032001c00685bf0052062a003c00d0b7e001a006c00d00120c3c30786210c7e234c41189af008e00349bd80ed172a02e42d34047801a0024187800905c6003408e86210c1e10c431f88d111a6208c20e938b02ba055c02389af11ba223c07680a50126102c5d184870b4d0296a9c8b4e801b0024188805f0c4201a4307863f11a62374411888f135e0294006814a814b183c310863f11a6208c4d788dd111e2adca3c8abe80ef4a04568400da8f2003422d406986120022006c42716d5001e00380ed01490026006862100124fdc034400d818a0034004806904c2024c058400d801a00249ec8077018b003400493d902c500360048069018a017c00640c580be006403bc161018a) (q (ReplayFast.packedGroup 6 0x394117831b04320c44162956d10e601fc034827681cb0c94145403fa85e00fa06dc0690015010e8a98042807f547c01e8179007e082c131826b04e210d44c9831110420414166403f82f200fc158829b13262094435815b043a036c3a580bf032d036e21e9300807f05e401f82430402264c410887100d201fc140403f8892015c0bc814901b609049c38821104e21c4402832103c6022409380f501ca18d4108823902e21ddc01f803881b710d402b8149087a0cac1e1815b01b607ca0bcc43d00ae0b6c15a823f06560f0c0ad84310c264e2c06dc82510d6548201ec217042a086c10f942f062218a401e951f0c364ce4378817905360acc158821d28ae0aac06d842f0e1905e61908178807b0b6c11f832d007905e6314916d106221d40bc95510ede0d9c056421f850a086c0d18031043d086e02b831f03820a140bc8311058a53543b7827a842b086c02b8214843f5544117421ba73e085c14381b705b600c415883d52acd085e10b821b273e0a1c16d803105620a34443882306dd086e02b87d1042f1f2c10ad39f050908261fb801c840f022417a413587da04d20fcc031132608d20efc43900624f2ca71823483a319a423a41cb860e090c97e8240834b06941ee83db03f106960f183e50475027e0e081d909ce06fa026c1a5009a027c11a404d834a013404fc6130cd5013615c811d01de036c0e1809f009a3d9490585df05e6091a04fc613013e545442b409f823a0ae407780c501b606940e1842f01a20b0c7a886f1081a09540e58247013e1b7439a8f328397186c309842f01b6177c79881cb06ae545443741cb8e961e543da87331e65069608e80068293035c07182b482870ae406b939a8227044c1ca412f8d6e493a065c0cb040e0a542e78068822f035c0a14113858e014c88940cb8226032c03485450001044e03491e900d248c40f6851501ab185c7d740938a9646d48f1406d830a1d4c0c84069a6ee029c04a806d2a5e024c03480a7047601b421c811d01aa02b41208113251a005a089d3cb01b20c0a06ac09300d201b415880a704760f4421c80d5023a18cc2ae824127960364410882710e2201442a847308fa005c1218499133e17442d881710ece0a9c18a81e281ab01b40348093014e4ddc06a823b056208d421c83c90217115444388232926090206ac0a700da03548a0825c81ab54bc036c0d5021601b4a8f82be80db03540498241014e4ddc08580d50862025415f82530536056c95a806d0c121d2c03c410b81aa01a408580d70401042e06a8201014e025421a80d501260afc120815b03e6209c412882310aa21ac443810b26ee094c1b993ea82171f2c0a48321037d0356053809500d2024c06a80e526ee0ac418d84a50469039604980e526ee0ac2072c093014e025412193871046221c07288830469039604980a7012a01a41219387104e2014410885901b20474190803908e6078c00b9331020e12642a3839c81ab029c04a806901aa10c49e58613104a021c0899377021601a4053809508624f2c41388051042184c06c811708e6039407a820f025e1f2c0d28547047a528438e9338834b060c0c081050511045e1078069014e025421893cb104a021c410815b025e112408b80f5024608240b881cb07860f640cbc321039104be1438195020a07fa08bc069014e02543e5843d064214d429893cb1042216430980d902ce02240ef81d903760aac17882c909321c3c37891b50f75044e9bb830900d2029c04a843127962094435882101b2035408e811304aa0a1c2218709014a48fc021822505521d2c17087a5025e0c5c3d487fb0e66531c1a781c2822701a4053809508624f2c41280870c26547c085c2850786056ca6b876f0322158c12840d5814e025406a806882030694a3f40d587aa1cea034c093003a0ad4049823f014e06a408982bd01aa068c1ea8611041e4ddc03440d582021f2c06a41018126015c11f80a70352034c15e40d580ae029c0d48093047e056c218843d056a184ca8f861b04421ee4071874b03f620944359327032d034e0ad83d50201024e049831d01a6024c9ec811d06960c4c168956f0331034e04993d9023a0d2c08792a9067e029c0e881170216025402b842b27b208544428887123a21e441191110f82085ca8393d1274e44940a281590d161cf4069821d10c61bd424a40d3842e0e3438882af049a23cc06980d50749045e04993d9023a0d2c053810f2552074420682ab043a0ba41e4811683a3015c142822b06660f249fc82be8217029c04a809327b204741a580a7021e4aa410f80570856085444391110c2a51c43d8868b0a9e1cf402b8215110e208c442885904360b8c19f9507028a0bbc38787130e22042c246847f0fba0f2419181d0843f015c21593d910f2221404a8215a8f20d1a0e8c7d1080a427a049c0310126044e22480a70c6606a4241820f26ee083407a82d905b605c4196811306360882089c113032f0c840de411385aa041a049c20f0125040635c86130569024e05380930202054c01882bd26ee0cb44c34101806204042de80a701260af416c81a90b9a06242ae899f23d60ad40b881a70ece4fe416d8221087e56fc145842d022e0b5c1948113037904069bb86330202104422087d1206e083401885ad065a0012080c0a7012600c415e82d903520b6c1968101032e) (ReplayFast.packedGroup 6 0x578c24740b1aa0e338a03fc671000a01963b68cf880c309bc11882c1107a23d4341405f8062015202dc26309120902014c17900aa00c402d826304d6003421891372282243c13080290071016e02a803100b60be415883550019016e2768055001a03ec01895430f5a44dc05680250396017a02ac2df00ca097c02a805b05b5015603f858d00c202c4032825f05be033c11f80550346034c110843d047e553c1b881bc81a70c6c030407f80c202c4032825f0016036c11f881d0346186c21e87b90e96097c069928103520fc4190831b00fe088206dc0d300f603cc0d140d3830e0b6a067c0610162039a030c06504be01840058007057a1db40da4061857a10ac032825f000e0b7c314845d036a52e43c08885110e1da43b5910910464ec403080cf0346450414f809b09020464a8386e90ea2030c0b9815909c1033e032825f000e0af421586290f0205c40da8767016203cc11f863123fe034c0d440b181621f4405880cf047e56fc1a982bc819f02c403282bd067e033c058800700ca097c15e842b08b2221c4118885123a442416f838101b60b6497b946b2762018407e80e512620ad206dc0b1000e0c2407b40b180ca097c05880db047d03960ae815702b6104a06dc2df0f960d540d140b181620b6c032825f0f9601ec0d140b180ca097c1c082df00b7003430a8439065a4e7c7a9805b25c1019606d8065057a10ac00380b126921db40cf40db80ca0af4215800701c901fe15c823f037a0f6c85a80e080cb019411f843100720c6c1908221037a089c095892110a60524a41406586220b64095892310ea01941de83f707d20fd40d482db037a092ca6480da80cb04ac490911100fe10ec22484690f960c840d180650c2a10e420d87ae80ff10ec224807f08d201fc08f412ba5ee036a08fc7cb03460c4418d8321044201949bb800b060a0ad2032c1bd05b20b6c1968065108e01a4338407f8162054c1f483f506d60cb403f87c30c2a10e44908823222207ec9d38467037a0b6c188831b05b20194110824b0582417a07bc221057a4fe415a40a58f920fea02ec33104a5007e006801f0f5a1f44034830f003219c407b90b6807b10b421b81fe803f00c415e82db03520f24216801f2216097a00fc03105b60af40d483c9085a1eb495f80690069003601e8095014a01fc02e800d063601fc018801f005f10c42158234803f017403f80a500620c9c006802f0612007c14d82530482066419583bb06da092c442876710e20e4ca528018803f01fc02e8031005e007c1588235292644d41dd401f80fe029402e800d006200bc1848327023e0a1c1b78823110e007a08fc32b27962084411910910e2221c1dd819525860474a2b877704c20326053818a805f0c9c0f181bf038603249e5400d806200340f181d9037e01343e5803903b20aac21e81bf085e072408f950f27fa11241de80190a5a00ba08fc1cd1e064f2a006c031001a0c9c1ff80dc801b00c4082811d01de1f2c21e83110072509c787811f001a3c4208fc065266a04cc05c400d84960034158405d807a01fc08f811d04d20c5c077810505460a5c150828f1e3a3c3c7428f1100ba1ac40b184cf0255058e01991fb0805047e03f8321023d041608e8104823f04740038101862e037608e80ef020a3c4a052c07f023a029406e828b045d037612a82850336221c4119493057d0296190807f01ba01fc052831b050a08bc3b7832b038208642178101058a0aac24f4101862202960e0828504aa029410c80dd045e109c1dd888504aa109c01483090589037608e828a814b0ae40e08285079e0474145822f07fe089c06b955e80ff01fc05281a3007a08ac12a828501ba0954215957304ee0c8c17d911a81bb00940c940a580fe0c940d1407f807a01fc18d805703520884052831107ee03bc0a4832100ae0b6c16c81bd04960cb41e78f3726863cfa052c057044210f43e582db047e10bc0a48321037a089c30d93390f721bc43a5930910da2154981831105b101fe02b82db057a001c196842b004a037412f403fa236062a01ec03d007e01fc02b80a504be015c15e842b05b60f24072c2bd065a03769a480b18c4a036a052c0b100fe00fc01e803101ba0294072824305620f249fc824081cb029407281dd04390396052819b110e208c1ea82bb29260802052c031050e07fc11a832b085e035c0ad80a5018a0c34072819481bb06dc018805701ba0a1c11a83c302b60c5c1fe8207038503760188211036e00c402b83d5062e0c241fe94810596092447f872302c60b9c034826a816301fc01f803d016206dc01884010062015c18b8309059608440b1806904d604040e640b180fe015c01f803d036e00c41878401023e06dc1878031080206cc0458ead017a0c341488fd9042a07fc121821d05a202c422a82e501b908560188215050e08d40ca832b086a056c072421580620774108c17904c5077606b864e8367091c00b82890576060208fc05703663ab408f80ef1e2506ce01880f500ae02040ee82f50366054c7aa84e909de0ab40b141dd895203d413486e505320a447fa8fc31fb21a242978ff90e4a03bc7aa419780c6210c097417980d2058a082c0d90292080203fc03f007a064c1428255079201a40ee8276807f00f401f87cb00fd00fe01e803f00ff01fc0c940e581ae0aac17f407f850a)))) (q (q (ReplayFast.packedGroup 6 0x343403281651a11019603a8017048e54a40108d0d0aae2ff452d835519a610e49408b9f0c2e17740b581150ef9008600b80752a522ff412380d11a0d005e03e8017029e019c0108d1f270e0c6c648402180ce4f44010831b01ed00869ec8017802e01f40658065263e02c4598401780fa032c0109201021201ec0328017023a1d5c06f813b01b618ac2e784a108464b2c3bd81ab23a6033c15640df80ce019403e80cb24021bc406f80e300f631b44c98c8a81c710d406b93592606179444c885081bf0474084807b00ca037c0ad80b119b9037e03381f502da32ec1838c8a81b702c466e8d1b02b60d72065c10900ce032c238927d0c26347a065c07b00fa185c0658b1102064af2065c07b00ce338c83f8cdc80f7019406580e700f601f43e68d1f00fa1f34033938701620c7464840cb80ca019c03e801701a6037c0a9950701b61f3406540db81b601f206fc07f00ca034c03e801722261d840b280cba73e2eb2032c01716a2019c0658c0b08e22fb403e87cf002e4c3c03240cb80fa1f3406580f317d9032e00b8b5100ce49f43098c0680cf01f407180cb00ce053c06f8bec80cf01f40718821123a442400b80df171651aca0093e102e21d9c0338cde81bf01f40eb80cb80fa1f3c03e930f0196038c08f80df17da042400b806581ce019206fc10901c62084884882300fa4f840b280df19bd047e065810901c6208c67180df1815032e03e862f0196040c95340cb80fa208408490bf02e24ffc31781ed1176153408f86510002145428d85190c0e032c2ac80350b8a1db42cd411f80fa1534410891d0291042600b809481c7538c03e87cf002e185c071809502b64ac403e92d3004215e419280f701de3c22071c07d0c2e1f3c41280871042442400b8bad02b60f74071862f217e241c32c40e39816005c5d6807d0f9e4f849878d2080fb01f4071801704460614a978017044606140ad819100ae0c840c4818f037602f406c80891d1e3a84a9f954880fb0c9402f406d889e520a00bc15102060424192818900be005c06b811303225034413882510aa21ac036807d064206ea089c7ad087a3eec006410986360602081c7cf01c7063c18d81810f96038a06fd39f0206034a064c5dd012901d606f80750192185488094ab1915037e08480c915ea037c03ac113023e3304064913308b6221448e80752802083c60540758226047c66080750212114c064913308b6221448e92f703161dbc06993210266302a08fc10908a6044c59b80c92266116c442891d25ee062c88494571816047c3b7937701a5047e089810908a62cdc0648c912266116c442891d25ee062c88494571816029c5d683e32692179488040c98226047c68f94ab0191047e216845b021201d42298885110e247408f412b87d60552064c0c90212044c8a08b368193050406983cb0212050c569814101a604ac229845d110a247492380c88287050401280d282830424588812b087e044c59b842d066a0fb4a4e412b82122b04095810902262cdc1ad8074825704240898b37085a114c19d818a82331df404a4109822601d42ab91e9021204641918c4a823304243b68323268e313a089d34b00eb044c0c4803108a601d439d818e82270c740c080570322505c0c7406580ca06bc33887fd1f7d034605887c9255d02c60a1802b0256034408980b1012a0464315855d0b9e4fec4108140828700ac09580d10286056459b4143805604ac06881570286056608980b1012a059408c4143828632420abc629286e20d449387cf0293185c97b92350069050e1838cc082831f34079861324fa4b4c6364119a50200d496981188163177499e83f10c26050401a92f71242249c411883528d605c40f3815302d64e2c05841418bba18ac2ae93c302ca4fec0a98817166d044e069876f273e500404a89270bba20d403f800528d618ac2ae827302e2044c0a085b2805704ac01580d30ede4e7c0c39401012a062c49385dd0c56157441a946b02e2019c2d982730d9a1d0c089402b82560344099890f110a00ac0a1953919024b4ca6d8d0c828704cc442882102862bd45888b2729462b941b481531261050e30b80fb231e1db40c585cf25ad00ae0158cb129562c0a015c12b01a204cc41080010896050c0a4949319a6320412c830103de30fc0158095017a52f20a4c30915e9050e0958133110a050ca9c8b26828704ac0998821132504ce3149109123a51ac3e192f705f904ae06886290302005c0c4812b048e109c3828309030504ae0c480170c52547c0c88611229e243c8849437060e060a068c629213620bc44380d10256005c0c49539286e00e4123412b81a2015c071c4e70321034684d8887105e24849c3882b12364bf4068946b02e218a497b87c30ece019c690931f28f23422068d387104e2154071909b105e51ac0b889210c524bdc3e187670ede019c06980350316002c0819201286e337c3788cbd01a20c2c625411f87464bdc0c54119a5023232084c3e108a608a40c58d211502046460480c3885a1164442891d265618a488482050f02221c88888232a0e18549d3912522824f44345874d006e06d4084817702e6030c3b586e909c10466a94807e81fb152c74540f782864e42072d29900fd034e14480e519da01fc06991e881cb0a243e780dba61e01fa069ccf705121534a558b1c819f) (ReplayFast.packedGroup 6 0xc6c050807580ea3d92050c081011201ec18d806d01b20c940778e870142011e3e7831106420c94a79804729e9028603d831b064a03bc040929d0a963f22040c07b063601b406c832501de0c4419080390102017c787920324163d947888f1d04ea3a12040c0a103b101ee05c806d06360c84040854b00f5020601c81d9039a184ca54935880f701ec18d806d01b20c94077862d010203cc745807d023102063e7869280ff175424c807e80f702e418d806d01b20c441908325010202a43e780ed00f6011ca79407b81720c8418d806d01b2020405480c500f603ec5dd82ab01821bc490086f9178d03b6190831b00da036404080a90f9e0c9407780f31e8d0316190831b00da036405c808101520c940778f07018a03ca054c03903b202a40e640c58f9e031205cc0b90f9e4bcc05c80890f9e0c6c03680d9064a03bc1908693017a03cc07e40c58cba0d7c271919881131f3c044808d008e025205cc31b00da0c8401c8031017203ec062826d01da090ca54899281db0aac176909b10b5031618d8321006202e401c80fb00da03640f5406d897601b404a807b06360c840df8201020a10d4021815b044e04a40b6406d80f60c6c19084bb006208040df82410556089c21781052906214491f829b1ef601b413840a9886a03ec093863d1002179444c407b86360c94077831100f6121401c409f8baa029202ed441012900f621a9332803f01a4140401d8646017404f8325063a0074a94800d015200f430a801f015e0cf437c81d9125a0a02057d2f704f1007e01e89211252444444792fd08ae07fa00ec01d0c6655cc00f81a70bdd027e19281bf04a610ac1f0911b00d209f202ec31d064a015c04f8313023a02bc02e82eb03fe0c6419c80c3041502be02b82bf04a609c415b83e10185017602b805d2ade03b202ec03d25fa1be448b891b10aa223ca3c819500ba4c0a054c2fb03860bec1a2409d811e07840a5408f813a3dec04e83ed07e2023c05780a901f2098407f818b00aa151c3b6800503a209148c780f501f6000c0ca8309018903fe0ea899e81f302741f683f1011e02bc1de81d5005e267c01f408f813a0fc41f683bd01f20154017808f03864914a4981be811f02741f880f900aa03fc9bb81e10102023ca518885110e208ca4982dd04e1023e02a825301b2023c079951a81ff02741f880f903160fb40f080db01fe070c04b876d205a0014081c1d124a503fe01783bd223503e609a809d80520154104802900aa0c740148055062600a402a809d014602bc07c81d503b60ef404080ff050e07fc0ca8343012e0a0c4268859020e03d4081825b04c1040e09b817481ff078407c802900aa02bca1483bd010203fc09e842b02060874ab7829a8207092c22b888b109e0a0c13f86d5044a51240568fde81ff015c16882c50c2a0cf437c81988053047401440f981f20ffc1978065063a027a07cc02900ae070430a83f703c61d4c18d81d903925384487891d01f23d4c0e640f9a7fa491c0fb4009898e002207bc4c900110236046800881e714d400440e78b9a0022072c4c30011038e260800881bf133400440db8b860022069c4bd0011034625b8008819f12d400440cb895e002205fc4ab001102ee26880088163133c00440ad8996002204bc6dd0011023ea4981f880c7018c097408b81da2cba043c4390219006e00d824e80ff151489681c680fb022c004407b81ae03646314075897600c2035c3e31651019e03794e9246606b2009c013003602ea032c05700bd016e03280430862056c08281f31056246c412886b023a03bc05f913700b60862032c0650086041408e80ef07ba3c4a032c11d01de0414021815b07de07640df81390382016e3e58f268087010c01881b700b6098c2248065045e0904190861303c6069404480690c6a08e42e2951f048610d49ac882502ce021c07a94dd039d0196018805b04c601a411c8377087200c49e5824080b7010c032803903fa00c402d4065808600c4006822f087a1f2c18882410636553c056824303c603ec21a808902cd010e018802f023a08d4003810a80171db400540198032025a015c02b07ca0f841e78b9480570d945ae4021811e002200bc59f0bd61672004c01700ea091c2a58075002e091c32f8075002e0024669824700420e846864021802e01d40158c81048e173c6848021164e0ddca06402b802e01d412385cf1a124bdc00b8075048e00849698d0d08722c9c49088232796341a004c075002e091c00485bd0bba173c5cf8d090c4a1db40be817102fe05ec069864717f9002600b8075001234341238617269d00263a9801700ea019468687a7048e185c01581ed0c5e00242e7855d0c0e019c03d934d19a6010c0358b9e80f715742e78761088203fa021c02b001201d400b82470b9e07b40328d0d0f4e185c317855d0c0e019c06984310086179423d4067834e4aa428f82948013005c03a8d09005601ec5cf85c50eda1894033800919a501ee03a801701ca091a033c01700ea019468687612066005c03a80651a1a34243b68625048e00ac31785bd0bba2e7c03f80f9000a113410681710b5e0ebc1d5817d19a61d8480c8ffb1fce0f94903402b80ea005c0108bfd0056341a032c075002e008459393cf1a750086032802100fd019603a8017265a091a010c075002e091ca948bfd0042)) (q (ReplayFast.packedGroup 6 0xc08e8027006202540178075000e101c0088019003600340148317245900a62038e910a62151c1ba828f052e1cbc392807d025a3adc754818d1d763aac06c8060801b009c0188011012a003408e8075000e101c00c816f061a3de200dc027000e00c41508406803300b42a38f890052047409181251e9a3c2418b87848023009c0188007080e025403a811d001a0044007801b0072151c0558f891d3a048c00c8f4c8073009c04a800d0062001c203801b00ea00b603e802985423a7200dc02d04d2012c022805300a2006c2a3807d1d0a3abc75480d901ae1a546b6918480370114025800f002204747488019861a046a003c027012a01d408e80071f0a006402580451e263ab403e81250a8e3fc200cc027006204740068007012a01d47c2801b005e474c7cf8019133e062c0bd833b04c1006608e807d0d9d00360138031023a001c021800d08021eb40348018804f00c4014811d004e001c1f98100804f009c01f811d0572001c39d8038804f00fc0e1802704a6077c0064027846a095c017804304c20d5412a861b045a01e43a5875d004e151c12993cb04262084059891d015d009e013809704f2036c04f403f809a0474017800708aa221c41194930072047402a83ff005e001c22a88871046023c0b68153016a00fa02ac11d000e0372013c05700aa009c009801f000e53da02bc055004e18c402b801f000e533c2e980731b961dec0a640558ba601540ce80010aba11bc31881e502d207c4280856f00b501560ce855d299e11bc3bd81e907e21f440a681e503e205a2013c3f301390096044805f15aa114c0418b13004e2cf40128b1f00aa01ac02e405580be2b54215845300aa01b422c402780be2b5422980831626009402c8b1f00d60f84573825902562c140138af680b3017c56a845300b20152041c05500be2b5400f80831651017e02f8089803e2ca202fc0550c5e114c04d8b130142062c0528b3d014e025494c8b1f077e0cac04491b100be2c12053c45301424fb40c540a581362c4c052867f0129029622980a10316026c58980552532068458f40a181362c4c0508b3d0cfe0292050d377163e026c5898089160a527c050409b80aa026c04a9299014e00f2052c0a70129026e04d82931679026e22987ad00d62cf430a842b00aa1ae404d81530e96444c051d11b006902861a48094811301541c492d315ed020e036953880bf05c49f34017853a005a021c01f00be004c02a844d00864ddc0c586250b8a1db4296817c80bf0d64009805f26ee062c7bd9599047501fe31291050f85019e30b85db0aee159c2ba949a807b19c40058004807703bc011402b8ca20e5a00ec0e51d71004e015801300fe00f403393f906460d8401e801d00fe00ec015806727f20c740418a8d018500760158089007601fc192803d00ce4fe4191801d0c2e06dc18e82930f921d1c2038c5101c23392033c03d00ce00f418e807f0076004c5ea8a010112324c30992b518e20a4c0618c9a807b00ec18e807f064a321404481b7003a04741918313196a343c15580a1007a022a050cc43190a185c14987c919ae101c3a380e0805702241f2802a80e30394803402b877a02240db8013064a0c7400e811d0aae0c8c189802b00ce2efc60c80a10f92022c62092fd00e2243a050c323064a00ec621801d0aae17f2033c3e3011100ee01d83230112004c18e801d26960d449408bd9178e10a4496403b81124a04191808900260c9400e8bbf0c2e019c2ed80970075027e3b692f724b21e72044c01d25660252041cd2727f2326a033c37f0039010696d801c8013002486580bb219d002607b800921d5004e00e932d003a0bdc00e854d003a18bc18e810f258244542268013010603ac00e4013803a18bc087911508320c8c009813f0262028c2f980cd0081004e960813f0026019a041d42b036203c2040c0d31d6501fe03f91e9003901fe2a6801c808f011c759407ba1be435c7628fbc80b7403c81b80091d7d00de02d8037200e02fc80a403781c6033c8004027a8f20aac443843910464444432950727a2449401b814502be1d34013407582b6010a032c01d00a9016e80890030196408201cc03904a501360ff804d04a5016603682ce808f408407b9002807300e40238059063a015202cc11d2282017c120404780720afc006845300ca090418e8055010654e4442910926ee09c4a2b8309033100e60238af70402185c02d87c9052631bc02c83d700ea025419d8c930c56173c01c80e700fa099c77b4075808e0804229933b17a61174036c1331109016e100861700b602542ee92d70401016e0e98c9704020f8c88d8459066e324a023c047012a08042ab8d7127da221c64983a30b9e029464b40478402155c0b08200807b1be497e891710aa00f201dc3e5007500e62a8809e803f000c19284bb00a9000e023832500be016c0238039000601b418d807511ca090ca72801e80eb011c01c806d06360c8410c81c1024208ba02dc04706361eb421e87cb0226186c00680950f721d2c02d40478006152c088400386360c8403d80810f9e02240508047015203b403f8075000502a62a58080814302042a5807b063601b406c832501de0c8405080231f263c3a050c07b063601b41928311064203640778e910ae24c8c787408981020c6c03680d9064a03bc0448e850642) (q (ReplayFast.packedGroup 5 0x4bdc8c78921124e208c24b8835010e080a007c01b009a00aa005c7330e42017a003c00b000e034405890148017404404090208013004c15280bc80073e847d280cf1f450006009804d001a009c0018001000a002c03e808d0eda2d92000c003000201340138013017a0034081801b008e02c40384003809601340138013017a000475780031d6e038c00d8046800701340138013017a000c00d8eb2800701142988733007d00060048043004e003400984bf009a0254000802100fa01a2000c04d004e004c05e8d350026002402880270002003c013800900260064012804d017a1cb400180110a123a1200cc013001201440138001009a00bc05e80110032033c3998eb68033159c0228d351d621484748800f809e003a008c04d004e004c05e8009005e3aca007c567008a031c30340098036011400840079d6e033c75840038006006c75c80d12045000e80b801b0006001c00e8eee800f000c07290228007000c0038e6d1c7a1a6404c40078036402402580090006378c00780611bc6001c02290e30c0e037c2b390ea801f45cc00480030a3e1474007891f000e438c07480df21d615d42bb908f1f0243c485490f31f36018c88f9324801f17cc0048003001a003c01690e2801f012c39980308013000c6f18ee11df2353c34c848f008a003c4898faf001a144c02b40039bc6000c7708d4f00123bd40568eef00323bfc02585130ad9006600487951de9002600485ab0aee0d8c03240098daa247c7688d4f1bc645cc2bb8ec701d23a7c02285750ace012c2908eff0c0e3a6c992851d1072065c77e40039bc602c40048019004200cc01c891f22e615dc02285750ace000c7cc81b90081000e02585130005010605880bb0922378c72e90a31f9243a403d8521264a1b247be883921ce210c6e14039803216ac2bb83628067002400c80b10176437c7328de30096144c2b781c4803302c405d86d500ca010486f8019123e0b4c85385190a2e3dfc8b990ed210a370c4228849107600cc3fb808501220ae40778f48803302ec058806521be39946f18053008a15741a040098daa002405890c5005e434a001c0030c0e006401c4069a7da2b8a015c04500ad000e015800280cf019c00140658192000a030c0d50005017e049800280bb4d2c001405ba382000a02cd1e90005015e8bb800280ab474400140538c56000a028c649000501362ee8002809718b400140458c2e000a021c7cf000500fe32d80028073196400140318caa000a017c653000500b606f90ea80531db403f40278bb6000a00dc54b0005006600185db000100468f08002801b173c00140079226003c955400380ca) (ReplayFast.packedGroup 4 0x3c04a804b0026006c02e8011003e006400080050006054c0ad8cdb008a005c1b4803f1a261cb401d40038096007c02e800b0022001400d80031f1201540798d128007001400d8011003e00640258013003e0174008801b008a016c02a800d0aee00fc2de803500061db40038d130e5a11341d491af002a008a002c04b0036016c009804b003654bc02e800d006a0154001800b00fa004400f80190eda4a04002800917d60ea42d7901101e63352004c04b0026006c00680550006007c0088001025603bc0048e8507723c5a00cc04b00b600340a34017809600041f5801b00ce016a008c01b00b2004c02e8035085600a2005c04b0026002c00d805b001a00f2005c04b0026005c00780010642002c02e801b00b6003401a801906a200445594019802601dc55f40178096004c02e9377006a113410681710036016c02a85bd00060d3497b400b80360164009805d00020c84045800f159210ac1f180a28013004c08b850f00490006025801b0002016a003cc0502f6005c9f040038026000c00f818a800712440018007003600dc00780088007124400392ad001e006c0098049091e07440028595016e01bc0014007800e124400540078922006c00340118c2a10e4313876d103a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35107 : (runProg 6 (evenMask 217) (s35107,get4 s35107 0) p35107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h31 h60 h63 h64 h80 h88 h102 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R Z7444 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4345,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1462 u124 124),Z5262,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z141,Z3596,(R Z7538 u64 64),Z141⟩,⟨(R Z1011 u24 24),Z4565,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1734 u42 42),Z5454,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2522,(R Z6708 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z322 u39 39),Z3830,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1192,Z4815,Z1192,Z1192⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5693,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2764 120),(R (R Z6886 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z524,Z4080,Z524,Z524⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨(R u106 Z2183 106),(R (R Z6110 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7158,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7462 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5328,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6500,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z177,Z3644,(R Z7596 u64 64),Z177⟩,⟨(R u88 Z1032 88),Z4675,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 Z1808 103),Z5510,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R Z6763 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4843,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u103 Z2021 103),Z5777,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z6942 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z551,Z4203,Z551,Z551⟩,⟨Z1391,(R Z5003 u102 102),Z1391,Z1391⟩,⟨Z2215,Z6204,Z2215,Z2215⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7479 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z931,Z4470,Z931,Z931⟩,⟨(R u93 Z1533 93),(R Z5364 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3722,Z7741,Z194⟩,⟨Z1114,Z4741,Z1114,Z1114⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6793,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,⟨Z1309,Z4892,Z1309,Z1309⟩,⟨(R (R Z2055 u39 39) u56 56),Z5988,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u49 Z2908 49),(R Z6991 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z574,Z4236,Z574,Z574⟩,⟨Z1415,Z5198,Z1415,Z1415⟩,⟨Z2249,Z6288,Z2249,Z2249⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3542,Z7513,(R u1 Z99 1)⟩,⟨Z984,Z4516,Z984,Z984⟩,⟨(R u88 Z1641 88),Z5421,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2490 49),Z6624,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z266,Z3767,(R Z7802 u64 64),Z266⟩,⟨Z1146,Z4787,Z1146,Z1146⟩,⟨Z1852,Z5612,Z1852,Z1852⟩,⟨(R u120 Z2660 120),Z6843,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z488,Z4030,Z488,Z488⟩,⟨Z1342,Z4942,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6050,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2991 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z611,Z4296,Z611,Z611⟩,⟨(R u60 Z1431 60),Z5225,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2286,(R (R Z6328 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3326,(R (R Z7417 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3399,(R (R Z7448 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R Z771 u80 80),Z4350,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1469 29),Z5271,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩⟩,⟨⟨Z158,Z3616,Z7549,Z158⟩,⟨Z1017,Z4572,Z1017,Z1017⟩,⟨(R u106 Z1752 106),Z5462,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2526 49),Z6720,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4821,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1940,Z5711,Z1940,Z1940⟩,⟨(R u120 Z2775 120),(R (R Z6902 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z533,(R Z4088 u102 102),Z533,Z533⟩,⟨Z1370,Z4980,Z1370,Z1370⟩,⟨(R u106 Z2187 106),Z6132,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3054 60),(R (R Z7194 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R (R Z7466 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z898,Z4422,Z898,Z898⟩,⟨(R u29 Z1502 29),Z5341,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6512,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z182,Z3651,Z7618,Z182⟩,⟨Z1042,Z4687,Z1042,Z1042⟩,⟨Z1818,Z5519,Z1818,Z1818⟩,⟨Z2574,(R (R Z6779 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R Z4850 u102 102),Z1254,Z1254⟩,⟨(R u103 Z2026 103),(R Z5809 u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6946,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z558,Z4210,Z558,Z558⟩,⟨Z1395,(R Z5012 u102 102),Z1395,Z1395⟩,⟨Z2223,Z6220,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z936,Z4490,Z936,Z936⟩,⟨(R u93 Z1582 93),(R Z5373 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,Z6576,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z232 65),Z3738,Z7748,(R u65 Z232 65)⟩,⟨(R Z1119 u24 24),Z4749,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4005,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1316,Z4923,Z1316,Z1316⟩,⟨(R u103 Z2063 103),Z6004,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2942,Z7017,Z2942,Z2942⟩⟩,⟨⟨Z585,Z4256,Z585,Z585⟩,⟨Z1419,Z5208,Z1419,Z1419⟩,⟨Z2260,(R (R Z6300 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u120 Z3304 120),(R (R Z7403 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7518,(R u1 Z103 1)⟩,⟨Z989,(R Z4520 u102 102),Z989,Z989⟩,⟨(R Z1655 u80 80),Z5429,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),Z6648,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3774,Z7809,(R Z294 u78 78)⟩,⟨Z1164,Z4793,Z1164,Z1164⟩,⟨Z1857,Z5638,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6850,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4044,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1346,Z4952,Z1346,Z1346⟩,⟨(R u106 Z2165 106),Z6064,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7085,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4318,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1440,Z5233,Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R (R Z7421 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7453 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z776,Z4364,Z776,Z776⟩,⟨(R u93 Z1484 93),(R Z5283 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6426,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z162,Z3620,Z7554,Z162⟩,⟨(R u88 Z1021 88),(R Z4599 u102 102),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3874,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4828,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1950,(R Z5720 u102 102),Z1950,Z1950⟩,⟨(R u63 Z2802 63),(R (R Z6933 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,⟨Z1380,Z4986,Z1380,Z1380⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨(R u60 Z3061 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R (R Z7470 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z906,Z4446,Z906,Z906⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5350,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6532 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z186,Z3690,(R Z7722 u64 64),Z186⟩,⟨(R u93 Z1077 93),Z4704,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3976,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1267 29),(R Z4859 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R u120 Z2883 120),Z6952,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z562,Z4215,Z562,Z562⟩,⟨Z1407,(R Z5024 u102 102),Z1407,Z1407⟩,⟨Z2236,Z6244,Z2236,Z2236⟩,⟨(R (R Z3182 u61 61) u64 64),Z7310,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z7490,(R u65 Z69 65)⟩,⟨Z958,Z4494,Z958,Z958⟩,⟨(R Z1604 u127 127),(R Z5384 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2475,Z6592,Z2475,Z2475⟩⟩,⟨⟨(R u14 Z249 14),Z3758,(R Z7758 u64 64),(R u14 Z249 14)⟩,⟨(R u88 Z1125 88),Z4773,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1838,Z5593,Z1838,Z1838⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,⟨Z1323,Z4927,Z1323,Z1323⟩,⟨(R u120 Z2073 120),Z6016,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2957 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4270,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1423 60),Z5212,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2270 106),(R (R Z6312 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7407 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z7522,(R u65 Z117 65)⟩,⟨Z997,Z4533,Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5437,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6664,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3800,Z7833,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4801,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1864,Z5657,Z1864,Z1864⟩,⟨Z2734,(R Z6862 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,⟨Z1352,Z4956,Z1352,Z1352⟩,⟨(R u106 Z2174 106),Z6076,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3009 60),Z7092,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4326,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z5242,Z1445,Z1445⟩,⟨(R u109 Z2314 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,(R (R Z7436 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R (R Z7458 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),Z5316,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z166,Z3637,(R Z7563 u64 64),Z166⟩,⟨(R u88 Z1027 88),(R Z4603 u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z1796 103),Z5494,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2551 113),Z6742,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3878,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1241 88),Z4836,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2010 103),Z5745,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6938 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z546,Z4190,Z546,Z546⟩,⟨(R Z1385 u31 31),(R Z4993 u102 102),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2211,Z6184,Z2211,Z2211⟩,⟨(R u60 Z3068 60),Z7267,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R (R Z7474 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z923,Z4451,Z923,Z923⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5357,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2440,Z6544,Z2440,Z2440⟩⟩,⟨⟨Z190,Z3706,Z7733,Z190⟩,⟨Z1095,Z4737,Z1095,Z1095⟩,⟨Z1826,Z5540,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z392,Z3988,Z392,Z392⟩,⟨(R u93 Z1287 93),(R Z4870 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨(R u120 Z2887 120),Z6969,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z567,(R Z4220 u102 102),Z567,Z567⟩,⟨Z1411,Z5049,Z1411,Z1411⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨Z3207,Z7318,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,Z7495,(R u1 Z89 1)⟩,⟨Z967,Z4508,Z967,Z967⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5410,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R Z2484 u80 80),Z6604,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u14 Z262 14),Z3762,(R Z7775 u64 64),(R u14 Z262 14)⟩,⟨(R u88 Z1134 88),Z4779,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u60 Z2643 60),Z6839,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u14 Z470 14),Z4025,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1330,Z4935,Z1330,Z1330⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨Z2979,(R (R Z7074 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z601,(R Z4280 u102 102),Z601,Z601⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨Z2277,(R (R Z6320 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3320,(R (R Z7412 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z7532,(R u65 Z127 65)⟩,⟨Z1004,Z4546,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z306,Z3818,Z306,Z306⟩,⟨(R u88 Z1180 88),Z4807,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1869,Z5666,Z1869,Z1869⟩,⟨Z2754,Z6869,Z2754,Z2754⟩⟩,⟨⟨Z518,Z4072,Z518,Z518⟩,⟨Z1356,Z4964,Z1356,Z1356⟩,⟨(R u106 Z2178 106),Z6096,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3041,Z7122,Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4331,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1453,Z5253,Z1453,Z1453⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z7440 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R (R Z7445 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4346,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R Z1463 u124 124),Z5263,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z146,Z3613,Z7546,Z146⟩,⟨(R Z1014 u24 24),Z4567,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1735,(R Z5455 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z6712 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3854,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z4816,Z1193,Z1193⟩,⟨Z1934,Z5696,Z1934,Z1934⟩,⟨Z2769,Z6888,Z2769,Z2769⟩⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,⟨Z1362,Z4974,Z1362,Z1362⟩,⟨(R u106 Z2184 106),(R (R Z6112 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3049 u124 124),(R (R Z7188 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7463 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5335,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6504,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z178,Z3645,Z7607,Z178⟩,⟨(R u88 Z1033 88),Z4676,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 Z1809 103),(R Z5512 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4844,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R u103 Z2022 103),Z5781,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z6943 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z555,Z4204,Z555,Z555⟩,⟨Z1392,Z5006,Z1392,Z1392⟩,⟨Z2219,Z6208,Z2219,Z2219⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R (R Z7481 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z932,Z4471,Z932,Z932⟩,⟨(R u93 Z1535 93),Z5367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6564,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7742,(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),(R Z4742 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,(R Z5553 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,Z4896,Z1310,Z1310⟩,⟨(R Z2056 u56 56),Z5992,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2921 113),Z6998,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4247,Z579,Z579⟩,⟨Z1416,(R Z5199 u102 102),Z1416,Z1416⟩,⟨(R u60 Z2250 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,Z7515,(R u1 Z100 1)⟩,⟨Z985,(R Z4517 u102 102),Z985,Z985⟩,⟨(R u88 Z1643 88),(R Z5422 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2505 49),Z6632,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3769,Z7803,(R u14 Z267 14)⟩,⟨Z1148,Z4788,Z1148,Z1148⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨(R u120 Z2666 120),(R Z6847 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u106 Z489 106),Z4031,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1343,(R Z4943 u102 102),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2992 106),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z612 u80 80),Z4306,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1432 60),(R Z5226 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2293 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3327,(R (R Z7418 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R (R Z7450 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z772 u80 80),Z4351,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1470 29),Z5275,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z159,Z3617,Z7550,Z159⟩,⟨Z1018,Z4584,Z1018,Z1018⟩,⟨(R u106 Z1753 106),(R Z5464 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),Z6723,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3866,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1232 88),Z4824,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨Z2778,Z6903,Z2778,Z2778⟩⟩,⟨⟨Z534,Z4097,Z534,Z534⟩,⟨Z1374,Z4981,Z1374,Z1374⟩,⟨(R u106 Z2188 106),Z6136,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3055 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z900,Z4426,Z900,Z900⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5342,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),Z6516,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z183,Z3675,(R Z7622 u64 64),Z183⟩,⟨(R u29 Z1044 29),Z4688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5521,Z1819,Z1819⟩,⟨Z2575,(R (R Z6780 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3911,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z4853,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2027 103),Z5855,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2880 120),Z6948,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨Z2224,Z6224,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R (R Z7486 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z941,Z4491,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,Z6580,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7749,(R u65 Z233 65)⟩,⟨(R Z1121 u24 24),Z4768,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,Z5579,Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z6807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z4924,Z1317,Z1317⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6006,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2946,(R Z7036 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),Z4258,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),Z5209,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u120 Z3305 120),(R (R Z7404 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7519,(R u1 Z104 1)⟩,⟨Z991,Z4530,Z991,Z991⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R Z6652 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3793,Z7818,(R (R Z295 u78 78) u102 102)⟩,⟨Z1167,Z4794,Z1167,Z1167⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R Z6855 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u106 Z501 106),Z4056,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1347,Z4953,Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6068,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7086,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4320,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1441,Z5236,Z1441,Z1441⟩,⟨(R u45 Z2302 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R (R Z7454 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z830,Z4369,Z830,Z830⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6428,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z163,Z3632,Z7555,Z163⟩,⟨(R u88 Z1022 88),(R Z4600 u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1786 u39 39),(R Z5475 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z6734,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3875,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R Z4829 u102 102),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R u103 Z2004 103),(R Z5723 u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u63 Z2805 63),(R (R Z6935 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z543,Z4104,Z543,Z543⟩,⟨(R Z1381 u31 31),Z4989,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2199,(R Z6168 u64 64),Z2199,Z2199⟩,⟨(R u60 Z3062 60),Z7205,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R (R Z7471 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z907,Z4447,Z907,Z907⟩,⟨(R u29 Z1507 29),Z5352,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6536,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z187,Z3691,(R Z7726 u64 64),Z187⟩,⟨(R u93 Z1082 93),Z4734,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R Z5533 u102 102),Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,⟨Z1278,Z4862,Z1278,Z1278⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6953,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z563,Z4216,Z563,Z563⟩,⟨Z1408,(R Z5027 u102 102),Z1408,Z1408⟩,⟨Z2237,Z6252,Z2237,Z2237⟩,⟨(R Z3183 u61 61),Z7311,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z7491,(R u65 Z70 65)⟩,⟨Z959,Z4495,Z959,Z959⟩,⟨Z1606,(R Z5385 u102 102),Z1606,Z1606⟩,⟨Z2478,Z6596,Z2478,Z2478⟩⟩,⟨⟨(R u14 Z255 14),Z3759,(R Z7762 u64 64),(R u14 Z255 14)⟩,⟨Z1128,Z4774,Z1128,Z1128⟩,⟨Z1845,Z5598,Z1845,Z1845⟩,⟨Z2626,(R Z6817 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z459,(R Z4013 u102 102),Z459,Z459⟩,⟨Z1327,(R Z4928 u102 102),Z1327,Z1327⟩,⟨Z2074,Z6020,Z2074,Z2074⟩,⟨(R u60 Z2959 60),(R (R Z7069 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z593,Z4274,Z593,Z593⟩,⟨Z1424,(R Z5213 u102 102),Z1424,Z1424⟩,⟨(R u106 Z2272 106),(R (R Z6314 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z7524,(R u65 Z118 65)⟩,⟨Z998,Z4534,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6668,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3810,Z7834,(R (R Z299 u78 78) u102 102)⟩,⟨(R u88 Z1175 88),Z4802,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1865,Z5658,Z1865,Z1865⟩,⟨Z2742,Z6863,Z2742,Z2742⟩⟩,⟨⟨Z513,Z4064,Z513,Z513⟩,⟨Z1353,(R Z4957 u102 102),Z1353,Z1353⟩,⟨(R u106 Z2175 106),Z6080,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u63 Z3011 63),Z7096,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4327,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1447,Z5245,Z1447,Z1447⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R (R Z7437 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R (R Z7459 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4386 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),Z5317,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6444,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z167,Z3639,Z7582,Z167⟩,⟨(R u88 Z1028 88),(R Z4604 u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1797 103),Z5497,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4838,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u103 Z2013 103),(R Z5755 u102 102),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z547,Z4194,Z547,Z547⟩,⟨Z1388,Z4996,Z1388,Z1388⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u60 Z3072 60),Z7278,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7475 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z926,Z4452,Z926,Z926⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),Z6548,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z191,Z3716,Z7734,Z191⟩,⟨Z1101,Z4738,Z1101,Z1101⟩,⟨Z1827,(R Z5542 u102 102),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 Z395 88),Z3990,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1292 93),(R Z4871 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5978,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6970 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,Z4231,Z568,Z568⟩,⟨Z1412,Z5193,Z1412,Z1412⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨Z3208,Z7323,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,Z7496,(R u1 Z90 1)⟩,⟨Z979,Z4513,Z979,Z979⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5418,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2485 u80 80),Z6608,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z3763,Z7776,Z263⟩,⟨(R u88 Z1135 88),Z4782,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1849,Z5606,Z1849,Z1849⟩,⟨Z2644,Z6840,Z2644,Z2644⟩⟩,⟨⟨(R u14 Z471 14),Z4027,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1332,Z4939,Z1332,Z1332⟩,⟨(R Z2107 u42 42),Z6036,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z2982 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z605,Z4290,Z605,Z605⟩,⟨(R u60 Z1428 60),Z5222,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2279 106),(R (R Z6322 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3321,(R (R Z7414 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z7533,(R u65 Z128 65)⟩,⟨Z1005,Z4548,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5448,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6688 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3820,Z308,Z308⟩,⟨(R u88 Z1181 88),Z4808,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1870,Z5667,Z1870,Z1870⟩,⟨(R Z2755 u56 56),(R Z6873 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z519,Z4077,Z519,Z519⟩,⟨Z1357,Z4966,Z1357,Z1357⟩,⟨(R u106 Z2179 106),(R Z6098 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3045,Z7126,Z3045,Z3045⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4332,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1456,Z5256,Z1456,Z1456⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R (R Z7441 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,(R (R Z7446 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4347,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R Z1464 u124 124),Z5266,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),(R Z6400 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z147,Z3614,Z7547,Z147⟩,⟨(R Z1015 u24 24),Z4568,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1736 u42 42),Z5458,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2524 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3859,Z328,Z328⟩,⟨Z1200,(R Z4817 u102 102),Z1200,Z1200⟩,⟨Z1936,Z5700,Z1936,Z1936⟩,⟨(R u120 Z2771 120),Z6890,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z530,Z4084,Z530,Z530⟩,⟨Z1368,Z4977,Z1368,Z1368⟩,⟨(R u106 Z2185 106),Z6120,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R (R Z7464 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z883,Z4404,Z883,Z883⟩,⟨(R u93 Z1499 93),Z5338,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6508,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z180,Z3647,(R Z7611 u64 64),Z180⟩,⟨(R u88 Z1034 88),Z4685,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 Z1810 103),Z5515,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),Z6766,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3884,Z366,Z366⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4847,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u103 Z2024 103),(R Z5802 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z6944 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z556,Z4206,Z556,Z556⟩,⟨Z1393,Z5007,Z1393,Z1393⟩,⟨Z2221,Z6212,Z2221,Z2221⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z933,Z4472,Z933,Z933⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6568 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7743,(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),Z4745,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,(R Z5554 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4002,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,Z4921,Z1311,Z1311⟩,⟨(R u103 Z2061 103),Z5996,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2933 113),(R Z7000 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z580,Z4248,Z580,Z580⟩,⟨(R u60 Z1417 60),Z5203,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2252 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,Z7516,(R u1 Z101 1)⟩,⟨Z986,(R Z4518 u102 102),Z986,Z986⟩,⟨Z1645,Z5425,Z1645,Z1645⟩,⟨(R u113 Z2506 113),Z6636,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,Z3771,(R Z7807 u64 64),Z276⟩,⟨Z1160,Z4789,Z1160,Z1160⟩,⟨Z1854,(R Z5619 u102 102),Z1854,Z1854⟩,⟨(R u120 Z2673 120),Z6848,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4032,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1344,Z4946,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6060,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z7082,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4308,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1433 60),Z5229,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2297 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7419 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R Z7451 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z4352,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5279 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6416,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z160,Z3618,(R Z7551 u64 64),Z160⟩,⟨Z1019,(R Z4597 u102 102),Z1019,Z1019⟩,⟨Z1754,Z5467,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6725,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4826,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1946,Z5715,Z1946,Z1946⟩,⟨(R Z2785 u102 102),Z6907,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z536,Z4099,Z536,Z536⟩,⟨Z1375,(R Z4982 u102 102),Z1375,Z1375⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R (R Z7197 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7468 u16 16) u80 80),Z35⟩,⟨Z901,Z4428,Z901,Z901⟩,⟨(R u29 Z1504 29),Z5346,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6524,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z184,Z3677,(R Z7626 u64 64),Z184⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3923,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),Z4854,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2028 103),Z5956,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6949,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1405,Z5019,Z1405,Z1405⟩,⟨Z2225,Z6228,Z2225,Z2225⟩,⟨Z3158,Z7307,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z953,Z4492,Z953,Z953⟩,⟨(R u93 Z1591 93),Z5377,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,Z6584,Z2472,Z2472⟩⟩,⟨⟨Z244,Z3741,(R Z7753 u64 64),Z244⟩,⟨(R u88 Z1122 88),Z4769,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1836,Z5587,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4007,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z4925,Z1321,Z1321⟩,⟨(R u103 Z2065 103),Z6008,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z2947 60),(R (R Z7038 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4262,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1421,Z5210,Z1421,Z1421⟩,⟨(R u60 Z2262 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3306,(R (R Z7405 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,Z7520,(R u65 Z115 65)⟩,⟨Z992,Z4531,Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6656,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3794,Z7823,(R Z296 u102 102)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4799,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z6856,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4058,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1348,Z4954,Z1348,Z1348⟩,⟨(R u106 Z2170 106),Z6070,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7088,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,Z5237,Z1442,Z1442⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6344 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3337,(R (R Z7434 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R (R Z7455 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4370,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),Z5301,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6432,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z164,Z3633,(R Z7556 u64 64),Z164⟩,⟨Z1023,(R Z4601 u102 102),Z1023,Z1023⟩,⟨(R Z1788 u39 39),(R Z5476 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),Z6735,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3876,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1238 88),Z4832,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u103 Z2007 103),Z5738,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6936 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,⟨(R Z1382 u31 31),Z4991,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2209,(R (R Z6176 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3066 60),Z7208,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R (R Z7472 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z908,Z4448,Z908,Z908⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5353,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6538,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z188,Z3696,(R Z7731 u64 64),Z188⟩,⟨(R u93 Z1083 93),Z4735,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,Z5536,Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3984,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1281 93),Z4863,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R Z5970 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6958 u64 64),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z564,(R Z4218 u102 102),Z564,Z564⟩,⟨Z1409,Z5042,Z1409,Z1409⟩,⟨Z2238,Z6256,Z2238,Z2238⟩,⟨Z3205,Z7313,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,Z7492,(R u65 Z71 65)⟩,⟨Z960,Z4496,Z960,Z960⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5403,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨Z2482,(R Z6600 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u14 Z256 14),Z3760,Z7769,(R u14 Z256 14)⟩,⟨(R u88 Z1132 88),(R Z4775 u102 102),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1846,(R Z5599 u102 102),Z1846,Z1846⟩,⟨Z2628,Z6833,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z460 14),(R Z4014 u102 102),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1328,Z4931,Z1328,Z1328⟩,⟨(R u120 Z2075 120),Z6024,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2964,(R (R Z7071 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z599,Z4276,Z599,Z599⟩,⟨Z1425,Z5216,Z1425,Z1425⟩,⟨Z2273,(R (R Z6316 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7525,(R u65 Z125 65)⟩,⟨Z999,Z4535,Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6672 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u88 Z1177 88),Z4803,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1866,Z5661,Z1866,Z1866⟩,⟨Z2743,Z6864,Z2743,Z2743⟩⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,⟨Z1354,Z4960,Z1354,Z1354⟩,⟨(R u106 Z2176 106),Z6084,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3012 63),Z7099,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4328,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨(R u109 Z2316 109),Z6360,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R (R Z7438 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4388 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5318 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z6448 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z172,Z3641,Z7586,Z172⟩,⟨Z1029,(R Z4614 u102 102),Z1029,Z1029⟩,⟨(R u103 Z1798 103),Z5501,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4839,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u103 Z2015 103),(R Z5756 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z6940 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z548,Z4198,Z548,Z548⟩,⟨Z1389,Z4997,Z1389,Z1389⟩,⟨Z2213,Z6196,Z2213,Z2213⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R (R Z7477 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z927,Z4462,Z927,Z927⟩,⟨(R u93 Z1530 93),Z5361,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),Z6552,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3718,Z7735,Z192⟩,⟨Z1105,Z4739,Z1105,Z1105⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3992,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1304,(R Z4874 u102 102),Z1304,Z1304⟩,⟨(R (R Z2053 u39 39) u56 56),Z5980,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u49 Z2902 49),Z6988,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z569,Z4232,Z569,Z569⟩,⟨Z1413,Z5196,Z1413,Z1413⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3209,Z7372,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,Z7498,(R u1 Z91 1)⟩,⟨Z980,Z4514,Z980,Z980⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5419,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R Z2486 u80 80),Z6612,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u14 Z264 14),Z3764,(R Z7781 u64 64),(R u14 Z264 14)⟩,⟨(R u88 Z1137 88),Z4784,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1850,(R Z5608 u102 102),Z1850,Z1850⟩,⟨(R u60 Z2648 60),Z6841,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4028,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1333,Z4940,Z1333,Z1333⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2989 106),(R (R Z7076 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z606,Z4292,Z606,Z606⟩,⟨(R u60 Z1429 60),Z5223,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2281 106),(R (R Z6324 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3323,(R (R Z7415 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3594,Z7536,(R u65 Z129 65)⟩,⟨Z1009,(R Z4555 u102 102),Z1009,Z1009⟩,⟨Z1712,Z5449,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z3823,Z314,Z314⟩,⟨Z1186,Z4811,Z1186,Z1186⟩,⟨Z1871,(R Z5674 u102 102),Z1871,Z1871⟩,⟨(R Z2757 u56 56),Z6874,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z521,Z4078,Z521,Z521⟩,⟨Z1358,Z4968,Z1358,Z1358⟩,⟨(R u106 Z2180 106),(R Z6100 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7147,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4334 u102 102),Z724,Z724⟩,⟨Z1460,Z5258,Z1460,Z1460⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,(R (R Z7442 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3397,(R (R Z7447 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z767,Z4349,Z767,Z767⟩,⟨(R Z1465 u124 124),(R Z5268 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),Z6406,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z148,Z3615,Z7548,Z148⟩,⟨(R u88 Z1016 88),Z4571,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1737 u42 42),Z5459,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2525 49),Z6717,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3860,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1229 88),Z4820,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1937,(R Z5708 u102 102),Z1937,Z1937⟩,⟨(R u120 Z2773 120),Z6893,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z531,(R Z4086 u102 102),Z531,Z531⟩,⟨Z1369,Z4979,Z1369,Z1369⟩,⟨(R u106 Z2186 106),Z6128,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3051 u127 127),(R (R Z7192 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R (R Z7465 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z894,Z4414,Z894,Z894⟩,⟨(R u29 Z1501 29),Z5340,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6510,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z181,Z3649,Z7613,Z181⟩,⟨Z1039,Z4686,Z1039,Z1039⟩,⟨Z1815,Z5516,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6770,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3885,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1248 88),Z4849,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u103 Z2025 103),(R Z5805 u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2877 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z557,Z4207,Z557,Z557⟩,⟨Z1394,Z5010,Z1394,Z1394⟩,⟨Z2222,Z6216,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R (R Z7484 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z934,Z4476,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5371,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2466,Z6572,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7747 u64 64),(R u65 Z227 65)⟩,⟨(R Z1118 u24 24),Z4746,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,Z5572,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4004,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1315,Z4922,Z1315,Z1315⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6000,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2934 113),(R Z7015 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z581,Z4254,Z581,Z581⟩,⟨Z1418,Z5206,Z1418,Z1418⟩,⟨(R u60 Z2259 60),(R (R Z6298 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3561,Z7517,(R u1 Z102 1)⟩,⟨Z988,(R Z4519 u102 102),Z988,Z988⟩,⟨(R u88 Z1650 88),Z5426,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2507 113),Z6644,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3773,Z7808,Z285⟩,⟨Z1161,(R Z4790 u102 102),Z1161,Z1161⟩,⟨Z1856,(R Z5620 u102 102),Z1856,Z1856⟩,⟨(R Z2678 u124 124),Z6849,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z499,Z4042,Z499,Z499⟩,⟨Z1345,Z4947,Z1345,Z1345⟩,⟨(R u106 Z2164 106),Z6062,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2999,Z7084,Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),Z4314,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1434,Z5230,Z1434,Z1434⟩,⟨(R u45 Z2298 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,(R (R Z7420 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),Z4362,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5280 u102 102),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6424,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z161,Z3619,Z7552,Z161⟩,⟨(R u88 Z1020 88),(R Z4598 u102 102),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1761 u102 102),Z5468,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2529 49),(R Z6730 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3873,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1235 88),Z4827,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1947,(R Z5719 u102 102),Z1947,Z1947⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z539,Z4100,Z539,Z539⟩,⟨Z1376,Z4985,Z1376,Z1376⟩,⟨Z2197,Z6152,Z2197,Z2197⟩,⟨(R u60 Z3060 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z7469 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z905,(R Z4436 u102 102),Z905,Z905⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z185,Z3689,(R Z7711 u64 64),Z185⟩,⟨(R u93 Z1076 93),Z4703,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3938 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1261 29),Z4857,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2029 103),Z5960,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6950,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z561,Z4213,Z561,Z561⟩,⟨Z1406,(R Z5023 u102 102),Z1406,Z1406⟩,⟨Z2235,(R (R Z6236 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3181 u61 61) u64 64),Z7309,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z954,Z4493,Z954,Z954⟩,⟨(R u93 Z1593 93),Z5380,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,Z6588,Z2473,Z2473⟩⟩,⟨⟨Z247,Z3756,Z7754,Z247⟩,⟨(R u88 Z1124 88),Z4771,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6012,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨Z2953,(R (R Z7053 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R Z590 u16 16),Z4266,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1422 60),Z5211,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2269 106),(R (R Z6310 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u120 Z3310 120),(R (R Z7406 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R Z7521 u64 64),(R u65 Z116 65)⟩,⟨Z993,Z4532,Z993,Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6660,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3799,(R Z7832 u64 64),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4800,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1862,(R Z5654 u102 102),Z1862,Z1862⟩,⟨Z2731,Z6858,Z2731,Z2731⟩⟩,⟨⟨(R Z506 u78 78),Z4061,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,Z4955,Z1351,Z1351⟩,⟨(R u106 Z2171 106),Z6074,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7089,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4325,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,(R Z5238 u102 102),Z1444,Z1444⟩,⟨(R u109 Z2313 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7435 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7456 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),Z5305,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6436,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z165,Z3635,(R Z7560 u64 64),Z165⟩,⟨(R u88 Z1026 88),(R Z4602 u102 102),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1789,(R Z5479 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6737,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3877,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4833,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u103 Z2009 103),Z5741,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6937 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,⟨(R Z1383 u31 31),Z4992,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2210,Z6180,Z2210,Z2210⟩,⟨(R u60 Z3067 60),Z7209,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z920,Z4450,Z920,Z920⟩,⟨(R u29 Z1509 29),(R Z5354 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6540,Z2435,Z2435⟩⟩,⟨⟨Z189,Z3703,(R Z7732 u64 64),Z189⟩,⟨Z1091,Z4736,Z1091,Z1091⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3986,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1286 93),Z4866,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,(R (R Z5972 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6960,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z565,(R Z4219 u102 102),Z565,Z565⟩,⟨Z1410,Z5045,Z1410,Z1410⟩,⟨Z2239,Z6260,Z2239,Z2239⟩,⟨Z3206,Z7314,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3533,Z7494,Z88⟩,⟨Z962,Z4506,Z962,Z962⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5406,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R Z2483 u80 80),Z6602,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u14 Z261 14),Z3761,Z7771,(R u14 Z261 14)⟩,⟨(R u88 Z1133 88),Z4778,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨(R u60 Z2637 60),(R Z6838 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4016 u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1329,Z4932,Z1329,Z1329⟩,⟨(R u120 Z2076 120),(R Z6028 u64 64),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u106 Z2978 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z600,(R Z4278 u102 102),Z600,Z600⟩,⟨(R u60 Z1426 60),Z5217,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2275,(R (R Z6318 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3319,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z7530 u64 64),(R u65 Z126 65)⟩,⟨Z1003,Z4536,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z302,Z3816,Z302,Z302⟩,⟨(R u88 Z1179 88),(R Z4804 u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1867,(R Z5663 u102 102),Z1867,Z1867⟩,⟨Z2751,(R Z6868 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,⟨Z1355,Z4961,Z1355,Z1355⟩,⟨(R u106 Z2177 106),Z6092,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3018 63),Z7101,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4329,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1451,Z5248,Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6366,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R (R Z7439 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7461 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4400,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z176,Z3642,(R Z7587 u64 64),Z176⟩,⟨Z1031,(R Z4616 u102 102),Z1031,Z1031⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6759,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R u88 Z1244 88),(R Z4840 u102 102),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u103 Z2016 103),(R Z5759 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2871 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z550,Z4202,Z550,Z550⟩,⟨Z1390,Z5002,Z1390,Z1390⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7296 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z930,Z4464,Z930,Z930⟩,⟨(R u93 Z1531 93),Z5363,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6556,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z193,Z3719,(R Z7740 u64 64),Z193⟩,⟨Z1113,Z4740,Z1113,Z1113⟩,⟨Z1829,Z5546,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3994,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1307,Z4889,Z1307,Z1307⟩,⟨(R (R Z2054 u39 39) u56 56),Z5986,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u49 Z2907 49),Z6990,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z573,Z4235,Z573,Z573⟩,⟨Z1414,Z5197,Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z6284,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7397 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7500 u64 64),(R u1 Z92 1)⟩,⟨Z983,Z4515,Z983,Z983⟩,⟨(R u88 Z1637 88),Z5420,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2487 u80 80),Z6620,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u14 Z265 14),Z3765,Z7798,(R u14 Z265 14)⟩,⟨Z1140,Z4786,Z1140,Z1140⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R Z2651 u56 56),Z6842,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z483 u42 42),Z4029,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1335,Z4941,Z1335,Z1335⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6044 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2990,(R (R Z7077 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z607,Z4294,Z607,Z607⟩,⟨Z1430,Z5224,Z1430,Z1430⟩,⟨(R u106 Z2283 106),(R (R Z6326 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3325,(R (R Z7416 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z7537,(R u65 Z130 65)⟩,⟨(R Z1010 u24 24),(R Z4556 u102 102),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1733 u42 42),Z5452,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2521 113),Z6704,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z317,Z3825,Z317,Z317⟩,⟨Z1187,Z4813,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5675 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2762 120),Z6875,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,⟨Z1359,(R Z4970 u102 102),Z1359,Z1359⟩,⟨(R u106 Z2182 106),Z6104,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7153,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z4336 u102 102),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R Z1461 u124 124),(R Z5259 u102 102),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35107 ok35107)
