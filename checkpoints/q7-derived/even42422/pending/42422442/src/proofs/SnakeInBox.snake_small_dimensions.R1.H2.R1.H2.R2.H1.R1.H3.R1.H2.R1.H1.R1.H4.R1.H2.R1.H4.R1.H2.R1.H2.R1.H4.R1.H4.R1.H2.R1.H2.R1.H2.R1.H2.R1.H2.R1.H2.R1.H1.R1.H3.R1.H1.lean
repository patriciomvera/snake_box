import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880247) (lf 127557308317776) (lf 57349)) (node (lf 48929945346057) (lf 783715955963707422) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040648847) (lf 6124994647185017716744) (lf 16040648847) (lf 16040648847))) (node (node (lf 22541129293831) (lf 3162391) (lf 8707836071577133973542) (lf 22541129293831)) (node (lf 88253503491431971867082756) (lf 12080144436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101717107974297) (lf 8264952085320225423400) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 1153030365385375752) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 774698310208405636) (lf 3162439) (lf 7674737355146901635140) (lf 774698310208405636)) (node (lf 128105521160357) (lf 6641539514444890226704) (lf 128105521160357) (lf 128105521160357)) (node (lf 1564855) (lf 11677564974) (lf 1564855) (lf 1564855)) (node (lf 141302345474265) (lf 135249460641806) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 15944596496389) (lf 878285499884830736) (lf 1153056760912593012) (lf 15944596496389)) (node (lf 97318524510351) (lf 6641611576436974796824) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1153035863883120662) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1597587) (lf 1693418338862694456) (lf 134156257230956) (lf 1597587)) (node (lf 101715094446217) (lf 819747502097350696) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407855654) (lf 6715389548831227346974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206673) (lf 135249057988616) (lf 15101206673) (lf 15101206673))) (node (node (lf 92919001325703) (lf 3473695) (lf 1107993272284790852) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499739) (lf 117659019165736) (lf 499739) (lf 499739)) (node (lf 53332287234073) (lf 9003074032256896827400) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 96217938927759) (lf 3424599) (lf 8707908145663846449220) (lf 96217938927759)) (node (lf 11611234443) (lf 6641611572038928285712) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728433) (lf 963869282075770932) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 1153051256509267982) (lf 1876131) (lf 1876131))) (node (node (lf 10268876933) (lf 9663963152) (lf 10268876933) (lf 10268876933)) (node (lf 8781505959783715618958) (lf 7379562404179991855128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455614661) (lf 13288824902) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 107763280150566) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 13221568645) (lf 16510730430) (lf 1044931881579905060) (lf 13221568645)) (node (lf 10478020865789331144716) (lf 963864889196724268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642742935) (lf 8264952079822667284510) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832836805) (lf 828759097586679816) (lf 14832836805) (lf 14832836805))) (node (node (lf 7379454317793297612932) (lf 3375405) (lf 1044953872617767000) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 622659) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 855787295240175770) (lf 100067101294636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778315) (lf 114358605185036) (lf 778315) (lf 778315))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1153040265150922822) (lf 1224988445433233416)) (node (lf 97318390292645) (lf 105562780467216) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 9002893894868871446548) (lf 7852630117) (lf 7852630117))) (node (node (lf 47830836371463) (lf 864780748853870616) (lf 47830836371463) (lf 47830836371463)) (node (lf 864788446912512144) (lf 711654508132024348) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 128107668971721) (lf 828753601303609382) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906668716) (lf 15973351534) (lf 15906668716) (lf 15906668716)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 891809494383247398) (lf 2617434119)) (node (lf 86441664369572064459407374) (lf 11677319203) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543159) (lf 1008893184392658974) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367))) (node (node (lf 24740152582149) (lf 3473723) (lf 1153029269094957112) (lf 24740152582149)) (node (lf 10920940896786378440712) (lf 6715299469142098378768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12685058205) (lf 810743595539005486) (lf 12685058205) (lf 12685058205)) (node (lf 1843421) (lf 1153035863212032012) (lf 1843421) (lf 1843421))) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 1153056758496673872) (lf 7674638247921714299016)) (node (lf 8707709976289488486564) (lf 7895918115857467949080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 1008923970718318668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 129752439291926) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 118209782145171) (lf 756694358065217564) (lf 118209782145171) (lf 118209782145171)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388872717) (lf 1108013062084804712) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019665060905138) (lf 118760409858116) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1138821) (lf 1112522164304265398) (lf 135253889826896) (lf 1138821)) (node (lf 48932092846101) (lf 864777994370547742) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002839869819446395028) (lf 8265105201110486532124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130855843971214) (lf 90169080578056) (lf 130855843971214) (lf 130855843971214))) (node (node (lf 40133852274697) (lf 3375385) (lf 1153051258119880742) (lf 40133852274697)) (node (lf 88255274414894044026257412) (lf 100060658950198) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288703145) (lf 819747496258879528) (lf 106115288703145) (lf 106115288703145)) (node (lf 972895731106496662) (lf 9002947931467330224136) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1171471) (lf 3293511) (lf 9002902928456405270596) (lf 1171471)) (node (lf 128104984289417) (lf 711647911062257680) (lf 128104984289417) (lf 128104984289417)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 972874286065451022) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10182836929063844724740) (lf 774698303698001936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 131403519221927) (lf 7895990173451506008088) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259986953) (lf 10403086356) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 11812503588) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1409359877) (lf 208914994790460) (lf 135255903092846) (lf 1409359877)) (node (lf 828746454143238280) (lf 1008913530189774888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107957927) (lf 7895981169550786134046) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151123) (lf 6789140484234552836104) (lf 5839151123) (lf 5839151123))) (node (node (lf 92918464454789) (lf 3195173) (lf 1044943977013116998) (lf 92918464454789)) (node (lf 30239724216359) (lf 12886237248) (lf 30239724216359) (lf 30239724216359)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 1153055654153191432) (lf 15101272279) (lf 15101272279))) (node (node (lf 10671480971) (lf 3391835) (lf 1153055658179723332) (lf 10671480971)) (node (lf 15771984011) (lf 7084360451406527102992) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151800) (lf 117659824472116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515))) (node (node (lf 12147990677) (lf 734172511369134104) (lf 12147990677) (lf 12147990677)) (node (lf 97318524526737) (lf 105563317338136) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311039013063) (lf 15570526312) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8560118002699601379364) (lf 11074183301)) (node (lf 103914386137229) (lf 1008913530458210348) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564237461) (lf 972874285662797832) (lf 14564237461) (lf 14564237461))) (node (node (lf 1006739467) (lf 3457327) (lf 1108004267401068632) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 134149814779916) (lf 1810587) (lf 1810587))) (node (node (lf 79724190736521) (lf 3309929) (lf 9003074066341757288518) (lf 79724190736521)) (node (lf 130303739125925) (lf 9664299024) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8707800032884510294036) (lf 7852564517) (lf 7852564517))) (node (node (lf 84023517546404981246148614) (lf 83567984533528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405331) (lf 7084306414808068325404) (lf 3691405331) (lf 3691405331)) (node (lf 8560262142083443769540) (lf 936849887965347896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1648378493627318318) (lf 107764488110136) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 1062946280223637542) (lf 10134560903)) (node (lf 104464276209806) (lf 864790095440904244) (lf 104464276209806) (lf 104464276209806)) (node (lf 35737953542185) (lf 123155906297886) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 42333143932933) (lf 3408193) (lf 1153030368606601272) (lf 42333143932933)) (node (lf 92919941079177) (lf 7895891089861657165840) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592311) (lf 7084369475098456277038) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1153003977508569102) (lf 6510338079) (lf 6510338079))) (node (node (lf 1204243) (lf 3219847) (lf 8781713147352444665944) (lf 1204243)) (node (lf 8707709976289488437388) (lf 6641584554839210524696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512007) (lf 10402988040) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145159) (lf 819740898585133084) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740197) (lf 810733699934355484) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344237589254090412032012) (lf 78074452492296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852679221) (lf 134153572876356) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1138823) (lf 7986815065) (lf 130856380121176) (lf 1138823)) (node (lf 10330573028832560988180) (lf 963857187447791646) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638441930791) (lf 6641584558137745408030) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 107761266884616) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 79791760533807327459983364) (lf 3391773) (lf 1044936280431722552) (lf 79791760533807327459983364)) (node (lf 99517145063557) (lf 1008913531129298998) (lf 99517145063557) (lf 99517145063557)) (node (lf 7084382990303170461848) (lf 8265006128515753967656) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1777753) (lf 8707836055084459556872) (lf 1777753) (lf 1777753))) (node (node (lf 25840603750407) (lf 3391821) (lf 8707800059272789360708) (lf 25840603750407)) (node (lf 8560081976655523119240) (lf 92368640737296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 175926223028284) (lf 7379562419573154644020) (lf 175926223028284) (lf 175926223028284)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877))) (node (node (lf 10268876947) (lf 819744752043212816) (lf 10268876947) (lf 10268876947)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 57730333745221) (lf 1044920335768289302) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 127554355527716) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 2483134469) (lf 17249001711) (lf 17181884534) (lf 2483134469)) (node (lf 972878684850651272) (lf 810742501865848876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015777091735) (lf 783713201681711134) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309215443) (lf 792724803009429512) (lf 16309215443) (lf 16309215443))) (node (node (lf 110512261111941) (lf 3326245) (lf 1107994371796418630) (lf 110512261111941)) (node (lf 88859811120685952419553314) (lf 13423370312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548459) (lf 810742496027377708) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 7231790286609372577804) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11745222791) (lf 3375457) (lf 8707800060372300988486) (lf 11745222791)) (node (lf 59926403964941) (lf 98965710602256) (lf 59926403964941) (lf 59926403964941)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 118757188632596) (lf 1990851) (lf 1990851))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766697) (lf 8265105198911463276568) (lf 106114751766697) (lf 106114751766697)) (node (lf 119310502125705) (lf 16375832692) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742797) (lf 17181229094) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1105927) (lf 3260675) (lf 1153029267752779812) (lf 1105927)) (node (lf 990895282651873428) (lf 810743601377476654) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9076653868811560468630) (lf 7896071241543333707806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482261) (lf 1098975075229401096) (lf 16443482261) (lf 16443482261))) (node (node (lf 11476787339) (lf 3424565) (lf 140753327489132) (lf 11476787339)) (node (lf 57727112241189) (lf 14362894422) (lf 57727112241189) (lf 57727112241189)) (node (lf 499765) (lf 8265042159511796252716) (lf 499765) (lf 499765)) (node (lf 120960373571738) (lf 891809492638416908) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 114908697059465) (lf 3162479) (lf 8560262142076933308496) (lf 114908697059465)) (node (lf 130304007577765) (lf 6715317487938654404632) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495621) (lf 8265105220901695832128) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477))) (node (node (lf 87421443301511) (lf 1008889885857701912) (lf 87421443301511) (lf 87421443301511)) (node (lf 12282388627) (lf 6641602571436743295004) (lf 12282388627) (lf 12282388627)) (node (lf 8560262142083443769480) (lf 936856485035114564) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911023) (lf 127555697705016) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 8707691956389057855526) (lf 11208351879)) (node (lf 352291) (lf 107214463926324) (lf 352291) (lf 352291)) (node (lf 3825639465) (lf 6715398561528040243240) (lf 3825639465) (lf 3825639465)) (node (lf 103367511405016791359471638) (lf 9002893888271801679880) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 95117487743115) (lf 3522881) (lf 9002947957855609290808) (lf 95117487743115)) (node (lf 128104984289447) (lf 6346382602065745772560) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 53332555800657) (lf 101164599672846) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 12013707411) (lf 3441021) (lf 1153056759033544792) (lf 12013707411)) (node (lf 61027123585063) (lf 756688305382555672) (lf 61027123585063) (lf 61027123585063)) (node (lf 15503777927) (lf 1044920334828765192) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 7305739397988488773654) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 819740899189112860) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730827) (lf 1152999579059339272) (lf 16040730827) (lf 16040730827)) (node (lf 16443662517) (lf 118760544075846) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204363) (lf 7852597305) (lf 129757942218856) (lf 1204363)) (node (lf 101715094462613) (lf 13087522846) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 8264898036627138740254) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513254010118275088) (lf 127552476479496) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 79791760605869320014209028) (lf 3522845) (lf 972885283463430212) (lf 79791760605869320014209028)) (node (lf 125905692565637) (lf 105564055633984) (lf 125905692565637) (lf 125905692565637)) (node (lf 864792845495894168) (lf 109962437656616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973401673) (lf 8707908112678497615880) (lf 5973401673) (lf 5973401673))) (node (node (lf 9731956875) (lf 3211601) (lf 8560262135479863541828) (lf 9731956875)) (node (lf 1400875) (lf 7379472327789397770256) (lf 1400875) (lf 1400875)) (node (lf 141300197744825) (lf 105565196386356) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 8707836058382994440206) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 963849490866397200) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 7379517368183718068248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933703852041) (lf 1441947) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 135250937036836) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630814725) (lf 17181884654) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 1302683) (lf 900814494413422636) (lf 1302683) (lf 1302683)) (node (lf 135802102669463) (lf 7084360459103108497438) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564352149) (lf 8560036922513145774088) (lf 14564352149) (lf 14564352149))) (node (node (lf 110512261243017) (lf 3260711) (lf 1071971072335528016) (lf 110512261243017)) (node (lf 100617059377319) (lf 123156241842252) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564827) (lf 7084369473998944649260) (lf 1564827) (lf 1564827)) (node (lf 123709622395033) (lf 11812306956) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9346855575561) (lf 3490145) (lf 8560262136579375169606) (lf 9346855575561)) (node (lf 11068532857727317475340) (lf 100065222246416) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 680003) (lf 963870381587398710) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 135249863294996) (lf 7315726437) (lf 7315726437))) (node (node (lf 30238650327059) (lf 810731500307120152) (lf 30238650327059) (lf 30238650327059)) (node (lf 7084346957107568115856) (lf 6641539521041959993372) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 114912455598217) (lf 2097307) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 13960085584) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 1153049058962374692) (lf 4764803079)) (node (lf 10551816850382935736334) (lf 963865983540641827) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 31339772813337) (lf 7896107270340352737310) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269854691476) (lf 7305739390291907379208) (lf 1098999269854691476) (lf 1098999269854691476))) (node (node (lf 15944059559947) (lf 3473719) (lf 7305793459875714990136) (lf 15944059559947)) (node (lf 31338833158153) (lf 15033983072) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 7674674273965792755724) (lf 6510321693) (lf 6510321693))) (node (node (lf 114910844559501) (lf 3482023) (lf 1153049061915164752) (lf 114910844559501)) (node (lf 130304812884133) (lf 6198817661073102192664) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630279) (lf 13422395464) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 108861718052886) (lf 15906676901) (lf 15906676901))) (node (node (lf 118207768879239) (lf 10201096216) (lf 118207768879239) (lf 118207768879239)) (node (lf 29140480991253) (lf 8264916049926136627228) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663115) (lf 1044943975603830854) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13356032135) (lf 3457297) (lf 7674737338654227218470) (lf 13356032135)) (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 4362543129) (lf 95668786282536) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748119) (lf 8560181037701221892104) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 95118293082253) (lf 3227973) (lf 1153049060304551992) (lf 95118293082253)) (node (lf 101716705222821) (lf 702640711807500304) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 118756785979406) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 1153055660595642472) (lf 7748434236364146507923)) (node (lf 11142328842320922066958) (lf 6641602569237720039448) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933166964805) (lf 882790748511567884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1153022669743390742) (lf 15638257863) (lf 15638257863))) (node (node (lf 13745439023113) (lf 13087506460) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025317) (lf 864776895462899740) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730767) (lf 8559955857719852957704) (lf 16040730767) (lf 16040730767)) (node (lf 7986896951) (lf 134153707094086) (lf 7986896951) (lf 7986896951)))))) (node (node (node (node (node (lf 155659) (lf 16577781975) (lf 129756331606096) (lf 155659)) (node (lf 48932092846103) (lf 810737553727979550) (lf 48932092846103) (lf 48932092846103)) (node (lf 6936804533563976614036) (lf 963856087936237596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130855844004038) (lf 7305586267904576503816) (lf 130855844004038) (lf 130855844004038))) (node (node (lf 40133315338247) (lf 3211543) (lf 1153040263003439142) (lf 40133315338247)) (node (lf 88255274414894044227608610) (lf 864791194952532022) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288719529) (lf 98967321215016) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 7969930263337716285448) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 774704907479523466) (lf 3211591) (lf 7969885260326791331908) (lf 774704907479523466)) (node (lf 128104447385737) (lf 6715326490739862650896) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 17181032462) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 29139004497941) (lf 734173610343907344) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221931) (lf 6715398552731947221016) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453641) (lf 828747553117241358) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1153040261929697302) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 7158066364012550996100) (lf 1693418338057388088) (lf 135255768875116) (lf 7158066364012550996100)) (node (lf 119307280490633) (lf 864783498371137576) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407855638) (lf 7084324430306089467934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085524113) (lf 17180983304) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110511187370119) (lf 3490079) (lf 140750643134532) (lf 110511187370119)) (node (lf 8412526037914533249156) (lf 1008911876090257472) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516147) (lf 123156577386536) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 1153051256106614792) (lf 6510288921) (lf 6510288921))) (node (node (lf 10671497359) (lf 3490135) (lf 1153049061109858372) (lf 10671497359)) (node (lf 15772000427) (lf 7084333429808762830864) (lf 15772000427) (lf 15772000427)) (node (lf 141300197695665) (lf 1008905279020564532) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 1153056754067488782) (lf 1925351) (lf 1925351))) (node (node (lf 12147957909) (lf 10939924496) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959233624260750) (lf 864774696439644184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502125765) (lf 13959913552) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 108862791794726) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10000375941) (lf 17248821441) (lf 1062946280089419812) (lf 10000375941)) (node (lf 10478164998020038606868) (lf 963864884029186092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 135802505322663) (lf 98966650126366) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482329) (lf 882802293115224072) (lf 16443482329) (lf 16443482329))) (node (node (lf 7379454317793767399558) (lf 3391789) (lf 1062968271127281752) (lf 7379454317793767399558)) (node (lf 8486322024707362447522) (lf 1597516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548349) (lf 7379562415175108132908) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 118756651761676) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 8707908146763358076998) (lf 1225023080250851340)) (node (lf 97318390292621) (lf 8265042144118633463824) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613893) (lf 900825483691229248) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 7674737328758622568468) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447049751) (lf 864774695835664408) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446778294416) (lf 8264852999531353325596) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 119311039013001) (lf 1044926383417786406) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 16376004724) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 936845490657034278) (lf 4764917767)) (node (lf 855771350710796430) (lf 11678277678) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772715033) (lf 10603823134) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426915254343) (lf 9076626821371245559816) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 24740957921293) (lf 3522875) (lf 7674737348549831868472) (lf 24740957921293)) (node (lf 10920940896786378424328) (lf 7084234350616960499728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12684992669) (lf 7896017207143898185774) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 8707836057283482812428) (lf 15101304989) (lf 15101304989))) (node (node (lf 936845489248256140) (lf 3449251) (lf 8707908156658962727000) (lf 936845489248256140)) (node (lf 8707655931444491223180) (lf 8264852997332330070040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504384708614) (lf 14362001484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 130851950936086) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488007) (lf 774708756574732316) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337380) (lf 8264925057125391384604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 59928820162573) (lf 140753058881640) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204357) (lf 7986913385) (lf 17181573200) (lf 1204357)) (node (lf 48932092846089) (lf 89620801486878) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857884217955877012) (lf 117658213859356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130855441318030) (lf 91268592222216) (lf 130855441318030) (lf 130855441318030))) (node (node (lf 40134926016521) (lf 3408153) (lf 882806693846089784) (lf 40134926016521)) (node (lf 99517413531813) (lf 963870386754863158) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288703129) (lf 8264961092519480180776) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108004270019068054) (lf 9076734907762302648328) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 17043571204107) (lf 3342663) (lf 1153030369411907652) (lf 17043571204107)) (node (lf 128105521160329) (lf 86871082516496) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441187619047702584) (lf 819754093328646196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 1062946278613024782) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 10182836931262867980292) (lf 774708755769425936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015240155279) (lf 8264925054926368129048) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933703852101) (lf 828747553519894548) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274537) (lf 101166076067876) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 2483101701) (lf 208914994659388) (lf 17181818990) (lf 2483101701)) (node (lf 972861642219094152) (lf 11275624488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107957911) (lf 8264916051025648255006) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761491) (lf 8560027915313891016712) (lf 1761491) (lf 1761491))) (node (node (lf 110510650499205) (lf 3227941) (lf 1062958375522631750) (lf 110510650499205)) (node (lf 30239724199943) (lf 12885450816) (lf 30239724199943) (lf 30239724199943)) (node (lf 11584834534455200006170) (lf 95669054717996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564384969) (lf 1153056753664835592) (lf 14564384969) (lf 14564384969))) (node (node (lf 11745222795) (lf 3490139) (lf 1153056757691367492) (lf 11745222795)) (node (lf 8633859947400709554314) (lf 7379508356586416799760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231151792) (lf 123157382692916) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 107762072190996) (lf 1990891) (lf 1990891))) (node (node (lf 12147925125) (lf 734173610880778264) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783081) (lf 109961363914776) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107132035271) (lf 15838961772) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 129753513033766) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 121506572181645) (lf 11543085091) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361651925142) (lf 100066161770526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449493) (lf 1044931879700856840) (lf 16443449493) (lf 16443449493))) (node (node (lf 9597722763) (lf 3506479) (lf 140751985311832) (lf 9597722763)) (node (lf 1384489) (lf 14362001443) (lf 1384489) (lf 1384489)) (node (lf 532541) (lf 105564659515436) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 135249326424076) (lf 1728715) (lf 1728715))) (node (node (lf 97316511015053) (lf 3342697) (lf 1153051260267364422) (lf 97316511015053)) (node (lf 130303739125901) (lf 117657408552976) (lf 130303739125901) (lf 130303739125901)) (node (lf 11953940559313576148996) (lf 963875879145537600) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 8707908119275567382548) (lf 6778560549) (lf 6778560549))) (node (node (lf 87421443301523) (lf 107212584878104) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282405043) (lf 7379454319987958022172) (lf 12282405043) (lf 12282405043)) (node (lf 7969930299079227113608) (lf 972878684984377400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1958123) (lf 108863999754296) (lf 1958123) (lf 1958123)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 140749300875302) (lf 11208302727)) (node (lf 1335331) (lf 98961147199523) (lf 1335331) (lf 1335331)) (node (lf 35737953542169) (lf 6641602578033813061672) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038939215151174) (lf 7969876220142187741192) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 42334217805837) (lf 3440961) (lf 7969930289725995352120) (lf 42334217805837)) (node (lf 128104447402149) (lf 8264825971336519286800) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592303) (lf 7379517380278345973806) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 90169483231246) (lf 6376054815) (lf 6376054815))) (node (node (lf 1543675923) (lf 3375485) (lf 9003074076237361938520) (lf 1543675923)) (node (lf 1433647) (lf 6715371531134182948888) (lf 1433647) (lf 1433647)) (node (lf 118210990497927) (lf 738675560167014408) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 936845489583292438) (lf 7449927751) (lf 7449927751))) (node (node (lf 6715326495144419672198) (lf 864780749122306076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 8264952078723155656732) (lf 101716973740181) (lf 101716973740181)) (node (lf 100344827939109294114947084) (lf 792711608869699592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958565) (lf 135253084520516) (lf 958565) (lf 958565))))) (node (node (node (node (lf 1204359) (lf 7986815033) (lf 134154915053656) (lf 1204359)) (node (lf 10330573028832560988168) (lf 1008893184392585246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772698647) (lf 6715371534432717832222) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 108860778528776) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 79791760605864921497911300) (lf 3440925) (lf 140749837828152) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 12215148598) (lf 125906229469349) (lf 125906229469349)) (node (lf 864792845495992488) (lf 105564391079976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348809) (lf 9002983960264349253640) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9961448974183116652550) (lf 3457357) (lf 9002947964452679057476) (lf 9961448974183116652550)) (node (lf 8560118005452542083208) (lf 6641602564839673528336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 175926223028280) (lf 864790089602433076) (lf 175926223028280) (lf 175926223028280)) (node (lf 827427) (lf 9002893891570336563214) (lf 827427) (lf 827427))) (node (node (lf 99516339626131) (lf 864780748316999696) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384971431) (lf 8264952076524132401176) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933166948361) (lf 11007123492) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 129753378816036) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 4630618117) (lf 17249001663) (lf 792724804888477732) (lf 4630618117)) (node (lf 237595) (lf 819749701120606252) (lf 237595) (lf 237595)) (node (lf 135802505339063) (lf 7895990176750040891422) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 6789149491433807593480) (lf 14430134419) (lf 14430134419))) (node (node (lf 92919001391241) (lf 3162407) (lf 140750777352262) (lf 92919001391241)) (node (lf 88859811084653856798556166) (lf 117658683621452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548443) (lf 7896017206044386557996) (lf 1548443) (lf 1548443)) (node (lf 15101272265) (lf 8707529812508821061644) (lf 15101272265) (lf 15101272265))) (node (node (lf 11745353871) (lf 3408225) (lf 9002947965552190685254) (lf 11745353871)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819))) (node (node (lf 47830836387863) (lf 774702703288090648) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318390276241) (lf 117657945423896) (lf 97318390276241) (lf 97318390276241)) (node (lf 128106595147913) (lf 16509747227) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 12349472824) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1006706695) (lf 3293443) (lf 8707836070477622345764) (lf 1006706695)) (node (lf 990895282651873420) (lf 819750800632234030) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 16443285653) (lf 1107982274484158472) (lf 16443285653) (lf 16443285653))) (node (node (lf 13624270987) (lf 3359031) (lf 140753461706862) (lf 13624270987)) (node (lf 31338833174537) (lf 15033172003) (lf 31338833174537) (lf 31338833174537)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1098975075497836556) (lf 1810525) (lf 1810525))) (node (node (lf 114910844559503) (lf 3211631) (lf 8707836094666878156880) (lf 114910844559503)) (node (lf 103915728511117) (lf 7084252369413516525592) (lf 103915728511117) (lf 103915728511117)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 11812388886) (lf 15638241445) (lf 15638241445))) (node (node (lf 100615985504407) (lf 1008913529116033048) (lf 100615985504407) (lf 100615985504407)) (node (lf 16308953267) (lf 6715389547731715719196) (lf 16308953267) (lf 16308953267)) (node (lf 8560262142083443753096) (lf 972885282054144068) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911023) (lf 129754720993336) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13355835527) (lf 3244303) (lf 1153022670817132582) (lf 13355835527)) (node (lf 417827) (lf 963869287243235380) (lf 417827) (lf 417827)) (node (lf 3825639449) (lf 7084333443002902364200) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 1153029265873731592) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 95118293049483) (lf 3547567) (lf 9076734934150581715000) (lf 95118293049483)) (node (lf 101716168335497) (lf 6641530507245635469328) (lf 101716168335497) (lf 101716168335497)) (node (lf 4228243487) (lf 864786791067549742) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 107761669537806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 14161191059) (lf 3473789) (lf 8781713156148537688168) (lf 14161191059)) (node (lf 61026049777679) (lf 8264898033328603856920) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486466154191170060422) (lf 140747891343368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 7674674279463350894614) (lf 6912794663) (lf 6912794663))) (node (node (lf 7896026205551489900678) (lf 1008892084880957468) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 8264961085922410414108) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027415695) (lf 81372987424776) (lf 14027415695) (lf 14027415695)) (node (lf 16443547829) (lf 127556637229126) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335435) (lf 7852466233) (lf 134155988795496) (lf 1335435)) (node (lf 101715094462601) (lf 774711505823563816) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424633258023) (lf 92369580261406) (lf 65424633258023) (lf 65424633258023)) (node (lf 1513262256791027728) (lf 129751499767816) (lf 1513262256791027728) (lf 1513262256791027728))) (node (node (lf 84122371432583) (lf 3359007) (lf 1044942877501489220) (lf 84122371432583)) (node (lf 125906229436549) (lf 105558217089088) (lf 125906229436549) (lf 125906229436549)) (node (lf 864792845361676440) (lf 1008898681950797864) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 48934106505241) (lf 9076842994153359736840) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 87420906365063) (lf 3244369) (lf 8707836088069808390212) (lf 87420906365063)) (node (lf 3154485291) (lf 774698305845559312) (lf 3154485291) (lf 3154485291)) (node (lf 141300197744817) (lf 900818886621462580) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 9002983963562884136974) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 963877532305375248) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 819738700165857304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729796874249) (lf 12349300792) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 17181212708) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 9463472261) (lf 140753999085758) (lf 1153012775078117412) (lf 9463472261)) (node (lf 1269907) (lf 94568939356204) (lf 1269907) (lf 1269907)) (node (lf 100617327796375) (lf 7379508364282998194206) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443400389) (lf 8707610875103090622472) (lf 16443400389) (lf 16443400389))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 1098992670099800144) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 123151745384515) (lf 96218610196615) (lf 96218610196615)) (node (lf 1466539) (lf 819749695282135084) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 101164465455116) (lf 778333) (lf 778333))) (node (node (lf 44531361898509) (lf 3514795) (lf 8707836089169320017990) (lf 44531361898509)) (node (lf 11068532865973856059404) (lf 7379562399781945344016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1614019) (lf 1008906378532192310) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 17181081620) (lf 7852597349) (lf 7852597349))) (node (node (lf 47830836371475) (lf 819738698689306648) (lf 47830836371475) (lf 47830836371475)) (node (lf 864788446912544936) (lf 6715326497336932417564) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128107668906181) (lf 747687708499165220) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307833233580) (lf 14496956504) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1153051257985663012) (lf 1543626759)) (node (lf 10551960965571011592206) (lf 963865983540813870) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825655861) (lf 8265042151815214858270) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070428668052) (lf 7674674271766769500168) (lf 1098997070428668052) (lf 1098997070428668052))) (node (node (lf 24740152582155) (lf 3359035) (lf 7674728341350577111096) (lf 24740152582155)) (node (lf 57728185999397) (lf 5756068777307456864272) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953559213) (lf 117659287601196) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 8707691942095406694412) (lf 761933) (lf 761933))) (node (node (lf 114910844559497) (lf 3252619) (lf 8781713142954398154832) (lf 114910844559497)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736550504451858498) (lf 8265105225299742343240) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 114359276273686) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782161559) (lf 13087473688) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 15772246155) (lf 1044953871208480856) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 17181376568) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7305658333200028598407) (lf 3522833) (lf 1153030367398641702) (lf 7305658333200028598407)) (node (lf 1466531) (lf 1008913530995081268) (lf 1466531) (lf 1466531)) (node (lf 3825541145) (lf 6715425583125804515368) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 8707754990291166740488) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 95118293049477) (lf 3260741) (lf 1153051259327840312) (lf 95118293049477)) (node (lf 97318121808009) (lf 8264843985735028801552) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581247) (lf 8265042160611307880494) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315920) (lf 127552879132686) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1220629) (lf 98966985793588) (lf 1153056760107286632) (lf 1220629)) (node (lf 11142328850567594852366) (lf 7895981166252251250712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259987013) (lf 936833944040112140) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 7674728322658879438870) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301653) (lf 756694358199435294) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681671) (lf 8707529810309797806088) (lf 16040681671) (lf 16040681671)) (node (lf 7986798647) (lf 135253218738246) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 130855843250256) (lf 77978150488493595035746308)) (node (lf 31337759285257) (lf 819744752982736926) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 1008892084881031196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114362766901390) (lf 7674521149379438624776) (lf 114362766901390) (lf 114362766901390))) (node (node (lf 13745036271621) (lf 3277079) (lf 8707908129171172032550) (lf 13745036271621)) (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288719513) (lf 7084369471799921393704) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 8560226073697495678984) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 774704907278172292) (lf 3227975) (lf 8560181070686570725444) (lf 774704907278172292)) (node (lf 101716705222793) (lf 7084261372214724771856) (lf 101716705222793) (lf 101716705222793)) (node (lf 1564847) (lf 117659421818926) (lf 1564847) (lf 1564847)) (node (lf 141302345441489) (lf 1153011674090078222) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 29139004465157) (lf 878288798419763216) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015240155303) (lf 7379481339386699038744) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745223) (lf 1044920335231418382) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 1153049058022850582) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1089541) (lf 1693417238545760312) (lf 17181802604) (lf 1089541)) (node (lf 119309428007061) (lf 92369916100648) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104703966975552176150) (lf 7379472335485979164702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329702032) (lf 6125057697579801018376) (lf 123159329702032) (lf 123159329702032))) (node (node (lf 110512261111943) (lf 3522847) (lf 936857585956028486) (lf 110512261111943)) (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516139) (lf 6641611587432091074604) (lf 516139) (lf 516139)) (node (lf 5973286937) (lf 9003083039456151584776) (lf 5973286937) (lf 5973286937))) (node (node (lf 11745239183) (lf 3211609) (lf 1153051260133146692) (lf 11745239183)) (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 869299194305118384) (lf 12080218164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 82473304375316) (lf 1990887) (lf 1990887))) (node (node (lf 99516339626117) (lf 9664225296) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524526761) (lf 7896071238244798824472) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595147973) (lf 14496235547) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 114360350015526) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11074117765) (lf 17248813248) (lf 1098975077108449316) (lf 11074117765)) (node (lf 10478164998020038606860) (lf 1008900885470511148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832836757) (lf 891809492369981448) (lf 14832836757) (lf 14832836757))) (node (node (lf 7379454317793767399556) (lf 3457325) (lf 1071975470382039128) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 1008923975214694486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575925) (lf 864785691555921964) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 127552744914956) (lf 1810643) (lf 1810643))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 9076843028238220197958) (lf 1225023080250851336)) (node (lf 130304007577771) (lf 109960827043856) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940561512800755778) (lf 7896107289032050409536) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693605) (lf 8560181044298291658772) (lf 7315693605) (lf 7315693605))) (node (node (lf 84022336846697872777953286) (lf 900803493190197272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 86871887822876) (lf 1466419) (lf 1466419)) (node (lf 128107132035209) (lf 17181311131) (lf 128107132035209) (lf 128107132035209)) (node (lf 201218077835366) (lf 16510222454) (lf 201218077835366) (lf 201218077835366)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 972874287676063782) (lf 4765048839)) (node (lf 87421510402190) (lf 11677491246) (lf 87421510402190) (lf 87421510402190)) (node (lf 3825655849) (lf 8265105202209998159902) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 1153022668803866632) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 42333143965709) (lf 3350935) (lf 7969885253729721565240) (lf 42333143965709)) (node (lf 97318121824421) (lf 7379382255796850196496) (lf 97318121824421) (lf 97318121824421)) (node (lf 864795044384964764) (lf 8264952088618760306734) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1810589) (lf 1153040261258608652) (lf 1810589) (lf 1810589))) (node (node (lf 936845489248256136) (lf 3539321) (lf 9076843038133824847960) (lf 936845489248256136)) (node (lf 8707709976289488486540) (lf 86871619387416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430052551) (lf 15033172044) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 135249997512726) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171532423) (lf 810737553593761820) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (node (lf 958579) (lf 129755526299716) (lf 958579) (lf 958579))))) (node (node (node (node (lf 1335429) (lf 7986913369) (lf 127557845188696) (lf 1335429)) (node (lf 10330428896601853558792) (lf 86866519416862) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 11812274184) (lf 1712209) (lf 1712209))) (node (node (lf 40134926082057) (lf 3424537) (lf 936849889374634040) (lf 40134926082057)) (node (lf 95119098552453) (lf 1008906383028650038) (lf 95119098552453) (lf 95119098552453)) (node (lf 101716973658265) (lf 100066832859176) (lf 101716973658265) (lf 101716973658265)) (node (lf 1108004270018969750) (lf 1153035862943596552) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 25840603766799) (lf 3457353) (lf 7969930296323065118788) (lf 25840603766799)) (node (lf 6789194545579406164104) (lf 6420223621556246741008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1441187619047702584) (lf 8264961099116549947444) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652176) (lf 1098975075632054286) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 86321931657363) (lf 810737552788455440) (lf 86321931657363) (lf 86321931657363)) (node (lf 131404458762415) (lf 95667712540696) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729796874309) (lf 10403102742) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 114360215797796) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 4630585349) (lf 208914457788476) (lf 135256305746036) (lf 4630585349)) (node (lf 972878684850667668) (lf 783720904101576748) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 8707601867903835865096) (lf 1990867) (lf 1990867))) (node (node (lf 92919001325701) (lf 3260709) (lf 1071965574777389126) (lf 92919001325701)) (node (lf 56628540203047) (lf 1008916274136809539) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564861) (lf 6715425585324827770924) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 78074720927756) (lf 14564384921) (lf 14564384921))) (node (node (lf 96217938911367) (lf 3539291) (lf 7969930297422576746566) (lf 96217938911367)) (node (lf 1417261) (lf 810727102864588816) (lf 1417261) (lf 1417261)) (node (lf 1153027620231119024) (lf 864791189114060854) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925315) (lf 108861583835156) (lf 1925315) (lf 1925315))) (node (node (lf 6641530511650192507012) (lf 711652308504789016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524493969) (lf 1008889885857775640) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912455614601) (lf 15973179502) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071986469458493610) (lf 130853024677926) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1153022670682914852) (lf 13221798021)) (node (lf 846763051944411276) (lf 11544059948) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076626847213796245654) (lf 7379562407478526738462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443482309) (lf 1062946278210371592) (lf 16443482309) (lf 16443482309))) (node (node (lf 11476770955) (lf 3375413) (lf 140753059053672) (lf 11476770955)) (node (lf 31338833174565) (lf 14362632278) (lf 31338833174565) (lf 31338833174565)) (node (lf 4094074925) (lf 900814488574951468) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 17181016076) (lf 1728667) (lf 1728667))) (node (node (lf 114908697059469) (lf 3244397) (lf 1153055658313941062) (lf 114908697059469)) (node (lf 103915728511141) (lf 123154966773776) (lf 103915728511141) (lf 103915728511141)) (node (lf 11953940561512599404548) (lf 1008911876090331200) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 1153049057888632852) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615582834835) (lf 963853888912908312) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 8264898035527627112476) (lf 12148170899) (lf 12148170899)) (node (lf 8560226109437932765320) (lf 1044936279022436408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 114361557975096) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 7674674288259443916838) (lf 13355786375)) (node (lf 303139) (lf 98966985867316) (lf 303139) (lf 303139)) (node (lf 4362543157) (lf 8264916056523206393896) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 8560172030501967134728) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 8560226100085774745656) (lf 81000834017446539126980612)) (node (lf 101716705222823) (lf 83572547584016) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362592287) (lf 7896026214343152943150) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 91268994875406) (lf 1843297) (lf 1843297))) (node (node (lf 5570207763) (lf 3391869) (lf 1153052360986968152) (lf 5570207763)) (node (lf 25841409253391) (lf 7084306412609045069848) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503909063) (lf 747682759421771784) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 140749300744214) (lf 7449927719) (lf 7449927719))) (node (node (lf 7895918115861830975622) (lf 89620667269148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 100344827939107644646129676) (lf 8707502788712033533960) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958517) (lf 17181474884) (lf 958517) (lf 958517))))) (node (node (node (node (lf 1335431) (lf 7986683961) (lf 135254426697816) (lf 1335431)) (node (lf 10330573028832560971784) (lf 10940039198) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424767508519) (lf 7379454321087469649950) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750363153) (lf 114358336749576) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 79791760605869319544422404) (lf 3473693) (lf 891820490170613828) (lf 79791760605869319544422404)) (node (lf 99517413499013) (lf 12214362166) (lf 99517413499013) (lf 99517413499013)) (node (lf 864792845495992472) (lf 7896107275837910876200) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288983) (lf 9076770936559321677832) (lf 6510288983) (lf 6510288983))) (node (node (lf 87420906365067) (lf 3490125) (lf 9076734940747651481668) (lf 87420906365067)) (node (lf 8560118009301034123400) (lf 6715389541134645952528) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 175926223011896) (lf 7896071253637961613364) (lf 175926223011896) (lf 175926223011896)) (node (lf 843843) (lf 8707800029585975410702) (lf 843843) (lf 843843))) (node (node (lf 10537312403) (lf 79169937760272) (lf 10537312403) (lf 10537312403)) (node (lf 131403384971407) (lf 98966247473176) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729259970569) (lf 11141341222) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 130852890460196) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2483200005) (lf 17248936127) (lf 6789149506826970382372) (lf 2483200005)) (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 101717107859607) (lf 8264925058224903012382) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352197) (lf 7305658325498614562824) (lf 14564352197) (lf 14564352197))) (node (node (lf 110511187435657) (lf 3211559) (lf 972891880533196880) (lf 110511187435657)) (node (lf 88859811120682653817520134) (lf 117653516156995) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 15101272217) (lf 90169349013516) (lf 15101272217) (lf 15101272217))) (node (node (lf 6420178585566483398790) (lf 3440993) (lf 9076734941847163109446) (lf 6420178585566483398790)) (node (lf 11068316684945203691532) (lf 819734302119346192) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 581699) (lf 8265042165009354391606) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 129752305074196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830433718279) (lf 783715955561054232) (lf 47830433718279) (lf 47830433718279)) (node (lf 106114751766673) (lf 123155503644696) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311039013061) (lf 16510050422) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429720636300764741676) (lf 13154779204) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 1153040262869221412) (lf 1543577607)) (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953558581) (lf 105563719991326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269854691524) (lf 140749300629512) (lf 1098999269854691524) (lf 1098999269854691524))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 140753864360052) (lf 7453250302387237781643)) (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 499757) (lf 1008900880974053420) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 140749300662284) (lf 6510321741) (lf 6510321741))) (node (node (lf 97316510998665) (lf 3244399) (lf 1153040265822011472) (lf 97316510998665)) (node (lf 130304812916909) (lf 8264843990133075312664) (lf 130304812916909) (lf 130304812916909)) (node (lf 15369543813) (lf 123158187999296) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 101165136543766) (lf 16443613413) (lf 16443613413))) (node (node (lf 118208171548823) (lf 10200834072) (lf 118208171548823) (lf 118208171548823)) (node (lf 8929043885775664726162) (lf 7084324429206577840156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663051) (lf 1044942876092203076) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 130854232637496) (lf 1958063) (lf 1958063)))) (node (node (node (lf 11208417415) (lf 3293455) (lf 7674728331454972461094) (lf 11208417415)) (node (lf 1351843) (lf 963869282075697204) (lf 1351843) (lf 1351843)) (node (lf 35737953443865) (lf 783718699239850024) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441748167) (lf 7674737322161552801800) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 86321394720901) (lf 3178821) (lf 9076770962947600744504) (lf 86321394720901)) (node (lf 128105521160359) (lf 6715317483540607893520) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 108861181181966) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 12013723795) (lf 3506557) (lf 9003074085033454960744) (lf 12013723795)) (node (lf 11142112669538808283150) (lf 92369177608216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1646665) (lf 10403020812) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 7969822184643240591382) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551422750854) (lf 10940022812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702859493557) (lf 100066027552796) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040730823) (lf 7305577260705321746440) (lf 16040730823) (lf 16040730823)) (node (lf 134706416615604) (lf 129755660517446) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1597579) (lf 7047159865) (lf 135255500439656) (lf 1597579)) (node (lf 119307280507017) (lf 783718705078321192) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633159703) (lf 6420241643651337650206) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729))) (node (node (lf 92918464454791) (lf 3408159) (lf 1062957276011003972) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 963875884313002048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516157) (lf 11274911784) (lf 516157) (lf 516157)) (node (lf 5973401625) (lf 1153049057083326472) (lf 5973401625) (lf 5973401625))) (node (node (lf 96216999387271) (lf 3359063) (lf 9002983993249698086980) (lf 96216999387271)) (node (lf 7181033515) (lf 8264916043329066860560) (lf 7181033515) (lf 7181033515)) (node (lf 106115557171377) (lf 7896107282434980642868) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 1153040261392826382) (lf 1990885) (lf 1990885))) (node (node (lf 10537345173) (lf 1008885487811190800) (lf 10537345173) (lf 10537345173)) (node (lf 8781442908838841073806) (lf 8264961083723387158552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57730333745161) (lf 13153894427) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541313192) (lf 11812519974) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 10000343173) (lf 17181884606) (lf 828759099465728036) (lf 10000343173)) (node (lf 1269899) (lf 107213927055404) (lf 1269899) (lf 1269899)) (node (lf 135801968418983) (lf 810734799445983262) (lf 135801968418983) (lf 135801968418983)) (node (lf 14161584277) (lf 9002758780282980319240) (lf 14161584277) (lf 14161584277))) (node (node (lf 7379382255801213173892) (lf 3326247) (lf 1107999869354557520) (lf 7379382255801213173892)) (node (lf 100616656707719) (lf 123158389325900) (lf 100616656707719) (lf 100616656707719)) (node (lf 1466523) (lf 7896026213243641315372) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 107761535320076) (lf 761939) (lf 761939))) (node (node (lf 44531361898505) (lf 3539297) (lf 9002983994349209714758) (lf 44531361898505)) (node (lf 90673421238057828838834188) (lf 864770298393133072) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630403) (lf 12214435894) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 972874286468104212) (lf 7047258181) (lf 7047258181))) (node (node (lf 47832446984211) (lf 819744752580083736) (lf 47832446984211) (lf 47832446984211)) (node (lf 797232803100295312) (lf 7084261378811794538524) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119310502109321) (lf 828752501791981604) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906717868) (lf 15570698344) (lf 15906717868) (lf 15906717868)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 828759099599945766) (lf 2617368583)) (node (lf 10551960982613777399830) (lf 1008901984982138926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953558569) (lf 109961766567966) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269451923604) (lf 7969822176946659196936) (lf 1098999269451923604) (lf 1098999269451923604))) (node (node (lf 24740957888523) (lf 3391803) (lf 8560172056890246201400) (lf 24740957888523)) (node (lf 57727112224777) (lf 5829855753602429288464) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559197) (lf 123156845821996) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 7969930265536739541004) (lf 6241755165) (lf 6241755165))) (node (node (lf 792713258540826760) (lf 3375481) (lf 9003074071839315427408) (lf 792713258540826760)) (node (lf 130304812884109) (lf 7379409281792660979736) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027664485213765386246) (lf 117661166649416) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 118757322850326) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615985488019) (lf 734173611149213724) (lf 100615985488019) (lf 100615985488019)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928551710733) (lf 140751985139800) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1122313) (lf 3195157) (lf 8707800042780114944038) (lf 1122313)) (node (lf 1351717) (lf 12080021539) (lf 1351717) (lf 1351717)) (node (lf 106115288719541) (lf 7084360464600666636328) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 9002902895471056437256) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 1153052358839484472) (lf 6346382602072256233604)) (node (lf 128104984289445) (lf 85771570872336) (lf 128104984289445) (lf 128104984289445)) (node (lf 12819292335) (lf 109962840309806) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 129751902421006) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 15944596496403) (lf 13086851107) (lf 1153052362329145452) (lf 15944596496403)) (node (lf 11142328850567594819598) (lf 8264916047727113371672) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 40136939708425) (lf 1044920335097200652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1153030366324899862) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945346069) (lf 774708756708950046) (lf 48929945346069) (lf 48929945346069)) (node (lf 134702859460773) (lf 105563585773596) (lf 134702859460773) (lf 134702859460773)) (node (lf 13624729743) (lf 1153002877594271752) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 17181491270) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 1106053) (lf 16577650871) (lf 134154378182736) (lf 1106053)) (node (lf 48929945329673) (lf 864780749256523806) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424759956) (lf 10469605404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130855844003982) (lf 8707538817509052563464) (lf 130855844003982) (lf 130855844003982))) (node (node (lf 22541666230281) (lf 3293463) (lf 1153049059096592422) (lf 22541666230281)) (node (lf 88255274414891845003001860) (lf 100066497495094) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 101717107875993) (lf 7379517376979811090472) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108004270019068102) (lf 8707800026287440527368) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 774704907479523460) (lf 3260743) (lf 8707755023276515573828) (lf 774704907479523460)) (node (lf 128105521225897) (lf 7379409277394614468624) (lf 128105521225897) (lf 128105521225897)) (node (lf 1564831) (lf 123156980039726) (lf 1564831) (lf 1564831)) (node (lf 1153045214430691536) (lf 936845489046421518) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 83417800140907063963435012) (lf 756694357259911184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 783709903146827800) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933166964745) (lf 9932333076) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 872488965) (lf 208914994790492) (lf 134156391448686) (lf 872488965)) (node (lf 119309428007049) (lf 107213658619944) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407757334) (lf 774706002426953758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 792723703497785352) (lf 1728595) (lf 1728595))) (node (node (lf 84122371432581) (lf 3178789) (lf 972886382975057990) (lf 84122371432581)) (node (lf 1368103) (lf 12885426211) (lf 1368103) (lf 1368103)) (node (lf 516123) (lf 6715398563727063498796) (lf 516123) (lf 516123)) (node (lf 12691792317210438467608) (lf 1153052355618258952) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 96217938911371) (lf 3359067) (lf 1153052359644790852) (lf 96217938911371)) (node (lf 15772016811) (lf 95667175669776) (lf 15772016811) (lf 15772016811)) (node (lf 9445602264933595545776) (lf 8265105214304626065460) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892547) (lf 11812372500) (lf 1892547) (lf 1892547))) (node (node (lf 10537312389) (lf 13087408144) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 110514274869385) (lf 14496784472) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 118758396592166) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 140749300858916) (lf 13221601413)) (node (lf 85837127663780156267462668) (lf 1008900880973979692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7010591510958326464662) (lf 819741998700740638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443449541) (lf 936845488643768328) (lf 16443449541) (lf 16443449541))) (node (node (lf 1138699) (lf 3359023) (lf 1098997068146311256) (lf 1138699)) (node (lf 8486322021408760414342) (lf 1008923970718318659) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 129751768203276) (lf 1810635) (lf 1810635))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 1153049061244076102) (lf 1225023080250834952)) (node (lf 95119232770189) (lf 1008885487811264528) (lf 95119232770189) (lf 95119232770189)) (node (lf 11953832472922519257092) (lf 8265042170506912530496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 8560226080294565445652) (lf 7852564549) (lf 7852564549))) (node (node (lf 84023517438318590189256710) (lf 89620398833688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 6715371533333206204444) (lf 3691421747) (lf 3691421747)) (node (lf 128107668906121) (lf 882806692436803640) (lf 128107668906121) (lf 128107668906121)) (node (lf 1648378493627318318) (lf 2097328) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 1044931881714122790) (lf 9597689991)) (node (lf 104464276209814) (lf 819754099167117364) (lf 104464276209814) (lf 104464276209814)) (node (lf 3825655833) (lf 117658348077086) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 7305793433487435923464) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 42334217707533) (lf 3375425) (lf 9076689898154307928120) (lf 42334217707533)) (node (lf 101716168335525) (lf 684626313297985552) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 82472901722126) (lf 6510338135) (lf 6510338135))) (node (node (lf 936845489248239752) (lf 3187075) (lf 1153049062452035672) (lf 936845489248239752)) (node (lf 8707709974640019669132) (lf 6420223625954293252120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503794375) (lf 123159664394326) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 17181098006) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782210711) (lf 819744752848519196) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 7084360458003596869660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114947140) (lf 792710509358055432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679221) (lf 130855037943876) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1597573) (lf 7986913337) (lf 129756868477016) (lf 1597573)) (node (lf 10330573011789929414664) (lf 107212987531294) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 101164197019656) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 79790579942186610048679940) (lf 3375389) (lf 972878686393663544) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 1008906378532118582) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288604825) (lf 864783492532666408) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108003719927611542) (lf 8560262102494514708488) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 25840603750411) (lf 3375437) (lf 8560226106682844512324) (lf 25840603750411)) (node (lf 8560118009301034123428) (lf 7379454313390888255504) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1441187619047702584) (lf 100067638165556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589619408) (lf 140749300678670) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 99516071190675) (lf 819734300642795536) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221903) (lf 6715425574329711493144) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535120437257) (lf 738675561106538518) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 118758262374436) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1409392645) (lf 1711431637323710524) (lf 17181868148) (lf 1409392645)) (node (lf 972878684850667656) (lf 810742494416699427) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015777091751) (lf 7379481342685233922078) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 1153011673687425032) (lf 1728659) (lf 1728659))) (node (node (lf 110511187370117) (lf 3309861) (lf 1098987172541661254) (lf 110511187370117)) (node (lf 88858040197222780681601030) (lf 13422362691) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548467) (lf 7084360466799689891884) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 81373255860236) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10671480967) (lf 3318163) (lf 8560226107782356140102) (lf 10671480967)) (node (lf 59926403964965) (lf 8264952072126085890064) (lf 59926403964965) (lf 59926403964965)) (node (lf 1153027620096901296) (lf 8265006136212335362102) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925283) (lf 114359142055956) (lf 1925283) (lf 1925283))) (node (node (lf 1237015) (lf 756694357796782104) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 10201169944) (lf 106114751783057) (lf 106114751783057)) (node (lf 128107668906183) (lf 16375513115) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 135251071254566) (lf 1941613) (lf 1941613)))) (node (node (node (lf 7231862348606289805445) (lf 3227907) (lf 8707745998485074772004) (lf 7231862348606289805445)) (node (lf 990878240020267148) (lf 11543273516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076653869361651826838) (lf 864777994974527518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832672917) (lf 1071953477465128968) (lf 14832672917) (lf 14832672917))) (node (node (lf 13624254603) (lf 3391797) (lf 1099008063262589036) (lf 13624254603)) (node (lf 22542605918217) (lf 14362001475) (lf 22542605918217) (lf 22542605918217)) (node (lf 4094074909) (lf 7896107278036934131756) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 8707601870102859120652) (lf 1663131) (lf 1663131))) (node (node (lf 97316511015049) (lf 3309933) (lf 1153056757825585222) (lf 97316511015049)) (node (lf 97318390243469) (lf 5829873772398985314328) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369576645) (lf 12885524544) (lf 15369576645) (lf 15369576645)) (node (lf 16443580645) (lf 1153055654958497812) (lf 16443580645) (lf 16443580645))) (node (node (lf 118207768879251) (lf 963877532842246168) (lf 118207768879251) (lf 118207768879251)) (node (lf 16308936883) (lf 92369446043676) (lf 16308936883) (lf 16308936883)) (node (lf 8560262138234951729288) (lf 1071957876786708536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 118759604551736) (lf 1958119) (lf 1958119)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 8560118003799113007142) (lf 10134610055)) (node (lf 319523) (lf 98961147322420) (lf 319523) (lf 319523)) (node (lf 31339638497305) (lf 94569274638376) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215151126) (lf 8707745983091911983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 86321394720907) (lf 3506497) (lf 8707800052675719594040) (lf 86321394720907)) (node (lf 97318121824393) (lf 5829873768000938803216) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 11812323342) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10134659219) (lf 3416479) (lf 1153055659521900632) (lf 10134659219)) (node (lf 61026049810471) (lf 7379454317788934766616) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430036103) (lf 828747552714588168) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 7231952421693516349462) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551489900690) (lf 963859940924637212) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702322573477) (lf 7084369465202851627036) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027415751) (lf 9002650693891923230728) (lf 14027415751) (lf 14027415751)) (node (lf 7852564533) (lf 114362497499206) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597575) (lf 7852597337) (lf 17181638744) (lf 1597575)) (node (lf 84122774184073) (lf 10603749406) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424767508503) (lf 7895963155152276619294) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396644407632368042000) (lf 118756383326216) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 79791760605869320014209030) (lf 3490077) (lf 936856486444400708) (lf 79791760605869320014209030)) (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 833265998702641304) (lf 8265042157312772997160) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348761) (lf 1153040260990173192) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 96216999387275) (lf 3178833) (lf 1153035866970128452) (lf 96216999387275)) (node (lf 8560118009301034107016) (lf 7084324422609508073488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691389105) (lf 8265006135112823734324) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 1153035863346249742) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12147925139) (lf 107212048007184) (lf 12147925139) (lf 12147925139)) (node (lf 131403384938639) (lf 7084369463003828371480) (lf 131403384938639) (lf 131403384938639)) (node (lf 57730333810761) (lf 1441819) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542568) (lf 134151425392676) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 4630683653) (lf 16577847487) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 1286299) (lf 864785690951942188) (lf 1286299) (lf 1286299)) (node (lf 135802102669479) (lf 95668115193886) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449555) (lf 7674593206973476683784) (lf 16443449555) (lf 16443449555))) (node (node (lf 110512261177481) (lf 3227943) (lf 1044949474571255888) (lf 110512261177481)) (node (lf 88859811120685952352403462) (lf 117660831105100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 14564270233) (lf 91268860657676) (lf 14564270233) (lf 14564270233))) (node (node (lf 1187857) (lf 3473761) (lf 1153035867104346182) (lf 1187857)) (node (lf 11068532865973856059428) (lf 8264961079325340647440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 134150351650836) (lf 1876069) (lf 1876069))) (node (node (lf 47832447000599) (lf 810737553325326360) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751733905) (lf 6346391615862070296604) (lf 106114751733905) (lf 106114751733905)) (node (lf 128107132035269) (lf 2097179) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906717924) (lf 13288996934) (lf 15906717924) (lf 15906717924)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 1302559) (lf 95668450983982) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 900806791993557022) (lf 31339772813353) (lf 31339772813353)) (node (lf 990910679371776148) (lf 7231952413996934955016) (lf 990910679371776148) (lf 990910679371776148))) (node (node (lf 1155085) (lf 3424567) (lf 140753998577782) (lf 1155085)) (node (lf 57727112241161) (lf 15033172035) (lf 57727112241161) (lf 57727112241161)) (node (lf 499741) (lf 11543347244) (lf 499741) (lf 499741)) (node (lf 794717) (lf 7231952416195958210572) (lf 794717) (lf 794717))) (node (node (lf 114908697043081) (lf 3285391) (lf 8707908152260916215888) (lf 114908697043081)) (node (lf 130304007577741) (lf 85772107743256) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026930679425286276) (lf 963880277192048712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 107762206408726) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615582834823) (lf 10939990040) (lf 100615582834823) (lf 100615582834823)) (node (lf 1482805) (lf 774704902915325980) (lf 1482805) (lf 1482805)) (node (lf 1925323) (lf 1098986071620747332) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355901063) (lf 3408145) (lf 1153029267886997542) (lf 13355901063)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 4362543145) (lf 8264925063722461151272) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415315) (lf 7969885227341442498568) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 95117487743109) (lf 3195205) (lf 8707908139066776682552) (lf 95117487743109)) (node (lf 128104447402121) (lf 7084252365015470014480) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 114358739402766) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 14161207443) (lf 3539325) (lf 1153051262549065832) (lf 14161207443)) (node (lf 11142328850567594852390) (lf 6420241640352802766872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535120453701) (lf 828747552983023628) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 9076626829067826954262) (lf 16577798375) (lf 16577798375))) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 7379562406379015110684) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027382927) (lf 7674512142180183867400) (lf 14027382927) (lf 14027382927)) (node (lf 2023543) (lf 130855172161606) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335443) (lf 1693418338862825528) (lf 17181769832) (lf 1335443)) (node (lf 119309428007063) (lf 810740302842593320) (lf 119309428007063) (lf 119309428007063)) (node (lf 93694038668630720082395158) (lf 6641602572536254922782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 134149546344456) (lf 14027399313) (lf 14027399313))) (node (node (lf 110510650499207) (lf 3440927) (lf 1098986073030033476) (lf 110510650499207)) (node (lf 8412526040113757855906) (lf 963875879145463872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 499755) (lf 8265105207707556298792) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 8781713103371979554824) (lf 6510288969) (lf 6510288969))) (node (node (lf 9731956871) (lf 3408215) (lf 1153040265016705092) (lf 9731956871)) (node (lf 11745468587) (lf 94567664025616) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728441) (lf 109963242962996) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 8707908115977032499214) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 1008913528579162128) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715651726) (lf 100065759117336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 99135754527527676485861384) (lf 13154607172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108407095464) (lf 101166210285606) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 11074084997) (lf 17181819070) (lf 891809494249029668) (lf 11074084997)) (node (lf 1286173) (lf 963864884028997667) (lf 1286173) (lf 1286173)) (node (lf 135801968418967) (lf 7896017198347805163550) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443400341) (lf 1153012773199069192) (lf 16443400341) (lf 16443400341))) (node (node (lf 7379454313395251101828) (lf 3457321) (lf 140751448440912) (lf 7379454313395251101828)) (node (lf 100617059360903) (lf 1335372) (lf 100617059360903) (lf 100617059360903)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 108861046964236) (lf 761883) (lf 761883))) (node (node (lf 44531361882121) (lf 3162467) (lf 9076770970644182138950) (lf 44531361882121)) (node (lf 11068532865973856010252) (lf 8265006115321614434320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 7674674278363839266836) (lf 7047258149) (lf 7047258149))) (node (node (lf 30238650327047) (lf 819738699561877528) (lf 30238650327047) (lf 30238650327047)) (node (lf 864788446912544912) (lf 7379409283991684235292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 128106595131529) (lf 1044925283906158628) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 15839133804) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 882802295128490022) (lf 4764852231)) (node (lf 10551960982613777399822) (lf 1008913530592428078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558553) (lf 963857187447865374) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854576788) (lf 8560117987306438590472) (lf 1098999269854576788) (lf 1098999269854576788))) (node (node (lf 42333143932939) (lf 3440955) (lf 8707746009480191049784) (lf 42333143932939)) (node (lf 57728185999369) (lf 6641512492847125954576) (lf 57728185999369) (lf 57728185999369)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 761885) (lf 9002947933666353479692) (lf 761885) (lf 761885))) (node (node (lf 936828446616682632) (lf 3408249) (lf 1153051260938453072) (lf 936828446616682632)) (node (lf 6936768500368374268044) (lf 711652309108768792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736542807803314182) (lf 123158724870216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 127553416003606) (lf 15369543845) (lf 15369543845))) (node (node (lf 118208171532435) (lf 711654507528044572) (lf 118208171532435) (lf 118208171532435)) (node (lf 64325255864341) (lf 783712102170083356) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928820162629) (lf 1071984265065775208) (lf 59928820162629) (lf 59928820162629)) (node (lf 16309182643) (lf 114362363281476) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13745036271623) (lf 3277077) (lf 1153035864956862502) (lf 13745036271623)) (node (lf 29140078370853) (lf 12080930868) (lf 29140078370853) (lf 29140078370853)) (node (lf 101717107974313) (lf 7379508369780556333096) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 9076689871766028861448) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 702640716170477700) (lf 3342661) (lf 1153055657374416952) (lf 702640716170477700)) (node (lf 101716168319113) (lf 6346391609265000529936) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819292319) (lf 1008901980485681198) (lf 12819292319) (lf 12819292319)) (node (lf 123709890961617) (lf 134149948997646) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 29139004465171) (lf 684626312694005776) (lf 1153055660864077932) (lf 29139004465171)) (node (lf 97318524510375) (lf 94568200896536) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933703852103) (lf 10403037198) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 8707800033984021921814) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 774706001822973982) (lf 31337759301641) (lf 31337759301641)) (node (lf 134702859460757) (lf 900805692481929244) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040681615) (lf 82472499068936) (lf 16040681615) (lf 16040681615)) (node (lf 16577880279) (lf 118761215164496) (lf 16577880279) (lf 16577880279)))))))
set_option maxRecDepth 524288 in
private def p40930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa16136803106660a12129c6e504a54bce0658134a5e3032c08052efa3c613043ee83d4a39b08e48e686d0a5db065497152eb84ee0b263c282c8a4e713dc93952e98d8e180a973c6e10e114b9625884b7076214aa471c4ab11e6238a46bc96311ad4b8e3728514a5c30d841b4832101fd09a62818268a5bf08dc12952dd819603fa96dc23d046e03fa96cc2790642008a95ac05925694b5e8cb848f03594b5620a82b4a5a713dc292484990c62124480855ea5a318b43f052cf802a1cd2966c7730abf14d42af52cb8442126a964c53500ca1582963c3cb09814b16205849aa58709dc3c08734a58322cc43152bf80ce4a0a95ec2ff06bd22a645492bb92d2219295cc6350da14ade94c8916a56b14d42af8093256724044b38862a5630c7c1cc52af8dda2112956c7550f6d4aae3ba8796a55311e42338d30a54f12ac473897911b54a96136920b05114a8e359884492db13ac286485992da2164950c9330ded4a7e264850ea53b1ff494dc97112c3208442dc85b12c1152629985489d6300c401c8eb08ab714d42ad529992ce240294bcf891f7a0b447ce529584da0a12949c069017918de31b86d0a5231344414528f80f21812946c3fb0cad4a2e6da8da7102236a2944c5330e7a16342a45287868a1302942c3db0e7e00d41435283863e034409a41078a0e20fa081c1030012041a8d7c4ff235d49de93b86f6a503201c41e527f846a13c40d8825ca4fb13ac92a527b89aa1ecc41652798df249de2889275927224ec47742678472099a939c31f074e0e7a938c84324df13ec41f526d8dd608d40d9825b24d719bc934c921113d14be2eb87cb107e12dc3d6452d84ea00fc3ae83f905fe0a8a062c52f095a14b2061c0c5000e030a92cc069018521362fb868890970014426884aa4a7033c0805251874e47aa446c96311193e8e2828840810309dc21a82f5058d014602a805700b2014c02880811dea3d647db8fa3070e09dc9308ff324a21e147fd88131f960bb421a82c0a4a349847f9827724b20b247e5844510263fea041c73f0509020609f805500a602047ad85f71dcd020609f805700a601440408fb91dee3e941c3878724c2488c92c9001088a3f344099008810304fc040807f0106015c02c805300a2489c9288787248e496492985f724c249a477d52538f0e4964923838724a649a677c881d1de1496613b9268a48f14f4923525384ee1e1c1c38efb0b560bc49299258a4d30bb421a82c6a4a7494c16352678c561a2a932c67b0ae5498e31d864d0da1498613b877b05e20b1292fc74f0f2d497621c8808a4b70f4c26052598a7a16ac3bc8572a4af0f2c224525589961442929c1db16dd49462fb8eeca49f18ac368487d92d221f24a8c96712a11a0e2f786830da149363af804d0aad23f649788fca49725a4454524988aa2da2923c67d0b5215ca458c1710981215e42b88b081ab08f406a5211870a0dfc260489ba422226a922c28d0045217e45286f910be24f2919d2331135490e16487810f0a2102920c785058d48fe13b82c8a47b05d40f5523b82de07aa8c8c6e3232148e618f83a5073d48de3ea8133073d48d62718250a46725e44985231834e0654011522f83220684011522d863e0e7a128c6e504a148ae2fc86011fdd48a624784db07621492913cfb91dde17dc7db4269847204cc13452258faa20fa911c2770f0e0b22910c4dd0a5521ae4ad886aa43f35944218d4ea41f08dc907521d831223ec43fc95710fd25364ad894ca43725a447b52198f0e0b1a90bc94d12b623e248ec979123948564488932918725bc4615213a34224ca908c97912d5248e49d89229243216c490520f89ba094a906c3ab0a4d482e47e892f115d482626d91e0924b23dc4b48924a40f23dc4b48946a40b1fb4268882aa4071e8c3dc5201875647a28ffc31f073547f63bb8794a3f71d3c3fa87250f291e7e3cf881710323f3a3cfcfd1103640323cec79d0e321e7a8fccfd72026207480d51f788e209fc7c551f586be130413e83c507c547ce42e8974a3e3035c3d791e0a3df021c70651eda34247628f5c4db0a49476626791d8a3d3123c29251e7891646528f2c4bb0745478e13c827b0981478618f8364a3bf076c11551dd901a202c80651db85a23e628ecc6df0fda20aa8ebc4e923694756474889192de22428e9d1bd0a19474614591cf89be0d7a8e6c17704cd233e4b788cea39714fc2a086d0a39305ec3f18658a38f0f2c8e2c31f09be13028e1c2330dbe090a8e0c17b042146fe23687ed0a1a20a48ded1a111d146ee270819b0a292186430891d0cdd46e61bd84a9084546de1548f9ca36b0f1c21151b38dbe20aa8d8c1a3046146be11c81d304cd46b618383c0a357229c459c967116546a60868eee91e3217c478493f909224fc38b48c992b22322463c979118d469e0b78022a34b08e413451a38c5619628d0c96f12d9467e11a84ed0a22097c8cec8e7233725e444d48a39276228a8ccc0d706c9465e244919589b214928c9c4df06c146462718252a31f13ac44bc4c90466144407188ef048a217642e8896a31b050c43bc89112de21da128c237033a09428c5c72b0e4608e413381d503a6202228ac23704a1144e28a849d0a25462611986d90992090a8c3c2350dd213b412e46fd817208c237dc6fd0d761bea8c2c45f09d2144a8c1c5d70c05) (q (ReplayFast.packedGroup 6 0x24ec48a485591ca2152434c8e510d1214e4978852921324bc4844887925e221a43ac92f10e921b6497886c92272564489490d92b2243245fc959117d21e64ac887891a3258c46848df92de237a428c96f10a124464b78910924f25e449348d392f2234a48dc95b1235211e4b388468e2f250c38b492992821c5a361c92d0d85249e49386c291c324ac36148df92521b0a255c8df0955237647084aa90a32374255400590a20012427c84f0009211e423800490a7214c002485590aa0012982c23726094dfe02f937ea8131b8c38454078d524b9a996c22726594d860329360889f14f422744438b0e110a152c27505490a163a28284a59b01949664eb1806a3ac2942c2db2509494627b9250a48f01dc9235191846e46420bcc23b02f10cae13c832a858b09dc16242c384ee0b0a126c2370499093e11b824e84ab08dc12a42a384ea0a8a14fc275053d0a8613a82a0858309dc16045738a7a15ca1eac27b07a90a7613a829c84cb08e413242638472098a8d9c4d72365155e29d8556a48301d492053bf8f064efa040c07501010e0613c8380a4c301c493052818a024a02911c0792445493629d924ca80b18ac34354038396008aa00c2ef029e02fa9ffc30527fb055405d53fb822a008a92cc21b060a49629fcc2f324314fde035827705de0e1c16243698bb21b421b1c36309620da29fac305029e02ea9f9c14f02694f2e2c893caa7e3053c9aa53ef806e4f2a9f6c5b10a7a19ec22753eb8f461eda9f4c6c70c094f9e3ab9390a38f13f48e348bd91ca22f2214c42909814f9602085bd2679490613b844524814d1e9a3878ea7c7212c48153e18d961a3a9efc36b02254f7613b84370f0a0b0a163c277058e0b142149210a6df09dc9b753db85da48629e6d1d50a15193e29a93cc8c7b193c31e53d984de0dcc159454b8a66152a15ac26f05690e063d38380a7af0bb421a8498a7ab0e2416448498ece2122164c07504ee111416453d38ece157a90cc27724314f46014820701294f3e0958022a79b19942b053cb8a661cf42a55219886a48629e4c0cf0da14dbe3c2936ea78f1e94368494b90d2252c3c753c58faa3e8a9e1d2bb01294f060b581fd03914ede11093b6a66701dc99946398c721b429dfc53d00ee1a142b948b980c222e29dec3090f31000e0018112a7771b94368486f92ce21ba4aac95b12a94ee611193b7807a03029dac0c70225236e4bc88db09554dc63bc9370a767137c20553b1920a4dfa9d7d3a901214eb63a69202a7571c442af53a990d22394485855d8a6a15729d3c41326c14e9611193a3807a02f29d0c4fb232d4d66032935926c14e7e13b92188cbf085c060465b8cb61b1432f538d80ca4e329acd35911794e7626d835ea737157c482c11310e624129b9c74f12d31ddc3cb48f791ee25a40329372a73313d422384af0a494e5e3bd82f726ef16fc9bb5395806e05ac2a581c911ea22064b388808e271c4c388841305694e4e3658686a72314ec0238556a71f0dac3e3538d8ede4d2c04b535b80b24d6c04a409784de025a9c5c7a10f6910ce216843306a54e263ee84c0a70f1d442e553858ea21e5a9c1c16b03914cce3bc853d0b5e4cca930c38724c14e06393872900454d2e9a58908a6e31d449b8534f8d021b42480d34f1201499629e87770b5e49929bfc76b0abd0e061c0834501a20caa221c0590edd10f621e844309814df621884c0a6f709dc16353798ef216949bbc7510f354dd695d8090a6e7240c96652d5a6b6024204cc26f00ae025e3b892d48003025c0008098a6e316943ca536f886e0b1a9b4c53326d14db6448889ca5774aec47b536b805a4d129b4c02d0a954d9e1378771083a0ad29b2c77b26c70bc43cb536184de1dcc15a40818ef602029afc53504de1dcc15a856126bb103c3308808a6b721a49acc8e512164b323b7c5350ede198c2b05357871249829aac227060a030a9a9c50704cd4d46315868ea69f259c431809486a70d4c1a184c0a69b486c481534b925e22ea9a4c357020119e633c86d0a68f4a644a2530386a6092498153458a661d1c2a553438d5a499a9a0c7d90eb61cd24abc41d12ad4cfe04a8867925e219a99ec21d00d20302227c78300da15ca226c44d096a113a99dc03b02924bc299cc74f0f354a16136928492af09bc4ab533789f6479a99ac8b710e7256c43953338cfa15ca998c00b000e07aa997c00703d9255e3b48061056922e6137816b03f6104c15a81c9117222164ab8884a65b0c2c2e380c2881b18843844409881a12bc204532b8aca1a1a90cc07924314ca60ce86e50cb148962829224a64f16dc3a88794a64b132c26a8caea647140441e532183e63ca41038fce83e708141058f3083df07cc00981eea63f4c7c9908f9105b23f42990c2dd05be3e2a98fce191c1e0b6c704531da05e3e6c1f08f3a9c3f37cc70f83e11c114c6e13a804505394c6627686e924ed4c5e237845708d22e5a98ac47b08ee2e42989c16f03591f0637086b30e111ef63e0871b0f794c4638585c30e194c3e36d80e724f61ecc986c33b261725cc462c95911894c26304860301a604d2983c31b06f50a963af82a4a60b1b94127463d8c7a1b42981c0cb01f94c063ec87f4a5ff1f643ad87f4a5fb04a401152fb89fa111a97cc16f03d9094e11b8252a5ef039c602494b91ca252a97ac7572405) (ReplayFast.packedGroup 6 0x551661680eb1789550e15c8398aa83120c3ce4f698ea60a7a71ac6e325bd380e27a84850a5138067b48e0300ca018c7004e039ed238d40308e029ed3015402b80591ed154fe02b85870ee602549598560aa7b085c97c553ba86616cc0ed80c0a86716cca194001840a53344548000a34f01bc8d355398ee60acaa9ac17107a90e5e0388396a90f1cfc015886510c6492c4598083050e521c266831b2a6954de04a8051000154d63b48057290e0ad41e384ef11bb0dec46488dca78700b41059345a7864d12a99c7530f2d4f2e01493d125764f2aa98c1372569539601694e4a8ff01c4a3f552f8ea64aaaa94c8db11820cea38ac0292a51071602282a0821f218c44088b310ca09bca64841302d61c54157810f038954b61ed8280aa5722a414355078092541aa44c74b291154a62c9854aa93f1d7c026949eaa4f01d421a937a880301243ae84010545549601392b4aa470cac26047a98f520caaa90c02d012953ee1c394faaa3f0be41fc82a2aa3b009c3b2813f2a37252c04955198c8217bca8bc6750da1529ea538286aa27148ca89551586e6521aa89c2ed0785544632086352a1f17cc36853478eca4d1aa86c7510b6e4e42a85c04d29430baca5054df8ea2537aa84c5fd0da1541e180875307ee0a8aa80c3dd2a0154163a78794aa071d2c2a452c18eda009c09c92c0aa031d2414354238e96508aa7fc5b70f3153f61e5844aa9f7054c1de54f98aea1e72a7bc16f04cd53d63b682b2a9e75054431479b8ea216ec3cd54f180f20b1aa77c76d00ae04f4960c37301264b0415954e5a9ca0252a76c159078553ae2e0879ca9d31de42d7879aa9cf03241b98112a9cb507443254e3a9c20b1c38c82a305420fa41a09211098210bc16054e1869a0fc414e54df8b4a155aa6ec7870589536e1a084c0a9b30e2c28b91aca9af009c09c94d580a64dfc9598090a9a701ac06054d1843a4a4a903c549240e1e3aa67c0670292087405e54cd806e0f6c14354cb8b8e00fc181933ca993018420982b4a98f1d7415154c5879613f422554c38e320a82a60c4df23c152fe3a985b3297b1de43cd54bb839e05e2a5cc1cd25b152de034821b018152d6181803f00d65282a59c753054152c601c874b0a960f6c47f8857050d52be01c874b283952b6a0a88a6a89b51343c754ab8c5e05e2a54c7750f29529e456887f0311529601f8362a9471d2c94a920b0a9552863bd8753293f4dec16282a3238e0a82a4ec75f0545526e02085b9017d52663af82a0a92f0d3c150549580d2086c05d53e38a6a4f8c3275493a83a240aa48c03f0539523e9258286a91b01b42d980bea91701042df80bea91300e42a554878ed20b5c159548590ca218c92588b3050e4a5415982b5099a0f6418d84ef10a22354211548380ae0b5c9e85481908a14644204547806e151a1cbc3970f0248fa9fdc16f27f64be2a3fc397274d51f601181dd026951ee27f844a8c73191431c41c582d607ec0e2464f80c6193a9d5c4850a49246627a85268c3300cc2f08618922f1bdc46f89328c33186448c891724364a649d554798796100aa3bc785058951d61938734a8e71b2c303547189b21012a37c74f26c951b63678604a69b4d349bf546b8e461edaa34c3f50a3e126a066c7a9019a0caaa33c6a30d2a2ecaa32c4f9234950de3ba9462a513177c94452b7a86e186230bd2cd256e185aa31c74d0f2d518628084c0a8bf148c1e0545d8a460f0aa2dc8bb056d51664489188a8af10ac0f8545587f619529fec03b27f9514e493888e8217042c0e254518dc2195aa27c8310c114d1e9a3855ea89b2514a0ad299259934ce0cb817898b300cca0a4c45988a31640d88d32988b06dc0d98c44a897481c2a2484f909e044aa24c3cb0809511e0208556a88b1ddc3cd544389ba1452a20c4f904c550fe01b9344a87b13fc131543b879a05e29f7c2f700d602fa81ec3d102f121ce9f7903c909f21cc427543985de01ac9de5437923623e2a1ac5570eb61962a19c06d23f150c63ba8608a85f0104a16c7510aad50ae4a08608a8531c642ab542790a622eaa12d21b0a8d508e2f08548a7574eac2a4542180d24c3aa0fd4190e7a00dc4a3941da436152aa0dd19b04b9506639e878ea82f1dfc2b9534ba6964d82a0ac5e12511504e2f08546a7eb4fd496654118eae155aa07c16f261d50363658604a81703bc01154018dc6093a9ffc113266a0aca9fac90b117a0aca9f7d04105aa40ca9dec389274f1e041625395806e152a9b1c6e10e194d7e28391a4a68321fc002530f83da07c4981c4ff2349490e3c38572a3f31de42b9410f821e212a8ebc06526bd25e60fe9394858f0bb4163496f89aa4c3a4b3c7a32559258e13b92428f3f1e7c8fc495b80e250024acc03b27fd250e03393f492831dd49de471380c21c4a49dc74d26c524e60a59302925f14ec9a0492d80ca4e9a041c26d0105090e119824284b308d412c425f846a097a141c26d05050a261368288850309b4140428784da0a1a122c2330489091e1198246848308cc12045458a6615122a3c5330a8d1536299854c925711548eb4261846a098212ec23504b9096e11a825a856f09bc15b42af84de0aba2b0c5350ac10ace13782b2856309bc15845638a6a158a479c59127dd229647988a4913323cc44c487b91e621ea470c93b11c1245649d893891cb))) (q (ReplayFast.packedGroup 6 0xec6cc803d00820f041b58d752d2216c42e385c31b4236a4b668da300c61d9c6bf813b2735515638c87b6a58b36641da9381007a00fc16584b3097a1edc3aa92c4a7030b2cb6f8d9928aa02ec9c096e32d7a1eec1d4879705964e0416296e5adc2364ab5ec23b047a5af2b71c23b047a1cb43978022a8ab01b46cc894328aa51b2b70cd9505a236a2b6fc2cb2c2a3662a2ad45502b63662a2ad6bb05961b2436680c30b865152b0ac3512c295b7695d93d0aa3f1d74a8f56db91ea0dacb6d54a78e920f84a5356db91660acab6cc75305fa1e62b6bcb1301d62cb2b6ad1ab2529157e2be855eada70c1ca7556d182ae00ec05f56cfa77a181ab66c6cf047a08e409a838f0c055b1e1c38071277a5b1ab65c2cf01255ade03680412d6e169c3908556a7ff0dcc3b693fea7e708f411c806727e63662b64c73905ae1e3ab63c6cf29ba180ab62c4c90db24c62b61c6df09ae20b2b60d19d0a1d374e2ca859d1ba5537603c94dcaa3b166c39f82dd2a394d069a08188ad7f1d343cc553f84021994a9f56bd8e3e1c8401156bb8eae01042dc8556ad731b2436680c30b86195ab49d6931b3d5ade11d823d0a76010401156b5891a0c32b59c6cf2d6350dc30156af8ef61e5aa22d4450d155ab63bd82f50f2d5aae11e82390c3e04d2b54c74d0f761c8c3ca539b81924e6ab53c2eb0f2d5a9635685728ac301642b052c38f464b0ab51c61f02cd515632b823b046e1b24366945503595a863ab85b58b6a155ab4ec05905b25a72b4fc2d32d3b082c04a5381847608f49c0569b8d22195ab47d68f05095a66020803d0cad5a5e323840aad2b46ac14256939b4215ec6d456918d921b3432b568f915e219ca9b568d8eea4c9ab45c6e9093d4e0e330840f00aa07e49c156898ef60b126e8c67b089535ee276850e9af335ec2f185df1af135ee6bd85e51ba15a1e0d9825aa93f1e1c03c949ead0b0fe414f568381d60912b40c5410a7a1a22b3fc7570eaa1952b3ec6d72b9559ee287967991ae23aab3bc6e52ceb034c36856738db255e2b38c1df03ca008ab37c62b0d56195ab36c4ff03ce099ab35c4ff03a6098ab34c1d504c9599e0ea8266accb13fc0f18262acc71b64b2b56618db2595c90a86f6acbf1b64b2b92150df1597637d814310f721ec49e565b8d961a2a24fc25f067f48cc37b4339867e127c19c56598d5a59129f0d3e10c15595e26980e3048959568878e850afa44bab29c5770b1e3962b28c09d075a0592b27d5170c0959360cd8408abe7131caf9564b9c5a415c16b9038874315bc305439d874212dc1ce564981ae585e0ce9304ab031384b0b527b8daa560493d564785721132b0fc8072c3d59160ce8656ac87076411756418a0a20fab1fc6e32375563e371958eac7b0e7c17683a2ac771ecc8df563989f6210cb124261878e0982b1bc785058558d606b824cac671b5c9025631863625bab17c4fb0a4958b63198178a40313dc900562b807a02fab14c6b50e15589e26e8250ac4b13642458528ac4701c41605621a77e490c224561f83b6112ab0ec8d107c5586e2ec80d4ac3313dc1d78524ac2f066c12656158eb20a82acdc17b2b3557d627b95f4ac271b8c2065529863654a2b08c2bb057e125ab07c7dd2a69583626c8528ac17210cac35609a53646cab03c8430e1958163719596ac0701d416048cb8eb20a7a451c8a3119558061548374848f57c48f98246aab71b84aad55ff89ba4b8aafed2530c7157ee25884ad095e0ae41cd8831089157e61e3845b07c557de42e8246abeb0ebc8f355f386360ceaaf8c7b30db620baaf7c6db24f557b628684a307c957aeabb88e8abaf1764aeb55e9857e4beaaf3c853125157963f191b2a75713d49d555e3876257862418524abbf0f1c22d95a8abbb138c07c824d031a0664aa986c7013602cc01192d92b5a053c06a55d981ee5762aedc31f075204943ea8505073d57660788022abaf046406a55d58766574e145830caba30f2c20355cf8ffa24aaae6d1d31055572e28695c9a37a20b2472c8e50bcd570e37195c2ab8f1b8420655c5835e08aaae1d1910a2a010c079818d004557061e395a8ab7f0a9c21055a989a256a2130c4f10dd6070c3fe8261084656f646b889eab771d6c2ab55b98586488c3e78608ab6f1e0416155b58dc61452ad7c4e32b5d56ce167906692cb23c44b255b1a34220aaad7c6e32aa556b607c824d06ca0d7c0cc95ab8eb20a8aad4c3e511a225c441555a789ae1b7c3d7882cab4b066c20355a385161012ab4c4db074e55a2ad0c62b0d11567e2b68734ab3b068cacdc7e3080d56661548420ab2f188438655958d5e1c2aac9c1a3080d5646370958f8d6a1032ac6c4db04a1562e0388022ab131c74aa455878c424d8aac2c5f9217d560e46488d8ab0325d448a86f2aaff4c2c19b55638a06558aabec6950df555ee06b827d06bd55e60c18242aaef46849025575881655ce25d8360aae312dc1b0556f89f6210c295556d83521452ab5c3af2ad313dc295556789ee0e7aab2c1b708455566aac85e8aac704848d255618d6a557e370870aaabb123c1db80c4aab71aa4385555992262252472c8e512e9555e3ae829eaaab25c442d88248bd725cc48985eaaaa703e496f55518eae553e1af83230f6d55360259410aa971d543fa95498e561eda8cac4f508fa4652aa3c0490539) (q (ReplayFast.packedGroup 6 0x5c060e196ff8dd60972b7ec6df2cad5bee23a8512adf30f2cad156f789760d9ab7ac36306ce0c7c1e056f381ce0ceab78c3c5080d5bbe46388e6a8f70f2ca3d56ed89c21452b75c28b062d043e030810eabbb5ac4aee46198aee1862a71c2e729c55ba6b7396e89bb300d46ec53ff80ba4ffab64c7692d9159de11b9676acfb132cb3e569f80ae5a7ab4ec5872d395a3e018968ea79716449e554f18f0e53c29d8c05f27614d1e2c09346a58301749604dcd8e9237322afc0590abd587e280961eacb318acb2c5651823a5942b43c6eb2d0d569627095a4aaf3133cabc5537804e54daad1c4df2b45520e2ce9482aa5b00d4a9654ff8ea253faa8ac0572a29508e0189422a94700e4a51545782ea515a9a4c04726915a0e2699682a517135c9454dd580da3752a81c0392a0552f617894bcaa730194a9c56858eba5a129b5c59326d554f6034953cabe31354af8555389c6554aab6c6e52ad9538617c94e09273010c49c51bf899646faa4cc04d293150be2df942ea48701e492142a5809a0a92b74c10726ea46bc3be8808adcf13e4b3356838dba5a0ab71c6dd0a1e4754b4156e18db2133c35186f7242a59cab6fd24d27ce0d7ab67c51525be032c91856c7834e0952acdc4d70dbe22448d082432b3646cab5fc2b925f55ae6263850a9bc31b746f056b38a0604cc13155c389c6570ab58c0f92b015a464229224ab17211408355738dce1b6437b554388f2144aa7dc4f108ce06c412c88a1113e232446b91b8a87b079ca1e526ba4d60972a66c4e104a14d06064802f2681515637581b304b95076091815ea7eb0ed429553df824646929c0c4fd2a854dd6283883ca6df49d437c533f83a613fc22352cf897612bc1458360a58b0e6c1cf80cb2b154a3e26f957308094a2e36f8244a43301c4975520b90be097a6f0c0e50489377e3098d429bb701ac17780be884f00fc17d9614884b109c25184249bb30f840c44dd58b5a5b426e9c5b3285d373e034816f042e07c26e6c3e1050d372e17c84069b8f00e4a0e4dbf9b3e369c2bc8da09b171d2c6c54dbb836236326c0c0651b01362e01c8d8a9b2300e43a5929485d70bac25c4d8f802e4b3a6c5c54924164a526c2c5b72821360e6be8205267e22ba6c0c77327e900063a580009afb1d2ca6640038006366225cc0452589000e6d584b9000535de6c982cf1b2912e63a682cb097225a4a1b88409ae30124b0a4d6f80ee1a1a001cdab00061d6416583511ade5a146c89615009a110e024865a80075b9c9458dc31ae2000c00380711b02110c09b8139270235f2221c2cb1b2235bc9458dc31aee363c6b88ddb000601e46ec86650b0e36fc015820100aa4eba001c2cb1b2235bc9458dc31aee363c6b88dbf0056376c10080550d9a4dbc6f0868b1b06000c43180910aea161c9218dd88007199c100805505964a64437888108863764a6e939f06d60e1c2078d81000607226c1d28b1b8635c411b813728aa360409c8d7d06ae040a6bbc23b0d9a08e403a9241086a486434381f49ae30b746c94d6fa51635dc6b796912dc135be6b796b31ae135de9458d6d1b220b2cb0a8351009201140038025009a4ef46dd94fb1ad24a2c6b682cb1b0636140298d771bb637346be8dd50b26082c0648139012253544318dd910de4f7ca6e4d7780a6374c16f8d8b1aee371c6e5820711e604e49ba4dbb9ada0b2c00393bd2d7d35b6b5c8d711ada0b546b74d859b9e0b7c6ef4d839b0a0b7c6c14d6b9b7635ac6b682cd1add36466c8928b05961b3cb63928f0e9a5ac2b63c3510f794a3e16586cf1b865b1cb6786cf251e370a9c0c237047a4e02b58d4e92d615afe36796c70c0d370e6e196bf1ae1370640384509b7b010c0af4d91adbe187c6de96e7059636443ac835129d60b2c6d482d705be36546cd936f2d0a36d44058db09b235b9cb7196e7059636426ded6e70596001cb0a8dc09b235b4c6de4d819b0a0b746c04d8f9b220b746c756e7a51635a2b6fd28b1ad20b2cb73835107865b7c2918db8adbf0b2ca758d9b05be36a2b5cd6b92dbd5b9e1658dc1adc65b4c2e08dbda97a36ee6de82d905a636ea6decdc1059e36f2b71cd9305ba36a2b70cdcd05ba36f2b48c2df2d21370eb708dc3059e36fab70c2d705ba36eab6fcdcd05ae3702b5fcd6d05a235aab5cc2df05a6370ab59c2db05be35aab48cd7105b236faa5ec77b2d7d515611e8239070e04d2a22c21701754e061ab80fca58b1d641ad82a092771dec49d528ba7024a2c6ca877b12763662945d28b1b360b2c16692c4a7034a2c1658d9b1b520b6c962cd9328aa3662945c2cb258a089c9c0944526de4a2c3a696aea88b4b1410d822705961b34b4894bd0e9a16cca229432ad2352f4165879d05961714b5953818596019c035806d270252f61658d992dc251546c953818d9e4e02962d2c51b314e06a1b860aa58b0b2ca2a92c5047608e46c6806903da07ac21c84351b264e04b705455807e58529c0c79d0d9a16cc2e38686a58b0b2c9c08025008200fc01d803d1b324b1438d87230f7a0cb46ba8d931b3e1d2ca2a8da30bc252f414488af11fa540c62c85750f3236a2a5ecd8907ae0f84aa58db0a58b4b143de545582b65ae29cdc74d29794b169c080071b3200f401f804105964b14a2a939b0a4655a416282cb0186364cb4885c72dc14e6e0618575000e) (ReplayFast.packedGroup 6 0x4bf2193c3272ed960162eb87cb0f59600e24683c0b003041c28391a52fff17e480557fd8aca172abfdc10d06e95fe6bc68de0afef1bac8cf57f581c63ae2bf9d3c50fb61e141cd57f185221022bbfd5b72efe5c92bf7c2b9267d5fb60cf8402afd713246f046d3826e1b4c24688452e655f6691283c0afab33ec0868c5aaf8b31dc0868c18af63087c13357ad908a3f1a369d6910da55e9e2b28608af43068c1e697e0aefb11dc289577584f65c2aba0c5e521b557ce282958b071e4692ad2d1f3251553068d088910dbe4a2c41680d70f5e530291cc7d52471500e19184c086eb08d48cd88c706ea236a654c1d12805230e03380be8da757ccba083cb2c3e140426591af2ede144447388e92336230c8d09775046e13840cd95a50982100c3f1831904fa20ac36986bb04aa035c634833504be0434654577591d22244be297e2ae8355b4265974f0a2223a4af988912e825eb2ba2d2fd23495d0609b83bf2c9b21142309092abe759341e585012be65d04bb784df0996144447491a12b365e4c11b819b2b4a130420187e3068e5d12ba0d5f30796587cbb784df0996144447388e923364684acd96ef2b4a5d04bd056efafb22f8aaf9c5010796137c11c933f03a657cc8f184c1054e1e0413287c306425df4084812f0516100cb77818f033e297c011564daf4e5dd4b265783af06341abc9cbc3021a2f8abbac8452f623f6ab26d7a72e9e04dc1eb84190996144447388e923364684bc9974110561f8cb26828b07821894adc9774af275d3c265851111d24684bd388e723365f5441587e3108a3f6cbc9828b2f0d5fa6bc691c2af4f562c3e7850709be21149ba96672f4d5bbe275837d2dde49f2bf3c5072e195f9626f84c108060a5496c57a7af4e2022be2c8e711d2466c44897e4abe7137c1e59725100a5f14bbe4c2b821a30ac5e18c610f6657cabf2d7e52fb25eecb7e8cd8afcb30acb7e8bc2afc732a4b7e8be2af5b5eb465f57e1839652aa97ec12f25f95f7e0e186eb2fbb142cbedd19d04b95f665e197bb18115f5e118822d00d202fa994c6ad0c564ca2beac6bb0dbe097c5e157d38dbe20b2be8c3c511b55f3e254836f08415f36279825eaf9721146dc53cf82624f3abe4c23b079a4712be3c6df09ae5ed412157c585165ebabe1c691045d04b64229374824f04b409357c1852a067c20457bf88c65edabdec27d08055eee08684f32e215df699f81d32efa0b12adcd6232b715ee677896231f3d5ede1548f9eaf6b47cc8d955f381c65bf4af997b3918a2252bd8c46119de043462457af8346100abd6d6fd17e55e4e23b9792af572fcc6f08d3aaf532f8c6f08cfeaf4f0f3c3ec9592af4b4bcc00392f0af4706a420157a18fc620aabcfc6e523955e7603a82c4af37231c4475799832606940115797a33a0962bcac47908c22e72bc9c46119155e4625d839aaf1f1f8c410578da3aa1442bc5d19d0a215e2627684792d825152b97c4092932196ab8dd19d04bd106620c8d2b2d222114b97971b107d5dbe27584ed18695cbe422972f2edd5e1e0d18408af0b59c4133576f9a8211847ed572fae5e1df441b884507962004bb7578188f22e2abb7cdb91a0e49f447497812edd5e0e0868c68af03137cacd84c1181a0c8c0d48ad9052e100ab97c845107a5c6e25a972f09be3f1c1e0828b0806068cb8d8bb4aeff0b244b1977d80e20992bbdc96300e24692bbcc50110815dde0db8210aeeb341c6a08ca32ee70aa422e905caee312ec25884bf28e9473625d84b10809049e09380229493099c8e681f0948b2914524873495b32b5456c8734aedf3594b848cdcad671b6c36f8c04a4731414b92831f02665acc91c924107455db62eb87acae170f340114419ae1634aa1bac37508320962bb5c4d50dbe5bf48f9882caed31f8c205571d900a5c723edc39b2eba0e7a340cfa30da21e0c3ed868110115d9e19283a2aecb40047c682d11f495d8e7768eeb05a23beabb0c0470ba55d6e28a975b25bd51d68f1947509815d7e02294b2ae9f13acba7575d80e24deabadc04302015d66b7e9757a3aa144abaaceb91f7204ec7775753a5064bcc8e8575192ee23c4289574f89d233baba6c13f1d7148b6282922cae97032c8e85749879e1302ba3c71d0e322022ba2c82b0da60952ba1d6f708155d0635d86db04be3182455c94d11555cfe26091e306461cd2b9ed6c124fd1f164a887c4a9b7137c1f494daae774b347fe573980ce0992b85d70b1aa95cde7068f9d2e6b01ac1605733a44a5c3ab98c4a906ed5c2e422970aae5f0efc7e3570b88a65c2c28988e911223374b7e956d18195cb61e18fc6ae570344195570b88a6144c47388e92336234c44891a1244a5c3c23f848d0516132c6838bb51a8213acb858c6926ea041c3be8d650fee350456c8ad509be1b6c6f0882b181a1f8c37281a904aa102c07980fb078a0f3c1e684231012008c0d7856b0d565682b94c29506c55c9e1f484c0ae4b141c420572383520952b90c7d10e695c7e1f48366ae3b200439a56cf8dca5b3ab8dc4791fb55bce3d996f2ae3313a48e9571791e2143ab8ac17b0fc6196ab89c28723560ad2b22c6b72c895c46375825eae1f0f047e3570d82124692b85c10d03620962b84c4cb2bde25bc4bb84a511e21442b83c4ff09815c1646295f2ae0706bc1165497808a525aab6c4e12ad9)))) (q (q (ReplayFast.packedGroup 6 0x46923a0cf9d1dde0dcc7e0434998ee47bc5c54169826e0af4244848b052a02ec1fb83f9152208e4367847d14be137cbf2876309824b641a3834902d204247ce8e0d1e4e3f0c75c8fbf04de015c014813f0e823ee491385f90a6a3f043d09813236e021c5ce5813979a1f9406c95e6afcb04dc244848b052a02ec14b87971f3a3ef470682d719452a4636782bd0912137c25d83e92fca0d8252fca5f152246dc51457e5afca51ae38c946aafcb518c94b8ca2af2b00ec05d5753a5fa098aba5c6c70c1552e644e825ca3a301a40f54ee7a5561e5c6b5c77710812a9694192f306c920ee1e28850882f159430142bd86de1b3ca5c84df082e20ec15e852519ee04dcbf2828b09be0f2c20195a306de1494b368d51235e2e9c325869d1f75105ea5c828b1076137c2928cf7082e0c5c3bd923f00e201d41319794882f137c2928d2f29720a2c41d8cf715422a9409b806b082e2e9c6b58c532ea604340d88ee707d607aa6b5c26723a20a2c26f83eb307635ac8d251d18516137c01e803b23a135aeb3892d92e95105e41d806b304e52e417b922309be14946978cf7026e02b405c8d471ad6314cba9810d1dea3c0477d8ef1082e1614773821d1df152e641d84df0a4a33dc552813719223ecc6cc981307961304a5c844b0f0a0b1403896652f2b3bbc0868c52a9733eccc0983cb00ea0b143bd8fbd05b60b7c7c48e0d052a52e4bca5813854e0b0cb9b877b05be3ef241dc4df0a4a33dc5508aa510760a2c186830f302634bc1e58449088e568c201877707d601a43ec874f007a008c39a823d2805604e26f852530262e9c2338fb2b07f00ec05e581389be149467b883b05160c3409b80ad014235acbf2cc532ea646a26b5caa1154a601a41dc4df0a4a2a9409b8c91236e3ecc6cc8f9d1a5e0b4c1e584471c1a01a4bca81cd2fc91b3e3678d6b05da612417693dd08fa148cadb883aa8df604c71f4d6b8d9e35ac23f847d309135aec1f8d6b0d9e04dca3783c0b0970434776581d80ce04d40048942ae771d343a79742a8df148c7d88d071b170aa46a04d6b8d9e0dbc26f832d07ae3244245852316e63ec46dc94db1f3635ac7118089010a0a04453929928de5f1478192cd1b1620faa37d1a5020e1804b9d4d8b8c023ff26b5c137018615d46b594951286099cbe28f029ad700f401d80411d9a09346c58fec8d9f60fcc258d6b303a328c1e5827709be14a4c29844b0f0a20c4162801700d61b3c202946f263d1b3e1e584df052e0d041a8971d0d9e1302c29c075088a4ef4420584fa8fe0992c0ed83f1ad635b6adb9637108135aec25983f09be04dcc2a984f303a14a41e58449106235acc338d069ad70f2c2248805088e5e54c298d6d1ad5619e1e5844709be075c0e698672fca13048e58341239a19442015867847a36546d6813506e635fac0ed84f0796111c0d79855307e137c63b97c5183213cc12c889d2b362f3411b981cb0c3019cc3080bab0cb1e5c95587771075618e03380bf30c3002409a585f8d5a08b2c2ed33100d202eac2dd28b10ee0502c2cd85905b20b4c7c358599c160b347045857b0ae0b541698e18b0af3ea416f8e0ab0ab60fc09b8239309e0f2c223933f2f2a614e26f83cb089220142608341080a328c92f931eb09f613c6a0982d1a0d61463bb88090e3a1e5ac27d83f19456136469888e9b172f340728d8ab09760fcc24c137078160b6154982caf2b137c03497950175610e1e581d330864cfac03c267300e4692c23c2db1f0d611606b95a4b087112c3c282c500e2098abcac2952f29610626f8295034a100ac1fc36f07623552c1ec36f1aa960ee03481f0b0731f548ff583780760d7a6b6cd6d052e1e5ac1ac4fb0a515f9626f84c12fca067c96c583380de4a0a947c297251d60c6adb9637107560be035937ab05b11947cf582b8762465ac14c01101fd609e03592ea86df14241b75825a6625252c11c0fb06bd60860d88422b03f06bc13351d1a3a212ec20157a388fe137c14583cb2f4560761a997238dca5c8ac0dc6db0bc620b2c0cd3dd2b6e488c1609623302f01d49f05815a81a1a221b7d56d06dd604e71782d11d3960460d88f52aff7470c8d9817b2ed15e5601e8402af030fac0f8577baef611d422f8c8aaef72e7422e8b7286df5a441b756ef908a3f6a8dcc5072ef50fae1e6816f08050dee25d840a86df04dc369832d07ae21146dc8fc707820b2c1458f9b23725dbcb77845305da0c1c23f83050a263ec480f8e2311ce1cfc3b4802b00ae231c4698283114e22b4459929910fe0acc15a837b06de20dc81889571ece07bc33085631ffa18042fa8f03027a402a1b7c51311ce5dbc815836f09965fec634437b9f8e137c41f883d0f861fdc1f584c106a60c64766813906f50fae22983d7078a0fac2118f3b02d607e40c456ef9fb65e54bc083cb2b461f8c93e92812ddd46e642281370da63f1c1e0828b1f360b2c19683d73022114c176830708fe0c142898fb1203e5d3c71188e70e7e1da402b88c711a60a0c45388b305660ad4283810726ea099c8d287c30fee06bc08491b8b02321146dc84df1fb65e54bc083cb09fe13ac260831924fa239c4638107234a1f0c084837ab01f132c415580d900e2102b77c8e92342239c8cd91b32ddd602e6f0965719a960262fc8f028d9f1b3c3d656f789be5bdc20158078396) (q (ReplayFast.packedGroup 6 0x18b41ea40d1872a0342c60c483018962fe34e8210b17b5bf444c897723b262dac5dc449054e0ddac5cc4ed0a214d0e0ed880726850df63a982a286f30df42528378b16f05a469558b58e9e1e5c39287f4b1672264c58c97723b162be0ed9342b13b62748ec58ad912246848e183df236559eeb3d892ab1571d4432d58a991d2629e274850ea3e3135c36f8891234247c2c52c03d035960e618f9838ae0313c4b8058a38fda5ed2c1cc7db307147c694591f11059628628787e32fc55276026949cab7b070c37584232b7a0972c4fc74f0fe962764ba885d2af1626e00580130175626636f95a8b12f0d941b09895808a531ac49c5ad0d11624600d800d01fd6046c088fd0b11f150429d8654b11b01140218402b11704f47064dcb9b96102a91bc503246d622630585650c496096263833aafdb1e943054e09891a3822be8c0e31da9567620380490809376e008800702012f6614897ec848300ec6ed4169848209a40b447a9a6be140c295838f020d0716c3a803f080505a6c44956d2b3a11f412081c5232a0eac0b48ca3176a11ec3d441c589b2567423e8241232a0eac1e58169038a2f64be841c583360714ac0559db1123504ace8c690912122c1208ca3244a148c5da81370362021c7a998251c195676ace9889908a48941205887a6624a4aacecd412ada05a426c82410a0a14941d58ca308ca1ea609b81030f523aea820d04107452f66ace8bd8b10b1ecc6b2466f8d7a19ba414c32f1051620e3a9874f08114d0626b91c326824a2ac40c56530291cae3958723101161fe446889e85370a6c20447858f0a2022c39c83130e561f6192961ab0f709e413b839ab0f3175c927587789c25c8c0d481c4b0eb100c66a82a0b0e70e4c22457218f9a5c82bf7c7230f71078e0f181dd00451f4e3e992f780ea0e62704c3cb2fdd2f66bda8c0c8fa71f4c1cf424182d204dc12083bf2f590906ab68169048212245ec8137077a1ea475c4c539c32382c1688e0897b355b40b4813702051ea697b8c5317b1034606887a896ab2d540438bccb0db3ae42918ecca5ef038c97b580b989202f2ab2c7fd2ac95d168e59744afe3131c2885707913e567e4468210a617181c30485d72b3d2af655c8abd0045071666a81c508050ce6af7930b06713356201875d080d30ae27f8448905f135419d930b105d30161e59706848355b4120433981ce1ecc19c4be3861e0c5c035923e8da71ecc812424182d209045f18bd9063661b220cc19f2fe1090636f82411a0e463c1208d070a121b4c0b48c2b083109066aa8d0709b23014be880e3063633541e58240afa305a466e55e7855a0aacaf357b380de07aa120c4d3080a101c13e817b0481335618d80e309a608ccb7e888f112a231419a827d1a82101427797d084835ecc1204cd180ce02ea664d1bd0a2110660b483d7026e33245be841919a20224c2d8c5381ca3352615c109021a4d7c6158c52afc746f48d956f38bbe540a602c7e302d25f8cc058bd906365bcc602570d89f25c32c05c6df02d2135c3f1980ab0e311ec10956f389aa57c498596f2b0df5374304586d92de3012c35cbd90dbe135cc05d1b312ea2174c0557b5af6a5bf2bd9d7b306695f8e3f181692fc561a627c91e6b0cf0b6c83357e397c65ed4bf14e39ae561302712ce331c4a0b6c71c5857b0ae383c7cf82d71fa161560d4840a9ad71dd46b5496192c223aac29c625201549ae375926ab0930c7c1d28360b07b0b3c75b582990ee051ac09d2f3000e4b72ad9c03b305141069cf860aa06707441324e279c4e4104ad98e4a9c4f389c16b82dd20655dee2b28688973b5dec5ce8c90b0230b447cf47d38fa64dec1cc55e983ae57a2bfdce5520d60b3c8234e279c4e0b4471857e589f214a25cec46508f62e72be2c83f107a1f2cb8e577f89ae37820b4c16909f660f2b9bc4d72385159e2b3860886df5db439a416986de5a440b454c18faa0e8a5b1cfb1082a3f6a1b7c169074e0dbc23e848916c60c7c3edc7d5278a1e143ed51ef8af639d25b1c169074e60e40b446cf89ae53021b7d25102d10af61e5844682d30dbc36782bd02d23554153848b091211f4b9a82c12c4601d4bbf98532e6e3bbcbe2810d010e2d8a8dbc0890d4a084a0b4c6cf02d23f1a624c0692e7105a60b488449717135cbfd43498ad656820b4c2bd08fa122424586cf02d20d24bf28b8b23de019c77797c5021a46dc62457e580d201bcc09434989be11f4244848b026e61241a497e506be0d8c9419855171733bc5c59811186961563a08eef286e4a5cbe257e5826e4bccbca97e530a731dc6778b8b186a021c0d88dfe8693122c244847d309204dc14a80bb069247be8f78b731916604460c5849826e4cc40f580bb003204d4c09c3492fcb47bcbe28eee82d34a740b451efa36e47bc5ce529d84ce01bc8d24169aada05a2548c4df034a03ec1264a5f81765e5401e824c82d3099c0b48a9104721b3c15e848908fa297c26f848b08a60cb41eb97e523c6130494e800b004a07c47ce8e0d1f120b3c1408b73114e0224a0a8c970aca3eda94ec32109be4b64b38816f08161f8c7ce8e0d1e4e3e241678b7319162f3464f8207253a46cabf2c32d07ae04dc06180bb0aea002c012804103e215947ce8f891f6a3edc966874b1206492c14441698d9e0af409b848909160a5405d834902d2) (ReplayFast.packedGroup 6 0xefcbc9923501155e4e99184949a1b5e0c5d3883d0a0234347ed5783974e5d9627d883c974f48945d3475d8eba1fd25d3cba72f06123c04581372ec959663729658af07022c09b8ba72dd25d9691a83be9b0700b46c14ba7811608dc09b9765077e138c0b48ba71fb61254219c43304a55d961d898beaec7022cb74c4dd30695b96241848907a9363eadf8d8f0e6959ee77684c0a7fb387cbd94d8b9a0e362c65153f38e9a0c3a9c4c28d30454e1e07d819904994a1e24a8fda9ddb10fcc8d4ba7974e62f26e1c4e92cf52fae15483792b061092045c08b1f8d2eb675c8e0d02723bba5c9c4fb31a12d56c4d983a86a700fc05d408b97d60b2c09b97d9322e0d4c1a0834f32420e9c26d84fb17d60b2c0b48b55092e20f416584fb02d22e4c5d68db909821f741ea800b05461c640b487dd07aa20240ba8633011635de358977a8117004c00582cb026e02fc711808b2faa3c0a5d6c4fb026e387cc8c926f098217e46ba93f31b4604fc6b44b9389f608e49c496e896ab645c1a983413242136c27d8db9098210b441e435389f620f4c908beb059605a45aa8497322e0e9c27d9831309e04dc6e18b930f3a61943bb871d10123bb45d683531aee35a25d6cbad1c453bb62b286b104361714c0a4bad9dda04e45d64eed9dd60b3c7764353b1c20d4a6e1d92117d60b2c0b48b55092e645c1d384fb3062613c26d813724de1df42fc86011b861e74c3294370e3a20243589813270e4afc1b34dc397d65b940b481371c3e64649438dc29c3f006400981349b872facbb28137302604dc1b392bf18a604fc5d6d83d1d692d5627d883d17d6645c1d39921309e0b2c9ee8b551726121426d813724de50dc5d684bf1aee0d9c9fe8d68975b645cc908beb074e613c5aa8485086605a4c368f0331ca2eb4bc94b93af065d8a5aad921322e0e9c5f582cb27ba1fdc242984f09f6114c09b981d24de17e42ff86011b8661949c3874f0d222d546b484330c72387a5aacbeb059605a40438b5517261fb4b044e1f82d2379470f98e49b875d946e18c53027e10cc766584f89f60b2c0b4823926ea041cc27935f04ce10e430085f9092e5ba4bd8821b0fba4e1c62983532eca04fc766592197d60b2c09b99212fb164961668f8c9b1f363c00e8134b09f4f54c2759238bea49bac90d917323f136cc1a591d861e0c3405c8794a70f1e749c39864b23705d4c8cc7dd07a956f627895bcb22f48945f582cb026e0ef47e3573185521194b989598b22b0b04b9a807504512f0e11982351785644e2568250b22346f44b6590fab060de2b06c4892c1964360ec8067045d63260d898c8b21709a41de590985ae41aab63c6e509c603ecb6355b389f2099a9fed5b327f9641e651827f19b9641613f8f88b2070dcc835590191ce5fc2c7fc4cb105963f6372924ea0674bf48198022b1f718440a358f98636133442858f5878e1164c1058d78b864e925f1c7190eb22f8ac44d8890c0d634e22c83e4b18f13d42418528b17f1ef4c42d025186b621466e4beb97d6211461a58b78faa63aab3cc3c709d2629cb3c8420986b489461a586b8d6e1bf2c1cc4cf318d5eae08697f6acf71154b3d57a986be1e8c3ac87b6abc7060c0d68f26ab7f006c00a8134aaf71404c7887cb108148de5da8d67030662fa8e1c6b71ad65412677c07d045530d660681691a562fac26791d912ea25dc42e88f11bc25ea493e8d4c97d761ac61a83a709f648dc5f5983930d630d491b8beb179a1b7c0b48c81074e13ecc6b4beb874e13ec26d81692af633bc5f58bf317861fb41e3845b09e256fc26888cd12d60f8c8e1929099df05a4695957b09f6136c1d3831f19dd56fe46993c50faa1fdcadf91fe99df133c3f691d912ea2174bd5928b01ae366422d8ceeaaf713ec1d398d2a46f61ac61a831f074e48da8fac459084530d6651986b2bc630d2677c4d123ea0d9446887af12e24a4261acc0d316e135cc7a823309b60ec4c7c8c3519de1fb48ec83c709e2116c4b5897112ea236c468885d063255eac7cc4d7046613ec26d98b32516035c6cc87ed23b225ac4b888d12f5613bc1e3845b11b60c648fa58f78f5e0d8ac7ac1691a56136c1d891e9175b62cc5d657778d3a5ddac79c4ef078e62c647198b0abc713ecc3584db2bc563c639a971d0f9e21023efc7df0c660f52abdd28b2af60f8a697c455314d34366978d0d1a2d34be236845b1a5d63be1e98448b1db0f1c1f158eb874a0ae427e91feb1d316b405e58e79caa3b5409f90beb1cb2fac0728d22b1c71b7cc6c58e187aa637e00c800b01fd612600c80fea3871ebc13e9848975b133c6f091c31759637626791c31769636e2648510abc313d4af057f989925fe2c6cc46b279a55e2c5dc27504ee0c3a254c4a9078a62eac6bd8d7090a62745b958d7a3d661aac6ac03b01fd47a627c91e8b1a7136caf051c38306470ac68c4db0a55633e36f989cb19b201c9e2561d8662236a255d61d09552e9e2368473174d60360c18f268fdf1404c0647e78fce1fbc38b58bd9a2e11e45c94d0d88c23432c39c2b927020e7425d9872a84f0194a139538b0d761ac606579184b606bcb2396bf10625e42c35d8bd02d232d43f6986ab19713b4bf858c989e2234c8cd841f04b20a9c0848398ab3f567c44958c7a3da23a4c62c46d0a1d62b626b98acb1870e3c1df43958c5e))) (q (ReplayFast.packedGroup 6 0x183c5a459cb8c2a184c6ac59c9b39238b473082cd1c756726ce482d905a640e2ce4d04b059e41c2952d2a50a99671e64c8b7501122c42ce2c6a30df55e1627c9784b38706c42789048a3471b8435491a2ae87137c1459742b3835c7c205459f811a167ab8fc4df09765c7ab3fd21323654f1eb3f93c70f6d4db6b9b936d04b966feabc936d28a966f630e8708ab270f2c2409592b3774a6cc0741278a064d7c13381cb024d66e647897f0b063143cc1888eeb18b1314c6259b78dce1a5437b599f80e25a22c3ed99f0b2a162484a57e1853a0a7c003871926f559163729644ad3b00acb4e424182aa090220cc48d08315ace0c897e0ad5b1b5cb594dcd806a3732b39c74f2d591f362679672825704acc3e43278f9a0c9ac3dc02b1f19521601a9484ac771354b1d548785ae521a962d87b258956b627195aca7c7018c9f153fb80de4feaa3ec06f28f925e62998978ac4301dcb1053cd89924f32947c74f251d66d633e99a49cd739ac2c68e8e96f71a8c5bd59b389aa20aacd8c1ab32d166be2698244b35b57bc5ea5941852a6502a5dc011000e041265cd68319714f369e68244a117063ca5d505f9c86417c169908ab0db0434c3659aba3e657bacd4c4ed28a94666acd928b0976466294fc4ed253d669eaf78b16af9b0434be659a580ee15cacd1d88b0df10dbe13d836eb343196432b87f327210dbe25d83cf06dd0ca619487acb33f426c2be90a8b307660473599831d1d66767258e430af63912cb4d9690cb9666e36586c70cb1666675c8fbf0bca3ed2ccbc6fb332b49d428940198032002c08059858bca3b02c3ac27533094b4e26c92d2879b002c1e6819730e95c8e2709722b3271a7ccc94d338c5e34cacc9c6a315c966460468212b31f0224109598d9c1a3ef416b8f9ca5a30f3c968598b8b2a4432602c23918096626acd8932b30f13241225981b30244642be9138b30b09e41b059838af639dacc0c5890b2a440acbfc8171f7965f60ed82bcb2f7391c1699062b2f31d3c3a98404b26b0134c9a56e389a65b8acbbc4e12eea101c20282752f3165d62658d7ab2e706bc824597189e64122cb7c27504ee0c4acb6ca3b32d7038c4f6586b891a068cc3554bb8c5e52eaca3c275328d65a69268408b2cf03945db59658dd2217c12d5963891a068c37e588db11a0412cb0cc4f18465a0c5de595f98521ecc62f595d8796656e28084469a670f3469959598e421cbc3df54bb879a52ea326c64d0c765422c5ec4cb31790cfe374833f04b5655e40193c4b2370fdcc8d59558fe61012ca9c1a304554b463f892d0a8ef01c4a3b5811b0223e2aa58cf2f1f1a3f7ca588fccb2a3002400381348c6f190c31b594fae4a141c9df8266b29b4aecb4f573f89be5cfaca5c03f252d65262568840ae835d04877594784ee0c32bbcd12d22a216247415477ab7251dcbbc59459af236aaabac4df2ae9650e229850eb1df140440098eeb283067c02753f589d64fd2b93d727327e3b0409c8e14b27f04ec09e8de4b27b01b401f80beb11748cc12e57279dee3ab409f8de8a0df3bbcc458fb8a0931ba419f825ca06f039c0718bc0a06b0fc4b934e2b87965182712ce2b206e40d416882dd1c4940de71582df05aa389281ace2905ae40d2715ce2b206e0b3416c8e24a06f41bc1678e5e9c57412481b82d31c5564ee0cf818f25f964e6351869f16dd64de33f8266b26b137c023804b2e8564ce8008fcd1032401ac98c4bb0962102aba6cfb92e9a3832833d93120ba419c16f8e30b26364c472582d51c8164c616b82d321210dee3a9874f25c20d8c1b0804306f564be1e6818f02f164b60ea86b10d1164ae1668f88b253043452a59278dae603ac90c62b249e17bc344591ba49a645e1fc865a92c3258428958f789c208dcb85d1e32e161302c72c6e90df1638637489269993132c664980eb1bb1e3441256b585165ad2c68d1a12bdd62fe37484ed241562f62769899ad82097ac36c4f32d15613e3b688b8ab3313bcacc4b7b8d2a2dea24fc6e909da127ac1ec6cb0c1560c648a86faaf671a8c41157938dce49da570c46115c119ae373866aabe3119c599443389e608d421953f5ad064754bf8523782464d7a19bc3371a55362e24b852891b313cca2a4337af664894bc984fb1a0e236460692211aca0ed4268990719ba30d418d8337118a25cc3f695f091b3489468397b324de5e4c5d38c6909e6328c27d883d0fee1f0c91b8d411b16115c1e3959911b223241bb8cdd09b64fd291bd2251a0e5eccbc98ba718d213cc651928108e248dc70184db0fda1b7c66e831b1aca30d4075882ea46f359c5da81b328aa61fc91b58238cde4812c0ec365009256aa1bbc31b06ed5f6603a8688af6713ecbc983b724425ecc69557d389ae22448d0928b2fa6035cc7b57b3af262e9caae84fb107a48943fb97b2afab1a740d9970728a95ece6068c69176a341c27997b31a8263d446a889131b95ece5da92811ace51549b698dcaf27022c5a657838fda6262b99c6e52aa52e9e27c93de8867466c46988db04b20db420f408b974e022c09b97328117022cab68432aec74c6caa3824c886710cc04597632c4e2e9c24b44338116137427d852b0116137427d8237107a2e9c9128137077a10ccbb14ba7974e3f1ab06c46704252e9e0b48ba69a1b13ecb064ba7a44a2e9cbc18d0d026e) (q (ReplayFast.packedGroup 6 0x40048068e19144e3f4400e80d702ae4a2c9d2889111323ccc49989770df646cc1ef8980803b06d4507857b139e1c9c2ba90010af240342be8e19144e3f440108017001e007476280330e5a28649d294d1017a3ccc7af81f702d628f449986fb157928f6c56921d147928660da89cf0e4e283c2bd857d1c3228648004a3da34246cc3a3854c8e5b1cb438f85e50f6e4062513c017001e089c05e8a1982b63ef2507c1b5139e1c9c2ba853d002e003c7f78ff30b2a16447098ff1141e3f2c11380bd02b63eda507c1b50a7a1c9c7f985911fe214ecb49853f0c6e06d429e87271ff23fca4edd1ab2a01273e0da89cf0a7a14ec4ed8fdd0b023f8a4edc5770b1a3fca4e7c7270369272e29e853b1fda15dc7fe47278aea1c9c38f8794934f16548f7499fb4825cda4cbd9ab2d0525f6322977e912b09c41398850908f68e46d1899b201506d655881b50d66673a321c3af232914c626c83cb08fa566a20bc3b305160d8a0dac9cf036a190c20b89331122468494585e52d85105e20b8ab10dbe1bec37c86e90dce14f42a08ad10a6264b450c45318d46276a0dac41715621b7c507864315621b7c29d8931126624d48cd889123422234b9b928b23665b0c01b99f90fc61ebcb8a9a3d11ea1a4435b86ab240a272c55b8a71036a265c29e861f159106d6b9b817d2516035c0bd897d0a625bf406c8a3d108e5d0c02881b530e2289a322c0e52ab1190e20b853b1fbe2ac4322861f0c85191620b8a29133e2ac436f928b112a224448989330df21b042f48a0e8c87269c06b864501ca038c32146458e5a1c7c3db4643882e28a44cf8a7b15621b7c29d8a3d141e24ccb8a85c30d6e1aac32289cb156e1b9c56186432dc2289cba18a709587021c7084a0f8a7a150437d86f92afa1a8c3748ab7139664b45074a7b94f605ecb9b8891113224cc4bb86fb23661a443f1988e94f714ec2a08a7b12ea2454b4d86fa94f714ec2a09a3b236528a656c9a350a761c0c6cf91ca933f2b0c558853d0a76267c30f85cb0b925c5403e80b5016e1e24445895f13a629ec514499f8dbe1c7c398853b133e26040b492050fea25d432d885d1e8305ecb9b4ac3882e2ac438f873115865a0430f899f130205a43f687f50d6e08fc010800f0a76274c0c181ad1e815a0620b8ad98a763f7a561c53b346e3f7a20bc4171561266e38091ca882f105c4cd86b3139d266e20b86910dbe2b0cd23893313352b269f4810902465a1c507499b8d56266c37b4a7b88f629ec0bd820d042a06bc34e9681159129ee29e853b0a82196c3f1881f104a1fdc34e86871591105e20b860d0a7614f42e485cb047e1c9c38f8021001e1cc43cb80b9016e673c4cf81690fea06b432d49cf8e5a1c9c38f873115b126064cf816914f51bbe2f18fe4882f14ec20b9a451301105e4cd86ef0c1a150429e86870a7e105c418901693371b9c568498193021b7c37b860d0a7a14ec2e586950d462adc4e78613016a266a4c0c6df13021bdad23c4d7130b22448d0981b2515260629d9715113a183429e853b0b96691c29f85410d1218140d7810904b61a8c306853d0a7e18143098981016a048c5b249818a7a15044c0992d1309691e39687270e3e14f429f87310a821a8c20b89cb0c0a64b43ea80b51b1d26164c28613141d6916499971591224684b8a5a438bc2177cad25a41a3e65b0ace7c53b0a821b84ce78657347f1f8c0bd97c6b39f14ec2a099ceb47b14ec2a0889123425cdc8d9817b34771f8c32e5a398e0a36e437f91cab46f1c14d1a55a5ab4a5b0ad1ac53b1fd95c568d997152e6d5d8601d9760b46717143ce4429885e10a23d3c7a30f4e0e7abf7c7192fdd68c63a691fcb45f01ac9db5a2d8272023ad15c053027a166c049599d80aa6672d14c73f0f1d667601581ff05b20252c3ed87d3339689e26e96ceb44b1d5498059f98e8667e2d0fda1f201a3ffc2c08ff0b4471e3460d5a21b4423d643338ffab44319943318f64902b402440a8fcca86b50d432b4ff990323fe2d0fda1f200216147f75a1f8b2e15fc7f948f78aee23dcb7949418b7e1d444a05a1d99461e346af492f8f0624ba8e9c4d723a65b0ad0dc227018168660aa95d6a88b01a4a22538fa71e5372d0bc5ad02b664f230cc05f02761862d0ac05f27a567e601999f8b4271d9c2af5a1180b200a41028094b41f056c061409985a60262d06c7750f31682e45e82b69ba34e7c6e89242b41301540ff9520b40f00b49445a0590ca680e90d873d0b2a4da2d00d4f327a1539e02b813929cd4d2e9a584b8b3ff01141a799fd82964bc2cfdc027027e024acfcc5e50a9154862ca9520a7ff03249ff42e980d600fc17480beb3ef1bfca8b59f58eb6468acf9c7b3169167c626e824cb3df1dd43c08310b3db1d4c17e8351053d1ed63d083330f693e1e62982dd05ae3e1a6dec03d1b7967ae92199e98bde493acf3c4ed098a0f1c285843311cd679627686e924f1678e37486d72415678623098a6b3bf06c493f84592e0d4a963a592a4b12b0fe4c4a465f80d200f432f48a991525402ceec06701795d7e17e975ead9700acb65575f869e5d7a964c66109731dcc9644303860612e2cedc0392a0167663b5893eb3af4a642b159d59f163e7c1678e0eb3a700e414459d1af1a46228ead1d52e6d641ec838d2ab39f1b8432a59cd89ba094ace5d9cb168a) (ReplayFast.packedGroup 6 0x6ae63098d3cb56f1834d568c4b0dd234f436a860f1a6e6adc8cd89312d016aded568c4b09ba55ac67884f31a7a1b54374825f28aa09740848d3f035e1594c0a93e90d22554c37b8cc131a363444995ab590f60512d59c6970ded6ac60448d36b55f13743718e35354e1452d56c4f909ba2a4cd55d1a5253a5b3ad54c8030ffe1cd2d53d5b335065192d52c6e92f99572626595c90a216a8ed5186db1a796a8e23684cb240a25dc4788d7b0a1e312c275923919e14b0e18f92c2b30b0c7ccc283a925870e648f092c306bd5d964219764a45b1f549164ad98daa1bac56c81b30d2e34c4c4586f509e624c44998cf1233646843ea825b021249ccaf78cc0b5432e9c6255a9f82f62244b9b51938f5e464ad4ed19b230d6a6e315932ab1c71314c715a99a34a003c1335a9784d233c2b83c4ed2e0e0972d4ac4793527132c8ce51c991224684b9b91c910556a460598230b51f1fb423699bab51b1f3c3e58734b517163c95d5a89886a5cd2b6ac02b059e015cb6a82b4b50f0c2439092aab50b02bc0518022b507032c021800eb503469425692deb4ff5d5cb2b402780a6009cd165a7da0123c0409e8e2090ef050443b8244b4f725ac4ba919b10ba4d0412f588b8dd2622c37a5a798bae1f2c3035a778f020e2421482c2b4eb053497851a79c562022007c00f234d049e0078126af0b003cbc25977801e65dab9fc00f2e7d0dbe007836eaeeb003cbba593b801e64eab85c00f2e1563de00798f6af33003cbcc41e3801e078a819c00f206532a60078ca8b1e3003cc78557b801e55eab90c00f2e414c2e007930aaea7003cba95807801e601abe2c00f2f894f3e00793cea5fb003c97e5475801e51d2bb8c00f2ee15c76007971cad9f003cb6752c5801e4b12ae1c00f2b8559c60079670a45f003c9175231801e48c2aecc00f2bb1577600795dca7f7003c9fd547d801e51f296cc00f25b11cd600787348047003c0115a738b1e5bcad38c05503fe023acecc53533b169be1ab99fca90f015ca4396ca918705444615a6d827a4ad2a50c0492941527e172949eb42f0becd0b56ddadba1c52d13c00f344d533e01d94ceb4d7192c2025a6980d60bbc9dc5a678ed222e2d32d2ff0cad698e65b87b31a4969863a687b8b4bf01ac17b93b8a577508c95d99fab4bb0bbca6956cb80ae5b2ad2dc15526a9686e1799a1ab4b36344474544ba8961e3a6e3d4191b8e251acebd9d7114d695e1829a0eb4ab055cc1f5a53807a01a410b80bcb4a313b426486d92f1b5e341225a4f88d64672d26c62b0d521952d25c2550cae1964d24c0472b754916007836506c2032c922424789ae03ac1235a45897612c420153b181924ec2a05c00f01ea502ad20cf551c1e07e47944dbd801e36f401180ef035968f6d1e8b6d08da2da2d1ec47308f231f2961c00f0eb24b0a997c00b265d68ee00798ef2e4110ae118842b045568e630f85d2b46f1b642649276b46b13b482459cf8cd23fc2cdfc4c933c159ae090966ab357239c6bd59a3908a20faa2cd4591265661618f83a9073d6606262846b0a1d360e16c8d82b207140441f58db926266da843c4f5210d62b623e9256b11f1a8c4c058739b321302c33c4fb10815e7e787990321a547fe27b83a723fd5c5e7d7902906e63c02b8ac0f906bd421e23e94fca0bb51bc16782dd210d211e4238f9a90e721cc82e82cd30cd5a6e34a9660ad2704941ce56818d461bdaae6c4dd2755483627b920cab7b16042cd8e66aaef13fc13350918446145282ed05d05a2424248cc4d9123126064c087ccaab30a8c1b04ab18bc2177c763400f9562003a0b0c10901ae05829d0c3b525614b3e2648ff8a563136cab752a59fbe66148015275816a0592919da0b121515061d38540a43b1374292520989da636a8ced9a9233a35ea8f7c6d9099267928e5c5891cd12b6634b8ad9335140fe93a850e9ff313ac2884fe98dae66da795c4610a2536feabb893295b348cc37a4ad189e666fa564c47d0a512b0e3c48824957b11b43f684cb240a56a44bb84a32e2d2ade3fa87ed1f852ac611b979e94f70edc9d04a71a37a35ea51ec4890189246623e8918945303e4b9149cb89b2272a513c5072ccd28667e58e0f0b123f42507c57d1c3127e61e3845b0ffa56f215bc771056d274e26595cc939f4b3cad149cb879611f4203499b879611f427a84469303485437d48479c460b3c7d84731b0b26752396c3a724111c9ed108f5c8e3f42ac81f83331da1150627b92b08a7f1b8c385453d8a0261ca29dd9810b0e16742c9910487bf15e42c28e6c836b00e4952401d8b2239e200bc6e909e2668a007c9f90a7a14ec0da800f002e00746df8da10aee211a00ec01d0a7e15041ef871f0e021b4238fc53d0e4e687a1efc53f0a82008638186d0803b005c29e8ffd139615e44239016802f28a429e853b1fda3f746cf857f13363f82007c1b50aea14f429d89cf0e4e00747ee8fdf1fc616242c28e111fc2008437d8933234246cc007822710323f22007c53b002e003c1ef80bc8043007429d853d1fba06d44e787271fc616247088fdf004226041efc15b1f69008600e853b0a7a3f740da87271fc616147f085891c2208fc1eb80211e56060c1ef89d3044e3f22010c021001e088c0d643df87ae1c7c398853b07be1fd47f4401d836a273c3938575002e283c2be85790af6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c06b80db01c218a4559961713b92acec5e86eb156518a6b0b89ea81c309a44d58ab313821bac263919e81b709a41b580e101b6039c13b826b002a007c0fb81ed15663644b4381b3113e3d44490869d03661bac93685390c52509c3394d9184d2282a028c9c730b2286c028847f090e120c51889b1146a13146c8826913fa66ac8cd99a9319a29026c8c9c730b2286c0288483146a140423f8a31098a121c4d8840f145a13ac28588e711d6231c4468d912cda290434e935f04ce04240d78439331e084c420813f0f8648ac9ac83789b2328b409b89fd2b7e04347774051938e04dc0288a2d1b2213fc4fe95bf021a3bc26c8c051138e366c09b91e31f660efc2908fda94734c047eb405184ea271c7c582771f3e616450d872f0e4209ec207836b09fa5afc2248051116a492c1429ab680a34d8415882af1f961da402893bf1fa216cc70749c78e5e1c843dc845304ee09ec4e385010891271e4e3845304ee09eccb5933f13fa07dcc2c8a1b01ae09d4d5f8a410dd628e42ba80b9061a140422381af1b220eac51a84ed08da0974518919b2b02239c90489e29b2327f409b8275145a56fc0868efd1dd65a3c6f44a39938e114c13b827b32d64cfc4fe9abf14821bacc2c81371472364451695bf3095364613b8d9508a609ec99f89fd14361ca4390873309fa5afca3a98b9035e130c276978b04b928e600a872908a6271ccb59abf0ae609dc13d933f30b209e42078ef509fa28e408494c09473114c13d9859138e286c207827732d64cfc00a8729357e15cc77a96bf035e28e44fe8a410dd61fdc12d889f233624844738d9126c21a643394d9189fa22d492598b92d2a00c41428d912a5a54047f28f350ca64082c5cca1b08a61c8413b8279146a0eacc5d94a907355a5613a8d9309fa478c26198b89deb27f409b8275145a56fc0868efd1dea3bacb4a9360b57f09ecb0f596b938e26c422980d704f609d4cb584731462136420184050ca205ec3f192df2f8e278acb5c9b108f228d24e3c45332d66afccac827904f609d453689c709816b2e7df9ac986663e22536cd93066636aa4e3c0e301ce27b44e384e109ba29b42358a98b58736648f15abf81ce616406b813704ee003400a827509ea13fc27e95bf144a0efc18698bb2eaa171405e4eef877e3bbad5dc27704f6656acb5d64932d565b62568446b0b3035c09b8277001a005413a82cb32da6164d619abab3e713d426e91e2b2db04dc2079abf32da1cbc390827533e66ae67c58333356f1ee47e959f381c6039c06b99f32c2e27b2cf9c0e7059604dc0068015017667ccd6284f50a3a271c0438d6923c567ce07180d7356e11f4cf99ab913d565b61658137001a0054d60996d33aa02ec4d880871ad26b1c51a99f335896b1e27a851d23c56b16165849ab3ab04dc24283c2b2db0b2c06b813704ee003400a827533aa65b4d61d61701756b0609b840f357f3eccd5ec2771f3a09d47c48277252e0b2c0068015059e3834a4a932d017e02eca46948b1ea63eec2ba82211f6e3ed403086651e4e1d2c4bc5abbb2d6278c0728a3ab2d7039ccb5592b84ee09d4c958f9cb2db0b2c09b8277001a005413a981133aa522c05f8fc90b8a3f342f0996cb3e71424d5b82cb026e003400a80bb33e56ae61658137002a1384ac08a5f33e56ade13b827500fa021cc2c99d5090226c407389c6b3e70f0c70657599436038c4f052c380360054006827931ee04dc07e827704ea3aec75a8eb708fe120405d8de5059e286cbac89e0a3eb0f1c8fa439f89fa0c7c1cf823709c613041e883d3258603cc07d802290f767cc58f4145828a21ec37c4e6787be399ad58c011000e03fad56d59f2e6d46d60e1845b0ffa13c48da5aa38346468ad4cc3cb0902101aac7c6dd01ca4f3292ac4ed2f165f3233bd25535324954d51867724aa094a33bc6771a62563c67884eb330223a48d084e3198257bc69e5aa3ac2e2e7ad4cd7231a1d563e33b958f2d216a5e0d98697209160660918264a4e7140c0908262a4ab60646259a9724aa2ce4c0c9272a4ab34f433b8d3109d6606462580d72b1e3504309935f0212050c43c88ed24a9606606b958f1a821ba4c0c9a9916720434be688a110f26ae40a15a998cee34c4ac78d4101f2330469e86d509da66e63d995c8b033563c33b969119e1584ecdc893cac0b184c36a99e4abfb140cd4c558fab1e2ce4afe86771a626a8c66097091a7957f6ab68d0eab1f19dc69895af1982131cac78b9f2c2655b43548d0f1a7e693c939d237189519deb1386e50ced2b663ea92728cef2e7cd568c4b15b2350437486771672554c69e8cc12ad71b5435193bbb1a21bda33bdaad18962e7c56c8d4109ba14549078043046e04dc33b8d3f03de1b5c34b81b320920cfc7ae84f3021233c43ea92732bf919de56c8d4135722e7c56c8d4109ba14540bd99c50d4624d4446956d1a1e11cc33b82150d566ac233bd56d1a1e19dc35184731f9e148c7dd4ad9908619de33b9627173d19deb7484dd0cee3504371960516721c2c386861d1a6e022471193552add19deb749aad1896137411b86e9356e6714498919b35762ce4805956b1a7a187c6788ad91a6e13cc69f86a104be405cc0c902b0be213ec41e8677277560661b98fb11f8e0bb4c0c5abbb55a312c3749ab7338a24c48cd97cd244a33c2d5bdab71672) (q (ReplayFast.packedGroup 6 0x5ec8d143ff8d3a0ffa79bc27b04ea615277fc37320c53bae13b82790a063baa77ac9e70ffa27ba764c6d7199126f628391e292cb143c4b28822810b02145338a8308d626f21dcc4fb077136ee3f68a0287b31acc1ec4d9193ca2932512c6230f81278637b9215335d0ee63908733144a2784d6184d909ba147c1dc87f51b223abc4eb8f4f14fe060c4fa46298b72170c32d43b9944a2784d6184dd09b236441dc87290e4209dc3998275044e123c3fa8dbb0c52196c9bb92969b771c8439987f5145629fc13f8ec88773278413c8015003e09ec1dc848b232a13644d88a33098208e44fe81eb1b750ee64f0827904f661cc39087330a3e1fd41dc90d49b23003400f82210359278652685251b222782777c2cb1da71ca4390879693cb1ecc55f49e1944a2794390873304ea130c26c84dd1dea278450f86df0fea18a48ec8eef1da53bd639998bb313e1ca4390800d04ea006c75787951da602dc07e4ed39da60ccc8224a259f8e279413c827b30e6147c512827504ee1cc2512c51f328e286c3d98a249ddf035c4ba885d04893bae090839893cb36644f291e29d9309d48224ebf8b1a481a4f2c9e504ea09dc94b872f1d91279626c87210e66279455b8a1e93cb137426c8721001a007c3998eeb0a3e4b5c75f87f513c93bae39798bb1d9369847df4ebf89ba1364006801f0a3e4b5c75f8a312b4a09d4cac9aca9d7f1c8439987f504ea4c724f2c275263a2792758c27904f6136cc394eaf8fda29fa6f2c72f0e4209e413a98910f6e0d9a615c277002a007c13d81ed185607c26d8c97312ee23144789825094a14326cbc6e33379314e7c38c531f520b3c7c84ab38e5e1c8427187b730e9295e059994694a32934af78abe94175f4cc5449fb89d213ac52949b78e4200342d085568a9717d434643ff8dd606ccb8343d98c3a1c1a06dc4cf31b10216042845908aa2702042c9b708be29a2028c137001a005400d805101b602141ec87e307fe152ccbb80fd1d763ae418488191d89152e53f83d9010a014409b800d04ea006c080854a938f13fc8f1454b9d6a0f7475d43ff810a09dc13d995b04ea036c13b808506260f641658051002a103c5058eb51d6e3aec6f2874907ba00ac14388a7115e22cc433936101323afc7659265277e3b0c2ba969e87b314041ec808501b60b2c028813704ee003413d82750036103c2248447138e03f475a8eb71d760ffc32586471d5e3af4758874b1afa229c45788b311fa4d842a58ebf0aea4efa1ffc051026e003400d83d9138e03f46ba827901b6021413d8277088e130475d8eb704ea3ad476183ff1d5e08244fd8231103a3b141848eb893f726a4bda89b087ff0ffc32993131d7a085c01c874b1bca164cca69368938f09dc042827b08921c840068279002a006cc7b930087b3006c0068085002a04dc0288ec901fa65dc1ec8fd7138e27ec27e95bf1dfe28e42369929140d28e6501810d14a127ee4e3801b001a0054cbb83d904ea3e5c7eb8db104ee09e413d8447098206bc1248f3707b628c45348a0309da5fc466488e70d76506a4e3c01b001a0054cbb83d904ea3e5c7eb8db104ee09e413d84ff267e13041248f3707b629a423c89b6810b036c0288137001a006c207847f090e040404243b98fda28c2042c7210e661fd476489af138e0ee40428eb9060a37924e3c2771d6e09d475a82cb07c23abc75c8307060a3b146f28769102e015c04482b51d8622d432494af1d7926be3f689b6877309dc75b82751d6a0b2c75c8307060a3b146f2873f0ed2015cb8940db80a204dc13b800d002a09d400d80db143626bc22983b901fa3ad475b9ac1059e3794cea80ba877304dc02880db135e286c0068279002a006c20783d9357a0ee427e99d531ee6b124d7c9c71435036e028827904f62acc06d8d75135e288c27a84c109b2295a4d7c05101b604dc28483c31d71036e55980db026e1ca43908277001a09e400a873304f609d400d80fd046e26bc7c58fb307b20ee427e9475089263dc1248a1f1e520f8451c49af826e003400d80fd046e2acc06d87290e4209e400a873304f609d41ec8a231b2e3e2477589af13f613f4a3a98f70492287c1ed8f26935f003413c8015003613fc0e998f7135e11ac50f49fb943a04dc4fd4eeb826e09dc13d844725f613fc50e89fbab7e46a44fd4d97801a006c07e83d914460ee411b8d9709c211b450f4d9789fa478a559c0db00a204dc4e3c9c715653646c958fb2956709dc13a8eb51d6e0b3475d40db80a204dc2078a0b1aea036cd5e9ac70785036e06d8a1d09fa01442298ab308fa4b0c5114ab380a2282c52bca1f0e421ccc3fa87ed1d91282e09b89c7801a006c08043d9846e67ca06dc051026e003413c827b00360dac06d80fd046e0f6427a84dd098118a63f68a1e87b304dc006801b00a20dac06d80fd046e0c6c229827904f6103c1dc9abd1b2e288c26384eb2d72239c46d946104ea3e2412484e11e4e0f6450f40db9aea3ae4d6383b880a3616402880e7144a036c02880e714ae271c06d805101ce04dc314935f1566120c50581371ddd2ace9af8ef11417043450546298e5e1c8413a9ab90a02005400d813504ce1c8413a848308725c941df92033595038609c8e2281b713f402880e7138e616413b82790faa63341d1839b0212036c1d58a2481b74f143fb826901c6) (ReplayFast.packedGroup 6 0x20cc81485010a0e141413a8f9504ee3eb4273841b1faa105454189e7031651d454689b704d5106e422845304ee3eb400a801f031629545038a8313d60aa420d841d09ae1b7c5118f63086607ac4b5848d240a09aa1b6c83504ee255c80f8fc7071a13ec280883706da0eec1838a1c86db09dc7d8838d106e40c43b8850109f6255c80f82751f36139c2568279065a275c81283670e8a0db41e09a87060e388c5b196d486db09d47cd82771f6236dc0aa83b30296388c78182cf06d9255e7e382751f3609dc7d882d109ce0e3427d85070a0220dc81889911c4600ac8f78957026e0efcadf832d1e06020c09e88a7201650542fa8ffc932309dc51083c12b7e0c147818b631322294c0868a04944340c413b8fb11b6e053c781836d060a28765b18a9286db288c50e8a2106da106c26592a724f9255e13a8f9b0ee2005400f8057005647bc04992b510c63ff4459895710223d9c80b867d03e947be2c4859b1ffa17d480551db93d629a4006801f2bc627027c3c6dd27993ac675883b89e9f476c7d74dad899213b437491ef0a2204ecb8d4d958a0a13026bfcd951afe0dcc6d64f41957e5fe44fa4e09899267426e0c6cb0bf61a1a6ddca1f0a252a1e263925494ef27d4b318a4c94e7133c6f04a7189da5fe2533ca8309de2952519c4c52c0928c639484ad0e4209dc13c82750766275c1b3815514561e5c6294a2d83162aa24fec8131f99275e39787210f6d26de26b86d733a20f84664426b84d629a24bdc5231f611a4e704947509b228d21f9c6932ae509ae0c58a7713ea3abc36c897b099209acbe3992712d625d44bb919b122a23c4cdb99e114e6299c6e08a0309da1ba48d4825f230e016c0b59a7a8317062c35489d7031627d41f989b7146209dc13d8a2d28ea27f413a8a711466265c5434a71899213a4c53968f24d928b698e827704f651d44fec4ad100e11224dbc9d703161c84006801f0e6628b41f98e0913e90fce4eb818b0e42003400f8733145a062c1f987f70dc218aca0292e7136e4a34d2643f393ae062c390800d003e1ccc51689f5031627f42738a7107e636d48f149fd88a61324287926d11d21f8c4fe4acd8fc63d3a538c9d7031627d4390800d003e1ccc5168453099209ec13a880707e626f4901850f24da23a43f188911e82102a1f9c3f307ea468a518c9d703161c84006801f0e6628b63fa81ad2345275e0c589f513ae114c516848114626a8c520c7e3147313249364a3189ce599c9014a2d8e421ccc3fa86af0dc269348d182192b4226dc97349d793ae062c39087330fea1ca451687950dc2693499387c0945b1abc39087330fea1e7a50fc46d08c2299a4fec8911f0d275e13b818b283612b4cbe9667240627d413a89af8dbe1324288968f1991263635a92e68317062c4fa89af131a1b7c2648acd149a69fc4d19237142a13b437597dd24da06bc0e18eaf14e22a4a4d7c98d135e13b42748a15235e2a4a4d7c4c924da1f8c75781a327652636229846108ee11b44d7898d065a28ac53f85090e521c8413b8275323a0efc059996f0f2a1ae4cb1498d935e1ca4390827704ea275cc8e898d145a29045188a3309d649f4cae91af11ce06bc4fe919b2dfd263626483b31c1229cc533898d235e28e4bfb8a0293af287c7048a1a935f26bc4eb8dbb143e382626f94749b771ca4390827704ea0e94c8e49d784ee29045188a331436657470481af13fa13b437597db241126be36f89af145629fc54989a31c125ae444b49af94561ca4390827704ea0eb4c8e418b8316275a4c3d7512365062e4fa89af137a633c0c584df14fd062e4fa89af08f226f436f84c90a121ca400a801f0e6609d427292370a2623a444891a12e6e4a2c415817b0fc610240c583c3077e11fc40481f12e4a0e3c132418b8e521c8413b800d002a09d40c587970176389cbac8986935f007c00a81ed0a125a544d78453357602124d7c6df09925c4c4bb882b1b7626bc276919d31b229cab89c4c911e222646bd97371356060c5015695ae265cdc0bd96950fc646cc4bb88f10a2611e44eb5713803e00540f682772eae114ccae931cad2b09d420484532d295ae62768a14ad2b13244eb8acd233a28529d9c27b04ea4ecab47c7e311d26a7c204547584f609d42029427b47e100aa0dc27b04ea5eba909d995336d2d8e5b1903094e309dc13d827509020af425697ae93df1b5c4f6c4cb08da29c490249e38dae649c4d8d213336d26a634a9048915b062ca0d84530a2623a48d088ad13c657bc4f648ada3aa144a0c5cfc70772211413a817b2836123423f845307ae0b2c7c48fc30a2600d46e688e711d222b44698891234221fc4d489b113ce13a40c591a3079255944f749b184ea3e240bd872f0e4226c4a1387b91f7d509e199928a93631ca43998a332346202452087fd1f8926a613a89b113524a2cd6496c2a837506ca139461b28e02dcc5d87290e421e52a13d94731760ee40068015017a17142e38fc725ce2112a0dc2752f0d4cfe006801b01fa279c4c897f514654c76549845f13ad4b5ed658ec71d736b2475c4eeb89d213ac9018eeb14a54b0e374927ea4db5f8c287522b8d3a1ff441049bd847226f26e0c4ff04ee09ec0f38dc0a40f4684b19520389da13a45024f3789c23cda8d4c6e90d46411636b86f6958b2b1453986d70fda603a7c3d7371e9f))) (q (ReplayFast.packedGroup 6 0x3fec7d785870ee622e46c29a7d25a936163a8950d0b6e683476594d7205122e62c3802900a60b2c18382fd27a269b47ec8f9910ca4024925950d1b0a54b476583332045193679c9015040e00a425c8f0100a601f40d7822b0c9a0b2c18382f11fb23ebc0878027011e3b2ca869a7c8c9b01f480a864d1f3222ac7d7807b059e1de42d28b6f29fe166480448ab9e02014c03e877b00f253fc7fd9a2134fa161c9d7464d800e01f480a8f012ebe3b2c09c94df00f61a34d10877b15d253fc0af44b99e721934003806f00ce01cc0388f651c423fec7d781f900524bc47cc8fc505fa52cc1be88ab202a5d642c388b9256612e2455c2fd110316ec3ce464d8c9a3e6444090150b764932440cdb50c9a3e644558ffb2a163ebc0268f391102388401482070b0e3f1417e94b306fa53cc45cc0571b6a5a7c0488fd9026e5364a6d48ab809a537a440c9451f89193679c864d1f5e20669308fc48c9b3f144a28e21059e4d247fd85a523f218042fb8661205240243b6881902963b2c455902327360c1c7ec864d117216644408f64a6933f144a28e21006a36d497c900926924d6c2c3951120294d6e167935aa69308141038fd92da6405297cc7731f8a251471082cf1032160ca9852f19f8a251471082cf005601bc0398f651ff654fc80a86490c8e3ce481681f9127305aca5348199f8a206480e89451c420b3c49c83071fb24bc42ba85830b323fec80a91f90c02192433e866120523ce4c278f64a5e3206480e8fc512720c1c7ec89451c4200ac02b82cf138e02544319371161f50547fd464d9f8a2514710802b059e015c4e3809510ca492ca80902d10c64a646da8661097219347fd49c78416081480a86491e7124e640c901d161e16942dd94051f8a206480e89451c420b3c0158b0f0b4a3fec2dd90152a7e3d9497893491e7205bc02b8db528be218ccfd80951d9607dcbab893925f2271c0f8545f9f8a206480e89451c422c3c2d28ffb25e250529a4cfc5103240744a28e21059e405402b9a00961f206480e8fc5128a388416792f10ea22c3c09f93911d954d1e3238f391b9a40b2978c7510b0616647fd94e920292516033814f0612522a40ccfc5268e3b2c023814b25e2388403389450aea165c05f9015060a191c40c8fd8928b019c7e2814b008e0b443b4873f0f1e251c4a2924b116650547fd85a7017e02f41828fd9250a5324a6352f1a68e3b2c7e2814b01964d24811804705a200ac2cd96c9128e492c041832d25e14d1e0848db3268e388402b859b027e5474a43534785a21cfc7e28067029e0104a818ffb00ca4d1c814838f2d0a16f480a945f12865f12a2fd0151f8a02e440e8fd928be40c2b42c0411f8a02fc1828fd9103a4054a89c64710332064816550380820b4430085a7205222aca089022a98f3ce410b8f64a8d31804780538fa7ce408a965c5f520114a262fa9028a42f192428a4ebfa9123faa494c8af11fa5222440c67d20291f163b282cb0b1a50644a3921b0e7a3afca81802d1f3238841fec2fb1f890fbe16587c5110240b4b42955707fa0fbc7ec81c512370b7c71048818eca1cf429987e5125209bc9c78fae8f8b1004aa3902d07ee20647ec45458bbe1d942c6873d0a8a1e843e288f490ab50e48148fd905de0b6c7cc803f084e408c30d85bd0b863fac80485df103240b420094c707fa0fbc79c81c5006e0cb494492172dfd186e40e90148b5b01ac01f94e282173fac39e8533202a0b2c2ba8db5103a205c8188fd9205a148c2968f9904da00e41688faf2fb63c0496585ad27f24e7ca7890091eca103ca34805b03ee088479c948912f205ac47a88f911fe1a5442a88811236042c30d52cb8f12148cbed8f01287240a47f590150aea3fec2e4937f02b6240ca89921b24960cb447995651e720f5c96557db829e0e1c1e057cfaf8e207440b90311fb240b4291852d07863e6419694a2af8f0c14be2c81d1fb15dde95d8d831d965dc6d418f38aeb301bc0399a20aeaf081c1008f3935063d9294dc6d70fda4a6c9025345805a164c9a253c38b264f0aba2c00b000e07c2a73c7752db122ae2f18745050a22ac3da533586e6539c99a953887a713f425783d107a65764cc2573188da2812b8dc4c911ce23a48cd8891230e07f4121528f898a4a3aad6d6b12b595c562629a4e848f1b74123454d806e15321efc58707bd5c4e16f9a08adff1ce49c549a78b1a269a1ecc6e107b1511601e9444ad731aa4a02569589ea62b2b47c6e1349959e62e39a5e85e70bccd1755e7861268caadfc581342955963a599d2a8eb1d3c9805425896e5dc25fac67717e9506e13795e6a76713bc1ba4a49a53a2922254c4ef2e61128e25184a8a63b08e4ba252b5806e5092947c4552cf11f6e28287da9b8713146e1528d8a0263c25f1c74d17c548262339564a407119cbbb51ef89de5f3a000c2d90001473e3a6928ea07f13c4c7a4bd9891a2f627b1c5012f8936de05a86b734712d8ed54883c8fc30f4c3f04a538c2a3262510c62b0d565dea50ed4dd0899281681f86f693cf12b49ef49b79b32264613c827b09f613024abc6df04f209d4945957901ae473c534483389c65c5220dc1c31ecd0db61b6902b06da106c28d8fc088370db413b8fad095a005400f85070a0220cc814841b1526105420e8fd51ec607ac10c85150dc6211220dc36d095a) (q (ReplayFast.packedGroup 6 0x5bca047c08f0f39031eb6c8fc4811f023c7108fd91b6a15d40638ffb0b5e01e4a6e901529420df47cc8819009a3fac3a58e2104163c0402994e4818f15d40268feb011e38840168fd90ef6156402c80c7333e5a24bce82c31e023d94b3281ff054669f49d742a38b8208bc3468b8916c2043430f8ae8818f20647ec808f1c420df42ba82a3018d0df66da82d91f323f1402494b306fa0e141f691c48547023c71080590aea3f640268feb0b8240542ae89031216486c434936b2d3a40b42008f98818f388402c804d1fd600b4d3e93a90125023e13b806b007a5a241b5808f0cbe05bca2285750b66008c09b81171ff6031c780805f120a1572047c06b2d121decc1784fd1b6a52d47cc8f65298a112c04785750b8a16cc8048ffb00c60a8a17cc8191e010a8e0268feb0aba240c90d96f3204624ec7e2408f807a09dc035877b305e0f4401196891b6a52d47cc9679202a01347f593ef0182045c1e9808f1ff662bca19408f8ab215e43468c951a3a09fc667404d85463884047901d009a4e5c7d7404d809a023c80e8649202a0a8c71085bf05f23fec15380650ee6168432f8f6534423f144a289410c9a5c5cd0782210ac63f64485841334151686047901d05460f7671083091f890be61518e211ba6023c80e42a3809a023c80e864905463e64a8390151fb2194c176c81b20590a8e015804d011e407432490150ea2012ca6f85571ff616dc80482a31f5e0b3ca9f87731eca2b94780806f25f10a8e026808f203a192480a804b29be3fec329902d05463f6401582f501023d941008fc524c222ac6c242a38e9200acb4e83dd05b254aa047c04d0ca640b404780dd902e4052047c649009b03740268fd9011e544c80e404d9f8a023c80e804d030f1d9c30d8ffa809b03747e2808f203a3ce46da81871f5e0bb417c8e21054600a47cc804d0ebe5384a4f94e3292e0a847fd807100ea3b2c1a085891e023d94d3b813903f2271a151c1871f5e1c44047901d01ba3f1417682f91c420b7479c82a30b42220a388cfc5030e3ebc17680dd05f23884047901d05ba3ce4d1489470b43492c2d042f9808216f411394d2854715d417685891ff64f6c9cf924327063d920c3c1871f32023c80e82d105461cfc79c82f9205a373492589470f1d0be632380dc8547061c7cc80dd1f8a023c80e82f91c42010418282a285f3023c80e82d1054e015c2c4859b1ff640242fa8711114e22cc17c82b28e234d1c06e45a19b9a191c81645618e32376c92986410973545c2b942f98bee5c5a0c3c1870aea4932151c575044e0304d07806d201216047fd418781ba023c80e818705ae38842de924c830f3f14026875f05f20a846da82a329b6145ca4b8ecb2a3e40b406e808f203a3ce40c38e210b7a32620c3c73b030e252ca9b418783ee07e424c84311ec903767e2808f203a40542b08fd90972023c80e8fc5030e3fec2b08fd90c36405406e8e211e7200a46d9873f05ba16847d78057290652144328863035e492c459822b050e0ad41eb840f092a148c81845a1811e407406e8e2105ba1cfc7e281871ff615847ec861b1e724054103859d00524f6c1768f6504562dbca6e80550b420e1cd3e951a8c371da43b28faf205201e417693bc8ac3023c30d901c830f3ce480a80dd1c42023c80e859d00b2061c7ec82df109268420c3c08f203a3ce480a80dd1c423f140c384b99f320134a8f84b8830f114c02c87670ab2081c2ce80291b661cfc16e809510ca218c818924b2532148c14385610c9e0f5cd1094851f5e0bb421a849281bb40547e2808f203a3ce402087111f321cfc3cd88b91ff61d9c40e8fd920620c1496a85231206241c485887d2496221445e8d4501ba3d9410d93d709323ebc20782d126c1037601a826d02d6018c0fe866527824f8c20780c70932124c05a83d70512061c19680dd047e03f47654d45a02a1c447cc879b11723fec7e2808f203a20747ec830525aa241c442890310fa40c42918f39006a0104a5b8f6534421a340b5806303fa4f046a28c9503120b4494752d5811e40743b380411f8a193c7b294b7292a16e40a792b3a01256fc78048b9a02a023c80e80410b4e205cadd902c8f3701047e2808f203a15d42c285971ff64024036815b2f8e02fa388c08f203a4054be2852d097116969668fae8973205c816408f9f8a12e43a88f390b4a16ec45c808f1c42374ca15408f9e7212e42d288b920123c04047871128621e6a4e3d4d520511c463a894e8811f04f4014805305960c1c17e82f11fb23e647d789c707b6023c432810f24963d9414393330e223fec572c58334d922e62dd8f012a1a5b4c7658fd9005e579c71089c711720b2c17e82f11f320f6c95948b9aa1a3b2c3a894ff341a4de43bd90291ff63ebc16993348b4b1694a178e208c9b374c3a885bf2855169680a84b91e023ce403e80530052081c3268d8505960c1c17e82f11fb208c47cc83db25664024d3e8599012222e44328ffb249616941438ae50e8a4e3c0af52b39f5e3c04029950d1d9668b44328863249622cc1408287050a0cb4388902305664bd4b8b4d859e021d446c2950d0b6e68349bc8ecb20523fec2c394d69b0b3c0403e900934fa166445c93791ff522e6029809110c64a6496694d51f5e4d5c814464d9e724054103802909723c04029807d000e19347b2807700ea) (ReplayFast.packedGroup 6 0x408c3a18f390e2a23d494c80572dba0b3c7cc975f1d9600b410388ff10d2024409c8f01027e0be4804408f81021a4401b8fd900023ebc026808f059e3e647e29507322e67b2047c081006e3f640008faf00ae01347f5808f1f32541c79c96dd0e8e40b41fc99ed1f89023e0008faf20521db404080371fb2015c0268feb005a36d43a58fc52dba0c1c79c808f2012031c76592c11e0217dc1c081531ff654fc7b2821901da0cb4a56929481db01bc1de83c306d60e2c28e82b3098222eca2b89092591031e1ab804329da05641de9a7509ee5d9c080408f810200047d78057009a3fac3a596dd1e723f1401b8fd9060e1db401692bb29de3b2c7808357029603b4b6d83bc810300dc7ec80011f5e015c0268feb005a40540408f99059e3f1418396d320124aec765808f205253bc780814b018e53a47fd8d8111ee0dac81183570779031e0008faf0eda0b3c0268feb0e9600b413785330e9a1d3c811902d34e61e8447a88ff127e215c3f48286811f405401b8fd900023ebc0408f991f8a5b4c8048307009a3faca1b90230f3a69cc2d78b0f11e9020680a8fc5006e3f64180879d2062148c951403780023ebc02b804d1fd600b41698081006e22ec43389092d3e025480a81ff1eca4ccc179408181023e640268feb0aea15f47fd8779018d00de0008faf05a6015c0268feb005a00dc47a88ff10d25a7c04a901503fe3d949998b0e806f00dc7fd80811f3200047d782d300ae01347f5802d00fa023c780813b0bea4024d3e809306fa3d94389810f0a923f1479c85df05fa35c4811437d80023ebc02b82d3009a3fac04780371ff604ec0408f99266640549b5902d06fa3ce4b6e874320463f141a893ac86fb100417e8fc4811f00dc7fd80811f3201347f585f720123f1417e975f1d961784cfc8547204635c479c403781023e6413a80011f5e0b4c02b804d1fd600b4496953926c23d941b5840f011e242c434969f006e025404990151e7207dc09b804902de0df497e93fc86fb02047cc80011f5e0b4c02b807d34fa04ec2e094e71f89023e00085a48103020404788650547486c15142f98bee0bce9668ffa8547013475f413b9f5e40a4b8b94f481db01347f580011f5e3f1402b802d257669cc765902300864eb4d37902929de3c02047c0011f5e015c0268feb0102360c79c82d3005a5a7ccce90151eca4ccc7fd80011f5e52b4a80864b205902060008faf05a6015c0268feb005a15d42be85930b1e3fec80a90090ef24ccc2fb8f652a0a104c8169501114e22cc15785f52e2d000600082f11f8900de2be9a10800301347f5808f1e7203b471080371f323f149308f0100a600047ec94f91b05000600080371f3204ec0768e21011e3ce404083ed2ce63d9447d902d02d621fc6ec40379f8a00dc0768e2124c25d7c78081391d9500de000813b01da38840268feb011e3ce401b877b1f8a498478080530546219490d924b07da3f6417995331f310bce16c8d7c854753e404840019f8a023c79c804d1fd603b471090090b1e0bcc1518fd900023e6409d803724c25d7c7808ecb00a6178404892b510c90bce40c9a7c854703b471080811eca01540268feb0b1e04ec0478f39006e0244432921b287e40b41518ecb312a52247cc42a3809a504c7f5413b81da38840478f39040a07e47ec80811ec903b60268feb011e3ce401b8db5296a01ac7cc968906d60a8c76588191e02032417590090bc204ec7e2943920520bcc0768333204652f42ba85b327623fea179c5e10e9621b4435894f11f21ed4a1190230aea52f2175d5e71f890a8e0268feb1b6a52d47cc874b00d65a243bd982f09fa103c0478f3900760bac151926128fe0e440a492c5291a4fbc05d8ffb0aea171c0e690151eca018c17942eb8b8a5b42151cf010076402415182eb1ff616cc3ce42eb9eca016c0268feb1b6a52d47cc874b0ef660bc207806b011e3ce42ac857705e640542e39a1b05d60302179da2112f10bae0478f390ef608b417585c7267240b2151c03b009a3fac6da94b51f321d2c3bd982f00d6023c79c953b1ff615dc151939485d701347f58577287e0a8e47a92991f8a4dfc09ed4392051023e3bd8277011e198409e8e212cf201acc17803d28664054b4484fd3442085ca22953d27f6469209ec2f3201201347f58db500fa00b42c7813d1eca01541518f992a0e52842008fd900e240b40ff9a7d0e8e0244432921b0a92177c2f0902305d63b2a151c2f3054504f617990090ef609dc6da816f010201d4bce8fd929420dac1be8f990b423fec999901504160be40268feb0b1e00b4029813d351602547658863008621bc9da80228b4336d403a94a11f3202047ec877b2f3a0df40268feb05e640242c7802d00fa09dc02c977734fa024ca57886485e7023c3bd804d1fd60bcc710879d0b8216ac80a8ffb34420164040979d1fb20df49e1925f20590f4ecce82d911510bce04786612cf21714a1990150cbe6882047c08f2a0e3e641e985a11c42171417945a1809a3fac01c80811eca01541f688ff10d253ac80a85930402024409b8fc52062148c9e291ac87db01347f594eb2ce640549b5902c87a701347f5808f2a0e3e643a5803901023d941e98e2105e615d42d98ffb00c6524c2ae43d3811e541c7cc82a385f240247e2813d009a3fac2c782a31276408a151c5df256e)))) (q (q (ReplayFast.packedGroup 6 0x5c4c7808f650126015c7d782770f0e0e1cbce80ed05ca40a47cc87650f8a17843c78ecb128e6a0c92592851e71024e000808f009a020408785cd0ba638840488fd91fd64074b898f650cfa00b4031900934563c0404a99fb03ee08147658c2b2ee10246000808f009a020408785cd20123f147f58e21005a018c80e80dd030e04ec4a389492436219cd038c590126408c765809134f904ee000804d1f8a03747f5806328324072087c0811c4201347f58001203a68140408e2100c6023c000901d009a3fac08785a90bee15942b490151e02014c9e595211e7207dc100940f1ec9043e0268feb01023884000901d1ff601649e9810bb406240a076c05328d102067e28063009a3fac000901d0e7a020481180ed2012177ca258001203a1da43b2813d1f5d03b6031808f000240740268feb0b86056cbe790148103109c7cc80ed205250e47d78081000240740478967205a205c80a85b105e503b60268feb084e3e640318001203a1cf43b28dc680c703b4811810b00c63882085c10f1f5e0b2c000901d1b6a0b7c16e8fc51fb209047cc406381da408c0878faf011e0b2c000901d009a3fac035813b1f320b6c7e28fd9021616c42e182271ff640244ac8ecb2846186447a8f0125320e1c9e99a8900c63d9209dc0ed0491043e000901d05ae0b44710813b1f3103b67e282cb011e01347f58001203a1cf40768faf05ae0b4416a8e211f323f64085803f044e16c42e189431ff6402478085df2b7e18644818ecb24360d3c98d854d07ee3ce2076c08f009a3fac000901d01da3e6416e8e21021650e42e190290a8a4022076c08f04960b2c0268feb0002407439e8db501da4ef481487650f4216b4a718e21008a3b2ccfc85e511ea23e447e929912a225349c5832d07de043a125c001203a3f6442a891a81db0b2c000901d009a3fac6da8011000e01c403580791e0238847fd82df1fb25384125834f06823b2cd3b80ed33f1092ea70829d05420fa438c871b24220b0c195842884831d641a89615053e002400383f107d20b1c9088723065610a41604091809a3fac000901d34de010ca0f8f38811f023c710804d1fd6000480e9a0301210726000901d0eca4a22048c08f1c42000480e804d1fd6240c4a98fc501220b2c16f82d705ba1e2c7ec8faf1f32043c6da94dd29e20dac1c4834d07e240a446587c70f42408a0c3c05700aa3ebc9ed8f64821f157c7fd40dd8002061c80e4091928e21940268feb0002407439e878f0ece1d947fd9029009a3fac0478e21005a000480e86011e0268ac965408f9f8a000480e80911f5e0bbca1c808f202a20747ec88411f4610bcb9a408f81223ebc06e8ffb021e3e64177806b27723ce40e4808f1fb107260488faf28720bbc06e822727e2683c304410f85d200fc0268feb0482256c0ad8ecb1e02186480440dd9f8a02447d792430cc21e1c0358277009a3fac000901d0e7a0bbc12093f7273e5374780840f025600cc80a80dd1e7223cc47f8857021e00fc7cc92851fb24fe47b2805b12f1043e035827734ba008c0ed83d12c59037601e865f004605cc345403384820bbca6e812b070a0dac9cf840f0f0e4fdc78092430cc201ac13b8001203a69a433e8f391eca05ac02d80331fb237440fd83d10392008c441803f24964a147cc403384823b2c064804d1fd600cc2998db50b5a4d547cc813704da213a048c001203a02447cc803f021e0b2c16a8fd90a5a40b41258ffb00da030411380dc849701347f580911f32000480e810f1f8a109c811824b1d9667e447a9299059600fc16a8fd9296e3d943b4864f202a4d549f8815b2565092e0488f990002407408782d51fb214b48168fc534b60372087c0911f32043c124d0230277109c7e2410f81223e64000901d0ed201347f5873d0f1e251c90d99f91d96043c7fd83fd327a05547e2410f809a3fac000901d0ed21cf4a264091800240743b4804d1fd60b4415189472831023e000901d009a3fac4949284810301347f58037a95e240a000c0011f5e02447cc808f006e38840268feb291223d494c80810b660bca076d34d2051024601b8e21012240542e3808181021e72048c0ed1e72541c04840ed806e388407682eb201103b601b8e21010252fc7fd808f00023ebc0268feb259a240c90d85470bbe178481183031d9502467ec808108020bb2047d4f901030f7401bc04d1fd600dc7ec80810b26163c80a90092da63f12040c0371fb200047d7804d1fd6020404780911e7203b47cc875306024aaa076c0570e960b3cb6e4091811e020401b8fd900023ebca838f991f8a0c1c0638091286e408a063c3070e9e4aaa048cfc5059e01347f5874b0d22015c0168db5205a4dac9a294a311ea23fc0fb8201065a0ccc459886910ae3d9476596cb050e05bc021813707ae06b41de824904960dac1c683830caa0abc260862d081e54d2047c081006e3f640008faf00ae01347f5808f20463f1404880c72a0e1c843a78f99205a0b3c9b59345294623d4100833311663d947659a830275031e814808f20461e840268feb0e8600047d7876d010200dc7ec8057005a09bc2998db30122541c7cc82cf018e40b49b59345294623d447f8201116624fc42b82b3056a1f5c143837131f223548fa40c7806e3f640488307018e1c943cb40c787f6627a048c0011f5e02040268feb011e) (q (ReplayFast.packedGroup 6 0x1849b34003801a0b2c7698003001a09dc13a9296803700d449c400d801a000c397872115661ee46c88fbe801b000c00683b909b626da006c9f5003628ac0288085001a007c07e81ad04d6132400182751f123c9c1ed83e124d903f6264800304ea144447497d30992144447491a100065794456401b810a27044f5800304f209d400d8957113225dcb61919323b5021607e818b13d628ac13a808501ae4a2c44c897723b246cc13587e3091a5e1a042c00304ea0b1c246869314ae3ae4bb5899280371cbc390800d003628d408282f30f7e021476340fd81fa28ac0c389eb1542281c37482b3091a0b1e53480030e421ccc55b42b39542000c13b8275061a295c05c8993152e185434f965f0df628d4be98932830f014451580030e521c8413b8275323a27d4264848d08a6143c47491a123b209aa07ec0511456000c394872104ee1ccc13a991d08a6121c24680fd144e202400081871dea2a34545827b89921b6434a9792830f3bd4264850f11d246843fe8ac481fb1ca43998a83144e2a7440487fd0001014651581870006014407e84e91dd64cfa07ec00307720acc006801b146a27ac54184f1140e558c13d80fd2fe90ace4fd8a6680a30acc00183b900a2264c4f5800d003e5184243847f1382578c53442b380060144006801f09da0acc4ee898328c2121c23f89ab035a603450142b389d601444de91af04f626d423c80030772139423f8fb284f7000c3978721001a09d400d9563131603f43dc92d6830f061c00184e70e521c84399827b1b325cfc55b826a830f000c2738eb0827b1a8c93b40b7ac9602dc84282cf1d3102de16e82d11c7502163d98a98802b2ac475e4003802a061c001872f0e421edc81280b71b2100560c3800313ae00541db83b50a4204f200ac00305d6005451882b2802b000c1638aa9108a021417583bb000648dc17c84cb0dc6103417684ad09c20bf4394872104ee005400f827b04ea114c50f83130892111c3ca867f0d7207b2176c08505d60eec00186e3081a188491b82f9099608dc71a91e3029620d430482ed32de114c17ec50d11d2468452842ed8e521c842d7879485d7061c00180b7030e000c95782ed03160b1c17542ed8006288c17983ad05d90b1e09282c6810b1cbc39087b7000605540a7815b04f209d404284b328da5adc1b399451aea29b451d40858006061c04280b7876628aa042c2fd000605540a7818704ea364419584ad27be02142728ec705e627d451582c7060a0be44d74085895a000c0a7815b0e5200542708303016e02143048573280e2112042c003029e0c0c059830504ee09ec4188449010a3f4a195c00302aa053c0c3813704ee478c763836d1f564ffc77e42fd8006061c3978721076e0ed429087b9027b286c4f2813c830f000c397872105fa0cac1da85210a361ee46c8818686570bf4197832a86674a9455886ee865f000c0a782cb060628b44224303858e0c0c15983ba8607000c28d8302865709dc13a8eef18a50c0e51883ba85fb0b2c13b82751da63e6c80f82d11f610be627584ed14010bce51a89eb01d62a62176ca55146a2a6418d84d50f664c34af742eb8e5e1ca439087331542291455c8a5d27ea27c2174c4d52bde1eccabf42e5a0ba51bc81d82d720b10b1e13b82790a0a5302161d18503625e5a159c23709c6478a157c6e924a90a8e3f68cc8854357ac28940ed89be38aa001c00309960abc55440039346000c56a82af1552062c37180ed0a2a05ec55f86db157a55b453f40ed83161cbc390873304ea13842718a7f1d5e1fd43dc8051149a36bc7cb902115260cbc6dd84e901d9000e1518aa905420a8c55489a304f209d44fa82b305860ec41d38a2b14c60b1c06b83670f5e000c4c842c7a516223c8cd9aa5142a08e427c91e2858727d44d1800d003603f452680e31aea478c28d8ecc856727d411982a31552268c397872104ee003413a801b0a3a136426d8a7f0f7203f40288a4d14ee2a4c071888f078e3b1c75a8ebb1d6e0cbc20888da855f0a8455f89f5132e293426d8de485471b5c4d182a319921f8c7578f371e810a8e28486ed09d613b453195f314290a8611b84dd13210a1e4b8897711a223c4af6424b8dc2581a124c61d0f81090635c99bc8393211481241879b56478a09ecdab132104ee36b95c8821f18ac354868a81db0f1c95340e1840607fc70b40dd9e0603847664093a932110a048c63d0aaa5af2047d22f24750206bda8bbe80c756dcb1b883880af0a54bba404d888210ec260403380b603244274001809a3fac000901d00ae15d42bd858d0b2a16447fd90091c4240540318fc50066685c7a74063800240740268feb00ae1654710858d201215ec7fd80631f32685c7e2406380c63f6402b8575009a3fac000901d0b1a40242bd8ffb0392164480a85951c42020410e82231eca3ce494288a7116653247d780331f8902060318fd900ae15d40268feb000240742c690090af63fec0e485951c4201b42c890151f8a00cc0ad8faf274a02f479c800b250a229c45994c91eca19f42fb930e80c7000480e804d1fd6015c2ca8e210b1a40242c890150aea089cd2b8fc480af01347f58001203a02047108fc5021e402402b88652436681c62c90231d960d5c3de405781223f64000804d0102023c08785cd20123f147f58e21005a018c80e873d3456) (ReplayFast.packedGroup 6 0x13741f044a18942092442244a18a6a12849a944e789ce23bc48a86fb0c262b02273c4cb0a12678428784e711fe201c54a48ff849223ee422883c85431b5c23682a0866723dc12488fb142609241998aa309da0924ab682a314f123ee12483330c5623ec4ce935303ca077c9af83b92cee239247dc249154605a453c9a8f0fee04b2199c8f7049213ec26e82370dca18acab692ed04a2510c90786d114f227440bd80cf0fda11cc0c595a9078a0f1c54788070fde07a422883331b8123d629c8537046a1ba448b4685b22257ba0c9c63303be064ca1d466b8dd223d2250d3750cfe1a148a041dd83ba27da1c3c46d0a2507760ee84a1033a589c47d89a50dce23dc2998537070e2a6c30986f324f624cc51b891109c658d42f443878dce14e429a9045070e24c4499891d234219ac407992691f7589c0ce88f70492267455d824915461b9447d878f0f6648d4523478f8a6614dc3c798fe91f7092406b80e704aa138c52344a183ba48d41289617095e12b407a80ef11f6128447bc2490dae1b6c55d44a181ae092429985390a6e128455d8a13148e08d437587b3124e243c2f644a18dce128447b48fd839a075c1dc48fbad66046c1a6826291f3046c13248f781ae03d407780f90f360d34c0c479b8a6614dc4ff879b1419046e08d8115003d23d611a85370a721b5c48b466d89f20bca0eec1dd13b1129e08d9664894314e429b8235122d077633681b303ba277c0db89e909fe607a1c3c5390a6e1bdc25389310942249a0eec66d036e06cc0ee86e7070e23d429985390a6e1b5c2658917094e36746d281fb0c92361a47ac1af141255dc54248df8dae26c490244a78a7214dc50284a7122d0e1e26e92e30366285c0d79441070e01cc29985351fba19247f847b58f6617b2336c66d03b919c647895428cdb14d429c86e70cda248449a904483bb09244f981dd142608d437581b304921ed455d41dd8492141c1f084e3148e22b4551935f26a601bc0d78671151e077446f899d07720454472c18b2609237e1249709157522e627f83e0915b137427c83e0915705a44ce48a985521092124c2491556210c370870d0e1649c4c9185f10a6614d47ee8da1257122962f78638910b1b8ca21823724e2210cb03853f0be218e23dac6db0f6921be1da919490db14cc29b897c90d75cdc36f94528f6b14e429a87b48493092456048659ad61e5242ad35f0c02653a3fad23713491c868d088912e6e2b348d9464584ea09922f3c50705e5092639086450492502430685330a6e56bc52795ef0f661b6c47242498e421914a04860d04922abc2998537134a1b6c3fa89d92c7e2a0490289731226179c2f487b301ae464452747f583ee1fd2322c72125ce09243228aae909f155cb4747f58d4a1fd2426d66903aa18ac42643ed89c64644079851501f60fb2322c9f70c8a18844d247f5826e14cc29a80891c2e3f8440c8ff08e43213c4fb86a9159e1a4439046458c221912390c4c90d6a27643908479319e285c4cb8a810472141c9a9929d149e137c0d79aad02f619c454a8e2b0796471c0ee92d914ca0a5427598a1081519c629c85350ffa46143fa8670909f1ad43548691049214cc29a89d9159e1c8423c8a170a0e55b4133929d234a2a043e387bd0fda293c36d99bb0f661fdcb9294172292191c88348498fda11b436d89d29033010403680bc8e431bac390926933511fd649188ee8fd31f1c13347d7a3b211b4ba847c78dc6138c8c883fd0a291f162a8966e83cf079c39e47bf860e0c142e947b987961204b0f47b58c32247c336479babde1ecc3c7c973122617b23c5c6e30e19191629985372fd61b743224787846a14e429b86c3114a09723b3c61d280d1d960d491a28ebf257441047478c561d0e403932a8e7b201c9334735816a08aa399c4cb046a14e429b892711ce25ac6bd881b301d1cbe418932a8e5304248cf47218a7214d40d9866c842b021c23782148e3713649634715883a5b52389c74b0b265392388c83107451bbe1a390348d275c8c0d484e130ee0d1c201465f8d46665a327d21514e5193627796008c3755e4c2691f48c3314dc29c88de8b7f579c70b45b388c2119c22d8b908b5b3f247e8857b1f9516a62659719301d0cce31580430c721a3c0678079003d005619980148b4b0b3404b403780ca15e401b876e8b430e949c0455583c6099a2a6ce5505a641aa2a4c6670cc63dc22a3c62502a65d2a2a2c01f035a03cc129452d89c64b7a28ec4b523c9110e090839c8883019491992cc88773dc47bb86631ee9104e3d197ec8823055c01d806725ba0214d2a408f82925e52001c003011d10060018b6287fb000cd4143fb80066a121f8c00335190fbe0019aa887db000cafe43e980066a9a1cfc003073d0f860019aaa87bb000cd5743db800649121dcc00328150e460018dbc8717000cd1d4389800624ba007c003001d0e1e0019a26824f000c093438580065e121c0c00332750df6001979883c7000c0f1436d800640ca1a6c00319510cbe001928c8657000cabd430380065c8217ec00326150be6001975285e7000cc0342ed80064c72175c0031ec50b1e00193ce8567000c97e427980065c7213bc0032d9d09d6001967084d7000c917418b800648c20c3c0032bb103f600195dc810b000cae14051800651f2011c0030e69007e0018022801b))) (q (ReplayFast.packedGroup 6 0x13cc93888430f9660246b1899719b65d944218b4b2efe03944478899122e56948cd897704b246cc0d887e30dc234fc4e587070a6a06ac32492db1af1092e93894650bf2092a4a8c08931f5253e8c6928a929b354c44282ae92970ec436149499fda25163828fe0928313843c342af855e359a49dc6df2af124e666c97091ac10abe5d98b4b10da197c15743e18a0e0f82497c4e307c10abe1578d5292535f248e381f09247633c68a492189d65fc2484c3c72b310abe1578909115a2ec45a58c090dbe05a4c4e8d2692130abc5d988ad1211245ec678d289213302c5a5886d0d461bec499889116965dfc6b148e1ae92469a436c6131ac51a4e69487cd18150abe5a58693055e2ec46a88c6502d2349c276998111d2468490286db1ac11fd622f973c855f1a4cb4889171696242443684cb055e1fd447a88e090db1b5c4368cf4922f2d2c6288b6118be184c32f4909974a2e2447fc4cb055d23d66d69a5091c32fec1578be08d27359c470869318cd23360848ad88d272ecc34983ab11fe1b5c11b86e911e91a4e36b88ff0dd2233411b8d3f0d861a4a47fc6e911fe136c1d386d71816519c8f892a091ff336c60589971ac523de351966091c32d2c6338d050dae043427988e08feb1b5c8d48933234255b43fa48f5919a1a4e36b84dd28ce34fc37b893323424814694847d1c560f2c349453d857214f4084979091c3519cb4548cda8ce670a455c6a3338521b608684f30d465a2a435c6d71b7e46a23fad20519c51e3eb1182c100ea51023c3c6e31c6a145402184ff0aaa032c8d2436d952246ecac0819b0d8a03cc1a68267096a05e41b646c389ea120c90e453991d266fa29bd24d08151016d1f84048a6b136c715847d04f20a5c8e6453391ce24c44b5850f09cf411440d99268493210c9124093853a555c04941e7b31246a20d3c65b0c5a627a099c53526be079c49082490d2a1e1c3618a9f0a6a069c0998a5b03ba2ad20f3c5350a0e599c29a82490d22079c31589210d3e1a8c36181a7138626fc4e289c908c213a499585652b1e1ffc4bf81230c3e18244188532894337049274249924214dc37386c304922a7c25085348493248429b86e7159e069c49082490d8614d428388fb100e139c37d893d11e266fc54a44e79242139c30782490d8614d428388fb0ffe21145578533020d139e12486c30a6a141c47d880712422a2423084e70fe914de0d389210db208cc29c8537122d197e23c865e8f0f23fc29a4733911e24c44b5928b30361be230cc501100e23ea29ac619142d14ce29985350aca0fc42a7910a8d87186450b8ac110d6069c49086d90c2621b230cc1a712421b6447a81a7046614dc29c89210db21ba447089750d86579430c46c392421ba40bd878e8c33069c26b81a712421b6437485370a7208cc47089752d86069c49086d90dd214dc29c82330d862264122861912661be447089750bc61ccc54d878709e22a244e588aa8f0f069c49086d90dd214dc29c82330d86226412188e112ea1a443c381af03fa2724116848b115747645374733834e248436c86e90e6521ae5d389a490031f2c200478f834e08cc29c853710d50d2626497de85431404400884083bb13acbfc41a7834e09244f981dd06922b1c34e89d12c4e2a8c55d88f72c2e48d406b82a08e87211404543498492069c4f986e5046e0774348862b0da21d0c0ce93292cb21d6c1a493010d0e1e3cd2584ad0bf621023c7c249034e27cc3a193292cb21d6c1a493010c560774348932a8e87069c124862b03ba1a444e886a5155a1d0c12481a70f1e284c11a81dd13a21a9455689f3046e1b9431586d10d222a3c27881b108ce22ac26e84fb121205ec0d48a79078e1fb426883e5119a234c46d91f506321fdc260965b0d0e15ac91e4909834e0924aff89f29157069c12489d1151e119c0ee86a5155a27cc551890906661f8c45549098492069c4e8878f14262a3c23381b103ba1a9455689f3046e1b9431586d10d2214cc29a81a9092a24240c5856b1f95242600885db2476499c7b7854f07dd1e3e0d3824903ba27443528aad13e608dc372862b0da24d4c3c7800901a62422455c8f70b510d2612481a713e607743488349115524861248ad6923f09d413141a7834e27da489c60f0df11f16ce586f88f6b007c3cdc56f0d111e3e37281e504ea062c3e245ed835e56820d3c1dd0a6614dc36b85ed0dca55b435189b9034e4814982851512e6035c271891313661ed44e441a7aada1b5c34885390a6e26e434f8695240a27144e6896b034e26b411a98e08bdb07743c787e30f361b5c2998537246a0944b0b84c301ae20ac4b989130bda1ecc527478f8f361b5c34a92352c4e585c99480d7153e290c3d9878e8f37589c54d82510986067436b86910a7214dc3cd82350dd213b43c38927035e239cca1822c8f37585c06b8251095a48d436b891f2cce1e6a48fc6951569246e4f382508a5b1b94296490f88aa16a21a4c19b211656041dc81d9013608aa0d3c62b032a069c484967704ea0d2400f49098c561b9411b826535024f2413a43338dca18ac19949079b7e1bda150c78f0f66291a0eec9f703ba0a82482c6ab265519ae40387ef0bf61a3a199c6ab0cb10a861248333158e0a8454f866b115a284247fd23713310a861248ac7054255b453a4333866619ac50b85070942) (q (ReplayFast.packedGroup 6 0x1ffc1f8452f99f26a9462a42838b9201042e84281a55e489401ac035255e1aac5154255a5e60d9a01ac62b006a14bc33086ed108a28ac2ba856526561114bbd8ffd072e0b24481890b1f62492c434970f07ae0cb4165828b1f36559414196cb1fda1cfc711942f203d0376315868700ee499a01aca4d0dda09543df862b0a5e0f5c1968661108a28ac2ba86ab0aca5dec2228ffd01ba0e5c481924b2e1e0b2c145986b1f3648ec14080351e751efe52784c90dda21149ba87ff020e14bcb36935f0c560fc430085f92ffe0a5c30999cb1a7a1aac2a7992d09d211844d78a0b0f7e1262527c6ed108a041c12a935f14865ffa526c6ed2d21291e3bc868c948b0f5c19693530cfe09d47f88295282a3e3c45382809487184c6034a3f978a6a945f24a3d900e113251dc57b1ff928de3a98794920f1ba44834a358d3e2cea500d66d092a16cc7ed476b9fde40042bd85891fbe010470a452f8cc218ac9578a010d5a28ac2ba856526565dec0ed90171ffa0e5c481921b0ed614ba518c5510b9d14be91283ef0a5e552c8178fc71036205c7ed91ad203d1dae2ba87370a9e3fb49b493951c46085c79d455d808250422add1fb0cb511162b28ffd0aea103c995977b088a3ec43b9844126b20dac165970e872f1574966855b00be3ec43b58f03072e40aa515c6ed145528b62fd951694231bb45084a2bb396614a507ca2b145a15ec5074a2d9fe616547094a2b9fba3f8c2c48e1094470104025822a81bb6ac4037806901b9287e18f8d94943713b4c624a1795c22b8a50ac4792be128463128a1094270dcc7d34a11b3963ffa504c4e30a29271e374920a8cd7488c18983c08ad707a4335425589c61b94b638a090d5a59640ce932913ea153c12a80f3136a499cad093010ad6271a504c6ed2ada2114500d281141216ce2d98a00940f4ff430445b38b66281a506c1e903c2007a504d281250d281e23c846d171d280ea3f8450940316cc5cb84731a1127fe3098d4e93f71a8c56e49f593ea59624e3c4e30336422c4e349f78f5a008a199d66f25fe0cca4fad5bb265111461e5845093e70c7c1d2835e93e36ad437d49eb852a102a4f4d655134e472c88049e783ca09d496c80d493cb170418849df9d1a3c5c09c8ee093bb18546ef49d98d8e03524ebc31f074a138c9c449d18d2228124e6c4c51a5d272649e88f1318926d60ec89b4938f09544d5c0f31355271603698e893874d2c7d349c1817a5344b9c49bf896e4a7496c49bd88ca56624dcd5b72c6e619a4dbc56f0d1926d60e7801e90af1ac400f83fb2c851c5e42b871693670ec451e49b1a9ee0bb2429c853117526b6264978c935703ec00f49a5810e11bc10949a3a6263ca23edc0e52cb91b3e367865a8f0b0c7c3ed443d887a1f743c2499199de051a4bcc4cf0489256ec28972490db01a40fa47d7932e336a367d54b312d06fe26d83b123d105060df81410d9e1e1e42195608d9f06fc0a0886d169609a46a989910dbe1414633878709da0c7c66497f90faa1ad43f189790fae5f2426f81a30d9e564cccd83a512b60b1c8204991981658fc6338d631a52262e276884892b71b7c69f878709d25fe466495c90d6a06844bc87e30f5e64d432d486d90da2d2c6a98d05181607746b1486d9696354c4ad8786837f21b428481be90db5a44436493993de3482436c86d037e050468184eb169624e460497f91ac124e691a893890db06fc5a5886d037e2d2c3c38991037e05044ce898b1815267628382f31333138c9c3499189be08e40a0850726a64d7c0e588451f8e4dd408383c10efa0acc246828b11c2067cd22486d8dae132c43699e518cd262e3eb8d2892f31f5c690495ba46a05020dfc95b1316359c5a5899112f221b40a081f7169609a40df89938dd2319a0dfc6d718ce1be4605893309ae597c44891a11056481451f97370fc632cc0bd89cb197a13c400b81b9037e2544cf149919696264413483a709b61b5c4368c0b23e2319c49998e493230e9c18f84db0282573490087db8faa1f6c8ff498bad22256a4c1c6d731a21be24bfc891233125f630a965e92c31cc44b0985692f3589c0a0495b9696359c6a98d051ac61b5c309895b18ce217e374885f3549256e5a58d670c263414b188cdb12b6302c07297e7129d256e27c895b028125863a98ee692b70bcc48bc19901f667c2161c4ed058505065d981410a6a1e1c5a543ed8f3a36a20a0c53507da245c0a0495782f2007a48bcb4b122e302c63384ed2ff2358a48bc91709da319a48bd3c50fee141418f823709c613041e284cb0a22239c474919b119e245c62f84792ada348415187ed0d7625841f281fd04b91b3e26597f90a22348436788e887db09a40a041338dc60fb2019c1330065254609993408fcf04cc3f3494d8266506a002c13300091c5e0998716927f04cc49f48538266214a425c1331095050629a8b4b055e05043c3cd632e12336a0a0cb4b129a1e1c26589531816358c6338d0509c61b6c0868cc9054614443f18d2911ce23b40d49723233621e406b825912a205040d88d5d010e07e410086770d66328479e83cb1b95254e27684eb186525365a58d6303ba34123c3c7871816358c48bc6db054655b4694478789d613a45f08ced0e0f138c3c345359766253429a8d52802b00549524535855e09246058d05055e092c6338b4b021a) (ReplayFast.packedGroup 6 0x99c09480250cfe2dd43518a451f4d10d602981f301ba0a0426d84fb0a4a1d1c52d843514411d1e0f9828109b613ec29280dd00a60de430688a128ca2a943a38aa514a62aaa552c5c30b826632529c49730ba2eb4ab681ea9143519436b88a10d563eea4e1c8072d2907ce1bc82810a36148c02980dd03e6270c2fc98670fde48644b0806714a317141a98a888f4f170c2e098568b7f3f3c7d387a705a616fa4e1c1f300a60de4140851b0a4603744e18a5b0fde4ef40f48a20938725842e185c515120d4c0348aaa83e7014c1bc82810a46183406e89c303e627c61bc85f900a61fbc9fe8a2083e70374b3682810a36099c02983790c1a148c4e18a930bf20424c33867f16ea1a8c4f88fcf03e606ac56349c38aca15d433094650dae2284528862b0d5628843438fcf1fe20b2423389c28e5f1594362872f2e95152e0ed854a93cf1b5c5274967981e4b0c638491f84c6077c48f85d913cd232625d817925b122863518a50870b17442e5875125550de606e8ae500a60a041c283791142019c26d96e7015e4afc9798aa506be4cdcad548a186f22b941c2806701ba0a0426d86ed011e02ec1a99951007a0d8c1af84f915aa12ec191852508161d541f7896729010de6572838500ce0374529810900a61594140852315d22d64b7393090f862c3c30989af18c66a9445088c906f20aa49a18d3c961f29dca978b0e96b3019c52980bb06a66544b368b0f0c262ebc4d797bf1a792c3e7d299251f992ba6140852315ca0e14033807d01ba294c08480530aca15d457496e72612242c7f78fa513e23f349c6883100012ba6033857501760d4c020803d121652c21c2c0dd15ca294c574828100a62c3ccc686ab2e9a5ff41c289b70ea225a2587c90b1f71294eb11966d14a52ba6140851b00a603743558ace95cb2afc0294ae18aca2a8a567c5650ba25ff46b5938480a72b3c0294ad589f25b9cb3684970a49294ea6e947f00e24c22029c28101ba2b5440e80dd15aa2b743ce805315c266345294ae180a63ee256ed47f28ed2b5e5e7977f19392b5614084db01ba014c56a8acf01865d5401d80bf002201a403693e9302a4244c6a4ad580a641bc567c6ed0c492b1e233847318f52076c3196e70185014e376862500a51ce633d85f530cd014e06e82810f3a148c02999cb1f9a400440e86ad1ffd014e06e80530502148c28d873930c604243ce99cb1f9a400470a82df0dae29440ff808932ca305239cc79d05025b9c94e82672cda030c160985714a664e47e690011ffe19fc409800080a70374140879d0a461984a3280530186672c39c821d04463d6c7978ac7159b50e4c374ac7a0023f347d28a7734cd1ce68008fcd103a3ffa029c5230f3a5c9c1a7931f14a640041ab90030e723e341968e1530f64a5445788671dee014c36b8ac703ee0254d11885f18f12b1e3ce9727069e4c7c52999c71c292b1697689aa95834bac91f878127c12afe2b286ab1535037614083b109b60374b174abb817a01b43128aa295730a34c1b4a9d953a4d4490c83150eee28da55bc62b2d322acc05e4ab18d561ab43158ab10bae0a3401d8041007a2a5c1b14ab586420352559c06900da5682557c03b155d2ac6a6880bd00da2a8a557c007051a258c1b193f314c9152e3f788070a952ab69028bdc95571594346977b155320c4c1e4a9da4462a72551c609281a2a86418868e953f15949f4436586c60d94145828f09764b643188178953b28dc3bc831495371824302883127252a665f193ea946f0c5451b830c81bb03743558a94952f4ab432e4a07862267bc91f46298cee2e54ce18c42868f699432c40dd81ba0a043768a0709b60ec424786250c56146424484832ef64cac1648eed0c520d1c11c8a9328060a3405883110f260fba314c4890906123c1d884db28ca4cc498981eb175a0bfc3149a2525c107ae9989ab103d5281e31582810a32120c2478a95140e0d1c2b2944f26552a5614083b115052a4e13381df0565281e1d884db28ca099c0ef8a07070b5194ba680cb070a011cbfe4a918c664b643ef4a0781620bfc4df827501960d7a1a3d3fd2ef5037614083b1091e120c2448519140e08dc26d862b0dca5b1c9768a8f0a2a4b7c2a280a501ba6464a0184c107de0d1c3c98310951f258c91197d8940f0a0426d86ed0c4a1b94b6392ed0a2a151445680dd106215bc50395a08f331dec3cc4a8db2f642320f5d84903d52a2e83590cd05a2411a544d81115120b54c234a899f220b347d44a85a6e6196a09fce231d9a04fc8054a838dda2a0631299cb1f7129feb61882d14f313445f64a77a0023f3416a8fa494eb4c846f98e0f0412385a537d4650501154e023855314c929b636687de94d33f3470a82d31f49299e617801719d51e9e80682d51f4d1cb627b831f09b61cb451d87a70f6d22c611d88b094cb553c1b14a63aeaa2976d58983e94b7488cb1195b7058258dcc0b4a5794760d9452ac4130f6d26de979806f136d29465b3885f16b1293e63c885f183528ee1b2875906bd282e0348a5e8fbf1f7c26046318c621f7ca018022935f184c680490b8c263272481c3c70306634a222c59d0b2239a2140c28116824abc31582810dae27fc4818c5514561ba435586f9088a5dec49881af2336005cd52922519d1240e14089ff10d34abcc0047bf9476407a2e4c10726ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0406e8030886b46842b640d5ac662c82051d6331601014e21a998c80630a0405184db09f614a406a8379107e20f45c980311c06014c1cf8b111b7228ac51081cf0436195c423425594ee148c7dc40a3850200c4b7380d500a6136c37684fb0c561ab49a185c31622028c2928961156615342b28a21265602bc12a81cf1062200c3ff885725b22a243a3823d0bb20d4432b87ad1b1d15363ce854c81471ab4315828109b6148c2458a8314424cac051821912d24dccc5542559ad61e5caf387530e9a2a6c95f825481473664cc680a3015e086c5488d768a9b1bb4ce5862514ed0fa62a69092817704240d79964806302ec06a828109b613ec940883f073e14a439b84971b7228ac1eb956d0e5e1fcc3558a210a9e00c432d83e903d51dae27a8ac88e5f136c27d8b9329b614a238acaed1672670c58545418a823e3232bc341052e4bba05dc0d50176537414089b90fde201c3c0979d26a116fe355868c8a2f2acc32b40bb81aa02ec28b85bf0d561e74061998c8b7f145c14084fb09b602ec292862b01aa014c7dd999314424cac21c8803092e55b42df998d252e2acc1a945bfa8c60dec4b4451781aa145a05dc62b050213ec06a80530a46145c2df89610d22664c559932b0aca02ec528883125d25a622dfc4fb0a46258406185650b7e1e9c2e38a8906a6019c0348aa28b7f030c2b28fcf0b7e3e9c54d82cd19a200fc7c74657ad3202ea2e1ca5b29ba1fbc3c0979d154115b6ad3897e8a2f014c58840d585020ec406a8fc687b70ec426d95e081ab0a041d884db2bc20352173c7ef31de0fc2164d24d2dbe0d8206ac0d505020ec4147c4db2c5d035606a82810762136c14782ff0592019c28b42c9851e0f6c140848f01aa1bb416482e715c2170c55542e7814a0a048e8923b0c660b9c2dc85c30e5e195a173c56507622a7c3028ab115350b26c438aba851f0a0424780d507620a3c9fe8a2115050a3e1478a2115290a3e54a828107621bb42b2828f05ce0bd41648075140e62243559392851f0a042448a95157e15941d886ed0c561aac343872f106262242eb856d06220a3c1f7456d8b6e51d432a43db85020ec437683db01622a021edc281091e0354998828d32a2001c1d883db0aca2b845558ac113c90f6e140848f01aa4cc414699510762014c19686ed33261894ce58a111c2a3d6c7c68aa3244615b433d83111f4a1e5400087710e6e1c5206ad66d050213e41d884db01aa1492133c28d23722abc18640d594de0a0427c8a930502136c53784f904ce077c1d8929d01aa0f6c1468ab909f208e48dc8a8309820c443c995492dc918c6315890481ab0a0427c826703be26fc146832309120b2c19686ed23720354058830b00821894ce588550ed63e34a518fde81ab0a3414084f904720ec426d83111ad62a0c3c983ef0c622412029c28100a655a406a4801892e296c83340d585020354029926e8fbf3e9c1688f8e8b8b407c2b1ce2305ae3ec22a5c9b51aed145e94192f306bd035614080d500a62e4a144c7730ac5035614486010bf2014c14084db0762152cb7385c5103a019c95f96cd323e12142458517043603522e2c28107620a242fc86010a96171435883848a970a0402984db0a9660d22e2c0531455152e140851705120ec4a3f85f900a6136c940883d073e125c39b82970b8a50dc9b9854b00ce250c4ac803d3381152e423854a8b8b014c14083b10a96125c1eb8c5300ce2564018454b9216402a2a0d06305a242da1cfc4fb10010dbe9a88687035e1a44c45429989b64b941b042898512014c5c9828085130a041b7828900a6136c27d9281107a1f2c1f7958d0532637cb128db925dd0a66b0d805325020a0427d84db073e0a6414b89b51b720354515439fac36014c940828109f6136c1b387570a5258946dc8a2b072e03563ef8d7680af035402b836686df014c940836f073e0a04029946503d62884515439f80a61f2c14084fb107a0fbc26d83b12502362c14b873707ae00c21b7d56d05020ec4029928109f6136c6c54289896e0a241a1832109760dba1cbc21b0432013c4da436f80a60a0426d85291d9a28ac78181391c46088410d962d07f50a261b783d706820d0c19184b700a64a04200873700630cb43308ecd1f3628ac01885750aca0a247fe88a725320e5a1bcd28114b50dbe25b82810762014c26d92811b150d1e1d38541057e0e7a0f9c6d7338504c6037923c80a70a0402980dd89ee0e9c18f84db319a2b649e287d50f0a04c43ff91ff24a20b9c4f98d9909825b940058ac525b9014e14084db03e603749d596e7068e387c1bc85f900a613ecc3391e7323228840ec98332d56130206ec28103e65b9c1a38e1f06f217e402986b101ba136c291851b321a5aac94184c10a36148c35896e70c1a152cc338a5b100664644f389610b8a2a241a8829706dd0d1e02981f30d620a0426d88a10e5e2aac27d852523ce08643158347265527c60ed8a2091430a04291805303e61ac43768aab03b2073c3a3c6b10c564cac41898890bb20fec2a9c26b0461146681a835e886b0d4c94b41f386f2037421a85f903e61fbcb1141f386f210d42fc87ef03e60a0426d962f01ba125c140851906f210d42fc805303e61d1c5528a2130ce136c9fe8a93052a4a5c2a981ab15091d1e1bc84350bf20a04c3380530aca15d406e89f11526) (q (ReplayFast.packedGroup 6 0xd41b888310a8e0ed4291800106de1ce4400cfcd1026400239cc035137213ec36a815b10ae25840d78c1b32e21ce21b7c6fb1266468436a85c313021ceccb8836f035e28722a3c5471f711ce6498919b12ce2e322e1c4fb1385151e1b8883106ca1e7431586fb1266468436a80350bf217d442b85c30a8e29a40f481e113020dbc39d8c1b09b6061c52b92d9329605722a3c1af0d0e1e7436a9331267a151c1b7998d1835151e37d8935111a24c48cd86d5171a299c4b3808d20ce114c109437186ca1e7437d89332342224401a86ed09f61b543f7884113722a1440083b50a460dc40a9815b10e6615c33f8a931a66151a1b8c6d5200a3e941b98371138e27622a3c4fb108218ac0a9815b1afe21cc39c867f0a8e182c03d9879152121ce77c8a132021200601a83650fde26e43ce86fb1266468427d86d514de2a4c24b88731002149426d9490952748145b48c11338631ea537ca8506ca1e7436a80350fde26e43158a6f1f721d047dd81510bee17cc6cc86d10c82283c60a8b6f3386321a548c3ef0bb21fcccd8801e85371fcc0d5829a950b1fbc36a8a838cbe2e32537c4d90c5613ec2928fb9331a3eec94b81510e7249341fc83f72e9619721b2c035174e00d41b28a6e94ef2a0436a86fb12662244ce18a0694df0edc7dc4365806a0edc31586fb126a223449984fb0daa29bc39c8a7706ca20c42fc8aa106de06bc39d84db0a4a114c54180d702ba01f417f82132fa62d3a541c89125162f1239dc6fb126622444ec4365806a29ec53b862b14de1ce41db82cb0df624d442d84fb0fde21043fb88030cfe2a14229851f15062a440a68151023e17cc90c8d991c021b4431c864106ca68c4507882110461cec7068fb529ca383479381f91ea50d966cc8363051a0d92548c45310821fdc37d893510b624cc48886d52e96182c3a085d5304e258c0ae8013000e035c0d685e90a865e3c32e4a838f7a2a0c0a685f31b321b443209998950b13ec3f783b7150a47ac27d83b715052a160a88a9c950721043a0982712c652ec0ae4a81abde2dfa53bc3b70df624cc8d084fb232e2602537c3b71f75260636a8b8d155a26046734a6989f6201c3f789c3938611f4a7e8a538f9e5e72528c3b7232d29162ec952294571a8c34f8b849423183c3518baa940f2fd4b418cc086df13cc1b74a018d563b0a4f9cafd2d062c7a4f3d70d0285276661696831789197e61b99c319e1172616596231f72148c5344275b26e405a0f2c61315d900d60f28275006a17244ec828318c500d60f29237006a276432f92af33960efc35186ab219527960fd945893b309d45d745c38b860de23c2c3a70f090d2627883488823104499d49bf8db25c6a322c6cb0c89240e2718ac4873f0e7c937471b899e240a2b5c6cb0ad511063b984408aab13d438d44ff89fe15521e9c02b07a52616371824092ff00c40a048198b4e2062047c067011d168618f85a0923f0e9c9694519a4a20c7c27b83a71b32136c28c490b88aa679a455c4c71b6120de27697dc8c8b1b1cd25462988ce48aa2e4c4eb09da30c2141c6e9027909d60f2865f04ea20dc30982830a721bb42e4861908f21a8c36a8bf5338630dc5e287470b5230b43f680f92e4618a22e4c4790daa4f342f191d28a7313ac2768c3684eb197c309860f03ca183437688450506048c322943d04ea300429c8d3684eb172413a9374850700c45938747163d09d628385650246181413285d90cfe09d414180ab0f262b3a41bc6d50cbe183c0f2860d106e2e345b28bab09d61ba44558b9f08c2132c48597dc9157201c940887f0d226a6a29cda470a7120de32f8613246e2bb209ec6d702791a860188b1a861f1b5c187413d899604f20f2c1e5106e22ac6278ba31a861a8436b86ed3386186469648ab906e197c0f289dd0c1e313459d860f174246a449991a1348e57bcb198bf7198628a468841e5906e0794376861917521b5c62a88ab0ced20de32f923700620efc95789ff0f7a21ec86841e59752159436b86ed03ca2fe4351862b14421aac0d786870fee186469699c308ce313cb049aad0fc605ec422865b0a9e17220f2cba90cbe184c2b286ed108a2d045fe9a43132e691c3518ccb126646a43158a210d56315434381df03ca447c0918107106e061c2a8891e92b3060c9b64943a352135c4c28932921706bc510487fa0925a2c0d7810915c11a1636c86d517bd197e43f865f1216250c276868492871ba436b86f9127a23c449991a1170e132c4c1882b16ee1f8ccba8453099627bccf0847717022e0cb7c8b6692171b5c43f865f0dd21be43d6c93d11e249f232fc87f0f5a197a3a3c4eb0e8d197e32f8b6490ff1bb430c890b0dae1ba437c893123362ea493f8d30800b21fc002490b8f5a315221ac4df2fa6207421a48a18c3e5e9a42bc5f526a1207614584988bd7260caf787b30d8217aa3d6d2370ad91e9e65c8bee8e8f1ecc09d472f89be10d2342c4cb0d4611e4c184657898e6782322c193140111eeb198be6841f0844107845308ce16cc23d807d2baa32122edc4c712d90ca62658684834b058c0b3811f0181064e0c981a501ea03bc08d8644834b064c0d288f904ea046c19441a589c20694126456d806215361df92af1f8d0ca68d284b713b26a0218ac5db06510c3e2658a0485030c3c18a803f0179037611b98fc8063) (ReplayFast.packedGroup 6 0x13f49634063802e1ffc08e85ed00c5047649e88f1023a125c3ae91850ced047615687ff18a9045e08b811d003d1ffe36a86e92d021d7424b86e91262466c93f86768f47138c18f80f907525b1c41991e1147656ac3db87a331d5080e26487ff137e35ec447820335391ffe8c484c9137e08246bd475d855a005c35584970eba276444888e90ffe2ef45db865717751ffe62a99bf1895018e09287d50df62284031475d8daa1ba43ae86f70df2284439dc7d50e751d76374875c8f9f632c5e847a78daa5a023aec9311266466c44886a324fe1e9c23c86e90daa670c37b8933127a224447899750f4d1d0601d80c08bd7126c7ed8519b47a11bc98a42ad8bd6125c00b83af09ee4874ab682ac892f633400b42ad892e0ebc27b921d046e18ac37287390da2584408e96510be20e720b8c4dd046e0ebc18f80f90a32287c41982ad0e5a67c40b8828d023a1512361c3af232a1b0c18f82ac8e770494450473989ba673497683b88a3303e428c4733926224cc8cd889124fe281a355d5db002d1a2e26b86d50e651a1e0d884f112b1197e4cb8c2d0a63633c4cb86a30daa46a4ce18933196e14c4660465588fa247a2f5c0172bb61a8c1d785eb0df646a42f6c60d0c1e04943ea97a718b917ae4988933233622448d095ef2c6617ac5db8bd10dd249fc8ca8bd28bd74a2cb61954534c61ba493f9195140d17560b18165007604122b5c7ed2bbd0dde27782a906ed151e2ea80dc867f02a418842ad89ba03e4419981d33e109563078613163100d623188a8802f005c68086d7002e2ebc12a8017006a0ab43518b4930da22b463142ad8d46005c12a8b490062040c66b82ad12661bec52199cb01c62802156c8912cae301a09fd861027d095600b8d010dae095400b8035174e318a12ac01704aa2eba155c6870ffe187c4508a9f07e2153c3f9865484ab00d400b86e90d461bdcce19971126634f40d791a1100e421cb198d24802f00d436a80170c1a184c155832d055a672c5938391132e25ac4ba8afd2336245412a88ad16150ab61558035055a2e34af78ba712ea30dc48a91a8855b0aac19687bd002e00d4af78975122a25ac8cd87b3174e183c30686d5055a095419f86ab201d0ab662e91a91755095637484f304be097437b8109035e0952155c0170c26151c36a8035055632ac5c683b5174e30dc35191a90cbe24cc8d09633232a339a155c017006a2e9c30782ab2e66334c5bf8c2d0d4613cc2f642ab8c26183c2b5833f18ba2d945e29a47111623544af862b0d56288499581af0fee201c6258467084a0844109882110460ab415582a903021faca8d456b8dd213cc2f5868b0ad62d5a345c6a30bdb1ba430686d50dee21fcce189332502691c5fa45eb8c1e2eac4a18c008ad72884d2381af2971005e2b580170b87039c2adc6d50bd5005e2b580170ab600d22b5c56b002e00c4655456b806a005c2b596310ad600c42e188ad0daa217c61645c38b861a8c5bf45c38df624cc44885bfaefe2f6a2b5c5470ab7265caf7898312ea1ba448a86fb13f622b4ce28ada8a8f00c458f44418daa1be449b887901ce279a1c8d5ef163d02ae0739966802f02ac01a8017174e0cfc1da86fb126646841b8d5ef1859005e0558035002e2e9c19fc6a316c9005e00b861f0d5642d213acc43311e2f120f4cce70f9a2f92055c27501561a8c5c640ab84ea1b5437486f91266468401a80ab076a07a4af78ca733862dda0f4c03501560edc13a80170aea103c2b2861f0fde1f3c1b8979d1fde11047d240ab84ea02ac0f0c6d504ae2a0a055c6d5002e159430f8371035e07a40f0833f021218142ec801f015605921b8c8070b7d09d600b82750daa1ba437c8931233613cc4e3810904ba06bc34883658c3e620213ac6d509e6005c30f887f20150956348988082a3135c53c40638d3e1a8c5ae40178daa00d40a88ba706e2018c34880170c5606bc34499232015018e1b882550f3a00d40a88ba700c60e4413a836509f604dc294897b2016407c3b4992302b605647fe8e231d9a162416b9524872300d427d815104aa0dc45d3839106ca14aa1c8c73901890dc60a8928084eb137442b900a84ab00d40a88ba70daa0edc12a869124de4a0400b85ed0bea42fa12ac035076e054412a84fb107a48845c982750e761bec49991a114ed0d9637d89332342136c53b873a84ab00d41db98c082a31b5401a83650d2228ac0a8879d32720dc44dc8255035e2e9c00b4255a4ce568441882550bee1d04291815b30ad0dc631588070fde1a1ca6e85f504a9054601a8ba706ca18ac51586910daa00d40a888310d1606bc1b880178d3e1a8c5ae801717310dc6348803514560544418862b0d0e17d4241881482a30edc31584fb0fde2a3c0a88fb886df42e477f8f0682a313ec42088030ffe1fbc1db8a7b0e82046408f85f702a25684001836f06224c9c2ad436fa49a1d7432d4365806a0d941b8879d06de20c400083910a8e4004ab6849713f90e4626e82370b86151c37292ed249e510c96f85ff0ad60e421b7c4dd09f61fbc420956d06dd215e0ac82528e7355b424b4371806a0edc26e823706e21ce437292ed249e4b7c1dc85ff102702740b2473986e2151e2f880dc86e300d427d8841006a0edc361919709ba0dbe11b86e52e664bb406e9879323229121b2c035174e0d943ce862b0df6))) (q (ReplayFast.packedGroup 6 0x8e426c84fb2ac64d7c9a9929d022a054cba2970b2e5603441bd4153a6be04543de93532ac608e426c83cb08fa30148ca81e3311a5cac0a9959d0f56498c00a4267802e2e9c5a540d5841e014c06a8266885b06dc0d98b0281ab55b406a43e189f60eac29e920c81ab1b5434b86e70dee24cc8d080d50daa1a5c37386f712664684af783e081ab197c06a43e18a622f6a133c20f00a6005cab687d6841f014c00b820f04ce0f841f4c3e90daa1b9c34b86f71266468491b99a687d348dc5a543e187c2014c10782670dda5a4450843e180a6083c1338017055b314466386e92ad5099e456801704ce2d2c36a86e70d2e0ab437b426789ba099c1f086d50dce1a5c37b893323420dc447b88df19cd0f861d796190faa04941ce96110e71099e00b89930d461b5437b89332342250a107c0530daa005c3eb86970dce1bdc49991a11122028cabc9a632d850356af78bb681474684b198bec80a7028c06a8053041e28a45a0420f81460354029820f168109961a09a44841f099c28384df0daa005c351826507520ecc8dc84991aa61b9c37b8931126a34c4469888d10b606dc1f08c7309de18a41f4820e87c30ecc231821300fa2582132c2670a0e08e400b83e1063e0484494826487d348240bd87e32de10f8613391b9002e1a8c36a86ed108a4dd4083872b2e8e1df401187b702461f643ee8265035e354c37386f7126624d444683e10516273caba845323810f8626f849907c2101c6e783e887c310d45e44267802e576c5088d52832f12647aa4053aada014a0b8c91f09121e12029c01702e2065c91c801702e2065c36a8b4b0d2e1b9c37b893510b6223449888d3167206dc02989b326ea2c443fb8463084a0f841094053a37213ec02983b10a462c449a98b5512c1014e8dc84fb09be014c244828b04ce4b845f187b715320dee395972480a72c4427d837b253a014a1bdc4df1ad6518c1bd879687c30b5cbd941978daa2d2c34b871482e32e9caed81710d16312c0db8017076a07bc7a94171974e005c0cb8c6681ab028c36a801701aa05c4271842d0d2e5ccc59999c307c22c12216c9d902e31b5423d87a681ab028c06a842d0d8605c491c86970daa1c52361c42d1402558c36a86e70d2e1bdc49988911262466c1d386c3352e670cb43849d02121cb406b824517e910b600b8a1281ab028c00b87a3085a5ccc06a47a3802e028c2168a01002e10b43458ba70d871b5434b86e70dee24cc44889fa8d171b5434b88f703c110b65a59733032e2e9c63341978dd21a2a051c0a3032e19545a091c7075236620cbc0a32ada10b405183cb09be1b5400b8d530dce1a5c37b8933032e2bdc59188f7160a13fc349419789be1bb45088c0509fe0c841e581970816562c3f887f307e11a4e8d08891171513fe14584fe832f06ac0cb81e311f113fe26f8c05064214041e5823928060a5c14a827903c65c945018264885b028c1e584df0a0211f421686c3046e248cc2084c1064213fc3498b0a8d87028c216886f09be11f436a86970dce1bdc49983cb2b362bf2349c6d511ee2c9a216c0a3002e21bc5a540a38daa005c349842d01461e8c5a040a38d860d1c5a581090dce1a5c37b89311266466c8d096872472028a216c6930daa005c2168a130dce1a5c37b89331122281436a86970dce1bdc4998891065a1f344b38be6885b1a4c26d83a71b32287c928842d2789284eaed8b4a940f11cc59440d58daa1b9c34b86f71266468445680d492470ed490e48b981ee03c427f447b8dce1a5c37b8933234211ea349c6d5002e1a4c4918a072e662c8c47b88b91609284636a8c5511ee33e2503cb4b1a2a281c91b8c50940f1a8c36a890693fb481c499492392461b54456801713fa1a5c37386f71266468406ac0a311ee03524fecb4b124703e4ce64693802e1a4c49189fd1401281657b95791651280646f8b308f9b1f345fe49fd8d261a5c36a86e70dee24cc8d08ba708f7224436a847b2af23462491cb4b174e1e9e4918bfa8d271a4c36a86e70d2e1bdc49988910f4e27ee5e2957918851e9e36a86e70d2e1bdc499889111ee07a2349c69313261e9a349c93311221a4a4f3c32502392796469920893b35ccc5a549c7897612c420349c3962e5a0c57b48b989c622e242bc1b710ad042e0859a12937f57bc6554871909621c24c0d5ef19b5259e68c8ccb12b3137c1d491f092534bdc494468b9a7e49fc8cd868b18151f5e3eb8c0a8fa704843e99272813f047c04f4943abde58cc65948f789e66a5a3fac4ed0fe9080e26486d90dd213b410186f7140a279482448a189d204f200bc063002e2eba42bc08708c6084a00bc01704d2215a43fcb492cae335a42bc06318c6018c00b86a30dae670cc668d3c9067301c5a488f719ad205657c957916591ffe68587cd17e11aae5e095791879018e00b82690d56018c5b2475d82f657da04fc09f02c9195e32b8ba88d57018c35586d503ca1ba437c8933234200c454046ab80c61aaa32bcb7f0cae281a39dcba9173e66fc5ab46ab8e761ba4355875c8e77005c307873b17551d7636a86f9126646845404733b1fe2ea22f6c4c72c09170e3098982892f1ecc616406380c600c424b85ed0c26170c61645ed892e018c5854497892e018c01880170daa1ba430986f9319a1cca24bc0630dd200c436a9681055b24cc8d08390823b) (q (ReplayFast.packedGroup 6 0x434bdd8259176606bc3549363324656821f4c6eb0e510dde3f7880709410ab624c97b6848b07bc20d416d976a05b45d741e982d625420b6cba903d21b6c156816d048a0ddc5c68b7f09d666e21bbd56316c90916ad795db171a2d945ab84eb048a60e45ca424589d60f2c23d88e906ed05b636d81e909da05b4cdc8b7e82db13b411a86db099656bc4ea8b5713da2e541e5837711ce23a48cd88912342090c12287330bba1c845d986eb124e097412f816d038225421bbc4df0996143cbbe845316ea568c1459426855b2ea40f482ad246e2d92156c1e9055a56bc5ab8b9f0e76118447483490e422eca156ca8112ea25dc42e88f10cad07a60f48bae8507201c08742778fc61d920f9c23709c6287a0f4caed2e122dfc0f48b9f0a0207cc5b28277171a07743838b5684ef08e409991c716ae2e54c5997ea83e75c245bf86db099613b44f68b95079607cc8e28b8d03ba49546648b570dd61f8c0d491a3176507ce11b827683d35c245bf81f316ca141c1418b8d03ba07a45ab428389d25c245bf813304ef5fe45ab41f389d21b6c265846133c216a447387e30fda466c5ca97011766468cac781a916ad07a63f491a483cf26ac8c841e3ab060dda0c0c45902fb09dcabc40d5850655e203fc6bd10c100a603f956d00a6301c02981e700fe00a43768017055e34f436b81e9126646848d987e32d861ebc448973702f64a2c06b86e701aa5d0c41940d58d2e1b5c0f48935111a24cc4488b4910ae2b5a014c0292ada01fa014c13700a6005c6b180d508ce06dc36b81e9126a216c4468931123a234c34b86e70422084c01486290ffa19ccbd984250fd6078a06ac05303ce1b5c0be80171ac61b9c06a8d2c82fb2e9c36b801700a6079c0be81e9126a216c446893323422244498891d11a61a5c3738137068e34f4ce18bc109ae5cdc41587fd08ce06043f584250ce65ecc10981e38ee601942c482d72a3505f669c86a333860fa203fc05303c601fc00b814103ce1b9c24e88df1142342a06cc3c70a6101fe03f88ad002e078c0a081e700a61a5c46f81f280ff014c0f181e7002e1bb415786d703d224cc44888150dae07a449a885b111a24cc8d088911262234c34b86e7055a5b846858a6b036e119c3fe92032d864a2ccc78213084a5ecc0be818101b201fc42589472d9114c627489cd13ca239a220c7fd2535078e91b81e2868f06dc0d98c4683e7342c0f98c3c83c7078c0f3801703de014c29886e70d2e129c0d98441068e1272220c6e709da04f21a3c6e5047e554ca2187bd02f63d84d3199df17e9078e0f38053002e1b5c0f1869703d224cc44886ab33861ffa0f1cd391806317c0f18d2083cf079cab6844100a6005c376834702821274b48853c8c172454822453d8dce237c09e84eb19c1127646f8d12868f0d1c08a81e688830d1c45681e6868f079cab686d7002e014c0f38531068e07a4498919b08810d1e29886d703d224cc8d089312336129cd4b88f72d0e1274084882d11be698c1a38ce08a63317c4358d208a5f24e462f44a791be30f20f3c6d7002e014c0f38d630dce03546a7447b879613fc26f86928883318ccd48d4e81ab1a8c06a41e7802e014c0f3844108fa0f2c26c86d703d224ccacd8c0688831b5c00b805303ce07a449988910dae0ab4abc8d2483cf050460183e90dd25b8469084d908fa0f2c0f3443589e21ff493543e9974e317a1bdcb3501c632ea156c8df17d10a0e0c184732b3d09de0c1959e83c71ba43434115894e4c0c08a827711ca062c25780f50772078ca55427584fe3ad20f4c6e73565014e02982750daa005c91b81e9028109d602986d503d2014c28480170dda09d4422922519b61d1c68242758282576c4a9828318cd035606a86f683d311e490940d58ce224f2051c4df1809014e0518053026e005c06a81410c261b9c4c18cca81ab0354456805301aa028c0f486e70daa1a5c30986f51266224430984410b7d07a609b81e08147028c029861310d20352051c0d52472035445686d500a604dc4bf86970c261b9c37a8935111a24cc44880d504ea028c0f491b917ea06dc42b846704262b5c03e83b10912574a0f4c4db180a07a419187f30fe20cba051c6d5026e25fc34b86130dce1bd4051893284eb1b54029813712fe1a5c30986e70dea24cc448977e84cf136c27f820f88fa51e20f4c4db09fe11f4a2440d580a6035409b81e10dda5a4436a86970c261b9c37a8931233614ba0f0c0170281035636a8137002e050434b86130dce1bd449991a101aa0dc436a86970c261b9c37a893323422244498891d233604dcbdd9a9703665a1c24e81091bc226fc3ea93c50fee19cc2ac860b2e9617640f084dd2eb50786309898317b5054e043987081ab0354ab680d5046e136c00b8153063e287c3ea93c5087a47fa0a9c6d5026e25fc34b86130dce1bd449991a102a658cc62141538daa04dc4bf86970c261b9c37a8935111a24c48cd97bb036607844a58a4f134a339a06ac13712fe13ec06a982b02a619543c241538daa1a5c30986e70dea24cc448893123365dfc51f40d5826e1b544bf86970c261b9c37a8933112224c48cd82752f765a1c46681e880a7014c00b80d507d203540298017055a1a5c36a86e70dee24cc8d095ef19950356107805301aa55b413386970dce005c0a986d50dee24cc44889f282a7) (ReplayFast.packedGroup 6 0x3940718cb084cb01440148b9480a3141c9ef805081a34d7c283972b01a2462cb92405180a2289c13382af0a0e05049af810923ce46bc245836d3056137c11c866d07025f0413287e32e921fcc1f897250fee0a4436c967f336d0a4634a8bf5179e1194148875e855f099c0288a270dda068c15784df2f42141c47d88452e8e041c9af83f105660f3c3f889ea855f137c240882085231ff4254426780a2141c133848b235e479c9af91b9077a19b41c08291015a106418991c30461099e0288a27077e050434a86ed108a099c86586b73395099e42290cb217e1adc3124051a46e1534157802915da4d7c09493530b92099c0d580508b9300a4283982b26a600c45aa81d523724d7c2838b75300225842e485230bf2256ccc642af855e00a457642afaada00a43768017055e1b9c34a864c8fb70a4ccaa464d96ae59845bf454d8276153401881410d2a4d7c084956d00522b8c5a98ba303aa1f6a254c8d3118e119425491ef0c9920ee277883a827748dc09d434da7be12dcc0c941d2bae0d32410c4ff28f119be26486d90d8657242f1927883c35c24670413b83c204ec59341e1827614243768845135e600209dc82f0276142437693251ff2239c477891d122a07842838a2726a623ec0a081af0fee1b9c34a866f336d078609d8509264a3fe447789151fd207820eac613175d04ee0ea84eb027620844bf413b89d621ec09d48618cd23ff2417c97f105313ac410c6d70dce20a20eac4eb09961444477891510421b5c0ea99b7028107560ea85090dda1ab4ad0935f0c02562a410d56d104120a62658828904314243768821108a290cc004821904225fc37384c90db213ac414c69524ed208626486d90dda13ac288918f11de245400b82af16f655ca3d1c3e307ca09f40bd83170a6208c2168c2390a0e041c9ba935f05a24d4a2a9c6ad0aa51cce3f6882112ba257c48e91a130450b761e384cd11d20b7446798ec8bd7585c0ce873287a71b7cc8091d32c3a4f3216ec8e711d2236c8d0882885b7029c110895685b3111445042d58016001c0fa42d181a259ea166c14f26bd067e0cf83b5075e0edc3de8c350bd60b7416c949102aa056c16882cd285e641c61a87bd1d9e3e3482785e11ac90b46a1c8868859b0b4416a82db059a421216ad05705aa40e2168d0f720960b4483842d9833e0ed41db82d91ed217ac3de8c35075e67243bd979d0f3a4d942ba874f07a50b662f5819f076a30d43de83b7075e0b7416c829f053a1c6400382c505a723e416982d505be38ea169d08505a63a6216ecc3518da320464d8c770db60c6c3f6882f01ae03acce68bcc85b31e8c16e82d905b63a6216ece6105ba43da3d1d04b20ae0b7c71645eb8f46067e422819f07662184c42419f833e07dc2f54445923e111420d491f8b16165c2cc8e6c9217403c70d82071e6917ae42285ea91f343dc73082d720e123367988f25040237ca451ce852ef2161473a48a19cd63a0a43bc04b0aad21be748916305ae42021e9cfd31c363d8481083d31f2521ae03b81ec90d3537456e860885d30c6c174486187661ef2200c0f72e510c8e25b83230801212e00381ac90671de43044815896e12ec24384469027075c0e681868fff02d4b5147e9876a4eaa1a6c0a706991f7611487d7816607123e9c4af32d906461e8819129551f36835963721ad01fe0c1821100fe05f23dac7150f391eae98d949102b9101605a84048f4f11f41e599790f2e5abc3bb969480ff01fc44447a38a460cda3c2c8a3260d0ffe23c83fe8e8f06c4485470783a2029c383473b9a6a070c6ad41c984d608aa0cfc1c91ac9045e1d4831f022e56b2090c3a9063e048208bc4e3133203e4126819f031a045a39cc11f003d1cce47e82288e5b0f2cbd74729824a1c5630f927483a34f7cc0c84b7039607441a681872bad1c1ec0c81230396074437ac18702b91b0e36e89ac8d57466c019825e839307246aa468785523ea2281c3233009101635b8230839304fc0e495db080a3504b998c0d1a0e13ac91b846118d20d243438d66880b46bc2028c68824349ccb3585030242072c0e887d3030e067a202c6db108a5ccc2028c0c8d2f026c00f41c9986a1ef40e44693878a5da204fc61f013d1a2e280925729fa294c420419f81660eb40ae418f831e067c00f46878dba11844f691d314723e1c69587af0fc6035c84586ad0c56068c32d8321326a26d43da440585d627b469584df0796120414b840519a90c8619095d68ce71ab4a0243658d620d92139c461069109c6138827311b519c614a801e8cbf061ca5281668caf1eccaf7970512e517762ff97248a7b047c40945318d222b0a234c46908ba4922234cb6b08d22e3a295c6e10cb1149e26b91c8894309e4991432589620c94bad449d89d611ee36d99b88837443c8a885931d0905b6cc1853b1ccd04fe5da8baf02da04fc3de88430da62dfa09fc84308364e8409f8b5f09b613e429583b12ad22e1c29495b328ca2dc4938976528fe10e47d882a9173504fe421888504ae2b9c93884fb2ad22e1c086847b07623c0cc0985f9027d11ee26d85271e1e604c2fc98e7257e4af4c30441ba742221457686db16ae135cbbf80e5111e466c20d8b6509f25194ad9810909b649c4bb2884325624f542948ecd076225eccff887716ea0b3c7cd441b95da210cab48b8d09e6)))) (q (q (ReplayFast.packedGroup 6 0x1a44350853b00fa200c1fd84d9091613dc37d83cd2e5e071425d81e50d2a0504315837b02062acc095801f2d321b1c82081090d3e1b5c3748ccd0c2605121fdc0290d2a1a7c0a083fb1985200e10186a10a7609a40148c2309b2122c34f83cd06f6309237dc0290df614ea1fdd08b06f70fec081812a840755b410186a10a7609a4401837b07ae00a40d184d9091607141e586d70dd21bdc49991a11262466c0fb882133661f8cb9786ad02825c0459c48218dae2bc458a898909e2139a1bdc6d70dd21bdc499889106f5200e57787db95fe1f5e4cb8b088de31f8c3784203aada1a8429d82690fae1f6c37480290346136424581c507961b5c37b89311266466c8d082032cc266cc3f1972f0d5a0504b808bf484071ba436b86f7126624c48cd80290346136424581c50796080c2789701209220060a081af30bd080e4488bd304064a2a3edc2690052068c35087d709161f6c40086e702821ab4b9787e32f6a2f12400d66117891f6e1348c2c8faf1b5c3d386e90fae170cb308bf88faf1ba437b893311222f543e8d77f19891e9e611876b977a1d7e4cb8c4e8df7122c26c83cb0caa0712378d1b333662eda350c509149902ae0559037184d156e309855a8a7700a429d848b149919561e595e90c0a063a29dc0290a7646c22afc0591202157a29dc6550d2209a401481a30d5a1adc11481410f3a14ec37386d70dee24c48cd8c1b2e02323232ac029079657a427e865509b21e9c30287b9031e08a4d4c947919aa526435b87f12c420c0c5078c9930ae49047d146558dda2114b964605847a279a29dd31f30ae01d40fa937b0016530a1efc21d26a50dee4e18b3c840703941bd417180023d6c3348fee805300a41eb80cd0dda05c48e386552f9505c61eb80cd0dda5a4401483d702e20332014c0290dae080ccdb893323421812101c01704050e0e282830307065d220b6c7d11006619a00ed98302da14ec1ef801c8d2f160c89c46859caa6424866456d89761f6ca12424389a61b6412141e58fe61fc418141d583ca075457340cd8ada00a406680532ada1b5ccdb847d07961364499959b16ad18165408bae8adb00a402982b300a21b5c5b284f32ada15b40e189a8886b5c040e1919b126255f4cdb86bd0de210d22b6c9bb16a21a5436b84e6870313643b5436d9ece3d542918f52819b014c159802910522ea2031c2fb28f1014e09e806300a625fc1da93370405014e1598051027a018c63384f3046a13641b680530916336c18d89971816066cac080d70199014e0298bb286db018c6b140cdabde13543d9833c80c70acc1c086d506da0c8c09e8063091613ec3dc80cd072229448f38d6d076a15b44cb8cc1305a31ba2b6c7bd17b62f3c5fa87b308ca3f4a1c8c031072247cc4f943bd90f64684b618afc86db04f41c082b300a20db4031848b09f61ee45288d6d0ad90db60188b0b2c6230b2066c13d0702018c1b6958123761b1c028848b0c9a5e943769889019a376c0cd823709b213ec3dc96e912c6479c1de883100025d241f8829331060c4c05c99cb0c4a20021c0c13d002e181424584d909f614941da86ad03460e048d8822d0976029c0aa95d713691936845819b2b0203bc07a83b9136a026c1144605802e181409e82b32c4e00c40fb84f30dd21ee436b864d10f61a844ca8b3515f25b0c18d84d312d625d48cd837510ba19be0a1825c8c9b1ba4be6885f113a290c448887e8c0b014463143818d5a068c1c045c9814e1a5a2b6cc4b305a306a19ec96b12e6236c46283c52f7a0cf22a6c03115ee265c58b44e789ae1ba4b4590490dee48540a1436dad6225fa191c61310bd080e0148bb2837f5c0c8c3413d856655b419186e909e604f46a98c0b15961b6410181be827b0acc191836d2ada139c2a68691027a1a7c27986e9002e10643378d58827b1a4427986e9027a1a7c5ab84191801153627986e9346e0c3c09e846116ae1ee45fa44e785662ff427386910d461a7c5d484191a91139e26b86d7154e13cc37490492d161bdc4998891028612a60fb8028883318ac2b2861f016a172c2a8854b0bb20464302432380a2319c02882b306da55b4376884518aa13ac5e286d92502312c23099bf147259f49e688e911de1f8c06b889123422454315973702f6106434886a30d3e196c5b28c5d0a9e154463183710646575c2a544198df6178c631436d8ada0502159c1e919cd0abe3068162852323f43ee41e9852207a41b682af05650e063eb91b086db014414881e9186e0db4b13897f0dae66dc498919b2e0224cc24584d917ca566c1e58cf086db0a440f482b3ac4e32ac5f289971a010abe1da933683d301441488c370dd21b5c0fb94cd14c233e45f284ed037f132c299919b230e097c0a18891113223a4499897709ce65d20a1c05b03d2090a09dc1c30869014691b805102760abc6738cf909f25b9c0a0848b056606fc1b698430f1e1a145f286e709f24d7c0848b27135e1be40a2893700fa21e44b0814301ca31d2159c3812dce05041598caa870355b45f242b38dce5a6c59342af80a20a460148b8c80a348dc0284265996e57bc692405185220994028813b133a25fc68c81bf235e4d7c0848bed0db2343c64187fd0952636a148c05116620994028813b05223464b73814117da1b9cb4d8cb685230994028813b2c4e32bcb188d1284cf) (q (ReplayFast.packedGroup 6 0xb4213ac8df028106460e68190800b04bc0118005015606e436c827518462c5c6628caf0dd2184c1e94275825e001405581b90206008c3af86e907f6038cb2f8ead13ba184cc9f8d13017202bc647829d04e90fee4cb8b3c879f332c62a86e9168227fcb2f41b997fa02ae097800500460f3c36c84c907f623d40559987112223a44998ff90372309c60f8c1d0c26273422086f883731b6447a812f004669fc23681b88883308437398cd02810fee00283fb0dd20f3c36c802316620f7c37c99cb09da132428888e72336461c0d799b7093d0fee1e7812f000a1f6a1e7c12f00460fec5e28441098e58141e7449f94420502220cbd114662f5a1fdc12f000a008c57789ef15e50f3627483cc879f27bc5f441b99772307c4cb8c3c800b00140dc86e917fa332c6a786d92d06224449986f70df21a443078d4908321a546a942d199965a0c6a7420383b21e6a0dcc005025e3152002c023000a1a4416886e9079e1b640dc8cb719ae1a5466d93430832330466989cd0c1e4dba0dcc00505a206e41e784ed0d221a54101844127ea358c20c869f07f511066808d052dc64d0c22a8cf087f735649fa8cfc879f1a445ed84c7180e1b541fd99e487130e2432c41b985a213b43748005026e008c1b5844109920f3c65b8a4b19ae1a5466d9343198211544e688371f0e239c0dc80e90d550f3e27686910d2a080c24f869f09ca4d0c1e78d6289cb34fc20c8d36893f13b411a83cc84071b6437480231a4a080c69486f90c1e106468f444185a21ba4002869117b6301c10186d50df20fee3078c0108321a5460542d1825e069e6168189978a265c63140058dae0014097802318860b446168c632d0622444748933139a55cc625934318cd00be3568418800b1ba40fb849f346a1bdc499893d112223c4c6581a700b6008c3e78a2f2312661c017816b0312032400243cd89920f1c1e643e18dd25cc21efc4ed13910f563fb82a7251d0b460978bc4834f131498c404f809e3da4507412f80461bb491b81a72c4e19b49af810305a204bc1ef99cb07a90f7e0d08551015e013c22085d287ab48dc0d396270cda5b9c0a086ed0046040c9af82d1025e1a547ff42d1834e09a491b80d10cda002cb13810326be46bc28380230dda0f7c35b97b10c4a672c1fd974d07aa0b44290900a87ab1bb431281032e9a672c9af85070472008c9ba97250a4217fc260863707aa1c74a54993285a3141cb33850704724d4c8d781cb07c1069e28392370046139430699cb0d6e0b440ce961705e6011c0d342d18dda008c16844e5a46e1bb413483bf26be2114ac28106825f04bc094826b0c4a17dc2a880af1462013c220c2310602154432d9557009d0fee3de887b20050f8639599191c71069eb2281a72ec10f4e32786f8879f11b4b7143cd88aa0f4a1bdc4872c8d05b634a816c85a3139442282d082db116c2204145834610120a1c1a33229008e0a2816d07ae008c02881430dae014c0f499b7126624f444888f1124265841eb802300a601440a186d7336e24cc8d0802903460dec37889ca86f70f5c011805102862f140b684d304660f5c014848b09b2008c029805102861b5ccdb893303d20c6cacd883b189505b60a183d700460144616414387ae008c029869502850516a66802882871b5c01494cd07ae008c02986e70dee24f44788933234222440f484f3209224c40a2802903ee05b44908143335a2fe20b6c4f307ae00a40fb814324fa2f520a1c4d7028505161eb802300a61a5436b83d70052122c26c802303d213cc0d19049035e05b40a287dd014e026c25a84bb097a5c2cd0c852482db0f5c01180530dce1bdc49991a103d213ccc36802909b2589c0fb816d2b261f8ccd98af11312139a0b6c4f32092070cc36816d131e139a0b6c4f3209261b40e18af481031a5409540238d4205b40148269004657d4a6687a6804705b4134802300522934b138bc48047008c0b682690282020437386952cc22c2a040c02302821b640b6826915fe66dc49988912efe309a011c0290102008c526432792d625d48cd885d064d0dc6448814282db05b401495f514990c9e12e8143a33608d412f82710285080e276961283cb070c230883682db00a40b69627149905b601480810dd205b4c3586d70f89008e3de802282db1a84498919b0052020424686e903ca05b4498919b126600a4040848d0dd2068c10184f12e02200412e420391222fd4b318b3883cb293426c83e082db24cc4488931233600a4040848d0dd205b426c83e1126622440b687bd1262466c040802900460504b808bd3162a5dfc65d416d97aa1f4458b40238d5a12340d184d902da07940119787080e666c14983cf060627da011c7f30fe20c9c01141e58ada1fc44e341c586e2318a0a2c23104521a44cb9412b8dd21bdc499823509ae22542734081aada14ec01481a30d42080c04081450282079424586912e5e1f8c134812b038a1ba484586d7336625d448a86f906f6672a0f2c54d167907163eb8aee828b1a54101412b8052020410186a10a762c5c26c848b0d3e0f341bd8b18810355b401481a304061a4429d812b01021ba452684d909160f34b9787e300521b5c2e199b32f6a25d448a86f90c2a0dec5ff4081825600a40d182030d221a8429d82690ed6136424583cd2e5e1f8c34f837b010104ae01481a30406) (ReplayFast.packedGroup 6 0xed426d8369000a0a941438bf509b60ed436b84fb23ce2fb40a883c702da1fb4b198c0b12d625c44ba96e711a224545e295f9046a1ba4278827d11b60c64536835f01ee03c4603854b122630021b4c0fd01f2093448b818d82ba0634199c2430e710c8603e95c4854b001491a8bfd054a48dc4f78bc4854b00141908bed09be0a9402989e3086a1f8cac98bf4864300140498bc4861f1ffc04f8186854b576c002429f890219520eac1d5027d0a763488444850f136c3f4425b85663392027c32d009d09560fb8028819b0f5c066405387ae014a0f4c3d703d1090e078832083431b9419940578976015a097c4bb08790486356884c81eb1314143409382420142002c12f009e0014b138093185a1ba407a83fb126622442df83bc8127024c35b804f004632dc46f841919b506260b398452409024e002804f2c4e024c0978023185a1ba407a8cb719a6183c12a40f5809e335a055d1ed1265024e36c86d517ad013e0c486e9009e024c05580f52cc6597cb308613111e466c34a8141144206bc0ed825d09e234f207ac0ab004604bc04980f502820014b138391169103d634a88df01e902ae011804f01261adc20c89971a4a237c6b1409383121ba400296270126013c35b8189000a589c01180b50f7a2fb460387ed2c661ecc4b589711b56234c468885b0156302c34a91b522d62fd42428191080a08bc0d086510c7e075c1b4801e81571fb426a962701564d0c5e78bf5076e123c187409395fa170c603404f83121ba4027809304862d14ce5965e84870624049804f0dd2008c4be86d916621a7c05dc85923b1013e00281890dd2013c1db848f0166024c36c80bb0c1a059c0b280d7021266bc4478891233624cc12d86f7035e5f0a05dc6d90dd21be44998891048666bc0bd80d7045202ec0ae4093800a589c600800503121ba4b13802317da1b5c902869f12ea2454379860f180d013e01183cf0db2134c0278c991a3e09fc3f6920511be25c46ae88d1268657e469b404f8f3a0f3c0118093009e265c64e827f0f1a3e42027d31b2a8e013a049c1890db20014374962703ee008c53e869f09ce1bdc2798933056622448d083af070e66bcd648a7e809f0a9414e829f2922024c02780070e325a921e7c0052c4e008c5f68bcf18021b5c238878d0fda481434f955483130014b13812f03110e1e1d781250f5506fe0df9618864711c4c6e40f5960203d459641bf896206fa055c7ed09aa09fc23880ab07c62fd41e284852c3d0c3e22d83c70f4506fe092956681eb1ba436a80eb13c100160978023037e03d46628c23195e1b543748005162e184c12ac9fd0df100160df80f5000a095434a869f198e0f846614255837e008c07a8caf2c6625d448a812f18461ba466286d50ded03d600280f504aa0c8c37483cf0daa0e1c07386130df224cc4888695061e05021c3c023000a06fc07a82550d2206743728a350d2a0e1c0a043cf84aa1a44002819d0dca03d40df80230d2a1a7c0a08d43070f18ac199932a864703d40df812f189e0c8c582430facb2150c2a385e884ab0954187832381ce156a187c2550daa03d40df812f160a1ba437b89332342669a12ac023025e06fc18740f5837e001437680f508821a5434f8d4b07c2350a07ac005033a4c1407a825507c227d212ac023025e06fc18786d704aa4eea187c6d7189e241c68942558dce1ba462840ab899a09fc05541bf804606fc1c383cf061e0e1c37481bf0daa0c8c1e9814108aa0f7c37c861304aa27c458a4455898a1b5427686e908aa274425343d3898a1b541e943238daa0c3c1c386e9037e008c589861306461be4c5f82b3126224f4084919b11e2461cbbe81af18d613940a08f2b319a32b2272c1bf00460e1c21a8cad0faa121c15c851d2d7d129e36a84ed0dd211544e6883711ce23bc0d7919b122a097c37c81090c1a620412a43fb8daa1be43098b1e861f0e1c0df800513de008c26584ed0dd214cc8cd819d260a461c0d784e5196610d434a8cad061e064422983b9013617aa1e7c9ef19610e1e0df812f00461bb46138c1f0daa0e1c46f87ed0282243c30c8c20870f06fc0978c270daa008c60f838718520f3c3f68abd184a243c0bd80b50d62477c61043e1833a596427293050aa203bc4da43cf825e06fc0118c1f000a309c36a86ed0d3e6a3c3fb991311f50e1e0df812f184e1b540118c1f0dda1a540b69a8f079e30820dfc02307f60f840df85ed1662696450d41bf87c20fec0df8005025e008c25386d51616039c309838711d223bc48889150df21b042f485432cb113960ce86ad0c560944982822d045612bc077809b05b50fee0df8005025e008c1fd84ed26521f8c76443e1837e0f8400243fb8dae30f499487e32686243c62343e1833a1ab4b2c9305008e03bc4fa89b50e6906fe002812f033a0fec1f0930501ae139437481be89cb008c61f995f08da127e45595ee87c30fec24f86d507c10b4637382d087c3131c1f041bf89da57bc0df89750d22182a253d7091601127e097802311be310a220c7bd108a1b4a1fdc12f004614bc0978023094e131c36b83e087a71a541e943e18d2a4c621e9c4ed07c10f3e3fb850111f50b4634a9730837f57bc3d9896b2cfa466c22981be837311c41f140ab88ae63b2002c1b901560014084812f079e049462a86e919f213cc12f889d1122))) (q (ReplayFast.packedGroup 6 0x26740e583bf05da261401281990f7a698c42a940120d242ac99d8047008a1dcc726909d20860b3c0784169819a58fc049816903aa48d426597ab187a58c460f41d582d20334b1f80931a2658fc91a9631195d05a6066963f01262ca459680cd2c7e024c91a8b132c92195a066c093019a55b412d40cdaada00140668093165e267465a96311a45051e0028168819b589c049956d000a345c00284cb165e5eac6204093819a024c1ee91af07ae4d7c28391b9133a0efc4c282f30332500499d8045008e1ad4118865b092647ec18840f18afa157a049c0050126589c67b80f12e9e212467f40f1a35e0332049c09309d603c2049c005019a0f5c11b91af26a6141c0e58093025e13740a3899d01a230d43de84c132321ff48114147800a34ecb18899d197d04be0028742819b03340978c3709d60a8c36d8c62825f075406684ed0dd604bc37184d1033a1ad4b0b870901ae183428888e711da466c43c825d0642051a0eacb0b019a13b491a819190f646fa097c005019a5dbc09782a30db63182097c0cd025e1bac00284d113da495436d8cfe825f00140668b25246a585c58e80d70cae2d1a078c0050a12211404582a30db62d1a066d62719f2589c62a9627019a043491a9617077e1ef4bd28f0b01bb332c3d98d4e819b589c5a04093800a589c59f408189d65b04bdd4051800a0cda027c0dd028100c63ea85052fe500a626f84810c0a0a7c1e594792bd219c2011c2c7002d001600280311499005e9e287d503c50016014801700a2001412a8c43000a09540278017056623fc5984005802e0acc0278023010220bc0024023802e013c159802312fe3fa43d682b280471ba4011800516f22a1c56f404f802e0acc02880310dda024c02780cd18722e4435186d711ee670c68a86191a11024e00b805100621b5c5a08c5519f227fc42f40178052005a018c02901e2024c01883a709b64f143ea91ff1b3204bc50f40f1802e12a40028023172902ae8ee8000802f0644002801704e9024e2548093174e03c401881410126237c028409381e202ac014803103aa024c15941d5805202ac36b8aed026e2d940ea885e8157589c07880ab0566013c0c8c03104e902ae07880ab03ae013c018814103222f120ebc0ab009e03c4018814103221b5c26d88df336e310c498893309161cbc469959b07620f141e58c1b18961ff44de41918dae07a2055c04f01e202ac57784f3009e00c40a088df15e61b5c21a869515ea5a2c0848190815703c4027803102822c2c27988df015506460d1848b09b613eca3c819103ae0a5496c801f047a15520ebc3cb03ae112c22383cb08063354145827929ba104c28141e98d2a61b2078c0f1115a03c4028800516fe2d5cc518ba715d903c600280f1171a00140118b9500522bb4b19889b354903c6002802301e1078e097851c831361fc0a941858ef611320bfd18d12f105b603481ec82c3078c22b890882574c6caa3824e8053013c25480171766013c01484a911be2e52078cb5b002e237c5b0409391be2e22040c0cd00a22d6a02dc22d045e026c13540538fc20cba027c005009e014c1d4872880a7016c159809309e603c436c81f702560204029412b8126016c159812b009e00bc694412b89e603c436c81f7010102ae36c80808127016c002809301560ed427d91e7188502ae027805b0566001404980f10db202ac61c8053336e24f4478839081570acc00280930156014c0b640ab89d609ec078405b809e02d407886d9000a02ac374861f00b613cc0b083b502550586055804f13de237c138412b82c2476202dc61f000a03c405a86d900b6097c1da818880b71ba407884cf0db204dc276846d025620dc0f493cd021203240d7805b1c120d94089818502fe2964438425f805e237c67a416192d625d48cd885d04be05844bc40ab809e02d407886d9000a02ac1da84db050e13ec914852508a62e9c61b86b71836312c8ec87ed05520f1c277896b2b82234c0bd95c5083d02ae02780ab246e00bc15240aba46e03c41eb86d9015666da152cc3306d23142138c02f1aa507a626786d905a107460e880f7069905b60178c3e809f0014aed804e82571ba427682a4809f04ac078804f000a05b41da84fb23ce347c00283b50dd203c436c8cfd09e647644b589752336217448a825f12f21be408480d7055d05b60b68d492d8a1a540298d1e82db27bc6a4413d86e223a2095c04f000a04ac1438c5d000a024c5138d3702da3572095c04f01e200140958093056630ec62684eb04f604f2095c04f246e31341b48c2e809f0014aed804e81773464cdf8d0e809f04ac07886d903ee1a7c027838701e204ac05d804f800a13ec1da91e7009e024c621404f800a0a1c0f480f1099e1a7c00283b509b613ec2928453050e08cc0279aa1078e13bc3f691d925365e0c4b589710ff21fec0c2827111b6234442d831d2bf2209419180830e7e1c5a0f4c1e9186e289c68241e982da33c2095c0f10db207dc34f835f07ae04f40f483f3127a23c40958391800a0f5c0498c55259e03c21afc69f01e248dc1af96c51a3203c405dc6d90d3e02ea1afcc550a720d7c62140ab9266468405591d9187102ae49e88f1015649f415940bb8dd202ea1c3c2b3025713cc095436989d60d7ec6291bd2c650a96236989883931adc0e441518fc65e1a078c005054a) (q (ReplayFast.packedGroup 6 0xdee10d89b5039e07640c3840103b60e5c1b1946b0eae19cc91f8a6506f6136c249440189be100414a9551328100be1d983b5108a00bc20dc79d07bb133c80f41298252090c356822b07ba15bc13543dd8d5a56821bdda3106210b6e2b785f70de9077e2f786d08317232425783608253090c05a809b014e02cc2e493b7044e422c319962d1192067c25780f185921b3a02dc6ad00b5034e10d82da817716444798925083502ae05d8b9506f602ac621818b17da0f7468c84790a0e24bc65b80d30f82188c69280f11661034e0c58bed0156310c1bd8507125e4a749af935307ba02ec5ca80d31a521a7468f923704d204a459883bf11ca02247dd94cf1c19062e0c58d1901a634a40558c432b6606bc26b80bb172a1a746928ba71662265c6f08cb7112622340ef81531905077e1bd83b1256106763fb9764831702ac621818b11d222440ce923716610676bf58d24831702ecaa18b9481a70decaad837b108634640558c432cda343c27480bb092a18ac11c86e10da21aa45ca84790a0e4d4c9af929d03be034c00f969914ea012c0c5968f14822fb205dc0bb06f502ae055819d196e06445f689971a4906761bd819d27422cc2272c10d09e6595cbcd9306800b0014bb744d3800a1cea0cfc005033d04fe002813e899f0014d0e44bb800a641a045c005011512e60028bc28953001461a44a7800a2e72238c0050c2d115e002921e88ab00145be444b800a2cda222c005164911060028ad2887b00145a64435800a2cfa20fc005168d106e00286a6883300145f94405800a34ea1fdc0051a690fce0028d6087c700146b343e1800a316a1efc00518c10f4e0028c68879f00146a643bd800a351a1c8c0051aa90e1e0028b2e86f700146954371800a2ed21b4c00519b90d960028b7286bf001464f434d800a320219cc00518d90cde0028c18864b00146454323800a3242190c00515f50c760028bcc85e7001464d42ed800a328a16cc005192d0b460028aea859f001467f42c7800a341a159c0051ac90abe0028c0c854b00146a042a3800a357a14ec0051685075e0028cfa833b001469592710f86210c0c88bed033a32dc95895690762339c641810d000a34ac09b8d2501ca253cc2d860d053a021c0eb86b9172906760c88bed0dbe595c44788c7244a339c279810d260d02ee37080bb2c5106460028d2b110a02aa05dc191000a34ac0ce80bb1886142405540bb800a34ac35a86e10e1204840028d2b028200645f680bb033b210c68c40bb966209a467381dd1a4902ae0ce80ab017634620cec0051a3234ac5f684c9033a2e5423c9789054635ea132c72111d106760d080aa8177001469586e32aa60994687819d172a11e405d9974833b585c0ce898d0d6a23f40ab822a84cb001469586e32aa6132ccf080bb91d2468413240ab800a34642768d2b1662132c05584792f1265d469488e711d223ac35486e10e42466c4468bed046e0ddc68781b104b246dc084810d1a3e339c30e87d52f4d02ae68c84cb166213b45ca812b17da1b7c44b8cb70156320c05d98b719ce5eac9a18d288177001468c8d2b1a1e02ec13982a391d21c8469440ab89da11dcac78d24812702ac049429f8d66196a14ecb311a3e1844692427f9c4607e479d427b8ee25b52065c0cb0292635213ac31f2f524782138c6e3237604aa12fc47300fd024600885d9012109763e3935284b713248ce42558ea65a9a127c06d0ae507b67078fd11b36166c50c85950b3a3f347e48fcf03da546492141ed9c1e3f442cd8fcd143207b42fb8ef083db615c7cf8e0f1fa216747e785951f92166c7e68a19049e07b445a424faa2a17d47ea41ed9b36492c9268f8b005607b40418fd3065a5a843ab97ef0f76190400387a5097107b66cd802b050a020c75d832d02b24e44023856083d3490c0f1c5fd2a2d078637196ec83af210c38741d5863663ca0d0c0052b22067cbd64199b442673c0004191800a5644695413d89da1b7c264929f106e04f44734169b2fe3eea049d0130126406a095c12b00320504994961734925962095c01902821ac40ce862b03424caa066c00518a6325a049c8110001008e16c829d0046106c2c791188047166ccc54019aada589c011809304d2310c91a80cd0126008c68c961704a212bc35a819d244a1f541349a63264a1ef428286e3064a1984375919f1f7e04241e1963d03220674b0b8ddb280208b400c81f48047589c01180cd0dc6067435a923504a2585c38484c301ae18340cc81d508da1fb40eb812b0cee13a40b489d30db6309a095c46d0dd604aa0ebcb0b0fda19dc8da88d5234221ec94841d58332008c62a89f90ced06661348092825735ec41b88ed035e21e44c84023819a46bc3718093004606640ce86b5246a0944b0b853f095e12c40c883c3025611b40ea80f1320a32720eacc2d1316335a0ccc023019a024c0ce86b5246a0944b0b853f199612bc2588191192609fc19c8d4e810b13f415c837b102a1c42011d1af1616008c0428b4083231b8c38484fd0572121c22486fd046220c420883a2810b13b40c84023819a024c330823709c602144cc8a1f0026008a066d627019905a6268850d13a61afc16e40f18f66039c24f40cdad22024eb138093019a03c4b1f8cdf164248d40f08ca481e3589c04980cd02d246bc371963f03ee4d4c9af85072372) (ReplayFast.packedGroup 6 0x13e421e95b32eca10e429484db163e091c5a441cf8f0e10f2087c10f15da10f43c38b4109da043c57681cf07ae04acc1c8afc821f073c0878b4b0366087c5a0846b0409087e0878b4b03661bac0e7843d110a5d9457e87f7033b1a7412f410f887a043c5a0819d110a2bf20cec21f167206c4278810f1682073c21e86df033a186a10fc10f168210f410cc8432501043e21e81cf08d6086459c8807021e06bc1024219839e11ac0d882058fda05720edd56d15f9073e055843d03b62bb4b1c963f1682073c57e41db84321f8c21e81db15fa22145a08479040a05762659975106e05744744205887a06bc0d881b316720a0c5a541db840a10f40ed955a840b08643f180ab16961a741028b3908ce1ff409d80350d7a66ec5a04205840a02aa10cc0ab043200d45a04219815610f426581cf15fa58fc57697890eca2d2a102c43d006a2d042658479233a073c5a58afd100e18ac35487ef046e1b8c6e086d0830f1a94cc84035806a2c2c21e888515fa5d943fb963915da13ec421926f09b255bc1c08d0d0a522ce458884530362081444e889f1122235c370955b07b25cdc454960703de5d1cd2b817b164e061c1c14035887a5d943fb884324de1f0cb1c8aed09b256cca3287a9035e0e046868109164e2ce458882a9321e00d2104c4e11c6a07849af83fd26a50816b808b4b087a210c442963915fa2bb40d88467073e0f64370862b0d521fcc5a286590d4a05ecd5641cf89da135c102851111d22244473919b0dbe26840e784d70a2223a4390843c840b13b4c1c41db887a1b7c4218b4113da13b426b89a10a22239c4748721233622440e7cb4b2e225e24375866e82971b84120404d839e0b1c0ed8205074e0da40a380ab029601348fb4205839e0bb20edc205058d052e1d7814a809b0ebc026814b8a46022c21e404d874e12a4102808b074e076c98d88cb0a42551ca48814b009a5d8c7b48209063a038c76342099c363f4c16f9018809b232c6d594912a8e3da419c845505a608a4bf0837f009908161d7843c83b70ebc06341d982f6267a0ebcf291c1e626cc5241cf8756073c16341d19d663b6c1048ee2839f0eac1d883b7110a32ac5938be501c61ef40818ec719561ecc68041cd89e604343c297ba8393125c631418f97b61ecc603418d836606dc62541879b1235a40fc8d8c823b047416a970a82bb1aecad8414daaaa209a0a5c1450a463efa0a2cfd31c36081479a4129863612aa07bc3cb2b02066cb5884e1052103c603d813e818f051c21e40a7aada04aa03dc4790721016e1b281b3066d00be03d81a101e2029c0018129005e5bacb5a91cf0ef61e52017d5db00b604a4078802f0e0e029c03d8003018e0a8c07b815d01ae204c0a280fd045e052ca75906682975374c3e91cf0f31051626f924d0e59031e03d80f1014e031c02d807b025203c40178707014e000c0a280f702ba035c07e87b520cd03de26f8243023e17dc0a6818f080208a4118801f07d64934a75987c80b704a426f80f1005e1c1c053805b00f6000c121816502ce049408f80f7030e063cbba82290806073492695b9028a076c546906720be15dc8fc858f1c8905161de81d705b25dcc1fd412980060512078c003033e051403d884501e103f6191833705e60c7427686c281e30ecc20d40a780f602d4059809f908a106a02dc0030486016c001824303b226d4053855280f7000c1da828e80a31bac09e402f933203f401740038252000c24781a0805f03e4271818d0499000e09495db00064f740d0828700a256dca404003825201ec12181a10006136c05a809b014e17249db821b044e03c431788c88007114c017807b0e0e04a400181a1050e027c2678fbc813f1c546db8109293a389c1af8337069a09841924003825201ec38382430f3a052c3a8874f03420a1c04f86b70cb6000c0e4414b82524aac4b481a129020142094c07b0e0e00bcb58848d0902122c42281db0252052c3429851061e5fea0a5c48d091601ec42280b50f3a133c866412989161204246807b04864e7c06385c904365cd4c17992f024a1e04c1e40c7818e1e743bd861f2eba0592063d5db108a56e4866861f099d01ee0cf83b307520ed42408845025201ecadc96d30c3e0f7203dc02f07660ed40cf96b1090204a410f981903b6089c42281cf03a2106c17285af018e057ca06807b325e061a063c3b5033e21141d98129044e5ac410f981903a2106c017848103b60b942dd82250486047c0a580c732825dd20e8c3b3076a067c09481cf043e089c1a7829502be34cc1994129876a067c42284812d620ea41d9802f048604a410d82192c06073c0e882d503b60b6c08f814b2eea17144229851018e0c3e14b92ab1071031e26f840b061e031c3cb946b06ce12dc41f42db876a21140cf84df0766090c0af834f08360b941bd87510e9e172c20580772ee9076e1af831d066e0c941398322839f211430f841a8253067c12181cf0252056cca941cf823e053c0e74129833e090c0948d330b9104a60cf8481076607441da8845005e090c09482db06f61d440ed85ca86f71e5c9558566861f137cb9d42db825217440edc569039f063c11541298f3a133c8ac91671f0a3a742cc84d307c100be121812903b2076c10d821f136a073c0c3802f061e059c0ae82db024a0dec926828d14b61e7400e998d05b1))))) (q (q (q (ReplayFast.packedGroup 6 0x7f46ff40f983120ed40e980f1108a137c30f83b3075248dc0ed80d701f20d0c1a780fd108e36e47ed84292b71076e07888450c3e057c7ed8499320618041c241d38c3e4b9a0d5c4cb2fd106764f4819d0b1e15dc73c419d9cda160c882418983121ad4017418983121b840174189881a00ba0c0c6c70e1103ae26b80510db612a41b496c3063603ac4ba875d06790576028958103365ac406b84a906d20c6caf784d5067902065fe817d181501c6ab682ae80a301c402880aa80ff2e9c01a407180e2353c159808128ca0424ad981af2eca1fdc22b926f0f8613ec26c8d0d07021ea42948c9d1a7a34042298bea80a301c46a782b3010256cc0d78885180e1b7c22b8051027e01fc69e81810d22557a03fc0711a9e0acc04095b3035e221460397650fee014409f82191ac611cc34e807e81030acc0388d4f110a301cbb287f700a204fc6318081015624ec44788d3207e34f410c8d630dd606cc0ce4081856601c46a780812c1600d2040c0711a9e0acc04082491a010206631810d00a204fc15980711a9e5d943fb845724de1f0c04094fb1a79020615980711a9e221460386df08ae49bc3e184e519ae13cc028813f043224646b183b128aa06cc34e8189193901c6028813f0566048401a8071180e05746b181ab1a02074c05584790412318c265808083a70acc0388c07098a06ac680815d1ac6048401a8051027e11ac0408c6309d66604475888d0a121a749a9935f035e09748db83bf1ab21acc7dd41ab899605746b18051027e5e241348c6282bb01c46038051027e0acc0d58c6303a6340423c997511ce234cc6693c51a7a1fdc0d8903f02ba09dc05541d3824200d41598071180e06ac631810d0d521b8c11b8051027e0b0c1bb8d3c835708dc31586e30da21aa42839409020f17cc8d2407180e2014409f82b308f21c844749975230a318cb368d3c80e3041c6b18051027e074c63185070d3a11e42648121006a633c36f80ab34fe335c03888410fee58243f181ab1a7a1cacba384e933c206dc3db93cd11d66ab406b888d02f65d0c0a98c9c835708e426491c7040a34040bd91d51ff101c6028813f08f2358c09080350dbe69fc66b98cf0156074c6318507047220c40d581af036e098c69e91c728f6114423f8071274d06ae028813f08f2358c09080350dbe69fc66b98cf0156074c63182390d3a6ab40bd80010ffa34f410291c70fc634042758a38820f358c028813f03a6318c28382390d3a11e409080350a12041c9ba877d0fee06ac03f80ab0dbe6ab4b049a7f02f61f8c66b820509be2384c98881d138d06ae0e98c6300a204fc9ba87f7020e0acc370850704721a7423c81af036e098c69e85ff0da218bc0ed98cf2c1202ac3f1820503560be20edc23f024200d42848cd70206630cbe841d380a204fc26497888243014409f82b303a6076c26486a91ac648dc09041db83a604dc028813f056603d43548d6283a70acc31092e705650486bc48c6280a3014415981db03a602acb1f812080a3074c05584810566076c10f8d4f0f72358c02886b5236211dc0598c9c843f00d410f8d630566074c055963f1a9e089409080518566074c055963f180e07dc8d7805118c5089615981d3015658fc60384c908c211dc69e8c9d235e318c27686df112e5eac66b98b71a01087e15981d3015658fc3dc812083a70f5c0e941db8f0e0aca0e9c2b303a61b8422b962883a702ac0e982b303b646bc63184ed04e260e460341db85661424138812083a714240d041219a9e34f46038121015613a4c1c41219a7a301c6a781d308c20acc35a86e103b6318c3848269048235640908d630d323f3cc018fba83b7353c2648461314e23a415982730e4205020e9d5910565036e1e980db0d6a2d9206dc6910dbe13241e981d323a6036c9e68a390a1e02ac3f188e911da224448686b32e6e31740bd80d70f5e318c0e485e50bc65d0c60d9a230b3d074e1e984e90a72312cc6780ab0d6631746318997185a62dc8e39a2307d9073e921995c82fb04dc07a813f02fa5644157891b07a505f609b80f52b2214241578371108a05f4ac096b10566035c1b48657244a0b1a0bec0ab021f13b4b9982b32c760da207ac0e901ea6a541e940f581d200d408784792b5e1b8c07a85151c6a05ec06b83ff185a072424f8c6281eb11e426197892b5e30b407a817b280207140e480d7115503d627080ab0fda56bc07a81c4821f6a545e240e9a46e00d206fd56d015501fe03f86bb02f900d60878b0b26be141c9a981af039e2ce45a481d30156076c5a587fd2ada2bf436d80351682118427484cb021e2c2c11c98a70b52265c7c391d311ce1fac3f28b1f01d2037c3d888d3084a108c1e283c9238a253459341db806a2d0423084cb087a629c474872103b5074e5a486db035e00d45a0810f161608e421e920512d61b8446995cf12562d2c3fb862b0bba1b420e7c10f161600d49a981af168210f40e9966d15da2d2c23c869d039e1f8c3f680ab12822bf4d56817b040a2c7c4cb8b48840b13fcc9880a2839f043c585935303a62bb401a8b4108f24d7c21e81cf15fa1f1c58f8205164e0ca45a44205821e09a458541cf806a2d0423c8986806b10f4421803501561fb40e78aed08e6043c58588ad15fa060c36f82052b822ce2102c03501561fb40e78aed021e2c2c4568afd0306) (q (ReplayFast.packedGroup 6 0x3f5c29286e5339a01340cf851506d613cc01a817b0c965f5408685351de2201c4db410b841a633c15788ad07a6142424182ed042a053c085421589060834c6782af07ae142406282c708ae5ccc1b484bb05d108361eb84f5011600d40cf922102ab633c157414f806a051c0558183055e1b940bd94431089042e01a8147015611bc04381f70596042c10a820d0d221a740d781b10a6a1cf4152410b828e02ac3f684d11112222c8cd88cf23420f9410f9205078a1aec0f997cd058d034e185879c8137026c06940f181e2053c08581551ced07662479a90837f18e4aaf40c584920ebc0df80c5037e4f14ab484f7075e488440282410c8610dc15782ed044a52440ec8a8a837f4f141d78831037e10dcb4941bfa78a0ebc41881be8483120c1d795e12bf603120ecc4832a8262d49bb85c70cb612a40ec42258d0a3da4bfd421f815612ec1f341b985da12ec0dc420b80a21ecc63741ed800a0eea0edc04b109d074e3b693d8836b1aa4344404bad1e012c8d141ad8dc2493a0ced0db21c615f472d4197832e22b4097819c832f59b41578a27027e065c0d6893b112623443f6871a835b289c09f8197319e10620cbc1970155039e07280e717b5067691b841f032e0e1c51382d1033a10d423584d10db648144bb88f104d225b4222419d915a0c8451382d1032e0e1c0c1966d08960f1c22c9782832f48dc0634189a49a5e1a0adc00523d505560a785811d1d053e078810b0b2e15fc73c410b8b36166434b40f191465de42ce8587225d03368088fd50416387202bc6c50e11014e2349317172100762a490e6800b062409f80f10e32014c1da83b30312126c02b95af003a48dc00283a90a321acc066810b058a5e740098007035a6902085c79d0a32126cc2b81ed18fe633c5e540cd8d661e74ac3849b0c4205540a78acd02b61824066883127ca1132078c3b300ae00140ac8053076a0ecc0c4849b00ae007491b80050752065c0ce813f0a3206d40788fc91f96042c70741b5876a0ecc0c480530752007424d94dd31de06d42eb832e836b0ecc1d494dd0312015c1da8005003a014c24d862105ce63bc1f8832f0c0e1c8c08f86b30ae506761da83a9076606240029237003a015c02981970d66126c09f86490aae1464d2086a9265d065e24d862102aa053c566815b019a01042de855682b716c49f6806d089a030433e932e819b04fc28c849b0c4204dc7e48f9f1f9616b475d80cd1f9903c609f851909363f42076c19d13d2269cade405380ae056c0cb80530686188400ac01500a1014e00e805701e2056c02981970c4203b20d5cf610356386a076c3d7065a03b46d58d9f1b26368c2ef81b480a70d0414b83f90a0603b413c86cd00a5065e02b800500b6001400e83cb09be065a0d5c1f91e69056e1a8801d0796137c002815b032f1924b4b415b80ae0d441a28357003a137c1eb8621065a38ac6cf8d931b4635d42f081b481e3007400283b3075203c41e584df0d16140c13c829734d63352078c01d0796137c002835134d651e202bc01d03120ecc1d483b5108a03c47ed805702b610bc9ee88fa82b70ed41d9884502b6067c00281370836211c7d885630aea187c1a78351052e407c8058ecd204a53a42f184711ff9056e00283b307520ed409b815b02aa053c56688450836402c7d88ecd0aea16c42de8ffd1fda03362f08470803b00741d98189076a129c24c96ee803b062409f9237000a0ecc1da95af0c420074a03849903de1acc06684670f3a3d547e88c450362688a066cc85178e304c23c84c9233a328200ec3b3000a03340cb8155076a062424c83a90c4256e400e86b31512109c9268014832f171c3ce40cd876a0ecc0c4800509320ea431095b9019a38940acc6b30f3903361d9800507521884adc83b503121264066801d069e0d4400a40f9a1be43bc2f08eda819b2204712805b8d66493200ec00500b600743548404803b001402d80cd07660ea452d83b5031204fc00e80f9055a0b3a07cc0050d52016a066c3b30d520bca02dc3b3076a062409f801d246e07bc02d80f92b5e033469c8bf104b6311a07cc3df35260fca066c189246e0ecc1da813f01f207bc06640f9868e06c462f40cd827e00740cb405b831204fc91b83b307520ed41e78c8f19e634b4627862103620aa4adc8f50803b007423a84631a590076647845f1911001600e815b25ce0074166800500af0ecc1764005876a0e4400e815b02aa053c0cf80cd00b65bec474889108ea053c0ad82af2e6e05ec00293e9281a5ab4293400587520014157819f029e0554b5689d30fc6666c03684df13a6474c3f187af0cb6015c2d38536819b137c1219553049a0df403693e880b7062409f401d831204fcae383b301f21e741da83a90766076c0bd821f246e016c0e980f9044a0fdc00e8c5305824f749de842f1081016e191831d000a06aa00ed23703a6076c1da83a90766062407c822507ee114c0bd801d29ba15bc62980cd06be0c8c19b869b0dd6016cb83401d83b60ed40e983b301f208941fb84df05460074d0f954d02b20d9c25b84bf334617c431e42258f3a01ec42284cf21f1087eab681d283b703f453a81d301f2646c26f818907660ed40ed87f30fe21264102c4390655076e20583cb0931074eae3819e81f3187c07c92e7033d03f646680fd03f2081c7ae40fd9c2e) (ReplayFast.packedGroup 6 0x6ab43d787e301ae05ecba184a8800700bcb13809f005e122c0558003006a0314157402f800600d404f845300920a941c884e9028e04ac157958f00a1000e02482a5016a02ac1e3819f005e0abc26b8233000602bc068844307a61414278839b063262c2068c09f058e034402482a5016a02ac01782af09ae08cc0ea40b5815e027c02482a5091a122c42282ed01c602d416340e380920a9404f848b072213a401782af09ae114c36f95cb09520124152809f09160e44274802f055e135c229850d12b223a2017c0df000602bc02482a507ae0f1c268819f2c4e246cb9982512c2e0e441e98369095a12c425480d709d208d41cd9529058d000e3ea82c70f86027c02482a500061fdc418802f0156123424582ed055207b43e6402f80920a9404f84530fda00bc2478391246e0f4c11a80d109de0b742ed402f87ae067c04f8049054a0bb4249816117260da2001c02f246e012415282c7013e2114247848b01561fb426883c709de114c1e9823500060da425d8128805f4dd441e84fb005d03460018368805f0b1c057809f00920a9401780ab091a0bb405ac2a903da41aa017c3d30722043c01782ae815f027c02482a5015e488c8dc83d3016a123c1c880eb07c619cc02482a5013e02d424680ab091e0f541c840b5815e027c02493dd2b6e02d41f1948106f102d605a8391015e01248dc83d301d60a9205ac049137202be024809f015e0a94ab183d309e20a9c22980e3016a1fdcb48848b01560f1c21088d5119e468406840e38092027c1528505054e123424780ab0722211441e87f7251d034602482a501560f1c26887ed23b206e408b82ae816b655ca93939f0a0a20f47d1868f108a147c1c9848b14d902beab183d3054e0f8c057809f08a6012415287fd01d610941c888d50916468405591d92c4e0aba057c049054a06bc0e1927307a5027e05780f7058e027c085837f01a200d41d6804901c60e4415282ed08ba558c282800506d2067c05a82af046e066c27095810c9a08a40778075023902d602482a509d25b8c090409f81c602bc068803501ee0b1c1d680b5013d042e07180af01a200d407b82c7075a0bb4282873130ae1d4c422986481ef012415280e3072213a40688035015e067c91b83d3046a03dc15784e102b903de0688035015e038c002836900920a941c8819f03ee1184119831b00920a9427484d507ae110428588e711d2236c1ba8891079204444a840eb88c20d240be40e3815e034401a819f00920ebc1db814300920a94057804d01a200d41db982d05d90346057812f009a012415280eb06d2135418d80d107a604349d99627111e5bf415740d1815e04bc0268369063613540458049054a13bc1b585210a3608e445680d126a64d7c15784c10396042411986df01c60f1446e88db0f8623044b59725066a20acc8c827d02a103ae09780af009a012415283b105da119402482a505da0aa41b58f9f2f721e3c08683d2815f02bc1c880492c9a0a92017c23300920a941e6802e815f012415284fb243a0abc26b80af006a056c8f380ab078e47643f6845b2f0625c40bd88d110b657e40dc827d016607642988316815f13ec90e82af04661b7c26b8049054a04dc8f380ab078e47643f6897112ea25dc468885d2bf202bc13e81412dce0f4c27896572516238c1b480d706324e72057c4fb243a0abc8f380ab23b225ac4698049054a02bc07584ef058d03ae02482a50ffa0f1c3f6845b2f065824211817b0d225c0a057c049054a1ff427d921d055e4b4c05583c70fda116c8da97832c120f4c0bd86910d3208c415180af024d03a6002872e805f00bc1b44085ad220b1a03dd71102120212024c049006a03a4097404981d60abc074804907a601ec055810f072103ae02483d301d20e44276807b307202aa074c07b015603ac07484f5033e4874157810b23b20dc44ba828710ba0da4b41805081d701241e9823500f602ac074803502160dc407582af2b9a006491a804d02820da408684f3099a0c6cb0f87ef078a1f0c46e40eb806a01ec05580c5a3b225d442e8a7300a1021e36d8050809346bc1b8810b235e0dc402482c700f602ac1c884eb010e638c08a82ae810f04bc01a4049a35e0124ab1803480930dc409780c5115a00d4b36804880f701ec0a3803501d20dc407b82af0dbe46bc1e987b907c61bac043839109da132c1eb8845027a0c9c23b91b305da1f8cbc3829305d5021e07480c509b20b1c0858371050e46bc07b83d3055e12e427980ea809307dc1f182af01d2051c05581830092021c09681a103664d4c1e941a181d23d52096c1471345021e23980aa809304b404382af028e02ac074847301120a8c0a380ab03061544794804900863f247c58ebb01c6528a096c147015611cc15781470156060c0fb83e301d23ca4707803d26263d540d9957707a5021e15781470156060c09b81f701d20b2c237808703ad03a60748391090a042c1b840e981d200d40458509108903a6284812d01d206841b840e981d20f4c22984cb0a12467430c83e2825b03a41e984cb0a12120442283712f120852074d3530a1210e4096407b82160e44265812f108a01ec07483d3233a085694083e28217042c0558147232a00d40028369029e0abc106c99700a1053e11f8070821713d428481f707ae11cc3f698cf055e137445683d30216))) (q (ReplayFast.packedGroup 6 0x68484a4057800609c411086e30a2a12bca00822702ae03bc02b809a842b086c9a9420fa48664f43ef420987724c12014c593005107ce2ca802883db164401441e38c2200a20ecc6a50051075e2c7802883ab163401441d38b3200a20e5c69b0051070e34c80288373162401441b78b0e00a20d0c5850051067e2c18028833b1604014419b8afe00a20ccc57d0051065e2bd8028832715e401441918aee00a20c3c59d005105a62cd802882c3165c014415d8f1a00a200bc4bd002d05560fb851880bb01740e94151800a3662066c05d03a622dc4aa83730eda1e843e4409588ea11ac22f8c7a80a711a40298b6c80b3016470e85870b263fdc9b88fe680b3387416580290b8216ac2db8791202203347fb8fe700b24d140169027012a218c45992990ede00043ec91d71f5a09543898f94829f1d4443b40138026212a0a3d32f2625050e2c58028827b0eec00283c0825f0664393412d863e136c27b84c081130224014412b8ef203160f18572816b02d4062412988f2281a078c0290a32126c06180f0813b02a404e801e824f08c453a813e824305cc0bb80af845602ba08ec229027e16ccd2040238046174c01440d580a2020405586dd01a9045e2f19740822b52a4419879482231b2c3198ab5003d043e03685ef035a15ca085c0290f7e3fb2078c19d2ca6395c2c190d881db285450b408d811a00a2075c5d101e200a2074c0f91dae177c76c40d98b9a03b4014c0291a92000c12580eb02160364600893b01d2000c370810f1656036cacb410f81d20364600810b2efe346a074c0e901b60e02074c0032c16210c69b810f01d2556c1228140821f000c37088432b2e042c06c8c0109ae2c1c6f08c568217000c421810b18ba000c370870d01ee03ac447919b00064894310814111b233f2085c24b000503deaad800281d704fc074c78701b603a4045829c81d3036caae841a81b7210c00140d9814600a46a440a3910a000a043c62b278d00a604380d9180200a40018cfd00a231742758209109202aa043c0a3010e014206cc0d90147028c01a40d9805201440ee8cfc81a31ad409f40a3814600a467e8cd3093a0142051c0032b5e132c6008005005233f427586df0146144466488e901a25f4c397828b0f3a036435a816881b30a2c2848bab09326a5427f8c5c805300a407180d8805300a401a970900a1036600180d901d2036c01484c72f12000ca038d5681d3036c276847b0051038e310800281b709a462e402999a6036c13480291802317427681f3078a000c09b827109961444473919b11a604fc9e299a90fee050423c98cd304234da014c26918ba141406d813709da038c0a08029014760e468f402989da1324be4978b09da5154b889701021234dc05180290b422dba071c003319a34dc13299be81b700d4aed8cd281b3263409f40c781b245e4063918081b30364405881722e103668bd880d22cd031e408916e814711dc05195db018d028e69b84fd2f9200a45d58d37238e08dc60080a3253e239c8cd945511d234dc8e38237180203463908d5c814734dc8e382371802132436486cd09fa5f24014831f01462d7423a850f11d21b7c06d8526818b2bcc0738be8816b099cb6b40af81fa04fa04fc4631a11021e276813714e230040018271027e1b6c4f68cc9352a06443f187650281021637581b30d3a11cc399407fb3ea155a018c31f006101c631486932411013626c820e8093558c8dc402f80ba22cc0e9400380920a94001837100fe0f4c0d884f1046a01c40178459078e13ec268808511b610cc18c82c7009a6322042c02f12d6021c902407f80060dc40178071115a0552038c085072201fc03883d280ff00bc02482a500061d1c1b840718722065c0178049054a000c1b880d907c500be055802f00060dc402482a508ce01c4001837100920a940d781b12b660f4a038c147006a0124152807107a613e4a32956314a2588c16382ed05523e7c4bd8f9c80e3051c01a807f07c613ec038809f0fee053c15786df14a20bb405a91a1015e12a441640b58c56000c1b8888b030e241415140af828e00d400284fb14a20bb40a782af09b2012415291a12fa647c48d98297058e26e44058ee70d0d01c626b8070813f0124152800306e213c40a380352ada18ac157809f0d221a941518051132e0da4057889d04b204242b282aa815f051c01a80052ada0abc36f84d91122468405797d3251620b405a80c4813f051c01a800306e255b415786df00920a9427884d92c126ab43f1817b013e22448d0928b105a02bc05a840b0952031627d84d9000a3664a01829707de000205ac7af01ae012415284f1046a0f14b8f885106620da2057c147006a1b7c8d0882d11224a2c02482a509e208d4acd83c510a20cc40748368813f1364001837100920a9444588d512be084c211842510460f1416b840709120bb203fc0030092198403f81ef06d901fe0a3807e805f000c1b88049054a0e4422f96ef015600bc1f18147006a0e4402482a500060dc422f84e9015e0abc36f809f23a64f343d780d7082e12a2057c147006a28a40a3803503260f4c1c884cb00060dc402482a533c21fd447486bb234212a4c7f409f8092000c24c402f8156051c1c8800306e200bc11f80f4805f02ac1c88049054a000c1b881b708be13a415786df0d3a12648e98a39279a) (q (ReplayFast.packedGroup 6 0x188438282991f7e21ec0448e0c842b0c1c17a830b0ea21e4c10a884504ba17d410d4215842a0c1c0958fb8842b085418387051f8d08563a983071f120bd418587510e9a1d3c3c9873705960854160c201218e41948618e49213200b40cc90a7056f3c2410785f521890ad6723819921490ab689881991d0d0a3e70a81991fdd04ae3a8874d0e9e1e4c38c860d000601440f18035000a0a3c0a185df03ae06446d58ff5055a0c2c7488ea30e02059429e812a855b000c0f180350bbe06447fa82ad2d1e50ca156cdab03ae050c002860d1d223a8c51b870103d20592147c79300a2078c3a88035000a3ed2141c1d71c3508d6b478140838f071c0c8819f1cdd071e88381d71cf5053612d87050451037e3719553000a336c02887bd0f663efa002c1c7029a071c28988e923420a3c06f8005130201420e3c0df051e071c6a9420d9bf206746fa417d9e5e3ccc0b48df282bf05f40af81d703aa397a0bed0db1cb607cc87641579c1e055c7e6415f9cae05a486e415783ae3f220a6c4790559037e0a680df246e00140d3414d855a6a540e38005029a0834665414d81be071c330808081bf0ab406f847302fa0ad40ab81b30dd6000c34e87330fee1ff433b8a250a0221043e181c70fda13341568473046a000c141805125221b6c4b58973029a231c462815d19260eb467c84f306364c1c46d833b0212128c06b8621060a057a0abc47902ad0ad60be956d055a071c00282b5352a32ba15ac17d055a071c0028473199613148ce417d847e05f40e3923718a90ace6d38d9f0052091208bc11722663a240cc9112855f13f4921962125f50ab60019591027d0aae15582ad034206e474842ad9cf6061c89d42ab9d32458c0db91428553571c00142a79c463fb4152c1991ff90a8e751914b0332449214ec2951d2239bc0f68e98852b0a5488d818722410a560f9802922c50a461488e7b1d22064c73742918522446c0db9106852300a40cc913a84433e34c3d80391cd1045e08b9109033e39c208bc1d7044103e60dc8e1481d303e408b80e8851f038c143d40700050a0e0e3800501b909f62d1864900fe15ca13cc835098108961128e1484ef454c89899b51efd09ce70b81a11c2509b6136911f22aa075c74b426d84da445c0e98e7284db050c0148e8c848b38641228e1684cf11f426c83cb32f21e748fe82f12d2909967f6900b03223ff2131cfed203e07548054215842a426485a81d71c9109867618ebd03da3b1212fc99b277e5a5212dc25b04be3f8c0c88ff284bf07540ce8fdc8427072c044821284bb428c85981991ca9096e7f78fdf032e400212cce8d033244da12ac073025503be72481992131026e077809b032e07b48534251b1ae624a126c0891c45092e7e58fcd033e383a04fc053013e321422c8c7c813f4c5c04f42479d3a07b4739424583da3842121ce971d3a068474042419c26064c708401980320502113d115226a06647454225a00207cc7ef42219cfa0644744421b873a5e7c1634215842a074c0a18e42842b391c014909684033e2413682010f3a0b2c18582f50436088411281b7005242c410a9061212a1d3c3b8950d2d1a3b4485695050e461edc855871f0e8a0a143d096d5114e1fe449f4225843638c47228e53006e20347218e510ea25434b4695051bce393c39182250f6e3932112c77300ca09b43a282850f42229c45999d90ff20ad2110c21b03863e24d1882211c62391472680650ee6064c721950d1bce675c14242218eee06dc01493272129086e10d8e47036e429210dc19b03a6391210ad0af101a42c2100c79d0ef23e24165830b05ea080471893711c86050c01c874b1c8e17dc6f587950e9a1d3c7268e51041e17d4727420f84da1db402e87a1116a22f43f3948e8403080401493710ef2541484f880d214207643bc87950e3a541409f848f090e2024b478844840300a49b890a2838f582c001401d88760074872866921e90076332801c8383383c7e782011ea9054e34e815283771b8c00c959502810606d3c832e81d703ac32380d882d7173c1144157898e467205dc523027901f602b80031086089c030d55f0005015e10a814b0382015c001821b044e088422981f700fa055c6d48f33201a3d7c05d81c3182e018462840bb8dc26484a03406182d65df447688eb1f7a22fc42d813d05c60b841b58061038e01840b58883110e21f445d8dd9103e107415b4057829602ec02b81810082000c10d822704421b8410f898d081a1c2c0a088c3155204ba0c0c041000601b4ac880be80af02ec0a580570006089c0e08229037601b4a0b8dd50302032c30341c182961e720ddc0bb0296000c10d82272b2208a422780010282089412185f70376199c0f68f56837701b405f8025089e00049218f5d1df23e9c1078ec303760704064826f10a60032114c2291fe640340c98fe28177052c3ce8003044e088411982410442000c0a5822704661e74122900d1fc6050c05d9000848b0884001814b044e08cc3ce80bb0487090c0ea81ed1ffd090e7f081611fbd02ee0fb8221044e198405d800304361c0cc9040bb9b12367c6d480bb1b4d090680b8fed03da407a119c04100fd08c6c819746845308a40d081ed1fb908a67f881971fc1089680686671ebd052e0a58002843f1b84a1a415782ba306a077d09b2152064c860409ba132) (ReplayFast.packedGroup 6 0x10402340a9800a02a40234201830e42a20ffc21704a1073e30e8088838f60a49454185802200d2095c1870052448a094c2471d2d045e07f81850f290406243807c81ff1e7400691fc81df36a40c38da681c31e1c00140cd9efa199c8a74047808e059a04fc865001a1e7201cc069007102660d881d92c19025e0468e0c812b1b8435986490c6a191ccb4408ba486097a032c1551f65017e04a809e80b3071c15640398dc202f4ba286a9156d00b600281668023078c028400d80221e4c00680590ea61d443a6874f059600b4892917f20b600e4a8088a71166017c79085f705460c24868405fa1a20b2c18482f1054642242fa805d22f900b6008800d00b21d4c3a8874f0f261c64165802d0116025c0668f89013242cc12e88a700be0bdc459929920d6169403290d6819b025c00680590022000c38c87930e9e1d443a9802d01161d44787825d08220b6c76a409780b21d4401690a281170b2c2fb85f5012e0bdc92190a30bde3e246e280991caa00e4457802910ce432c92399f71eda022cd38409785965e7c851906b019a434c3b6805d012e0ac49df84151e45033645a924b01333e24ced90d4805b0044006805901de1d4c3a8874f0f260b2c18482f1005a39cc894907720a200aca8088a711664a6404c912b00ca442c2fb85f5277e025c89340658e321c749b0935d051100b63a787530ea200b416b82d101c238bc74080392a02019406640e1854a000a066c8a711664a642d2936105123aac20786612e8d00b63a787530ea217dc2fa80ff005a00a481585f70e9e1d4c38c80e1019a3ec2070cf1d1e0a491c07040cd80ba03347cd40ff9be20b3c71f40e1819a025c7d840cd916a492ca80902e812f1db402e94c91dd100463c9800d00b203bc3a987510e9a1d3c39b82cb21fe413487090fb0072424c18482f11cca41cc0cc90e90bee17d4788820f21f9003609580590e9a457c001875100b21d3c3a9812b1f1a03bc3c98737059600446e490f121b6089c846803906120bc41608e5b20da4ccc7b982011e7e025c45388b3001a43cc33d9747042a640a04bc0051b920a1494a8ed9065a010c0818ddb33fa040437191f90bb2593a008c75100b21d3c3a9812b1f1a1cdc16590bf000a0c24178822100220a14a8092951dbe0cb43c5810280231d4c0958751044201643c982cb114e22bc45988671d1a09b412c907f266602647c0916134e207fc932813f0022001c039827101fe277a02cc12b000601643828097000a3ee204bc7530256000c02c87050f2603bc3a8874f059603342ac80e10252045c45388b3012e086c17882b482531d3c3a8812b01de000c02c87050ea63e341658309039e229c4598128839f0b7484b412985ee0c2406685590006016438280ef02561d443c982cb05bd038606685590f261d4409580ef000601643828226819b04ac077800300b21c147e6875100060164382875302563e3438088430f2603bc3a782cb1fbe401c6d18fef00724ccc12a95011eb63bdc457886701c204fc0ff8e1505ee0332070c1f70d5e09c4a1991f91c2a6ac40138ec0819b4ccca19806d0d5e28f49d284090b650166001874f0e9a1e4c077812b0ea20b2c170805906120bdc0708129039e3ed47ce81931f6e489c2fa80cd1f81073e40d90ce82531e4c3a7874d0ea21d4c077800305c2016407082f706121cdc1658f892186431c84c90650072540445388b3253204a485385f7056d04a638c871d00ca4d8414485a5081e198440490c881db0b1c42040e18612423c31081c3046901663c980ef0ea20b1400182e10c421c0c421879301de1d443a6871900b236ac14885f5048208bc09f80e11c0e022407681290fde073a120c683334901663c9874f0e9a1d443a980ef00060b841578703048217dc2fa85ef05c60b2c02c82c305b2033416942e385e2490c1638d99269e210216ccef3005237a2169c2d91c150b0e1658fbb1df20bc40668fa6855f18843818843058609042fb85f50bde3eec17883bf278a14746d3934f055e1a02161c2e30052206c16582c31f8617dc2fa82f105a63a940668e3c85c7188438181d90386206c09f81410586375c341822e85c34b9c00142db8bca0142160d0db21d600a472d4227a11a436c871830905b5086e10d8e36812f0b04032892d26c2025c20782272e8e19fc70281991ef50b7e846909720c642940c98065125a4d8485a80971ed6103c85e867f2e8d0ad615a909684b3096488b42dd80724234a8090ba822f3e3411081172a02436c87182db8332396a163c4ad2ae10a9616382a512910b461688ea885b300a47d042d7a0f6066471f42418482385c4a481991fe109061208029036e3f72169cf0d1e363c4c18480291bdd0b167e78e0f00523f2202cc05920210b0e16282c285a344a40cc914c859f39947538ea91ce638bc02e803913b50b3610e932f29a10b1e16381b70052442a163ce81032639ca162c2c51ce2064c73e42c5836e00a488442c3a23a44f40cc8e928513019414442c18582443473481b722010b061608029033244b2160ce7503263a0a156c2ad2221086e83a819920f103be183812b01de3ee210ac5fb0c7108060fc801a81df000c3c987510ea60c2c18382150bee03bc382825c81df080407790a6842b1d4c1838f8905ea0c2c3a8874d0e9e1e4c39b82cb042a123c00182c1027e)))) (q (q (ReplayFast.packedGroup 6 0x2ec09a4121815e09a4c5b8120824f430472481b9214d044674a9165037244fa043c08703b61fbc11c84bd0966552c5ec933080fb08840a6824f00f903beaa6855d024d02ee92e972481274cbc949407d80fa023e158824480fb03c415a824480a703c4117822880273664009983d0043023c07893c68027004c11080290042093c92183108043023c6cc824101e26482009cd990052023c1ac835b051a0a2c12980530bde0904010801307420442009c22101e2093c9218573015e28dc009863f090e18b4404809280a71d6452a402981c61ef4014879d00fa03c405d816b0bee0d5c3ce824504c2066c09c803480531e7403e80f10176014c84d90c10052392a05dc0bb040e01f4078924d01de1ef4aa680af024e1d5c15b851f09be56241028492856f4f9caa840efaa9a049c3ce945d068a0d5415b80ef1ad10adea0880072a9a02bc09382b7010e048215bc42b26f902ee03e80f104d20adcaa681270176081c03e82b701e2553409393e70eae49348d787bd14ca147c26f8492856f1e74078885502d5081e03e80f1027e081c15d80e304e7022401a4207840e0adc03e808f01e25534a08800b000e02bc11c8273057f17dc341930e85771e741224207827e01f43ce80f1040d0ade09f807d0f3a03c415b82079c32403410382b12a9a3cca15bc13f00fa1e74078827301c600d42f780891ad20914010954d282218ec113932f015d01f6071808f056e01f436682bb28d6090215dc55d0f3a03c4114407d856e694c07880c300fa5f5c0479698856f030c03e855d0f3a03c4116962b00da08a215ac18703e60972158d00d00523f8a157c273201a198c7f9427384e6061c0dc8ff08527011ca08422fa8d608820c8c157156d050e0a1819083db049c183879c8327043c0c980b9015a01fc32982170121066e7798ef903da3bea087c2870326066c05c80a102b218ac14f821704d6499c11e8783021d066e0ac862b053e085cad041938326066a0ffc7790441066e0ac827d02ae0a1c3158ab32d320a7c0ff80be8327056413e82871566526a0a1c14302c208ba0a1c1930336050c8824193a21e064c897422f832206840f6910084070a4c00683128123089c117862b02b2080cbbd826b0122076a156c62b053d0a9611080ff148d021e0ab808682430b540fa8121043d06460c8910d2206067488c4191832244b40cb9150832306440ea913884fb038c02f400384fa000a010c021000500e601c800281bf037c001414d829a000a04ac095000508ce1198002837706ec001421f843e000a14fd451000503460688002821f043c00142898a56000a025c04b000501fe03f800283b7076c00141bf837e000a0d6c1ad00050a163b2800280b7016c00142198432000a13dca25000507860f0800284eb0a7c00142718ece000a136d3a10005097e4a4800284bb251400142498492000a12cd363000509461ec8002848f5d940014235ad72000a117d68f0005089e8d1800283cf66f400141cfab2e000a0e0c7c1000506d6938800282bf1ad400141598d5e000a0abc6e10005055630e800282671c3c00140fb8e16000a079c709000503c63828002811f1c0c00140798e02000a03ac6ff0005017e4c6800280a7014c84c81f31c91014e0c381ed1c8500c60e99162803b1acc0014017802e000c27186e312064b7a00bc0032b5e48d404780a30062005c15f8053092201ac03a807900be138c0998237027e007432486b301e203ec079401d8282055400e405f8006138c37185150006005c02f807900ea18ac0da405f800606540f340318006138c3718515046e138c50f8505002e0aec1d282b9063e22c4b0789ab04ea3e8a00bd235027e000c91a8017014612542d9805f0062138c0998237143e07041ca81ef1dda35bc91e4155ac1e287a07dc0891c1d017e001805f2b5e48d409f8031002e028c09985b3092a00dc07981cf1c1d03ce00181ef028212542d98705085a3de202fc0030d6648d400b80a3092a16cc02f803109c60c7c164815680cf1c34001405f80060e940ac8003014648d400b83a500a6124401884e30dc61acc90b815e8063000cad792350062017c35980c280bf000c01886b300060e944eb95af246a0c7ccee8505073100c600b80a3246a16cc001803113ae56bc91a801700be48b46cb99dc8063005c018805f8006028cad7923509c60c7c0998237074a1244061989b30ba297c30e806700da62043048141071a1304c8c801c80a7017c029408f8006138cada40378d52000a00bc00309c61b8c28a98b70006005c07d9190802f000cad79235027e028c24d8237063e13f4271925b02661b8c96f80f3044e0d5c1a78017141605bc50683fd10d60e8c0478003063e13f41d186e30e1620c401b408f80061acc32586490f3a1d84181403780060c7c27e83a30dc6028c91a813f02aa126c207832d046e1c242f8838b0c7a1cdc01b80011f3e09ec7c540379c5238cc72c8e631cba00dc72b40178006028c0aa95af246a126c27e84e30dc6113422383d10a8a023c28e8017018620c49884017800607043548016811f000c27186e325be028c0aa95af246a126c047838f00e659040e086b30e0a192407842278006138c37192df01e608dc18f84fd07360e6400785ff089a20c431c870a84431e740068794843700147e3420fa3f2001ca164047800a) (q (ReplayFast.packedGroup 6 0x1f6496891fa804f00646d58e6f1d321d442ab8157000e47e492780370bde03ca00ccdab003239bc0138e9102c23a1c0418ea1010f17bc9314083804e205c748407d8bde18f2013c0270cfa1924017c1ab01a1009e3c492431c7636ac92686491c5a02dc6fd81570c8e18d4a848ea10da237b46e685fb114e00bc74f40199b5605a403e8019011a009c0419243249a19240ab86470c6a077c7a481f902d2061c2ac8dab20fa3e348ae82772a1237343bf8f15114e456c45995148107006433e86490355009e03e801902d2061c8a98dab0bde18f4485401982d2061c3c480d10552454c043924310de42042fb85f51e3204fc92691690032414ca8a88b51176492c01588670106009c19681031dc5021e0c3816901a2454c6d5807f82ae67a203ec789052a05a488880f12249016679a81ab00fa00747b081fb1fa601647df407d9ec207f4807400380da0104001405b841a37da02cc00526a9014e0298e7f03423a6a029c1b7030e4512022c1b9033a37da014c029024d010e0ab92b8805b1dd41104029805206dc10040299c8a06847254023848a023c0f981871fc10086094812b22ce07cc88f400f801e451c88581f31d01003e0078197037239ca00ac237096612fcb5e83612975003e74e8199224500360788005001e05940b1860900da00ec00180150f3a003408a4003a852000a00ac0f1001e1824002816500da181c0b180cf0076007ca398009002a0414010813f02b2088c059821d0ae605e4c9788c90e3212bcaac402181e200140b281630076182403681f701824fb407682ff051602ac23980f1004500560788005001e18240b2806d0c0e058c067803b003e4fb40ca8042801f03c408f8119024a048c0078021005a057c00a825b01e204fc09b804700fe00a4082823f2bfe078406f804301ea02ac3fb808518a900a609f80f1000a059c02980c0802b03c400a8025808e50b200ac02101fe010c110877b0f3a0464092800f005a03c430186cb024601e40028009004a063c00a80d702920414014804500a20c34229848901ba14e47c340258f3a046401680f102be460c091800900b2052404e802504421c943ce800d006e0cbc0f74053a60a03c400480530466016c039d019200606747fa405b80b6014400281c9031e1b7496b8cdb19562b44d4a9a6301ba122404a405381e2096a016c079000a00b46cc9508805b008400780790d9a01cc016404380f2652428a402d80f21b340f48255023e19d40918119000a002400f815f041204fc997802d019601140d5833f012e082a016c0f1008e002400a40218c92003c07880090042052400a4025827e034c6998051015611cc07440218232047c0168043003e0654082400f8232047c03c80f100120544010801f001e009402981732a12057c004800501e2192406c8d3300fa541c163809e80fb03c406c82210e32045c06d85b30495014e00480f1023e0094010800f0232007c0a88079000a014c02d80730c060364365879d207a05e41458301096a056c08e40738c5e5422029c62f031652aa012c00502920d8c02d801480430014005865e801f047c0a88123023201e407880050012003c00f81772a12008401280ff0f3a50b4014828b01d900a68fd865c804b06bcb9980f10d22001400480d900b601fc323957502be07bc055813f02fa035404b818307b62f3a010c00502920d8ca65805b04b5002600480f100f20084012941100e60014a35822f1b3266d406c80690052176400f817502de014c03e85d9000a36642ff85d502c60d2c1ae827880fb0084039822f004a504400480f128d666d406c8079000a366401485d90f4a1b2c304800f152d00a610e86d10cf205dc0144073804a5044010800901e20614a68807326660892039c02500420024a68941101e208bc06c4025804200240788025052651ac11799b504b500960108009004a51accda4025801203c4010818500e6157401240739fde057c70a828f03723f7c800805b0c8e5aa4110877b1f1a00dc803832d0ec63e943a49745081e5b52029ca090f7900a6a10811b02d9008e7e68fd103aa3f22010c00901e20084014855d052606140118f5a8053008400480f1004b51ac110825a80470a3c70a8fdf0c923cbc0fc80d0804351ac3de800902be00840c28221001201e40788023046e14b42718515004a4f9c1ad8357042a014c921824f0a8241bc01440538ade4e8c1124029873a0dbc1888b0c804700840c28221001201e40788da3004a69e401187b70eae1d54112900701864fb41828001101e3f32012c0730189008e0c29a790f6e1d5c1128a6300690086004807901e200146cc802300420592011c11f0189008601b824e8013036c1178008802705dc15f40098046004c09f82a900120b8401482cb0bee17d43de832d03360094010829f056600f44e2402582ae1b3431599eb0282072c12e8fa7202240340f9805d048a22d44e2924b004a00fc0418f8e8047002411440138012008c02980090046004c2b8856f00f9004e043800900460aa42fa85ef0bee00a43de946b002615cc3f783a506ae0d443358ab5091a0e5caa58090810f00240118029021e028404340238046050c143806d010f51ac2b9400985c2038c2ae954d015e1d5ca0882e100521ef4a3595890f6e4fac0439411000e00242ae954d015e03bccd284130242) (ReplayFast.packedGroup 6 0x7a001c01d055a153c0ab863130f20fba000c27b055201a40008003043601e4002809d0476006400640058006086c15480790002038c11e81190bb2006430340038002001407181650c020aa40ab800d039d00061548001005a038c974800d00cd0006071825b0552005400d82a90c9209f409f8003000200dc00980068037038c1494001a49a0aa43238649003609f4002803700060c4418b8025248655d41368363092a22e40004003855200dc00d821b0006036c91b8000804b0aa401b924d0c9209f409f801b01c600141888317000e490c0c780430306698c244847f0092000200dc0e30049003e01f8033001e07dc00d9a571f8d006e0fb80450066086c00d800f005600f44e2810a805700ac7b340458436003c7b38045007e07dc061830b005500fe007803f027d0116007805700ea3f1a019c00f007e04fc10d800f00363d9c099826504c601b499693a500573f6c0fd8f3a8037086c12c8061001e5aec0208f6702be030c40c864900ba023409f942d249a05040298059036607241d88298801f006c0af802b0036057c09f800f203e07fc153400f8036096401086910f1200cc0078d73114900ce0f9825e8057192409f802184fe3d9a00dc2591ece0114010807300363a5c8b3802b22ce06e48a08ddd010e031a015ce97037245046ee82a90bee1e0c03f8f1d027e493492185730bea4154841916d00561da41b98032803701cc0228f670036090c0c381b7228d006e03b802100fe021c926924300fa0b9404081871c5e3aa400d8dfc810345e482c801b1e9901de6b981871bc501ce0ec82a904e63a5a022c045055201dc152814100e603fc8b84077808a0aa47b38665054a0502022c2a903fe0a940a080ff00890156070813e806709bc02a81bb02826ac477281390192044c0198875037a516a039c6690cc63e0a032c0413015016e03b82be80a70184000c0650002014c04b801502be04fc324808100b601cc05581831e663cb40ce8f2e80e711fc04a405b83de020c02d40658002014c04b80150152057c09f97332ada023ca08807301ba0724b8a9a6280a7057c0008097028200bc166804133ba0614805944f02e100060ab80970c6a038c07881411b72014c36882cd008201942da85f10462000204dc62f053d025e114825b01e2042a037c4d92b66519403797808123030c034c0150551018e29180fa80af085c01f40539c46407c0dc8ffc807f052c01f81932486113c029827d02be0614036941700024f1402b8fff1eba3e9c2fb841d10e633c202bc19304fa070c0a040538202113201fc03f01fe09f40af8052807f057c13e803f00a71a340978140807f00fc0af814d1446155c0af95a10eb65d1c080879e808b03348a0403f82be018201dc0ff005a20e2014c1550381008e0ab815f03ce00260af80630076123402b879d0046055c0af82a90346017c031803b091a015c240822b0012087c31581410d9a1e742ab87192e8e090415780528013646c0ab82a901f61e74004803f0cb2668414f83f52dea0f0c6cc8087005100fe31582d504d2215409e80288077055c0af82a901f6002403181a3236208b4034800b015a0104b4c803f053600ec3ce80450c5a5bdcd2283f107865db404d832f10aa21b2034c15f2362068c116806902ae03ec004821f0c5618b4317801f0122196c3f983f1062a0cbc2f3886c81231b3436592630311018e0af82a902ae03ec00481a309b2122c8d8822d00d2024405f821f0cda18ac31781f500c64652048c48b09b2057c15481a3001602b401f803b008a5bdca3c886d321661a2047c0df0281023601b819080a7014c088402f811a00bc0cf81691fe502367f780f92001020e0c68d3f0362319a03ac0050612030a032c8611ecd017602089c080b73d647af819d1eb5012e061806d2866490c140404785de1f4cc6340458c5600dc0ab9699156602fa021c05b00863d140cf8f468087016c02281691e8500c61e592432c420af2013c0f11c45005600e802701e2057c00a80c3027e06141398e14805f38640ce8e12804f007400a815f027e030c711808d338d00560af801d0436005401780e3000a05940b1806d0e81005600e879d01c6096c002801d01c6086c004815f008e009c3238649249a055c31a8557002a1b440678031027e036c24d8064806355b4aba8104805f1804006402781c600140d2401980da28b4a0b4013826e08fc06f95ff2e6603d406e40078026001c70d819f2005004e0098ff4800f004c00c8007055603c48bb81b92295001e0038013052203c41514007800e009ca8680e3249a053c98281ed06c600d40738050800f057c32487511b5616d4005800701a206ac0a28043006e07c49978431020d009ea868ec68033004c00c82ab1d2239ec07180ff204608d43318140803303c47514013803207fc2a1829d004e36ac00985ef0c7200ba009c07500ee03440ef81f70025009e00c802705063a1a013c01903ae400a00cc0191b56009c2f78031035a36ac043924d0bee17d4921820f016e01f40254031803207fc89040279fca009c00c8dab006206b46d5820f02ae455c36881d30c6a458a018d24d004e00642fe85fb0062490c1079157016e074c8b186470c92012e82b8f1f22e642148ba8f4b00ba46ac6e640318bf617f40138019006e012c018915680971d44a1682fd0096))) (q (ReplayFast.packedGroup 6 0x1e0158001800204fa001c003000a31540008007005604fa003c003178a000c0288077112222644748977337e312c041977d186e306c3ea98eb0389001602a800180160074000800728ca08e400580050112055c00695090012009c01740098002001c27c809e800f002c01b8009000e001400081f703de036c010400b801e055c005400f8002001caff800903ee003c00280fd012a3664008807500e604c409640118006000400395ff034e003e00094650472055c170950f001b055c00084f9001207dc365862b1491002600084f5000e001400489cb08fa46541c08a7501e2007401b8267006203aa004c15700020024005801d002a120c0448005015611cc707400b800e0014000806314e900260ab80010016120c00a80f302aa00140008483002a0022005c007000a29d400e8089015611cc720400983b2022470b4007800e036c00040078002055c003823928ca06fc2f98066800f094400381f7001203dc0a3800e8013028c00040078012094400386490076000426c801509125f9404b808b002500261288037000f02240ec8e97000b00140aa81c1000b000400481f70122001c00280db0432024c00f40098002001c0fb8091061200240fb808c80130024123400783ee0004046800701b6091c01d8009ae8e511c012400783ee0014046809301220004241804b273207dc048806b05ee014c0208096800b001c000946503ee00a405980410016024427c929d0142001423995b304720ec402c830900a21ef40ab809700b603a2003c1f70052024400095b30072120ca3280b30082020401684f92bc2012c257809701fe0bdc2244005800213e4ad99465047207dc0ab800709b200248cb848905f60fac006806f007218acb3a8004801b055c026803d0035002600084f9253a56cc0fb8015001a01f4036804d00d1001e0ab81f7000e00540f38090800f0004a3288ad019656cc0fb8007003a070405885b9262609d4016809b2a9660ec1ed848334c602b40e840078002519445680cb2b6607dc01c83db015a01e2000c02903ee0024008808903b2001c283809f0002312404b9417089e5c92008c08903b2055c0fb803e800f0044003400980063154028800300122f1423c80610db630b400c80ab002e1fb429c89d28033000c0048bc500c230b427186db08f206a400c8bf509d216a48c287e311ce23ac14288d3111a216c043869d00e202941458c1a8033000c0048bc52e4606a40308c2d09c61b6c11b84790796144c47491a1301e1f8c20595d10a021bba003c0071c45002611f81f70052076404480510092002400c80111dba02ec74140198012014402480290112076411f81f700c900260288049005207dc0ab823f001203c402340098022022411f81f71c2a02ec03c40079c2a03c470b4003806a000c09f80e100562ff40048087000e038400480870dd600ac5fe84cb003207945fa4019805603845fe84cb278a1fdc9128009010e1bac2768019038600cccba883712ca239c0d7815d233601ec5e74033805603845fe8477179e62dc5ed806100a100663ea82a1005603845fe84cb278a002404381550032114c23b846d179e02ac05c82b904060fa40c0401982aa0384004808700562ff4276815f32ea239c8cd97110212181ca39860934f20062004c02b01c22ff4143805102aa1b6c00489ed0155000e01a80030066010c0fb82570492036c123821904e22f940ec800f009e19fc0398f1c8067010c0fb8257006606cc12480db048e06d45f28f670fee1f0c3e581ef0872021405484a1087e02ac5ed87f3052e51c2021cbfd08f2010cd498086808707dc13881d90112055c01fc037013a385a001c0a30006023cd4a869d036600fc021889f111a216c05a8c93008a4aa433b80b7042218a409d801d02f61f8c3138288808b014436d95ef240a332cbd180aa808700fcd4a970100ba34c467c8043199657bc028403fb52a25ac8cd970128aa017469884a519f2010c665805700a1000e11b803700a21b6c001817b035202ac4f6856b007e34c2001c237006e01144b8888d000600fc04480990ced011611387e300a21b6c3309205105602ac261804480f30044766807f1d8100d60148035027e014403c889912ee4764011c023015500d6044801100a2012401a407f827e02240ec80f100cb3b0c70b807f34a900662b485d900310006000806481270004049408d80020232025c001009500d60e380348177000452e4011802200d205bc213006900e60008038816b054c01a40b380026772057c1e3006902260448034815b000405a40a9839a00d2053c17f0069029642b803481430004c1f409d80022ada04ac00103d5021e00081408107077401a40818002694a03fc001356101f6000944480f35dfc01a4077afd600d203acbad006901ce00093fc80db00041a9406980022d52030d70900690176bdd803480b3000492c405792de00d2029c0010179013e08680348093039401a4007806a001c5f24043846e010a023c001006a04fc0338ecd02aa29741264045800208dc02780370352000c3224043a38e005a01ac001006900660ab8018807f055c1bb4033811e302a016c037055900ae00080a6804b113c04b401f8906011a00dc4f5136100661358389053d004e0af81ef003a003a006c00102ae18ac28b400789965eaa002c0b1014a) (q (ReplayFast.packedGroup 1 0x143fb88410bf2017a002c0010046000c028935f02124d4c0d7800500921b74053860d038202ba002c005000e00245fe8dc317e9002600091af0005) (ReplayFast.packedGroup 0 0xc000850726be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40930 : (runProg 6 (evenMask 217) (s40930,get4 s40930 0) p40930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3038 127),(R (R Z7462 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z574,Z4198,Z574,Z574⟩,⟨Z1353,(R (R Z5153 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u103 Z2022 103),Z6766,(R u103 Z2022 103),(R u103 Z2022 103)⟩⟩,⟨⟨Z147,Z3422,Z7613,Z147⟩,⟨Z904,(R (R Z4455 u56 56) u120 120),Z904,Z904⟩,⟨Z1442,Z5347,Z1442,Z1442⟩,⟨Z2229,(R Z6855 u64 64),Z2229,Z2229⟩⟩,⟨⟨(R Z296 u102 102),Z3642,Z7733,(R Z296 u102 102)⟩,⟨Z1030,Z4771,Z1030,Z1030⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2473,(R (R Z7080 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z470,Z3976,(R Z7852 u64 64),Z470⟩,⟨Z1177,Z4966,Z1177,Z1177⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R Z7376 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u60 Z3075 60) u64 64),(R (R Z7480 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z605,Z4266,Z605,Z605⟩,⟨Z1382,Z5210,Z1382,Z1382⟩,⟨(R u103 Z2065 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z175,Z3464,(R Z7650 u24 24),Z175⟩,⟨Z932,Z4534,Z932,Z932⟩,⟨(R u29 Z1471 29),(R (R Z5404 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2260,Z6875,Z2260,Z2260⟩⟩,⟨⟨Z334,Z3719,Z7754,Z334⟩,⟨(R u93 Z1076 93),Z4813,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1647,(R Z5619 u102 102),Z1647,Z1647⟩,⟨(R u113 Z2510 113),(R Z7166 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4033 u56 56) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨Z1845,(R (R Z6314 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7506 u24 24),(R u65 Z65 65)⟩,⟨(R Z692 u16 16),Z4346,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨(R u106 Z2173 106),(R Z6818 u24 24),(R u106 Z2173 106),(R u106 Z2173 106)⟩⟩,⟨⟨Z191,Z3527,(R Z7667 u24 24),Z191⟩,⟨Z983,(R (R (R Z4607 u56 56) u102 102) u120 120),Z983,Z983⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5450 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2303 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,(R Z7781 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1122,(R (R Z4855 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5698 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z7254,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z530,Z4078,Z530,Z530⟩,⟨(R Z1252 u120 120),(R Z5064 u102 102),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1861,Z6406,Z1861,Z1861⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3341,(R Z7569 u24 24),(R u1 Z102 1)⟩,⟨Z750,(R (R Z4405 u56 56) u120 120),Z750,Z750⟩,⟨(R u60 Z1420 60),(R Z5280 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z6834,Z2189,Z2189⟩⟩,⟨⟨Z259,Z3594,(R Z7696 u64 64),Z259⟩,⟨(R Z1014 u24 24),Z4739,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1532 93),(R Z5512 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7015 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z402,Z3860,(R Z7817 u64 64),Z402⟩,⟨Z1143,Z4931,Z1143,Z1143⟩,⟨Z1789,(R Z5802 u102 102),Z1789,Z1789⟩,⟨Z2574,(R (R Z7302 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,⟨(R Z2942 u125 125),(R (R Z7446 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3049 u124 124),(R (R Z7466 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z581,Z4211,Z581,Z581⟩,⟨Z1357,Z5178,Z1357,Z1357⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6779 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩⟩,⟨⟨Z159,Z3432,(R Z7626 u64 64),Z159⟩,⟨Z908,(R Z4479 u102 102),Z908,Z908⟩,⟨Z1450,(R Z5354 u102 102),Z1450,Z1450⟩,⟨(R Z2237 u111 111),Z6860,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z300,Z3649,Z7738,Z300⟩,⟨Z1034,(R Z4775 u102 102),Z1034,Z1034⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7111 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z483 u42 42),Z3989,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1181,Z4973,Z1181,Z1181⟩,⟨Z1828,(R (R Z6174 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2628,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7484 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z612 u80 80),Z4296,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨(R u45 Z2096 45),Z6795,(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨Z179,Z3489,(R Z7654 u24 24),Z179⟩,⟨Z941,(R (R Z4538 u56 56) u120 120),Z941,Z941⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2269 106),(R Z6882 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u103 Z341 103),Z3735,(R Z7767 u64 64),(R u103 Z341 103)⟩,⟨(R u93 Z1088 93),Z4827,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1655 u80 80),(R (R Z5639 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4050,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1230,(R (R Z5008 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1849,(R (R Z6326 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2720 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,Z7516,(R u65 Z69 65)⟩,⟨Z714,Z4352,Z714,Z714⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨(R u106 Z2177 106),(R Z6822 u24 24),(R u106 Z2177 106),(R u106 Z2177 106)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7671 u24 24),(R u1 Z195 1)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z380,Z3799,Z7788,Z380⟩,⟨Z1128,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1128,Z1128⟩,⟨Z1735,(R (R Z5713 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z7267,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z536,(R Z4087 u102 102),Z536,Z536⟩,⟨(R u29 Z1266 29),Z5077,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1865,Z6502,Z1865,Z1865⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7434 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R Z7573 u24 24),(R u65 Z116 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4426,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1424,(R (R Z5303 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2209,Z6840,Z2209,Z2209⟩⟩,⟨⟨Z265,Z3615,(R Z7704 u64 64),Z265⟩,⟨Z1018,Z4745,Z1018,Z1018⟩,⟨(R u29 Z1554 29),Z5521,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z7067 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z406,Z3868,Z7823,Z406⟩,⟨Z1147,Z4939,Z1147,Z1147⟩,⟨(R u103 Z1798 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,⟨Z1335,(R Z5118 u102 102),Z1335,Z1335⟩,⟨Z1946,(R (R Z6733 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u62 Z2953 62),(R (R Z7450 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3060 60),(R (R Z7470 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z4231,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1365,Z5195,Z1365,Z1365⟩,⟨Z2043,(R (R Z6783 u16 16) u80 80),Z2043,Z2043⟩⟩,⟨⟨Z163,Z3452,(R Z7637 u24 24),Z163⟩,⟨Z923,Z4496,Z923,Z923⟩,⟨Z1460,Z5368,Z1460,Z1460⟩,⟨Z2242,Z6864,Z2242,Z2242⟩⟩,⟨⟨Z317,Z3672,Z7743,Z317⟩,⟨Z1038,(R (R Z4795 u56 56) u120 120),Z1038,Z1038⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5598,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4002,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨Z1832,Z6270,Z1832,Z1832⟩,⟨Z2664,(R (R Z7405 u16 16) u80 80),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3242 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R Z617 u80 80),Z4318,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1392,(R Z5226 u102 102),Z1392,Z1392⟩,⟨(R u109 Z2121 109),(R Z6806 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z183,Z3496,(R Z7658 u24 24),Z183⟩,⟨Z958,(R (R Z4576 u56 56) u120 120),Z958,Z958⟩,⟨(R u93 Z1486 93),(R Z5434 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,Z6907,Z2277,Z2277⟩⟩,⟨⟨(R u103 Z345 103),Z3758,Z7771,(R u103 Z345 103)⟩,⟨Z1105,(R (R Z4834 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1659,(R (R Z5659 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z518,Z4062,Z518,Z518⟩,⟨Z1238,Z5042,Z1238,Z1238⟩,⟨Z1853,(R (R Z6338 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u62 Z2742 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z7530 u64 64),Z88⟩,⟨(R Z720 u80 80),Z4370,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u106 Z2181 106),(R Z6826 u24 24),(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3566,(R (R Z7681 u24 24) u64 64),(R u65 Z232 65)⟩,⟨Z993,(R (R Z4680 u56 56) u120 120),Z993,Z993⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5468,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6973 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z386,Z3818,Z7797,Z386⟩,⟨Z1134,Z4909,Z1134,Z1134⟩,⟨(R u106 Z1753 106),Z5738,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2551 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z543,Z4103,Z543,Z543⟩,⟨(R u93 Z1292 93),Z5089,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1869,Z6538,Z1869,Z1869⟩,⟨(R u127 Z2831 127),(R (R Z7438 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,Z7583,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4436 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1428 60),Z5328,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2213,Z6845,Z2213,Z2213⟩⟩,⟨⟨Z276,Z3619,Z7709,Z276⟩,⟨Z1022,Z4753,Z1022,Z1022⟩,⟨(R u29 Z1565 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2446,(R (R Z7071 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7832 u64 64),(R u65 Z440 65)⟩,⟨Z1166,(R Z4943 u102 102),Z1166,Z1166⟩,⟨(R u103 Z1810 103),Z6006,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2590 49),Z7344,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z562,Z4170,Z562,Z562⟩,⟨Z1344,(R Z5129 u102 102),Z1344,Z1344⟩,⟨(R u103 Z2006 103),(R Z6747 u64 64),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u106 Z2982 106),(R (R Z7454 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3067 60),(R (R Z7474 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z594,(R (R Z4240 u56 56) u120 120),Z594,Z594⟩,⟨Z1374,Z5203,Z1374,Z1374⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6787 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩⟩,⟨⟨Z167,Z3458,(R Z7645 u24 24),Z167⟩,⟨Z928,(R Z4518 u102 102),Z928,Z928⟩,⟨(R Z1464 u124 124),(R (R Z5378 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2250 60),Z6869,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3690,Z7748,(R u103 Z330 103)⟩,⟨Z1042,Z4803,Z1042,Z1042⟩,⟨Z1639,(R (R Z5604 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z7153,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,⟨Z1195,Z4992,Z1195,Z1195⟩,⟨Z1836,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1836,Z1836⟩,⟨(R Z2677 u120 120),(R (R Z7409 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7496,(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1396,Z5236,Z1396,Z1396⟩,⟨(R u106 Z2166 106),Z6812,(R u106 Z2166 106),(R u106 Z2166 106)⟩⟩,⟨⟨Z187,Z3503,(R Z7663 u24 24),Z187⟩,⟨Z967,(R Z4602 u102 102),Z967,Z967⟩,⟨(R u93 Z1491 93),Z5443,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2286,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2286,Z2286⟩⟩,⟨⟨Z354,Z3762,Z7776,Z354⟩,⟨(R Z1118 u24 24),(R (R Z4845 u56 56) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5674 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z524,Z4071,Z524,Z524⟩,⟨Z1248,Z5060,Z1248,Z1248⟩,⟨Z1857,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1857,Z1857⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3331,(R Z7556 u64 64),(R u1 Z92 1)⟩,⟨(R Z745 u16 16),Z4397,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1416,Z5271,Z1416,Z1416⟩,⟨(R u106 Z2185 106),Z6830,(R u106 Z2185 106),(R u106 Z2185 106)⟩⟩,⟨⟨Z249,Z3577,Z7688,Z249⟩,⟨Z1003,(R (R Z4696 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6984,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z395,Z3830,(R Z7807 u64 64),Z395⟩,⟨Z1139,Z4921,Z1139,Z1139⟩,⟨Z1765,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z547,(R (R Z4107 u56 56) u120 120),Z547,Z547⟩,⟨Z1315,Z5097,Z1315,Z1315⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6578,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3395,Z7597,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 Z1432 60),(R (R Z5336 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2219,Z6850,Z2219,Z2219⟩⟩,⟨⟨Z287,Z3635,(R Z7722 u64 64),Z287⟩,⟨Z1026,(R Z4759 u102 102),Z1026,Z1026⟩,⟨(R u93 Z1582 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7075 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z455,Z3881,(R Z7841 u64 64),Z455⟩,⟨(R Z1171 u24 24),Z4953,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1820,Z6062,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R Z7352 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z567,(R (R Z4176 u56 56) u120 120),Z567,Z567⟩,⟨Z1348,(R Z5139 u102 102),Z1348,Z1348⟩,⟨(R u103 Z2013 103),Z6758,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z3003 60),(R (R Z7458 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3042 127),(R (R Z7463 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z575,Z4202,Z575,Z575⟩,⟨Z1354,(R Z5159 u102 102),Z1354,Z1354⟩,⟨(R (R u103 Z2024 103) u111 111),Z6770,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩⟩,⟨⟨Z148,Z3424,(R Z7617 u64 64),Z148⟩,⟨Z905,Z4470,Z905,Z905⟩,⟨Z1444,(R (R Z5348 u56 56) u120 120),Z1444,Z1444⟩,⟨Z2230,Z6856,Z2230,Z2230⟩⟩,⟨⟨(R Z297 u102 102),Z3644,Z7734,(R Z297 u102 102)⟩,⟨Z1031,Z4772,Z1031,Z1031⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2475,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z471,Z3982,Z471,Z471⟩,⟨Z1178,Z4967,Z1178,Z1178⟩,⟨Z1825,Z6126,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z7382 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u60 Z3077 60) u64 64),(R (R Z7481 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z606,Z4270,Z606,Z606⟩,⟨Z1383,Z5211,Z1383,Z1383⟩,⟨Z2074,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2074,Z2074⟩⟩,⟨⟨Z176,Z3465,(R (R Z7651 u24 24) u64 64),Z176⟩,⟨Z933,Z4535,Z933,Z933⟩,⟨(R u29 Z1473 29),(R (R Z5408 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),(R Z6877 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u103 Z335 103),Z3722,(R Z7758 u64 64),(R u103 Z335 103)⟩,⟨(R u93 Z1077 93),Z4815,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1650,(R Z5620 u102 102),Z1650,Z1650⟩,⟨(R u113 Z2511 113),(R Z7172 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4034 u56 56) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1200,(R Z5003 u102 102),Z1200,Z1200⟩,⟨Z1846,(R (R Z6318 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3300 127),(R Z7507 u24 24),(R u65 Z66 65)⟩,⟨(R Z694 u16 16),Z4347,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1404,(R (R Z5243 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u106 Z2174 106),(R Z6819 u24 24),(R u106 Z2174 106),(R u106 Z2174 106)⟩⟩,⟨⟨Z192,Z3528,(R Z7668 u24 24),Z192⟩,⟨Z984,(R (R (R Z4608 u56 56) u102 102) u120 120),Z984,Z984⟩,⟨Z1500,Z5454,Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6939 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,Z7782,(R (R Z377 u16 16) u24 24)⟩,⟨Z1124,Z4863,Z1124,Z1124⟩,⟨Z1712,(R Z5708 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z7257,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z531,Z4079,Z531,Z531⟩,⟨(R Z1253 u120 120),Z5068,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1862,Z6426,Z1862,Z1862⟩,⟨Z2787,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,(R Z7570 u24 24),(R u1 Z103 1)⟩,⟨(R Z771 u80 80),(R (R Z4406 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1421,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1421,Z1421⟩,⟨Z2197,Z6837,Z2197,Z2197⟩⟩,⟨⟨Z261,Z3596,Z7697,Z261⟩,⟨(R Z1015 u24 24),Z4740,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1534 93),Z5515,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z7017,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3861,Z7818,(R Z403 u80 80)⟩,⟨Z1144,Z4932,Z1144,Z1144⟩,⟨(R Z1791 u39 39),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R (R Z7303 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,⟨Z1329,Z5110,Z1329,Z1329⟩,⟨Z1940,(R Z6670 u64 64),Z1940,Z1940⟩,⟨Z2946,(R (R Z7447 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3054 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z585,(R Z4218 u102 102),Z585,Z585⟩,⟨Z1358,(R (R Z5179 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6780 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩⟩,⟨⟨Z160,Z3433,(R Z7633 u24 24),Z160⟩,⟨Z920,Z4490,Z920,Z920⟩,⟨Z1451,Z5358,Z1451,Z1451⟩,⟨(R Z2238 u111 111),Z6861,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z302,Z3651,(R Z7740 u64 64),Z302⟩,⟨Z1035,(R (R Z4780 u56 56) u120 120),Z1035,Z1035⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5589 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7113 u24 24),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z484 u42 42),Z3990,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1182,Z4974,Z1182,Z1182⟩,⟨Z1829,Z6190,Z1829,Z1829⟩,⟨(R u60 Z2637 60),(R (R Z7400 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z613 u80 80),(R (R Z4298 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6800,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z180,Z3491,(R Z7655 u24 24),Z180⟩,⟨Z953,(R (R Z4539 u56 56) u120 120),Z953,Z953⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5427 u56 56) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u106 Z2270 106),(R Z6883 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u103 Z342 103),Z3739,(R Z7768 u64 64),(R u103 Z342 103)⟩,⟨Z1091,Z4828,Z1091,Z1091⟩,⟨(R Z1656 u80 80),(R (R Z5643 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4054,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1232,(R (R Z5017 u56 56) u120 120),Z1232,Z1232⟩,⟨Z1850,(R (R Z6330 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z7517,(R u65 Z70 65)⟩,⟨Z715,(R (R Z4353 u56 56) u120 120),Z715,Z715⟩,⟨Z1409,(R (R Z5254 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u106 Z2178 106),(R Z6823 u24 24),(R u106 Z2178 106),(R u106 Z2178 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R (R Z7672 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z989,(R (R Z4677 u56 56) u120 120),Z989,Z989⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5460 u56 56) u120 120),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z382,Z3800,(R Z7790 u64 64),Z382⟩,⟨Z1131,(R (R Z4890 u56 56) u120 120),Z1131,Z1131⟩,⟨(R Z1736 u42 42),(R Z5719 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2532 49),Z7278,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z539,(R Z4088 u102 102),Z539,Z539⟩,⟨(R u93 Z1281 93),Z5078,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1866,Z6506,Z1866,Z1866⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R (R Z7577 u24 24) u64 64),(R u65 Z117 65)⟩,⟨Z830,(R Z4433 u102 102),Z830,Z830⟩,⟨Z1425,Z5314,Z1425,Z1425⟩,⟨Z2210,Z6841,Z2210,Z2210⟩⟩,⟨⟨Z267,Z3616,Z7705,Z267⟩,⟨Z1019,Z4746,Z1019,Z1019⟩,⟨(R u29 Z1555 29),Z5522,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,Z7824,(R u1 Z408 1)⟩,⟨Z1148,Z4940,Z1148,Z1148⟩,⟨Z1800,Z5974,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z7335 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,⟨Z1336,Z5122,Z1336,Z1336⟩,⟨Z1948,(R Z6736 u24 24),Z1948,Z1948⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7451 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3061 60),(R (R Z7471 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z590 u16 16),Z4235,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1368,Z5196,Z1368,Z1368⟩,⟨Z2045,(R (R Z6784 u16 16) u80 80),Z2045,Z2045⟩⟩,⟨⟨Z164,Z3454,(R (R Z7642 u24 24) u64 64),Z164⟩,⟨Z924,(R (R Z4498 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1461 u124 124),(R (R Z5369 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2247,Z6866,Z2247,Z2247⟩⟩,⟨⟨(R Z323 u39 39),Z3675,Z7745,(R Z323 u39 39)⟩,⟨Z1039,Z4800,Z1039,Z1039⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5599 u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),Z7134,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z491,Z4006,Z491,Z491⟩,⟨Z1187,Z4986,Z1187,Z1187⟩,⟨Z1833,(R (R Z6294 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2670,(R (R Z7406 u16 16) u80 80),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3244 127),(R Z7489 u24 24),(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4322,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1393,Z5229,Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z6807,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z184,Z3498,(R (R Z7659 u24 24) u64 64),Z184⟩,⟨Z959,(R Z4598 u102 102),Z959,Z959⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2279 106),Z6912,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u103 Z346 103),Z3759,Z7773,(R u103 Z346 103)⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z519,Z4063,Z519,Z519⟩,⟨Z1239,(R (R Z5043 u56 56) u120 120),Z1239,Z1239⟩,⟨Z1854,(R (R Z6341 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u62 Z2754 62),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3325,Z7547,(R u1 Z89 1)⟩,⟨(R Z721 u80 80),Z4374,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨(R u106 Z2182 106),(R Z6827 u24 24),(R u106 Z2182 106),(R u106 Z2182 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,(R (R Z7684 u24 24) u64 64),(R u65 Z233 65)⟩,⟨Z997,(R (R Z4693 u56 56) u120 120),Z997,Z997⟩,⟨(R u29 Z1508 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6979 u24 24),Z2329,Z2329⟩⟩,⟨⟨Z389,Z3820,Z7798,Z389⟩,⟨Z1135,Z4910,Z1135,Z1135⟩,⟨Z1754,(R (R Z5739 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z544,Z4104,Z544,Z544⟩,⟨(R u93 Z1293 93),Z5090,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1870,Z6542,Z1870,Z1870⟩,⟨(R u103 Z2832 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3385,(R Z7587 u64 64),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4446,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u60 Z1429 60),Z5329,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2214,(R Z6847 u64 64),Z2214,Z2214⟩⟩,⟨⟨Z281,Z3620,Z7710,Z281⟩,⟨Z1023,Z4755,Z1023,Z1023⟩,⟨(R u29 Z1567 29),(R Z5533 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R (R Z7072 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,Z7833,(R u65 Z441 65)⟩,⟨Z1167,Z4947,Z1167,Z1167⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z7345,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z563,Z4171,Z563,Z563⟩,⟨Z1345,Z5133,Z1345,Z1345⟩,⟨(R u103 Z2007 103),(R (R Z6749 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u106 Z2992 106),(R (R Z7455 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3068 60),(R (R Z7476 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z599,Z4254,Z599,Z599⟩,⟨Z1375,(R (R Z5204 u56 56) u120 120),Z1375,Z1375⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6788 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩⟩,⟨⟨Z172,Z3460,(R Z7646 u24 24),Z172⟩,⟨Z929,(R Z4519 u102 102),Z929,Z929⟩,⟨(R Z1465 u124 124),(R Z5385 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2251,Z6872,Z2251,Z2251⟩⟩,⟨⟨Z331,Z3691,Z7749,Z331⟩,⟨(R u29 Z1044 29),(R Z4804 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1641,(R Z5608 u102 102),Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z7155,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z4028,Z497,Z497⟩,⟨Z1196,(R Z4993 u102 102),Z1196,Z1196⟩,⟨Z1837,(R (R Z6306 u16 16) u80 80),Z1837,Z1837⟩,⟨(R Z2678 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3259 u125 125) 127),(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4334 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1400,Z5237,Z1400,Z1400⟩,⟨(R u106 Z2170 106),Z6813,(R u106 Z2170 106),(R u106 Z2170 106)⟩⟩,⟨⟨Z188,Z3505,(R Z7664 u24 24),Z188⟩,⟨Z968,(R Z4603 u102 102),Z968,Z968⟩,⟨(R u93 Z1493 93),(R Z5445 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z357,Z3763,Z7777,Z357⟩,⟨(R Z1119 u24 24),Z4849,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5675 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z525,Z4073,Z525,Z525⟩,⟨(R Z1249 u120 120),Z5061,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1858,Z6350,Z1858,Z1858⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,(R Z7560 u64 64),(R u1 Z99 1)⟩,⟨(R Z746 u16 16),Z4399,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1417 60),Z5272,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2186 106),Z6831,(R u106 Z2186 106),(R u106 Z2186 106)⟩⟩,⟨⟨Z250,Z3589,Z7689,Z250⟩,⟨Z1004,Z4733,Z1004,Z1004⟩,⟨(R u93 Z1528 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6987,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z398,Z3854,Z7808,Z398⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨(R Z1786 u39 39),Z5774,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z548,(R (R Z4108 u56 56) u120 120),Z548,Z548⟩,⟨Z1321,(R (R Z5098 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z1917 109),Z6630,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z139,Z3399,(R Z7604 u64 64),Z139⟩,⟨(R u113 (R u65 Z876 65) 113),Z4452,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 Z1433 60),Z5340,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2223,Z6851,Z2223,Z2223⟩⟩,⟨⟨Z290,Z3637,(R Z7726 u64 64),Z290⟩,⟨Z1027,Z4763,Z1027,Z1027⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5546,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z459,Z3923,(R Z7842 u64 64),Z459⟩,⟨(R Z1172 u24 24),Z4960,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1821,Z6070,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z7354,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z568,Z4190,Z568,Z568⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R u103 Z2015 103),Z6759,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z3008 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3043 127),(R (R Z7464 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z579,Z4206,Z579,Z579⟩,⟨Z1355,(R Z5160 u102 102),Z1355,Z1355⟩,⟨(R (R u103 Z2025 103) u111 111),Z6771,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩⟩,⟨⟨Z152,Z3427,Z7618,Z152⟩,⟨Z906,Z4471,Z906,Z906⟩,⟨Z1445,Z5352,Z1445,Z1445⟩,⟨Z2235,Z6857,Z2235,Z2235⟩⟩,⟨⟨(R Z298 u102 102),Z3645,Z7735,(R Z298 u102 102)⟩,⟨Z1032,Z4773,Z1032,Z1032⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5573 u56 56) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2478,(R Z7094 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z476,Z3984,Z476,Z476⟩,⟨Z1179,Z4969,Z1179,Z1179⟩,⟨Z1826,Z6146,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z7387 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R u60 Z3078 60) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),Z35⟩,⟨Z607,(R Z4278 u102 102),Z607,Z607⟩,⟨Z1384,Z5212,Z1384,Z1384⟩,⟨(R (R Z2082 u102 102) u120 120),Z6793,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩⟩,⟨⟨Z177,Z3467,(R Z7652 u24 24),Z177⟩,⟨Z934,Z4536,Z934,Z934⟩,⟨(R u29 Z1474 29),Z5418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2262 60),Z6878,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3726,(R Z7762 u64 64),(R u103 Z336 103)⟩,⟨(R u93 Z1082 93),Z4821,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1653 u80 80),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z502,(R (R Z4035 u56 56) u120 120),Z502,Z502⟩,⟨Z1228,Z5006,Z1228,Z1228⟩,⟨Z1847,(R (R Z6321 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7509 u24 24),(R u65 Z67 65)⟩,⟨(R Z695 u16 16),Z4350,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨(R u106 Z2175 106),(R Z6820 u24 24),(R u106 Z2175 106),(R u106 Z2175 106)⟩⟩,⟨⟨Z193,Z3531,(R Z7669 u24 24),Z193⟩,⟨Z985,Z4674,Z985,Z985⟩,⟨(R u29 Z1501 29),(R Z5455 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,Z7785,(R (R Z378 u16 16) u24 24)⟩,⟨Z1125,(R (R Z4864 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z1733 u42 42),Z5711,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2529 49),Z7259,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z533,Z4083,Z533,Z533⟩,⟨Z1254,(R (R Z5069 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1863,(R (R Z6490 u24 24) u64 64),Z1863,Z1863⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z7432 u16 16) u24 24) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R Z7571 u24 24),(R u1 Z104 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4407 u56 56) u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u60 Z1422 60),Z5298,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2198,(R Z6838 u64 64),Z2198,Z2198⟩⟩,⟨⟨Z262,Z3613,Z7698,Z262⟩,⟨Z1016,Z4741,Z1016,Z1016⟩,⟨(R Z1552 u126 126),Z5516,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7021 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R Z404 u80 80),Z3864,Z7821,(R Z404 u80 80)⟩,⟨Z1145,(R (R Z4933 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u103 Z1796 103),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z556,Z4138,Z556,Z556⟩,⟨Z1330,(R (R Z5111 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1943,(R (R Z6716 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3055 60),(R (R Z7468 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z586 u16 16),(R Z4219 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1359,(R (R Z5183 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2030,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2030,Z2030⟩⟩,⟨⟨Z161,Z3434,(R Z7635 u24 24),Z161⟩,⟨Z921,Z4494,Z921,Z921⟩,⟨Z1453,(R (R Z5359 u56 56) u120 120),Z1453,Z1453⟩,⟨(R Z2240 u111 111),(R Z6862 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z308,Z3656,Z7741,Z308⟩,⟨Z1036,Z4785,Z1036,Z1036⟩,⟨(R (R Z1628 u24 24) u64 64),Z5593,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7115 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,⟨Z1183,(R (R Z4975 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1830,(R (R Z6234 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R (R Z7403 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7486 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z614 u80 80),Z4314,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1390,(R (R Z5218 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6801,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z181,Z3493,(R Z7656 u24 24),Z181⟩,⟨Z954,Z4571,Z954,Z954⟩,⟨(R u93 Z1484 93),Z5431,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2272 106),(R (R Z6886 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z343,Z3741,Z7769,Z343⟩,⟨Z1095,(R Z4829 u102 102),Z1095,Z1095⟩,⟨(R Z1657 u80 80),(R Z5654 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,⟨Z1233,(R Z5024 u102 102),Z1233,Z1233⟩,⟨Z1851,(R (R Z6334 u16 16) u80 80),Z1851,Z1851⟩,⟨(R Z2731 u125 125),(R (R Z7419 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,(R Z7521 u64 64),(R u65 Z71 65)⟩,⟨(R Z718 u80 80),(R (R Z4354 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1410,Z5258,Z1410,Z1410⟩,⟨(R u106 Z2179 106),(R Z6824 u24 24),(R u106 Z2179 106),(R u106 Z2179 106)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,(R (R Z7677 u24 24) u64 64),(R u65 Z226 65)⟩,⟨Z991,(R (R Z4678 u56 56) u120 120),Z991,Z991⟩,⟨(R u29 Z1505 29),(R Z5464 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z383,Z3813,(R Z7795 u64 64),Z383⟩,⟨Z1132,(R (R Z4894 u56 56) u120 120),Z1132,Z1132⟩,⟨(R Z1737 u42 42),(R Z5720 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2549 113),(R Z7282 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,⟨(R u93 Z1286 93),Z5083,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1867,Z6510,Z1867,Z1867⟩,⟨(R u103 Z2829 103),(R (R Z7436 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z7580,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4434 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1426 60),Z5322,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2211,Z6842,Z2211,Z2211⟩⟩,⟨⟨Z270,Z3617,Z7706,Z270⟩,⟨Z1020,(R (R Z4747 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u29 Z1556 29),Z5526,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z7069 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R Z7829 u64 64),(R u1 Z415 1)⟩,⟨Z1160,Z4941,Z1160,Z1160⟩,⟨(R u103 Z1808 103),Z5978,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z560,(R Z4154 u102 102),Z560,Z560⟩,⟨Z1341,(R (R Z5123 u56 56) u120 120),Z1341,Z1341⟩,⟨Z1949,Z6743,Z1949,Z1949⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3062 60),(R (R Z7472 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z591 u16 16),(R (R Z4238 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1369,Z5198,Z1369,Z1369⟩,⟨Z2048,(R (R Z6785 u16 16) u80 80),Z2048,Z2048⟩⟩,⟨⟨Z165,Z3455,(R Z7643 u24 24),Z165⟩,⟨Z926,(R (R Z4499 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1462 u124 124),Z5376,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2248 60),Z6867,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z328,Z3677,Z7746,Z328⟩,⟨Z1040,Z4801,Z1040,Z1040⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5602,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z7147,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4013 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1190,(R (R Z4987 u56 56) u120 120),Z1190,Z1190⟩,⟨Z1834,(R (R Z6298 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7407 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3246 127),Z7490,(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨(R u106 Z2164 106),Z6809,(R u106 Z2164 106),(R u106 Z2164 106)⟩⟩,⟨⟨Z185,Z3500,(R Z7660 u24 24),Z185⟩,⟨Z960,(R Z4599 u102 102),Z960,Z960⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2281 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z347,Z3760,Z7774,Z347⟩,⟨(R Z1116 u24 24),(R Z4840 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5667,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,⟨Z1241,(R (R Z5047 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1855,(R (R Z6342 u16 16) u80 80),Z1855,Z1855⟩,⟨(R Z2757 u56 56),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,(R Z7551 u64 64),(R u1 Z90 1)⟩,⟨Z722,Z4378,Z722,Z722⟩,⟨Z1414,(R (R Z5264 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u106 Z2183 106),(R (R Z6828 u24 24) u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩⟩,⟨⟨Z244,Z3574,(R (R Z7686 u24 24) u64 64),Z244⟩,⟨Z998,(R (R Z4694 u56 56) u120 120),Z998,Z998⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5476 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),(R (R Z6981 u24 24) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z391,Z3821,(R Z7802 u64 64),Z391⟩,⟨Z1136,Z4916,Z1136,Z1136⟩,⟨(R u106 Z1758 106),(R (R Z5743 u56 56) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2553 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z545,(R (R Z4105 u56 56) u120 120),Z545,Z545⟩,⟨Z1304,Z5091,Z1304,Z1304⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3388,Z7589,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4447,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1430,(R Z5331 u102 102),Z1430,Z1430⟩,⟨Z2217,Z6848,Z2217,Z2217⟩⟩,⟨⟨Z284,Z3632,Z7716,Z284⟩,⟨Z1024,Z4756,Z1024,Z1024⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),(R (R Z7073 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,Z7834,(R u65 Z446 65)⟩,⟨(R Z1169 u24 24),(R (R Z4948 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1818,(R (R Z6042 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7346,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z564,(R (R Z4174 u56 56) u120 120),Z564,Z564⟩,⟨Z1346,(R (R Z5134 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u103 Z2009 103),Z6755,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7456 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u60 Z3072 60),(R (R Z7477 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z600,Z4258,Z600,Z600⟩,⟨Z1380,Z5208,Z1380,Z1380⟩,⟨(R u103 Z2061 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z173,Z3462,(R Z7647 u24 24),Z173⟩,⟨Z930,Z4530,Z930,Z930⟩,⟨(R u29 Z1468 29),(R (R (R Z5386 u56 56) u102 102) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2252 60),(R Z6873 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z332,Z3716,Z7751,Z332⟩,⟨(R u29 Z1057 29),Z4808,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R u113 Z2508 113),(R Z7157 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4031,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1197,Z4997,Z1197,Z1197⟩,⟨Z1838,(R (R Z6309 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7501 u24 24),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4336 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1401,(R Z5238 u102 102),Z1401,Z1401⟩,⟨(R u106 Z2171 106),Z6815,(R u106 Z2171 106),(R u106 Z2171 106)⟩⟩,⟨⟨Z189,Z3506,(R Z7665 u24 24),Z189⟩,⟨Z970,(R Z4604 u102 102),Z970,Z970⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z360,Z3764,Z7779,Z360⟩,⟨Z1120,(R Z4850 u102 102),Z1120,Z1120⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7231 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z528,Z4074,Z528,Z528⟩,⟨(R Z1250 u120 120),Z5062,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,(R Z7567 u24 24),(R u1 Z100 1)⟩,⟨(R Z747 u16 16),Z4402,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1418,(R (R Z5273 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u106 Z2187 106),Z6832,(R u106 Z2187 106),(R u106 Z2187 106)⟩⟩,⟨⟨Z255,Z3591,Z7691,Z255⟩,⟨Z1005,Z4734,Z1005,Z1005⟩,⟨(R u93 Z1529 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z7009,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z400 u80 80),Z3858,Z7809,(R Z400 u80 80)⟩,⟨Z1141,Z4927,Z1141,Z1141⟩,⟨(R Z1787 u39 39),(R (R Z5775 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z550,Z4122,Z550,Z550⟩,⟨Z1322,Z5102,Z1322,Z1322⟩,⟨Z1934,(R Z6650 u64 64),Z1934,Z1934⟩,⟨(R u113 Z2934 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z141,Z3413,Z7607,Z141⟩,⟨Z883,(R (R Z4453 u56 56) u120 120),Z883,Z883⟩,⟨Z1440,Z5341,Z1440,Z1440⟩,⟨Z2224,Z6853,Z2224,Z2224⟩⟩,⟨⟨Z294,Z3639,(R Z7729 u64 64),Z294⟩,⟨Z1028,(R (R Z4764 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u93 Z1590 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7077 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z460,(R Z3938 u102 102),(R Z7845 u64 64),Z460⟩,⟨(R Z1173 u24 24),Z4961,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z7369 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z569,Z4194,Z569,Z569⟩,⟨Z1351,(R (R Z5144 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u103 Z2016 103),(R Z6763 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3009 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3044 127),(R (R Z7465 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z580,Z4210,Z580,Z580⟩,⟨Z1356,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1356,Z1356⟩,⟨(R (R u103 Z2027 103) u111 111),Z6774,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩⟩,⟨⟨Z158,Z3428,(R Z7622 u64 64),Z158⟩,⟨Z907,(R Z4478 u102 102),Z907,Z907⟩,⟨Z1447,Z5353,Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z6858,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R Z299 u102 102),Z3647,Z7736,(R Z299 u102 102)⟩,⟨Z1033,Z4774,Z1033,Z1033⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5577 u56 56) u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2482 u111 111),(R Z7110 u24 24),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,⟨Z1180,(R Z4970 u102 102),Z1180,Z1180⟩,⟨Z1827,(R (R Z6173 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7483 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z611,(R Z4280 u102 102),Z611,Z611⟩,⟨Z1385,(R Z5213 u102 102),Z1385,Z1385⟩,⟨Z2083,(R Z6794 u24 24),Z2083,Z2083⟩⟩,⟨⟨Z178,Z3488,(R Z7653 u24 24),Z178⟩,⟨Z936,(R (R Z4537 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1475 29),Z5419,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2264 u42 42),(R Z6880 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z340,Z3733,(R Z7765 u64 64),Z340⟩,⟨(R u93 Z1083 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1654,Z5638,Z1654,Z1654⟩,⟨(R u113 Z2513 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4036 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1229,Z5007,Z1229,Z1229⟩,⟨Z1848,(R (R Z6322 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2714 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,(R (R Z7511 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z696,Z4351,Z696,Z696⟩,⟨Z1407,(R Z5249 u102 102),Z1407,Z1407⟩,⟨(R u106 Z2176 106),(R Z6821 u24 24),(R u106 Z2176 106),(R u106 Z2176 106)⟩⟩,⟨⟨Z194,Z3536,(R Z7670 u24 24),Z194⟩,⟨Z986,Z4675,Z986,Z986⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,(R Z7786 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1127,(R Z4871 u102 102),Z1127,Z1127⟩,⟨(R Z1734 u42 42),Z5712,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2530 49),Z7266,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z534,(R Z4086 u102 102),Z534,Z534⟩,⟨(R u29 Z1255 29),Z5076,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1864,Z6494,Z1864,Z1864⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R Z7572 u24 24),(R u65 Z115 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4422,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u60 Z1423 60),(R (R Z5299 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2199,Z6839,Z2199,Z2199⟩⟩,⟨⟨Z263,Z3614,Z7703,Z263⟩,⟨Z1017,(R Z4742 u102 102),Z1017,Z1017⟩,⟨Z1553,(R (R Z5517 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3866,(R Z7822 u64 64),(R Z405 u80 80)⟩,⟨Z1146,Z4938,Z1146,Z1146⟩,⟨(R u103 Z1797 103),(R (R Z5853 u56 56) u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,⟨Z1333,Z5116,Z1333,Z1333⟩,⟨Z1945,(R Z6719 u24 24),Z1945,Z1945⟩,⟨(R u60 Z2950 60),(R (R Z7449 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3056 60),(R (R Z7469 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z587 u16 16),(R Z4220 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨Z2041,(R (R Z6782 u16 16) u80 80),Z2041,Z2041⟩⟩,⟨⟨Z162,Z3451,(R Z7636 u24 24),Z162⟩,⟨Z922,Z4495,Z922,Z922⟩,⟨Z1456,(R Z5364 u102 102),Z1456,Z1456⟩,⟨(R Z2241 u111 111),Z6863,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z314,Z3671,Z7742,Z314⟩,⟨Z1037,Z4789,Z1037,Z1037⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5594 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7117 u24 24) u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z488,Z4001,Z488,Z488⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨Z1831,Z6238,Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R (R Z7404 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u62 (R Z3183 u61 61) 62),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R Z616 u80 80),Z4317,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1391,Z5225,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6805 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z182,Z3495,(R Z7657 u24 24),Z182⟩,⟨Z957,(R (R Z4575 u56 56) u120 120),Z957,Z957⟩,⟨(R u93 Z1485 93),Z5432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R (R Z6902 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u103 Z344 103),Z3756,Z7770,(R u103 Z344 103)⟩,⟨Z1102,Z4833,Z1102,Z1102⟩,⟨(R Z1658 u80 80),Z5658,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,⟨Z1235,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1235,Z1235⟩,⟨Z1852,(R (R Z6337 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2734,(R (R Z7421 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z87,Z3321,Z7526,Z87⟩,⟨(R Z719 u80 80),(R (R Z4355 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1411,(R Z5259 u102 102),Z1411,Z1411⟩,⟨(R u106 Z2180 106),(R Z6825 u24 24),(R u106 Z2180 106),(R u106 Z2180 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3564,(R Z7679 u24 24),(R u65 Z227 65)⟩,⟨Z992,(R (R Z4679 u56 56) u120 120),Z992,Z992⟩,⟨(R u29 Z1506 29),Z5467,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6954,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z385,Z3816,(R Z7796 u64 64),Z385⟩,⟨Z1133,Z4904,Z1133,Z1133⟩,⟨(R u106 Z1752 106),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2550 113),(R Z7291 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z542,Z4100,Z542,Z542⟩,⟨(R u93 Z1287 93),(R (R Z5084 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1868,Z6518,Z1868,Z1868⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7437 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,Z7582,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4435 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1427,(R (R Z5323 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2212,Z6843,Z2212,Z2212⟩⟩,⟨⟨Z275,Z3618,Z7707,Z275⟩,⟨Z1021,Z4751,Z1021,Z1021⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2440,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7831 u64 64),(R u65 Z434 65)⟩,⟨Z1161,Z4942,Z1161,Z1161⟩,⟨(R u103 Z1809 103),Z5986,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z7343,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z561,Z4166,Z561,Z561⟩,⟨Z1342,Z5127,Z1342,Z1342⟩,⟨(R u103 Z2004 103),Z6745,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z2961 60),(R (R Z7453 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3066 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z593,(R (R Z4239 u56 56) u120 120),Z593,Z593⟩,⟨Z1370,Z5202,Z1370,Z1370⟩,⟨(R Z2052 u39 39),(R (R Z6786 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩⟩,⟨⟨Z166,Z3456,(R Z7644 u24 24),Z166⟩,⟨Z927,Z4514,Z927,Z927⟩,⟨(R Z1463 u124 124),Z5377,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2249,(R Z6868 u64 64),Z2249,Z2249⟩⟩,⟨⟨Z329,Z3689,(R Z7747 u64 64),Z329⟩,⟨Z1041,Z4802,Z1041,Z1041⟩,⟨Z1637,Z5603,Z1637,Z1637⟩,⟨(R u49 Z2505 49),(R Z7151 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4016 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1193,Z4991,Z1193,Z1193⟩,⟨Z1835,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1835,Z1835⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7408 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3255 127),Z7495,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4327,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1395,(R (R Z5231 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u106 Z2165 106),Z6810,(R u106 Z2165 106),(R u106 Z2165 106)⟩⟩,⟨⟨Z186,Z3501,(R Z7661 u24 24),Z186⟩,⟨Z962,(R Z4600 u102 102),Z962,Z962⟩,⟨(R u93 Z1490 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2283 106),(R (R Z6933 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z353,Z3761,(R Z7775 u64 64),Z353⟩,⟨(R Z1117 u24 24),Z4844,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z7199 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,⟨Z1244,Z5058,Z1244,Z1244⟩,⟨Z1856,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1856,Z1856⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,Z7552,(R u1 Z91 1)⟩,⟨Z724,(R Z4386 u102 102),Z724,Z724⟩,⟨Z1415,(R Z5268 u102 102),Z1415,Z1415⟩,⟨(R u106 Z2184 106),Z6829,(R u106 Z2184 106),(R u106 Z2184 106)⟩⟩,⟨⟨Z247,Z3575,(R (R Z7687 u24 24) u64 64),Z247⟩,⟨Z999,(R (R Z4695 u56 56) u120 120),Z999,Z999⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6982,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z392,Z3823,Z7803,Z392⟩,⟨Z1137,(R (R Z4917 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z1761 u102 102),(R Z5755 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z546,(R (R Z4106 u56 56) u120 120),Z546,Z546⟩,⟨Z1307,(R Z5093 u102 102),Z1307,Z1307⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6558,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3393,(R Z7596 u64 64),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1431 60),Z5335,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2218,Z6849,Z2218,Z2218⟩⟩,⟨⟨Z285,Z3633,Z7718,Z285⟩,⟨Z1025,Z4757,Z1025,Z1025⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7074 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R Z7836 u64 64),(R u65 Z447 65)⟩,⟨(R Z1170 u24 24),Z4952,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1819,Z6058,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7351,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z565,(R (R Z4175 u56 56) u120 120),Z565,Z565⟩,⟨Z1347,Z5138,Z1347,Z1347⟩,⟨(R u103 Z2010 103),Z6756,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2999,(R (R Z7457 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u60 Z3074 60) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z601,Z4262,Z601,Z601⟩,⟨Z1381,Z5209,Z1381,Z1381⟩,⟨(R u103 Z2063 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z174,Z3463,(R Z7649 u24 24),Z174⟩,⟨Z931,Z4531,Z931,Z931⟩,⟨(R u29 Z1470 29),Z5403,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),Z6874,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3718,(R Z7753 u64 64),(R u103 Z333 103)⟩,⟨(R u93 Z1070 93),(R (R Z4809 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1645,(R (R Z5613 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2509 113),Z7158,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,Z4032,Z499,Z499⟩,⟨Z1198,(R (R Z4998 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1844,(R (R Z6310 u16 16) u80 80),Z1844,Z1844⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7503 u24 24),(R u65 Z64 65)⟩,⟨Z671,Z4345,Z671,Z671⟩,⟨Z1402,Z5241,Z1402,Z1402⟩,⟨(R u106 Z2172 106),(R Z6817 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩⟩,⟨⟨Z190,Z3512,(R (R Z7666 u24 24) u64 64),Z190⟩,⟨Z979,(R (R (R Z4606 u56 56) u102 102) u120 120),Z979,Z979⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z366,Z3765,Z7780,Z366⟩,⟨(R Z1121 u24 24),Z4854,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5694 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z7240,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,⟨(R Z1251 u120 120),Z5063,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1860,Z6378,Z1860,Z1860⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R Z7568 u24 24),(R u1 Z101 1)⟩,⟨(R Z748 u16 16),Z4404,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1419,(R Z5279 u102 102),Z1419,Z1419⟩,⟨(R u106 Z2188 106),Z6833,(R u106 Z2188 106),(R u106 Z2188 106)⟩⟩,⟨⟨Z256,Z3593,Z7692,Z256⟩,⟨Z1009,Z4738,Z1009,Z1009⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7013,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z401 u80 80),Z3859,(R Z7811 u64 64),(R Z401 u80 80)⟩,⟨Z1142,(R Z4928 u102 102),Z1142,Z1142⟩,⟨(R Z1788 u39 39),(R (R Z5779 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,⟨Z1323,(R Z5106 u102 102),Z1323,Z1323⟩,⟨Z1936,Z6658,Z1936,Z1936⟩,⟨(R u113 Z2939 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z146,Z3417,(R Z7611 u64 64),Z146⟩,⟨Z894,(R (R Z4454 u56 56) u120 120),Z894,Z894⟩,⟨Z1441,Z5342,Z1441,Z1441⟩,⟨Z2225,Z6854,Z2225,Z2225⟩⟩,⟨⟨(R Z295 u102 102),Z3641,(R Z7731 u64 64),(R Z295 u102 102)⟩,⟨Z1029,Z4769,Z1029,Z1029⟩,⟨(R u93 Z1591 93),(R Z5554 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2472,(R (R Z7079 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z465,Z3975,(R Z7847 u64 64),Z465⟩,⟨Z1175,(R (R Z4962 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1823,(R (R Z6110 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z7372,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z4195,Z573,Z573⟩,⟨Z1352,(R Z5148 u102 102),Z1352,Z1352⟩,⟨(R u103 Z2019 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3037 127),(R (R Z7461 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40930 ok40930)
