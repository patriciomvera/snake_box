import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s23319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964048269376) (lf 57349) (lf 57349)) (node (lf 8781505959233624260750) (lf 1062940781927301158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761433) (lf 936838890231824420) (lf 1761433) (lf 1761433)) (lf 3514795)) (node (node (lf 11476787339) (lf 783720896249823262) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1130538760359821392) (lf 35737953558581) (lf 35737953558581)) (lf 7852564517) (lf 3342663)) (node (node (lf 3825410069) (lf 1044920334828765192) (lf 3825410069) (lf 3825410069)) (node (lf 8523358271) (lf 8560226073697495678984) (lf 8523358271) (lf 8523358271)) (lf 69826572574827) (lf 16107462768)) (node (node (lf 12416508041) (lf 138000520839188) (lf 12416508041) (lf 12416508041)) (node (lf 1646729) (lf 1044949469739221012) (lf 1646729) (lf 1646729)) (lf 1144050111280365750) (lf 105563317338136))) (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (node (lf 16174686381) (lf 1130531061630828592) (lf 16174686381) (lf 16174686381)) (node (lf 1663131) (lf 1153052357631524902) (lf 1663131) (lf 1663131)) (lf 3277077)) (node (node (lf 918828891447050372) (lf 7527172396562072010796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288703129) (lf 1108015261108060268) (lf 106115288703129) (lf 106115288703129)) (lf 7986798631) (lf 3211625)) (node (node (lf 12617752730) (lf 738675560435449868) (lf 12617752730) (lf 12617752730)) (node (lf 11806208975238779568176) (lf 8560027917512914272268) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 62129856913489) (lf 1134996726765027356)) (node (node (lf 1044936279761125512) (lf 1130494776001740822) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323533) (lf 738672810045767702) (lf 130306155323533) (lf 130306155323533)) (lf 2072827) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 6715398552731947221016) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 1130531062167699512) (lf 64325255864357) (lf 64325255864357)) (node (lf 17114603743) (lf 8560226100085774745656) (lf 17114603743) (lf 17114603743)) (lf 3309863)) (node (node (lf 29139004465171) (lf 9297978767246163886132) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056383) (lf 8707493781512778776584) (lf 2056383) (lf 2056383)) (lf 13282160193960349040712) (lf 3408249)) (node (node (lf 319523) (lf 1071941932861472780) (lf 319523) (lf 319523)) (node (lf 13758963845) (lf 7305649321597894688782) (lf 13758963845) (lf 13758963845)) (lf 132507192074417) (lf 1008900885470511148)) (node (node (lf 90673421238059478307651596) (lf 140754333909014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978771065159822) (lf 9076843001849941131286) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 14093884496544902529086) (lf 17046683678))) (node (node (node (lf 13355901063) (lf 1134992876326076444) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258023) (lf 1130534361642156102) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 8781713142954398154832) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 100615582834835) (lf 85221278121992) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 7674584199774221926408) (lf 8389107757) (lf 8389107757)) (lf 110016382146554406048989228) (lf 3473791)) (node (node (lf 10847144912193109418018) (lf 936833944174329870) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 1062931982679457812) (lf 57729259986953) (lf 57729259986953)) (lf 16577880243) (lf 1008905283517022260)) (node (node (lf 61026184060943) (lf 1130534359360454692) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353741) (lf 792723702155706404) (lf 132506252353741) (lf 132506252353741)) (lf 141304224686273) (lf 131953073193006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954281152576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446959) (lf 91269867929638) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843353) (lf 1044925281288912932) (lf 1843353) (lf 1843353)) (lf 3227913)) (node (node (lf 24740957888523) (lf 1008901980485435422) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825655833) (lf 1130533264412213352) (lf 3825655833) (lf 3825655833)) (lf 1941733) (lf 3244369)) (node (node (lf 12416393367) (lf 1071941932593037320) (lf 12416393367) (lf 12416393367)) (node (lf 4228243487) (lf 1153035862943596552) (lf 4228243487) (lf 4228243487)) (lf 13503521126143666995246) (lf 89620398456856)) (node (node (lf 11879620745) (lf 127553751547924) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035209) (lf 1108013059601661972) (lf 128107132035209) (lf 128107132035209)) (lf 9372058511608756486326) (lf 123155503644696))) (node (node (node (lf 1409392645) (lf 6420169582758764707864) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 1130534360165761072) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 828759096244502576) (lf 6510321693) (lf 6510321693)) (lf 3440927)) (node (node (lf 1171471) (lf 7527082325669036064814) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 138004682145902) (lf 516147) (lf 516147)) (lf 15638257863) (lf 3195245)) (node (node (lf 2080612377) (lf 792718755963994124) (lf 2080612377) (lf 2080612377)) (node (lf 106115557171377) (lf 8707691942095406694412) (lf 106115557171377) (lf 106115557171377)) (lf 62129722695729) (lf 100066497314846)) (node (node (lf 11745468587) (lf 891797948437413910) (lf 11745468587) (lf 11745468587)) (node (lf 14966988999) (lf 792716005574311958) (lf 14966988999) (lf 14966988999)) (lf 2072701) (lf 139648446742556))) (node (node (node (lf 4764852231) (lf 7084360455804573614104) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 138001058267192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 1107986671322693688) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 1237015) (lf 8265006136212335362102) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 936823494652624904) (lf 1400987) (lf 1400987)) (lf 16175145161) (lf 3219847)) (node (node (lf 1466531) (lf 1107970729880502284) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9076536752677232869390) (lf 1630279) (lf 1630279)) (lf 132507057856721) (lf 810743601377476654)) (node (node (lf 130304007577765) (lf 1130500274499485732) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 1153052356557783062) (lf 53331750395977) (lf 53331750395977)) (lf 141304358953199) (lf 105564659515436))) (node (node (node (lf 1188963496369373188) (lf 8264916049926136627228) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 135802102669491) (lf 1130538759688732742) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 1062977063193772136) (lf 1990887) (lf 1990887)) (lf 3391803)) (node (node (lf 963870386017198226) (lf 738675560167014408) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953559197) (lf 7305658325498614562824) (lf 12953559197) (lf 12953559197)) (lf 139104396091597) (lf 10940022812)) (node (node (lf 12282355879) (lf 1062934733740933134) (lf 12282355879) (lf 12282355879)) (node (lf 1646791) (lf 936838887815544852) (lf 1646791) (lf 1646791)) (lf 2023543) (lf 1080963977066709046)) (node (node (lf 91277957943850287122169894) (lf 1130538757407031332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104422856248672278) (lf 7674674287159932289060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1157564759124345024) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (node (lf 1369155862660497452) (lf 828759098861748272) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 761939) (lf 1153056755543883812) (lf 761939) (lf 761939)) (lf 3195149)) (node (node (lf 9887797112474035109892) (lf 6641611587432091074604) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11511056563710617616408) (lf 138004279492712) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 7449944167) (lf 3318163)) (node (node (lf 253979) (lf 1107970729612066824) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 8781713103371979554824) (lf 12953575599) (lf 12953575599)) (lf 16175194287) (lf 819744752580083736)) (node (node (lf 15637717129) (lf 138004682096660) (lf 15637717129) (lf 15637717129)) (node (lf 1663115) (lf 140753998102548) (lf 1663115) (lf 1663115)) (lf 7852597305) (lf 10469228572))) (node (node (node (lf 11074084997) (lf 900803493189894168) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1107982275759226928) (lf 12282388627) (lf 12282388627)) (node (lf 6510338135) (lf 9076861030542101807152) (lf 6510338135) (lf 6510338135)) (lf 3195173)) (node (node (lf 1215997189164187654) (lf 8855256906177794457646) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564861) (lf 138005219033204) (lf 1564861) (lf 1564861)) (lf 16040911015) (lf 3342703)) (node (node (lf 6509813785) (lf 1130512367516958732) (lf 6509813785) (lf 6509813785)) (node (lf 869299194305118384) (lf 9076861010750892507148) (lf 869299194305118384) (lf 869299194305118384)) (lf 13577312605488510795824) (lf 139648916504606)) (node (node (lf 1417261) (lf 1130531059885998102) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 7674674279463350894614) (lf 16040681671) (lf 16040681671)) (lf 14020088513050138345532) (lf 12214255646))) (node (node (node (lf 9597689991) (lf 7379562404179991855128) (lf 9597689991) (lf 9597689991)) (node (lf 101167217918116) (lf 140754334187576) (lf 101167217918116) (lf 101167217918116)) (node (lf 17248821471) (lf 9076734941847163109446) (lf 17248821471) (lf 17248821471)) (lf 3211569)) (node (node (lf 47832447000599) (lf 9371846809433940754486) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 6124994647185017716744) (lf 1548349) (lf 1548349)) (lf 15906726091) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 1130485979371716622) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 8707800029585975410702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419314385) (lf 918829986595848227)) (node (node (lf 8707655931444491223180) (lf 1130512369127571492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884082760) (lf 7305658340891777351716) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 9445881521099197104318) (lf 131952938975276))) (node (node (node (lf 1188989885655097348) (lf 7379481341585722294300) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 135801968320663) (lf 1130531063778312272) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 1108015258625015916) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 1253401) (lf 792718755695558664) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 1153018270757289992) (lf 16980091061) (lf 16980091061)) (lf 139104127393965) (lf 11678277678)) (node (node (lf 8486322024707295297670) (lf 1107970730014720014) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 96764808265748) (lf 114912455614601) (lf 114912455614601)) (lf 8523800631) (lf 1135039058432458864)) (node (node (lf 131403519221903) (lf 1130500274633703462) (lf 131403519221903) (lf 131403519221903)) (node (lf 16577716439) (lf 9076626836764408348708) (lf 16577716439) (lf 16577716439)) (lf 1157563658807279808) (lf 138550545711156)))) (node (node (node (node (lf 1204363) (lf 138552156323916) (lf 1204363) (lf 1204363)) (node (lf 106114751783085) (lf 1130512369932877872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827019) (lf 1153018272770555942) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 112710479093893) (lf 8264952087519248678956) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 1071986464089030764) (lf 12953526455) (lf 12953526455)) (lf 7986864231) (lf 3162467)) (node (node (lf 1286173) (lf 698136016963354636) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 1153056753664835592) (lf 17114325167) (lf 17114325167)) (lf 1974385) (lf 89620666892316)) (node (node (lf 15637880969) (lf 17181925396) (lf 15637880969) (lf 15637880969)) (node (lf 14027432139) (lf 7305649325995941199894) (lf 14027432139) (lf 14027432139)) (lf 206716105719864) (lf 100066027552796))) (node (node (node (lf 1351813) (lf 7379472332187444281368) (lf 1351813) (lf 1351813)) (node (lf 64325255864371) (lf 891813891691561016) (lf 64325255864371) (lf 64325255864371)) (node (lf 6376054815) (lf 140749300465712) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 95667109314694) (lf 9372026949020989390894) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056381) (lf 6051162634893771505672) (lf 2056381) (lf 2056381)) (lf 9076870068535266164902) (lf 3457393)) (node (node (lf 6510092317) (lf 1130531059214909452) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231119024) (lf 6051207674188580175886) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 141303419363565) (lf 810742501865848876)) (node (node (lf 59926672416805) (lf 137998776565782) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040648847) (lf 1153030366324899862) (lf 16040648847) (lf 16040648847)) (lf 1153060609606910140) (lf 14362001438))) (node (node (node (lf 10134610055) (lf 8855337958876459368472) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 1130531063107223622) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 1153051260267364422) (lf 876645) (lf 876645)) (lf 3391797)) (node (node (lf 47832447049751) (lf 129752774959212) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 8707538817509052563464) (lf 4094074925) (lf 4094074925)) (lf 68727060930637) (lf 3359103)) (node (node (lf 15369412773) (lf 792718756098211854) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789254) (lf 738672804676943892) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8892402629997261095088) (lf 1080959575597277230)) (node (node (lf 1433647) (lf 1130531060825522212) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 6789194542823244169252) (lf 15101206733) (lf 15101206733)) (lf 141304358904033) (lf 105564793733166))) (node (node (node (lf 900803497552822404) (lf 9371765730346996776988) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076626847213796245654) (lf 1130534362313244752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852597349) (lf 140753998102644) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 1677910025) (lf 891797947497889800) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8707691939896383438856) (lf 1564735) (lf 1564735)) (lf 9298240007368015970476) (lf 13691543628)) (node (node (lf 15637733541) (lf 90170355646484) (lf 15637733541) (lf 15637733541)) (node (lf 1712329) (lf 936857579513495572) (lf 1712329) (lf 1712329)) (lf 140204310421687) (lf 94568200896536)) (node (node (lf 8781505959783715651750) (lf 936839992360697894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577650839) (lf 891802893958037540) (lf 16577650839) (lf 16577650839)) (lf 3219847) (lf 123157516910646))))) (node (node (node (node (node (lf 90117) (lf 112163071557696) (lf 90117) (lf 90117)) (node (lf 1450033) (lf 1130533259983028262) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 9076734923155465437220) (lf 15101255881) (lf 15101255881)) (lf 3547567)) (node (node (lf 13624270987) (lf 864785690750451742) (lf 13624270987) (lf 13624270987)) (node (lf 31339772813337) (lf 140751448268880) (lf 31339772813337) (lf 31339772813337)) (lf 15906709733) (lf 3375433)) (node (node (lf 31337759285257) (lf 1130531058946473992) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309039) (lf 8707800026287440527368) (lf 4228309039) (lf 4228309039)) (lf 69826572574767) (lf 16912769148)) (node (node (lf 15637880999) (lf 108862053597204) (lf 15637880999) (lf 15637880999)) (node (lf 15638012041) (lf 1062963868517138452) (lf 15638012041) (lf 15638012041)) (lf 1144050111280234678) (lf 109961363914776))) (node (node (node (lf 872488965) (lf 138554572243056) (lf 872488965) (lf 872488965)) (node (lf 132504104607917) (lf 1062946279485440048) (lf 132504104607917) (lf 132504104607917)) (node (lf 137453853294746) (lf 1107976775718043686) (lf 137453853294746) (lf 137453853294746)) (lf 3162391)) (node (node (lf 918828892453707914) (lf 8855337969871575646252) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 1130538762238869612) (lf 12416622745) (lf 12416622745)) (lf 6912794663) (lf 3228009)) (node (node (lf 103364630364300) (lf 1130493675819008012) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115691389105) (lf 738667312487628812) (lf 106115691389105) (lf 106115691389105)) (lf 62129856913457) (lf 94568939094046)) (node (node (lf 1044936280432230536) (lf 792718756635082774) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15906480269) (lf 9076536757075279380502) (lf 15906480269) (lf 15906480269)) (lf 2089211) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 7084333434206809341976) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 1062950677531951160) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827031) (lf 1062950674914705464) (lf 1827031) (lf 1827031)) (lf 3326247)) (node (node (lf 29139004497941) (lf 9371765743541136310324) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 8707502788712033533960) (lf 1466539) (lf 1466539)) (lf 16175145191) (lf 3424633)) (node (node (lf 1351843) (lf 1130534357749841932) (lf 1351843) (lf 1351843)) (node (lf 1646725) (lf 7674584203072756809742) (lf 1646725) (lf 1646725)) (lf 141303419363537) (lf 1080958479508570156)) (node (node (lf 90673421238057828838834188) (lf 747687708499165220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065127054) (lf 1153049058022850582) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 14093884496544902398014) (lf 95669054717996))) (node (node (node (lf 13356032135) (lf 6641602571436743295004) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 108862053974086) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 1062963869054238800) (lf 1990885) (lf 1990885)) (lf 3178809)) (node (node (lf 118209782161559) (lf 137997836255240) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 8560027915313891016712) (lf 8389107741) (lf 8389107741)) (lf 132507057873101) (lf 3506559)) (node (node (lf 10847144907794593103878) (lf 1130517865209397262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 140747554865172) (lf 57729796874249) (lf 57729796874249)) (lf 137455464243378) (lf 1080962877555081268)) (node (node (lf 25841409253391) (lf 90170356301860) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 9076590807967389319204) (lf 1761367) (lf 1761367)) (lf 141304224555201) (lf 138550143057966)))) (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (node (lf 62126769446957) (lf 137999850307622) (lf 62126769446957) (lf 62126769446957)) (node (lf 1646745) (lf 1062939679798427684) (lf 1646745) (lf 1646745)) (lf 3260681)) (node (node (lf 42333143932939) (lf 819754091852234782) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362543157) (lf 1071984265065775208) (lf 4362543157) (lf 4362543157)) (lf 15906676901) (lf 3342673)) (node (node (lf 12416393353) (lf 1130534357481406472) (lf 12416393353) (lf 12416393353)) (node (lf 8523341871) (lf 8707908112678497615880) (lf 8523341871) (lf 8523341871)) (lf 13503584177088541540398) (lf 774708756306296856)) (node (node (lf 15637815461) (lf 138004279394324) (lf 15637815461) (lf 15637815461)) (node (lf 15638012041) (lf 1108015258624950292) (lf 15638012041) (lf 15638012041)) (lf 7986913385) (lf 131951596797976))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 96767426068528) (lf 3691421747) (lf 3691421747)) (node (lf 8389369933) (lf 9076626843361478115376) (lf 8389369933) (lf 8389369933)) (lf 3490079)) (node (node (lf 25840603750411) (lf 7084369475098456277038) (lf 25840603750411) (lf 25840603750411)) (node (lf 516139) (lf 1108016360619688046) (lf 516139) (lf 516139)) (lf 15638257831) (lf 3162479)) (node (node (lf 4362330141) (lf 1130500272888872972) (lf 4362330141) (lf 4362330141)) (node (lf 141300197728441) (lf 8560181039900245147660) (lf 141300197728441) (lf 141300197728441)) (lf 62129722499121) (lf 105564055535646)) (node (node (lf 11745452171) (lf 1130512368188047382) (lf 11745452171) (lf 11745452171)) (node (lf 16040730823) (lf 9076590800270807924758) (lf 16040730823) (lf 16040730823)) (lf 14020088513050675347548) (lf 11543085086))) (node (node (node (lf 2617434119) (lf 7379508360984463310872) (lf 2617434119) (lf 2617434119)) (node (lf 846777897163571364) (lf 1107986671322202139) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510321745) (lf 1153056756886061112) (lf 6510321745) (lf 6510321745)) (lf 3359023)) (node (node (lf 17044108140563) (lf 9298023804341949300790) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056363) (lf 1044909887320129544) (lf 2056363) (lf 2056363)) (lf 1080992019110461640) (lf 3375485)) (node (node (lf 1351717) (lf 140754333827084) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 1153012773601722382) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 132507057856689) (lf 819750800632234030)) (node (node (lf 130303739076749) (lf 828752501791981604) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1153056754604359702) (lf 62127843418185) (lf 62127843418185)) (lf 141304358887615) (lf 109962706092076))) (node (node (node (lf 1188989884648439812) (lf 9371720694350722990108) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107859607) (lf 140750777180230) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 9076861061328427384936) (lf 1892515) (lf 1892515)) (lf 3473723)) (node (node (lf 7896026202252887867526) (lf 1130493675550572552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 7674593206973476683784) (lf 16980123837) (lf 16980123837)) (lf 139104396091565) (lf 1335326)) (node (node (lf 11745419399) (lf 1071941932995690510) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 1044925280483049492) (lf 15638012103) (lf 15638012103)) (lf 8523800691) (lf 1144014371850010678)) (node (node (lf 91277957943850287122169870) (lf 140748495478820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419007622332438) (lf 8560118002699601379364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1157564759124213952) (lf 109963242962996)))) (node (node (node (node (lf 1138823) (lf 131954818023496) (lf 1138823) (lf 1138823)) (node (lf 1369155863667154990) (lf 828759096714264624) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 778323) (lf 6789194543922755797030) (lf 778323) (lf 778323)) (lf 3244301)) (node (node (lf 9887797121270128132100) (lf 8264925065921484406828) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115288719541) (lf 1108013062084804712) (lf 106115288719541) (lf 106115288719541)) (lf 7986815079) (lf 3375457)) (node (node (lf 1286299) (lf 1130538755527983112) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 1062924286635638792) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 1080953530968047640)) (node (node (lf 12416589961) (lf 10402824212) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 6125057705276382412822) (lf 1679437) (lf 1679437)) (lf 206716105818216) (lf 94568469331996))) (node (node (node (lf 1122437) (lf 1134990677302820888) (lf 1122437) (lf 1122437)) (node (lf 16308953267) (lf 1130538758212337712) (lf 16308953267) (lf 16308953267)) (node (lf 8523620447) (lf 9076870037741356564528) (lf 8523620447) (lf 8523620447)) (lf 3227941)) (node (node (lf 1215997190170861574) (lf 9371765740242601426990) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548467) (lf 17181925492) (lf 1548467) (lf 1548467)) (lf 16577781959) (lf 3375473)) (node (node (lf 6510092319) (lf 936833944040112140) (lf 6510092319) (lf 6510092319)) (node (lf 9445602264933595545776) (lf 1153051256375050252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13577312605488242360368) (lf 783720896249823267)) (node (node (lf 26941055131685) (lf 1062934734277804054) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624729743) (lf 9076626829067826954262) (lf 13624729743) (lf 13624729743)) (lf 141304224653501) (lf 12885426206))) (node (node (node (lf 10134560903) (lf 7527136356769936703512) (lf 10134560903) (lf 10134560903)) (node (lf 103366241173668) (lf 936857584546742342) (lf 103366241173668) (lf 103366241173668)) (node (lf 17248821457) (lf 8707908146763358076998) (lf 17248821457) (lf 17248821457)) (lf 3244337)) (node (node (lf 30238650327059) (lf 8855401025763917086774) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 7305586267904576503816) (lf 4362575925) (lf 4362575925)) (lf 16040943787) (lf 3473789)) (node (node (lf 12148121765) (lf 738675560569667598) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504384708614) (lf 8707908115977032499214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419314353) (lf 918829986596020270)) (node (node (lf 8707709976289488486540) (lf 936838892849070116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513271053890756684) (lf 7674593222366639472676) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 9408965512754617893054) (lf 138550008840236))) (node (node (node (lf 10268778631) (lf 7527055294175667142684) (lf 10268778631) (lf 10268778631)) (node (lf 7010591510958326464662) (lf 1062963871671484496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089999768121016482) (lf 140753326997612) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3375425)) (node (node (lf 1677910037) (lf 1130500272620437512) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 7305739390291907379208) (lf 12684992669) (lf 12684992669)) (lf 9298240007368016167116) (lf 12080930868)) (node (node (lf 11879637157) (lf 1130538755930636302) (lf 11879637157) (lf 11879637157)) (node (lf 15638012103) (lf 140749299908628) (lf 15638012103) (lf 15638012103)) (lf 7986667575) (lf 1144046257687216240)) (node (node (lf 131403384971407) (lf 1130504672680280102) (lf 131403384971407) (lf 131403384971407)) (node (lf 14967038103) (lf 7674737337554715590692) (lf 14967038103) (lf 14967038103)) (lf 3162371) (lf 139650057355316)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (node (lf 12953460911) (lf 936845489918836784) (lf 12953460911) (lf 12953460911)) (node (lf 2056415) (lf 8707800042780114944038) (lf 2056415) (lf 2056415)) (lf 3293455)) (node (node (lf 112711552966797) (lf 8855247897879028072492) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719513) (lf 1130534364192292972) (lf 106115288719513) (lf 106115288719513)) (lf 7449927751) (lf 3195235)) (node (node (lf 1946329101) (lf 85221546557452) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 76973598736396) (lf 1581121) (lf 1581121)) (lf 62129856946281) (lf 774708756574732316)) (node (node (lf 828759099600830600) (lf 738675561106538518) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980237) (lf 7674584207470803320854) (lf 13758980237) (lf 13758980237)) (lf 206715971502136) (lf 105563585773596))) (node (node (node (lf 1105927) (lf 7527046284777389129752) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 1130512370469748792) (lf 29140480991253) (lf 29140480991253)) (node (lf 8523603999) (lf 7674737348549831868472) (lf 8523603999) (lf 8523603999)) (lf 3211559)) (node (node (lf 1543675923) (lf 7084369478396991160372) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 6493884492663606050824) (lf 1564851) (lf 1564851)) (lf 1908841) (lf 3482023)) (node (node (lf 6510092313) (lf 1062934733606715404) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620096901296) (lf 6125057700878335901710) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 132507192107217) (lf 810742495423397932)) (node (node (lf 59926672416781) (lf 1107970730551590934) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978771065159878) (lf 8707800033984021921814) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139105000063164) (lf 15033171998))) (node (node (node (lf 11208351879) (lf 774704900767727644) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 1062958374113345606) (lf 31339772698647) (lf 31339772698647)) (node (lf 843843) (lf 1153056757825585222) (lf 843843) (lf 843843)) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 698134917183275016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074909) (lf 9076473698983914684424) (lf 4094074909) (lf 4094074909)) (lf 68727060930605) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 1130504671069667342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 891795194289242132) (lf 1646665) (lf 1646665)) (lf 9445818464106941382832) (lf 1135002774548742190)) (node (node (lf 26941189349415) (lf 1062939682415673380) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948557) (lf 7305703376888051138596) (lf 16174948557) (lf 16174948557)) (lf 141304358904001) (lf 109962840309806))) (node (node (node (lf 1006739467) (lf 7527136358968959959068) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 114359612112976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258149) (lf 3162439)) (node (node (lf 3825410071) (lf 1130512367248523272) (lf 3825410071) (lf 3825410071)) (node (lf 4362592311) (lf 8707754990291166740488) (lf 4362592311) (lf 4362592311)) (lf 9298226494919463764140) (lf 14362632278)) (node (node (lf 12416589991) (lf 91269867290644) (lf 12416589991) (lf 12416589991)) (node (lf 15638077641) (lf 1044943972181000212) (lf 15638077641) (lf 15638077641)) (lf 140204310323383) (lf 95667712540696)) (node (node (lf 8781442908838841073806) (lf 1130517866820010022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 8560226089090658467876) (lf 135804116066455) (lf 135804116066455)) (lf 3260675) (lf 131953610063926))))) (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (node (lf 35737416622125) (lf 1071947981182058534) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255833) (lf 1153035864822644772) (lf 15101255833) (lf 15101255833)) (lf 3178761)) (node (node (lf 7453250302387237781643) (lf 1008900880973791262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655861) (lf 140754334384208) (lf 3825655861) (lf 3825655861)) (lf 1908965) (lf 3408201)) (node (node (lf 3825410057) (lf 1062934733338279944) (lf 3825410057) (lf 3825410057)) (node (lf 4228309023) (lf 936823497069035528) (lf 4228309023) (lf 4228309023)) (lf 69826438291503) (lf 17046986878)) (node (node (lf 15637733513) (lf 138001997414420) (lf 15637733513) (lf 15637733513)) (node (lf 15638077641) (lf 1107999865461932052) (lf 15638077641) (lf 15638077641)) (lf 1112522164304265398) (lf 112160387203096))) (node (node (node (lf 1409359877) (lf 139654889193596) (lf 1409359877) (lf 1409359877)) (node (lf 16174817457) (lf 1130533260654116912) (lf 16174817457) (lf 16174817457)) (node (lf 6510321741) (lf 8707691961886615994416) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 7527046286980775231620) (lf 9371846803936382615596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526425) (lf 140753327317100) (lf 12953526425) (lf 12953526425)) (lf 16040927463) (lf 3309929)) (node (node (lf 2080563215) (lf 747682759690207244) (lf 2080563215) (lf 2080563215)) (node (lf 141300197744825) (lf 7674638245168773726220) (lf 141300197744825) (lf 141300197744825)) (lf 62129856716849) (lf 95668450738206)) (node (node (lf 1044936280432214152) (lf 1130500273559961622) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1062963875027697804) (lf 7305658333195195957270) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056435) (lf 131951865233436))) (node (node (node (lf 1543626759) (lf 7379481339386699038744) (lf 1543626759) (lf 1543626759)) (node (lf 64324987297813) (lf 1130533261190987832) (lf 64324987297813) (lf 64324987297813)) (node (lf 17114587351) (lf 9076861034940148318264) (lf 17114587351) (lf 17114587351)) (lf 3375405)) (node (node (lf 10182728842672787832836) (lf 8265006135112823734324) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466523) (lf 675614712372822024) (lf 1466523) (lf 1466523)) (lf 15638257865) (lf 3449251)) (node (node (lf 1368227) (lf 85221547343884) (lf 1368227) (lf 1368227)) (node (lf 1679493) (lf 8560027918612425900046) (lf 1679493) (lf 1679493)) (lf 141303419363505) (lf 1135001675037114412)) (node (node (lf 130303739125925) (lf 1130494776941264932) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770662473870) (lf 9076861016248450646038) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 14093884496544365527102) (lf 98967589650476))) (node (node (node (lf 7305658333200028598407) (lf 7084324429206577840156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855654) (lf 138001997791302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 9076861048134287851600) (lf 1876131) (lf 1876131)) (lf 3277113)) (node (node (lf 819738705199775878) (lf 698140414741495816) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559221) (lf 8707601867903835865096) (lf 12953559221) (lf 12953559221)) (lf 139104127639757) (lf 3539327)) (node (node (lf 10847144912192639614982) (lf 1044920335231418382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1477237857281687560) (lf 792723697592205332) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 8389566579) (lf 1144013272338382900)) (node (node (lf 34637770711055) (lf 137999716089892) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426780905495) (lf 1153018272636338212) (lf 65426780905495) (lf 65426780905495)) (lf 141303419248833) (lf 139649654702126)))) (node (node (node (node (lf 1138821) (lf 139650862661696) (lf 1138821) (lf 1138821)) (node (lf 1369129474381430828) (lf 1130538757541249062) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123159665246360) (lf 9076861023945032040484) (lf 123159665246360) (lf 123159665246360)) (lf 3293449)) (node (node (lf 42334217805837) (lf 918839882200645662) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 1130534363923857512) (lf 3825639449) (lf 3825639449)) (lf 1876133) (lf 3359063)) (node (node (lf 1269787) (lf 85221278908424) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1044909888126124040) (lf 8523341855) (lf 8523341855)) (lf 17114734831) (lf 783715955561054232)) (node (node (lf 12416491657) (lf 129752774836244) (lf 12416491657) (lf 12416491657)) (node (lf 1679563) (lf 140753461166100) (lf 1679563) (lf 1679563)) (lf 7986913337) (lf 138548666662936))) (node (node (node (lf 2483200005) (lf 774702701744472088) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 138000521396272) (lf 12282405043) (lf 12282405043)) (node (lf 6241755165) (lf 8707800048277673082928) (lf 6241755165) (lf 6241755165)) (lf 3277089)) (node (node (lf 9961448981879698046982) (lf 7379517380278345973806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417835) (lf 1130538762373087342) (lf 417835) (lf 417835)) (lf 16577847527) (lf 3244399)) (node (node (lf 6509813789) (lf 828747552983023628) (lf 6509813789) (lf 6509813789)) (node (lf 141300197728433) (lf 8707800028486463782924) (lf 141300197728433) (lf 141300197728433)) (lf 62129454063665) (lf 123156241842206)) (node (node (lf 15772016811) (lf 936833944711200790) (lf 15772016811) (lf 15772016811)) (node (lf 14027382927) (lf 1153018271696814102) (lf 14027382927) (lf 14027382927)) (lf 14020088513050675347516) (lf 11677319198))) (node (node (node (lf 4764917767) (lf 7084369463003828371480) (lf 4764917767) (lf 4764917767)) (node (lf 846777897163571364) (lf 1130538758749208632) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585320401457348688) (lf 8707800060372300988486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327)) (node (node (lf 30238650343447) (lf 9371810780636921724982) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056347) (lf 1062924286098046984) (lf 2056347) (lf 2056347)) (lf 7449976939) (lf 3391869)) (node (node (lf 10773132750418740527108) (lf 85221680775182) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027664485213765386246) (lf 9076590795872761413646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 141303419347153) (lf 819750794189783086)) (node (node (lf 6936768500368374268044) (lf 1130504672546062372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 6494001601647080685604) (lf 62128917192781) (lf 62128917192781)) (lf 9445881521099734106334) (lf 112161729380396))) (node (node (node (lf 9740205143286557491204) (lf 6641611578635998052380) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135802102669479) (lf 140754334302278) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 1153051262549065832) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 963870386017198214) (lf 747682759421771784) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058221) (lf 8560036922513145774088) (lf 12685058221) (lf 12685058221)) (lf 132507057627309) (lf 11544059948)) (node (node (lf 12282290311) (lf 1130534357884059662) (lf 12282290311) (lf 12282290311)) (node (lf 13490512009) (lf 90167738400788) (lf 13490512009) (lf 13490512009)) (lf 8523800679) (lf 1144024267454660680)) (node (node (lf 97318524477583) (lf 140754334023716) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104422856248573974) (lf 8707691955289546227748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9482770506746634698944) (lf 112162266251316)))) (node (node (node (node (lf 1204359) (lf 123158993305676) (lf 1204359) (lf 1204359)) (node (lf 1369155863667154988) (lf 1130504673351368752) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 778315) (lf 792724801667334182) (lf 778315) (lf 778315)) (lf 3260685)) (node (node (lf 9887797121271134789636) (lf 8855220876281263800364) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416639157) (lf 1130538761970434152) (lf 12416639157) (lf 12416639157)) (lf 7047274567) (lf 3490145)) (node (node (lf 1269907) (lf 140747891343368) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 9076861008551869251592) (lf 12819292335) (lf 12819292335)) (lf 17114718383) (lf 1134996726496591896)) (node (node (lf 15637881009) (lf 16845275156) (lf 15637881009) (lf 15637881009)) (node (lf 59928820162573) (lf 6493992586751244533782) (lf 59928820162573) (lf 59928820162573)) (lf 1693418338862825528) (lf 95667980976156))) (node (node (node (lf 11074117765) (lf 6420241640352802766872) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 140749300785200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338079) (lf 1153052358302613552) (lf 6510338079) (lf 6510338079)) (lf 3260709)) (node (node (lf 11745222795) (lf 7379562416274619760686) (lf 11745222795) (lf 11745222795)) (node (lf 1548459) (lf 140753998405750) (lf 1548459) (lf 1548459)) (lf 16577781927) (lf 3408241)) (node (node (lf 4362313753) (lf 1130517865075179532) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 1153052355886694412) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 13577312604388730732592) (lf 783720904101576748)) (node (node (lf 24741897609229) (lf 1071941933532561430) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040681615) (lf 1153022669743390742) (lf 16040681615) (lf 16040681615)) (lf 140754468946156) (lf 13422362654))) (node (node (node (lf 11208302727) (lf 9298023787849274884120) (lf 11208302727) (lf 11208302727)) (node (lf 103366442524836) (lf 1130517868967493702) (lf 103366442524836) (lf 103366442524836)) (node (lf 140752589668560) (lf 1044943972986585158) (lf 140752589668560) (lf 140752589668560)) (lf 3309873)) (node (node (lf 47832446984211) (lf 9371909859828724056118) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 7674521149379438624776) (lf 4362575917) (lf 4362575917)) (lf 9224444023324234301610) (lf 3506557)) (node (node (lf 15369347237) (lf 747682759824424974) (lf 15369347237) (lf 15369347237)) (node (lf 14430052551) (lf 9076861011850404134926) (lf 14430052551) (lf 14430052551)) (lf 141303419117745) (lf 1008901984982138926)) (node (node (lf 8707709974640019669132) (lf 1130517866685792292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271053890756680) (lf 8560036937906308562980) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 141304359002337) (lf 139649520484396))) (node (node (node (lf 10268778629) (lf 8855220867485170778140) (lf 10268778629) (lf 10268778629)) (node (lf 9076653869361651925158) (lf 1130533262801600592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1153056760375722092) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 13745439023113) (lf 828747552714588168) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 7674674271766769500168) (lf 16980091053) (lf 16980091053)) (lf 9298240007368016167084) (lf 12215148598)) (node (node (lf 12416508069) (lf 85222217662484) (lf 12416508069) (lf 12416508069)) (node (lf 13490512009) (lf 936849882931986452) (lf 13490512009) (lf 13490512009)) (lf 69826975031351) (lf 85772107743256)) (node (node (lf 131403384938639) (lf 891803996086911014) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650887) (lf 8560181053094384680996) (lf 16577650887) (lf 16577650887)) (lf 3187075) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (node (lf 16174686383) (lf 1130517867491098672) (lf 16174686383) (lf 16174686383)) (node (lf 1826971) (lf 8707908129171172032550) (lf 1826971) (lf 1826971)) (lf 3326223)) (node (node (lf 774704907278172292) (lf 9371756731943835041836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416639129) (lf 129752774901868) (lf 12416639129) (lf 12416639129)) (lf 7449927719) (lf 3342691)) (node (node (lf 85837127663780156267462668) (lf 137998104690700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592313) (lf 7305649320498383061004) (lf 4362592313) (lf 4362592313)) (lf 62129856946257) (lf 783715955829489692)) (node (node (lf 1044936280432230564) (lf 1130493676490096662) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15906513101) (lf 8560027923010472411158) (lf 15906513101) (lf 15906513101)) (lf 1024123) (lf 109961632350236))) (node (node (node (lf 1006706695) (lf 8264916047727113371672) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 936849887965347896) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101321431) (lf 8560181064089500958776) (lf 15101321431) (lf 15101321431)) (lf 3227943)) (node (node (lf 97866870866067) (lf 8264961099116549947444) (lf 97866870866067) (lf 97866870866067)) (node (lf 1564843) (lf 7305541231908302716936) (lf 1564843) (lf 1564843)) (lf 7047274569) (lf 3252619)) (node (node (lf 1297071879068287000) (lf 1062926486128656396) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 581699) (lf 6493992582353198022670) (lf 581699) (lf 581699)) (lf 141303419363561) (lf 819749701120606252)) (node (node (lf 59926403915789) (lf 1130538756467507222) (lf 59926403915789) (lf 59926403915789)) (node (lf 999913480043151502) (lf 9076734915458884042774) (lf 999913480043151502) (lf 999913480043151502)) (lf 2089087) (lf 16107044894))) (node (node (node (lf 13355835527) (lf 783712100156686364) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 1130533262130511942) (lf 65424767508519) (lf 65424767508519)) (node (lf 106994141370981130044981282) (lf 8707908152260916215888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031)) (node (node (lf 84023517438318590189256710) (lf 1130480481410842632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107765) (lf 1153003977105915912) (lf 8389107765) (lf 8389107765)) (lf 62129722466349) (lf 3408255)) (node (node (lf 1368103) (lf 891797947900542990) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 936831191234035732) (lf 57729796874311) (lf 57729796874311)) (lf 9445818463007429755056) (lf 1144009973803499566)) (node (node (lf 26941189316623) (lf 1130533259848810532) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 7674638258362913259556) (lf 15101206729) (lf 15101206729)) (lf 141304358772929) (lf 112161863598126))) (node (node (node (lf 9597722763) (lf 8855301932278463594524) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 138002668879952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852630117) (lf 3227975)) (node (node (lf 31337759301641) (lf 936833943771676680) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592303) (lf 891787500795248648) (lf 4362592303) (lf 4362592303)) (lf 9298240007367613317292) (lf 15033720928)) (node (node (lf 11879637129) (lf 137999849668628) (lf 11879637129) (lf 11879637129)) (node (lf 14027399305) (lf 1062958370958917652) (lf 14027399305) (lf 14027399305)) (lf 140204310192311) (lf 98966247473176)) (node (node (lf 8781505959783715651726) (lf 1044926383417786406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108007568553853078) (lf 8707800041680603316260) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3449251) (lf 138550679928886))))) (node (node (node (node (node (lf 90119) (lf 123158187999296) (lf 90119) (lf 90119)) (node (lf 62125695688749) (lf 1130534359494672422) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843401) (lf 8707908128071660404772) (lf 1843401) (lf 1843401)) (lf 3211529)) (node (node (lf 1155085) (lf 864786790262095902) (lf 1155085) (lf 1155085)) (node (lf 4362543159) (lf 1062977065811017832) (lf 4362543159) (lf 4362543159)) (lf 15638241445) (lf 3490125)) (node (node (lf 10268893321) (lf 1130533257969762312) (lf 10268893321) (lf 10268893321)) (node (lf 8523341879) (lf 9076734907762302648328) (lf 8523341879) (lf 8523341879)) (lf 110621361578709332567834670) (lf 734172511369134104)) (node (node (lf 12416589989) (lf 114359611818004) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 1062977062656868372) (lf 14027399305) (lf 14027399305)) (lf 1144050110474928310) (lf 117657945423896))) (node (node (node (lf 2483101701) (lf 6346382606463792283672) (lf 2483101701) (lf 2483101701)) (node (lf 1080969475564880044) (lf 1071953478740197424) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8389402717) (lf 8781478938181588418608) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 918828892453707908) (lf 8855355984270085161004) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 864792845495992472) (lf 140754334613612) (lf 864792845495992472) (lf 864792845495992472)) (lf 16577798375) (lf 3342697)) (node (node (lf 86441664369572064459407374) (lf 1130494775330652172) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744817) (lf 792710508016173068) (lf 141300197744817) (lf 141300197744817)) (lf 62129722695761) (lf 98966985670686)) (node (node (lf 3154485291) (lf 1130504671606538262) (lf 3154485291) (lf 3154485291)) (node (lf 14027415751) (lf 1153012774138593302) (lf 14027415751) (lf 14027415751)) (lf 2056427) (lf 138548935098396))) (node (node (node (lf 2617368583) (lf 6715425574329711493144) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337380) (lf 1130534360702631992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2089183) (lf 1153052358839484472) (lf 2089183) (lf 2089183)) (lf 3391789)) (node (node (lf 10182836929063844724740) (lf 7379562420672666271798) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2056371) (lf 891787497707831304) (lf 2056371) (lf 2056371)) (lf 16175145189) (lf 3187075)) (node (node (lf 1400995) (lf 137998105477132) (lf 1400995) (lf 1400995)) (node (lf 125358017413252) (lf 738668411999256590) (lf 125358017413252) (lf 125358017413252)) (lf 141303419347177) (lf 1144008874291871788)) (node (node (lf 97318390243469) (lf 792723704772952100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1153051257046138902) (lf 1712209) (lf 1712209)) (lf 115457101795695841518534718) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 1107994370387132486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 8781713156148537688168) (lf 1925351) (lf 1925351)) (lf 3359035)) (node (node (lf 963853893275631750) (lf 1130485978969063432) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559213) (lf 1153011673687425032) (lf 12953559213) (lf 12953559213)) (lf 132507057823949) (lf 10939990040)) (node (node (lf 88859811120685952352403462) (lf 1130531059349127182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 891802890870751252) (lf 14027399367) (lf 14027399367)) (lf 8389566517) (lf 1008906383028650038)) (node (node (lf 61026049777679) (lf 1107975678689460260) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672326) (lf 7305739405685070168100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1157564759124345056) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333678124) (lf 140754334040102) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 778333) (lf 140748495159332) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 9887652997285959254020) (lf 1144037459110920222) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543129) (lf 127553751646312) (lf 4362543129) (lf 4362543129)) (lf 1892455) (lf 3424599)) (node (node (lf 237595) (lf 137997837041672) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 9076842994153359736840) (lf 12953575607) (lf 12953575607)) (lf 140203907735727) (lf 810737553325326360)) (node (node (lf 15637880997) (lf 130852286480404) (lf 15637880997) (lf 15637880997)) (node (lf 1925323) (lf 17180819476) (lf 1925323) (lf 1925323)) (lf 7986815033) (lf 139648178307096))) (node (node (node (lf 9463472261) (lf 864774695634059288) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 1107982273275625499) (lf 12148170899) (lf 12148170899)) (node (lf 8389369885) (lf 1062946276868194352) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 1215988393071165446) (lf 7896026214343152943150) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 94905178124558540946620442) (lf 140754334629998) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16040911047) (lf 3285391)) (node (node (lf 4362330137) (lf 891797947766325260) (lf 4362330137) (lf 4362330137)) (node (lf 141300197695665) (lf 1062926485658894348) (lf 141300197695665) (lf 141300197695665)) (lf 13577312605488510992464) (lf 138549404860446)) (node (node (lf 8633859947400709554314) (lf 1044920335768289302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730767) (lf 7305739397988488773654) (lf 16040730767) (lf 16040730767)) (lf 14020088513050675216444) (lf 12080021534))) (node (node (node (lf 4765048839) (lf 7379517368183718068248) (lf 4765048839) (lf 4765048839)) (node (lf 103366442524850) (lf 140749837656120) (lf 103366442524850) (lf 103366442524850)) (node (lf 15101321425) (lf 936857581929496646) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 47830836387863) (lf 7896107283534492270646) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 140746615324680) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040960235) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 698140415144149006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 1153018271159943182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141303419347121) (lf 864786796906020910)) (node (node (lf 8707709976289488486564) (lf 891802896575283236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 6789149506826970382372) (lf 62128917192777) (lf 62128917192777)) (lf 9445881521099733975230) (lf 123156845821996))) (node (node (node (lf 1188989885655097350) (lf 7084333436405832597532) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 135802102669463) (lf 1044949473161969744) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925283) (lf 9076870070726705397868) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 963870385950048390) (lf 1130494775062216712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 8707610875103090622472) (lf 12685058205) (lf 12685058205)) (lf 139104127590605) (lf 11543273516)) (node (node (lf 15503646887) (lf 137998239694862) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 140748494503956) (lf 14027399367) (lf 14027399367)) (lf 8523800663) (lf 1144037461594194016)) (node (node (lf 131403519221927) (lf 792724804284579878) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038151) (lf 828752499174735908) (lf 14967038151) (lf 14967038151)) (lf 1157564758318907584) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 131955086458956) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 891809493645049904) (lf 11879702701) (lf 11879702701)) (node (lf 778267) (lf 9076590809066900946982) (lf 778267) (lf 778267)) (lf 3162383)) (node (node (lf 112710479093899) (lf 7527082324569524437036) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107974297) (lf 140754334580840) (lf 101717107974297) (lf 101717107974297)) (lf 7047274535) (lf 3514795)) (node (node (lf 1269899) (lf 140754333794312) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 1153051256106614792) (lf 17114325175) (lf 17114325175)) (lf 9372026984762366017710) (lf 1144003925751349272)) (node (node (lf 15637815433) (lf 138005219033108) (lf 15637815433) (lf 15637815433)) (node (lf 100344827939109294114947084) (lf 6789140491931134230550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 206716105818168) (lf 98966515908636))) (node (node (node (lf 1155205) (lf 7084324427007554584600) (lf 1155205) (lf 1155205)) (node (lf 31339638579237) (lf 140754334122032) (lf 31339638579237) (lf 31339638579237)) (node (lf 8523604055) (lf 1107982273276182576) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 11745222791) (lf 9298239972726016966702) (lf 11745222791) (lf 11745222791)) (node (lf 1548443) (lf 140754334695542) (lf 1548443) (lf 1548443)) (lf 15503777959) (lf 3441009)) (node (node (lf 6509797401) (lf 1044920335097200652) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151792) (lf 738668406630416398) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 132507192107241) (lf 783720897659125804)) (node (node (lf 26941055082509) (lf 1130534358420930582) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 9076689879462610255894) (lf 14966907023) (lf 14966907023)) (lf 140754468946108) (lf 13690830878))) (node (node (node (lf 13355786375) (lf 9371810764144247308312) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 1044943975603830854) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 9076861042636729712710) (lf 843877) (lf 843877)) (lf 3375413)) (node (node (lf 30238650327047) (lf 9371846814931498893376) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389140541) (lf 8559964864919107715080) (lf 8389140541) (lf 8389140541)) (lf 1941613) (lf 3539325)) (node (node (lf 12148056197) (lf 1130494775464869902) (lf 12148056197) (lf 12148056197)) (node (lf 13490512007) (lf 1153052356020912142) (lf 13490512007) (lf 13490512007)) (lf 9445818464107210014896) (lf 1080959579020197934)) (node (node (lf 8707709976289488437388) (lf 1044925283906158628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 9076545771971115532324) (lf 14027432137) (lf 14027432137)) (lf 141304359002305) (lf 98967723868206))) (node (node (node (lf 13490135177) (lf 6715425576528734748700) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361651925142) (lf 1071971070926241872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 1108016358136643694) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 31337759301653) (lf 1130504670667014152) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 8560117987306438590472) (lf 16980091037) (lf 16980091037)) (lf 8855504637150434525356) (lf 12886237248)) (node (node (lf 11208532105) (lf 137998775795732) (lf 11208532105) (lf 11208532105)) (node (lf 128106595147913) (lf 1062950674377408532) (lf 128106595147913) (lf 128106595147913)) (lf 140204310421719) (lf 10200793112)) (node (node (lf 7010555477762724118670) (lf 1130512369261789222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430036119) (lf 8707755005684329529380) (lf 14430036119) (lf 14430036119)) (lf 3195139) (lf 109963377180726)))) (node (node (node (node (lf 729663413244969092) (lf 138553498501216) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953460909) (lf 1044931880975925296) (lf 12953460909) (lf 12953460909)) (node (lf 2056395) (lf 9076861025044543668262) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 918820095354028164) (lf 8265006130714777223212) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953526453) (lf 138004547928172) (lf 12953526453) (lf 12953526453)) (lf 7986798663) (lf 3178857)) (node (node (lf 10537353356) (lf 698140415009931276) (lf 10537353356) (lf 10537353356)) (node (lf 4362543153) (lf 7674584201973245181964) (lf 4362543153) (lf 4362543153)) (lf 62129856946225) (lf 810737553593761820)) (node (node (lf 1044931881714614408) (lf 747682760361295894) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027432077) (lf 8781388851895389683734) (lf 14027432077) (lf 14027432077)) (lf 1040507) (lf 112160655638556))) (node (node (node (lf 1543577607) (lf 9297933715856727310360) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 1130517868027969592) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843423) (lf 9076689898154307928120) (lf 1843423) (lf 1843423)) (lf 3260711)) (node (node (lf 15944596496403) (lf 8855256909476329340980) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564827) (lf 8559919828922833928200) (lf 1564827) (lf 1564827)) (lf 7584161865) (lf 3375481)) (node (node (lf 303139) (lf 1130533258238197772) (lf 303139) (lf 303139)) (node (lf 1679561) (lf 6789140487533087719438) (lf 1679561) (lf 1679561)) (lf 132507192074449) (lf 918828892922937388)) (node (node (lf 90673421238059478307651620) (lf 140747891458070) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074081079438) (lf 1153035863883120662) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 14093884496544902529118) (lf 16912449566))) (node (node (node (lf 11208417415) (lf 918820090991067164) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 1071965573368102982) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892581) (lf 1044949470544724048) (lf 1892581) (lf 1892581)) (lf 3408183)) (node (node (lf 84023517546404981246148614) (lf 698136016694919176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 6493992579054663139336) (lf 4094009373) (lf 4094009373)) (lf 68726792233005) (lf 3441023)) (node (node (lf 10846928735012479320070) (lf 1130512367651176462) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1044917583901540372) (lf 44535120453641) (lf 44535120453641)) (lf 1990771) (lf 819754099167117364)) (node (node (lf 61026184060967) (lf 1071946881670430756) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079633) (lf 8560081973902582349860) (lf 16175079633) (lf 16175079633)) (lf 141304224686305) (lf 123156980039726))) (node (node (node (lf 13624254603) (lf 9298023790048298139676) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 1107999867945271376) (lf 1515577) (lf 1515577)) (lf 7315693605) (lf 3293511)) (node (node (lf 1677893641) (lf 1130517864806744072) (lf 1677893641) (lf 1677893641)) (node (lf 4362592287) (lf 9076689871766028861448) (lf 4362592287) (lf 4362592287)) (lf 1957999) (lf 16107044899)) (node (node (lf 15637815463) (lf 96767425511444) (lf 15637815463) (lf 15637815463)) (node (lf 1908937) (lf 1107994367903711252) (lf 1908937) (lf 1908937)) (lf 1144050111280365782) (lf 100065759117336)) (node (node (lf 8781505959783715618958) (lf 1130531060959739942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843415) (lf 8781587017975575740452) (lf 1843415) (lf 1843415)) (lf 3482023) (lf 139650191573046))))))
set_option maxRecDepth 524288 in
private def p23319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c27b406f80de00040384d978952120c60285471b2b0dac2654d8f97f605c46c78bf29b27128c68c4d918c721b1c3028d7d00d5363e0218d7d00d6183c33886811b1212ac2418ce5069b151c602417197f60d340b84d8d832a2f721a6c4a906e60d641fb83f51736300c01f8d7b0c1a1a44320834d17a6360e0a084a104c605921a6c4a906e60d641fa8c031b0a060c5f4417197fa2fcc5fd80431afa01ac30686910c8205c412b8d7717a612ac30786710d020cf46c18b9b1aa6300c6c6849b17fe30142e4853d02d20cf428b846d069a0f8c2bf4d8d9afa34626c5c31f0521360e0218d7d00d61834348864102e2095c6bb8bd30c1e19c43588d7f1806127c68c4d778282128c0b24171808635f4035860f0ce21ac4340833d1aee2e6c6a98c0302e236226bbc60f0ce21ac430386c90d36360c5f48d6d1aed36266888bd29b07360c6c3cc031b0b16346004d83867a129c6bf83f917a6160c2c281410946157c22e84cd17fe36062e48c0482e312ac0a2833d02e205fc0ec8bdd180a360424d8bff0b92160c1f1834c9b030cf41a883e30b0616f42e48bff099a147c2834d7f8956051413883f902e2160c0bf81d90b7a2f7460285c917fe133428f849b0a0d35f60128b689af701bc6bcc0f516d1341e0a080fd04b6341c0374d7783062f4a6bac53d180935ce0ee81629a4317242518141067a34842c1846d07c6145c1a881d91ae319fc6b481629adf01bc6b6c60f1ad719c43408d109abb35743214d698d2219026b3c14102ca355c0b18257180607646b2c4ad0b9234846b1c46d0a2d0fce1f984229ac3336c34f4d5f83be058a6aec6710d020d3a6adc243018d001601f80df000a01b26acc0f900d9355e1318d409aab009c0118b1e9aa7127c1f283509aa31a443064d4f896609ee02b835884f309e415d827a81bb011409280dc814f04fc0534d41828235026a6c63d1a971af430c4d4987ee0d626a3c00f001603926a2c00b01cd350e0a081631a0a01b26a0c4970096059269fc141017603dc12d81651a7b037c31f82558d5e1892128c2550566094269dc3df1a7310fc22a4cab863232aa27ec37b01db121426540e981da005407444f9871a0ef2230c4fd08c213e235dc6d30c931aec3244d37891a056a69ac07d013934ce27f83ba9a630c541394d2f8ce21a9a696c5f50d3d053e09f802b037a053a695c07d017134a622184229a4f168c2d085ea8b0f325c16785610469160e2c184690b0d349625a817099870c4466146e5856a0af410f83368cf31b94337c2af0cf219ba691c2670dbe198636286609a4312b42e485808247044c09145cb8b96347e18885169a3b01f404f4d1b8226045c04f4d19808633da03fc07f013d345e12e81649a2b010c0138cf68cf718142fac5f50cf60d3a689c01708e53446251834f867a0d3a687c33d009e0d42686c2b705920732685c145096211ca684c14101f2098c0348d0782ca341633b860499cf0d7c6734d03856e108a680c11b01fe1dd267fc383099533f621f83bc99f701ac318c6310d92181a329c6bd0ca533e626081630cee1a7a679c6c70c9d339e6738cf300d533de19e834f00d633d633d8cf38d8e1812678ca2d0b1628ca677c58b150133b61b1835d11f506a60d481f699d704943da4ce988e616942114ce7867a050431c867b02ca15cc1a84ce586fe132a671c7a5025a1ef2670c289051e231a190c2fd0641337e36886c38b2e17f62fe86c286970cf41a54cdd8c5e336e363867a99b304fc0a745ad8b3a16b266bc05300f133563bb812b0f01334e0288057077916ae2ce85aa99a3016c665497592ea239407988e092eb03fc07c8974999f167416e85ac999b12942654ccb80c60ef2053c23f08f600b40a840a38c721b1c331400d814600340534cc98b3e15bc2df4cc785c2137c2d84cc58bba0bac19d45f9888217e2661c1a9043207f22fcc5a30bba16de18985d0867716842db433986760ac419c45f7801217e42fb469399021a4a64dc2191935330618c85d2997f11ec0a74cbd87ea0d622e9c5a30ba5199635786649977050c01c801e92db1b2430f46ab8d8e1aaa1d4c3a70752108a4b5c96d12d6108a65cc48d00720d1a65bc6c90c6132d61fb836f06b1021608b808499670eb41d581fc996305140b84caf85e60482656c2a505ce087c1984cab8b46111c28a85d09953051425b81708c271af43094ca78226329a310c6af0c4116e62d085b88d1b1b6c34646478d9e191a347c5fd0d1d32960898ca4994f0ba40914ca585ee048a64cc56705ba16ba36cc21b193114c636c85309947129c2654ca1895a160236cc6d90db61aca35ccc8d09b61b4c29885ff8bfe1ae2646c2df1919327e64086ca993b1b743668c9299370b9c1984c9385b6324a64cc2a50661189e1508626992f051c0a482ce992b168417a84f10b7532162ce8c849927167421785670b5d321e17d8c86992319d419046598d9e1962647c4db0381323621784db0b61322e2ce828b0ace0c842d686758d9a19d2644c2ef0241321e1158266990b10bc2d74c838c5e19de36386388c071b9419086030ced1a662fa869908b9193635d864c8c971b6c32546cd8d9e1b32315c6970c55320636d86d898ff0a7c313c2e50661026e089809b05e6048a300c6010c4d31f617b81218226048226ac4d50592108a63dc38f0775) (ReplayFast.packedGroup 6 0x9401f817106c20d3403682a5053a181c30288c70d921b1c30f862301b604ac062434d807e05c419e8361109e09b46018cf51aa505c65fd84191ba22fec1a68171163e2e6a0b8c47d0d36098c601847d04ae1a6c020814108322fec1a684a902e20d6c65e83f500ba16142c18b4308c6132c0ca85190a1a2f7430c8bff03ba12740b1447d88322fec0ca8bdd090a11f258fc0611b4d211607c8068876f0edc211447d8d360504020847d180612840b286390d8e18141a68d7d108a01845cd8d7900d1211634d8141008211f460184a102ca2fec1a68da7173603e46be86390d8e181434d804100d111f60b8835b17f60d3425484cb0a321a6c0208141069a2fec65e861900ba11f40af46a980c20fec1ac46198c7a1af430c86390d8e193c302869b00822fec1a68cbd1afa01745a181dd042601a409780b28d372fec5e981830831198e0258d3e88332fec1a6841900ae369c5cd8cbd180612a40b8835b06b20f8c6e48be888fb07745a1441988322fec1a68d891b1e066a20ccbfb069a018c5f48cbd1b0d0d365fd841915c206641a6841915c2014c5cd8be900e630045b48251048603dc3be4419869a00ec5fd8d7d18022da420c848f095612942538bd317fe300c0a0858d17d2373c6de8bdc88332fcc0b8834d17f612141ad8b691afa00ec26584191b9e060c5ee8bd3094611f46018d99173601645a18dbb1ae511f61a6803b02e22fcc5fd835b090a132c20c8dcf17ba060c5e984a300160d1c6008017067a11f460245078d921aa223ec1410a320e4c24289d50a7a151c5ff8bfd03be133423e81630c76190c36486710d521a6c35884e108ba141c0dd855f0b7a2c7c2bf847307360fc426a441997f6363c1a6803b1ab6017c4228b9a87870e3421143bf877e10641e1434d97e6198c1a64dd183322b82331cdcf0cc5185e36386169b9f06545fd46ad8d7a1ab2331cbfb03322f745fd8ae1008635f45b48663091e12ac2528bd317fe05046dec1df02c636ee31c86c70c0a36c607f80689b33010c07a80bb0fd5198e5ee8ae117f605c41ad848503062f4c251814109962da46be804301fe198a6baccf3042134f60848db08fd7098c1f28d3d1aed198e034860d0d2219040b181df1ae915060a08dba869b2fcc5fd8663069a065c570434d97e60d345e98bfb17d235f40278b69020615042538c031a2e152e31c86c70c0a01a22a0cbf3069a2f4c3f58b9b17f605c42428be91afa198c027835b099615042a58bff17fa133403484a3009e050419e86070c1a1b24348869b0c82345c6bb8c0304ae0fe42c2855f1b3211723f5cbe91afa013c6e680fd0fd618ea331c34d1ab62b84331810702e20d6c6bf4d9587c60d4a6c6c5d91b0b110422a4d7f806601e26bdc1250165198e1a68bd3009e2fa45ee8b9b1b9a18e4363866304b62da407b8c010486362a6adc06703350d365fd834d008635ea422c84517d10d365f48d5b069a35fc60146678db6199c1574d7f9b0a2fa21a6cbfb095605c41ad83f904e21614231818509962b846be834d00d2040c5b4434d8c1e19c43588d7f069935ee0c28ae09ab72fec0c28b9b17d22b84422cd7d01fa01a430387eb8d92187c5b48c010176356a0b8cbfb02e21fac422805d1686015c57080611736018c5e9803b1b1a0dcc0a084a903ba35ec30686910c8235cc0af84a1093a095c6018bff07ea160c2c2850d08c6132a422c06100ae018c570803b00ba2d0c5e98be9173603f412d884517ba341c24e8bff1b2315046c4c4a91b2921160a081dd00de34140af47eb82e22fec3f5819917f605c43f58ae1108a2f4c5f984a31b12363402c8b43007636446b9c1411ae536265708b9b01f22b846be803b00da183c338868100762fcc4228d889adf2ffc6c08582908b060c3f5c7eb00e60154028805317362fa41c580fb17a62fa45cd825b1686213c0cb8bdd03ba36f442247eb97e62b846b78be900761fac02f8bd31afa04146b647eb97d22e6c07e87ea9b97120c267853709ed1fae1bf87ea9adf2fcc01d8dcb00be2f4c57080f11add372e2058bf300762fa45cd80f115c235f4036860d0d2219046e68dcb17a5373612d8d769b972e6c02d8ceb168537265b4818517a6012c2508d3e9ad7013c6b58d769b8f35340584dc5809e345c6b5cd6b0c85370e17381cc8fd72da45f48c0104a2090c425417182e22b845fd81990fd537060798b689b6f0d441f180e88fd736dc1c58be905120a3c14687eb0fed36fe0588d4b0cf91fae3f58801045a0b941254dbd9a620c5416181f69b73336c1a84db7830a36dc6dc8b9a9b77058c1098cf399e618e26dcc38b020e1e0a6dbc38b17a62fa412d80c9032e2f7418f88010fee0c3c13982b3066135d66ba8bfe9b6b1b1c3114db384b605926d0c0371b4136c61fc826f01d136be0218d6d9ada01b26d6c38d0781345e0a08d169b570f8c2c14da98176037a6d3c4a906e635226d2c46b003d368e19e82631aa635dc6b4cd690cfd36861d183469b3b0e6c2114d95890a365265ec4a706e632f26cdc49b069d05c65fd8d9b02e10d361a68bfc99eb33d40374d9b9b360d3423a8d9d095236526cfc4571a3136765f98d9b008611d46ce806b004235541d1837f068d367622b867a9b372ff46ccc47d1801365e364869b08b9363e2a98c0482e32fec0b88d971b1d345e2508d1680e3)) (q (ReplayFast.packedGroup 6 0x1ee43d887af0ae60a145f84d5384f2350c6a68d3d0ff204b43cc4d4d824a2e4a6a1c125172d34f612d825d174534de0198c9a8d4f011c3534d2d892e058a692c4af06b134865f5835d17cd34465a2835d168134265ed835d17bd33e602381dd02c635340594ce7809232d2654cca913a933961c9839517ee33262448346993312542968c98998f14b42958c069983158c239462d8bca0ce230ac62d0c2932fe0588d4d02c532d64ea84a303ba32a6340826902c5326e029810700f132661a7867d0cd6323e1ea8c8d88921032643c53d1a721032642c43f09f1301625b8358980712a41ac40ab815617da600c4ad1a412ffe2508ce697e700fc6844be98082350a35cc59d0d712f7624b8cf88c7312b431c4bd3893635c23f5c04f0fd513562d384d48db70b8464746cf807a1a9a364c0411ae51b1e0278da28d8b0cf46a946bd809e3732357c13f197d1a762ce8cc68d2f10dc6644695890a33920a6c13f0299054609f8150823b043c08e46918502321a093c111024d059e0a0816682bf05040af4351867a0d420b1c14102c505860a081608b83167c2e045c78b3e171a2e1c59f0b8516fe2cf85be8d13167464646878b3a32622d7c59d0b5d0d4e19e83528b6316742d845c58b3e171233fc6970d2919c634b86868c3b19c430e460f8ce2183a336c6910cfd186e348861a8cb71b1432d45fb8d9e17ea32ec6db0cb918b6357862c8cd71af434446118d9218422f9c6c70be5117634e845c855f19b415746698cd60aba2fdc669055d00262fd80088be717cc0044b9b8092366a5b4c04f1aed2d0e0a18d36829f11fc0a749d5809e34424e9c311193516de2d185b68d63018465a40bd822a02f22b1c5a50ac506be0a381ae8b9b168c2e645cf8b46173a2e8c5a30ba1047e089811e82b7050c0ad45b58b4216d211ac149046916ee2d085ba8d530b8c642460b888e182a34dc4b30d51187e0318ca882e30e7c1a3408385860af413a4005800a2fcc041804f1a5a2f4a002c0050c3e05c20ebc4590a1107460e882b503ad187e312861e8c8701ec058462586ea0fd46a7408382e2020c60085910b161a6c5f4450b899e13ca041c0831b822e6a20cc4891b4109a6338864281bb049403d80ae810734b45e9841917e600140b88cc106b612fc041819317b9020e0b88005180230142c58c030066042c5b489d513a634f45cd80bb01ba095c1348d410c7e1abc31280df01b60f8c2068451084602f40928b4300a2020c00f847108d61c4c2ec857e81bb00140858171092a0cf46ad86430c7e19c435786810d62189406e81df17fe17246ca858281bb2da405d80050066042c0b88495067a01e40288b4301ba2ffc1a9850b07c6349206ec5c90b060f8c06e4d5b800a00cc0a0816303ba2d0c6a4c05100f134fe1c683a4998310646968bd317e634fc5cd8171092a0cf400281931b462f746018c0108f233e46028bff0b92330433886431a82359c12b85190b0613041f18db90d3d33e60a08cf89a7f05040b88495000a064c5ee8c0108f2162c601826f07f2160c6c08bff19f3077c2918cf898f7133c63d4d2f892a3572696c41903020012570c4951a59183608380e8897b04943bb41659ac21302062c38d077500165708171000a0d6c1b08bf3018a00ec020803f17a62e6c25b8d48818b2b840b8800506c22fcc1ad80c507ee01841ac84b30c3d03165708b69004a10640b8800506c22fcc0628bdd173602ec07a816507c60fd4601860d01be1894357863f1a82356a0b2cae1000a05c41b08bf306b612f40b2861f8c3e300a0b2c4b306b201740318b4317a6152c0a0816502c6095c0f38d6e8c73358c2bf460d84c6356a002c17115c218341f18d2f07ea300c1fb8b9b0b1e2fa40628bdd02f62f4c6ab82630c7218fc36386af0c0a189407c80048c1b03145ee8ae1083218340208d5a8c4705040f381628c1b34bc3068b9b0c4612cc1b486a88c1b2b8430680f91a7d183669781710c1a1a443208da717a6050424b8d5702c6350460182570966160c6c08bff03ce2d0c02e8d789b4f34bc0318d8f896e35e269fcd3f15c1361e0a081649afb050424b8db29af30da41ac4d2f9a5e188a6adc17b17a534be5f98d5b1a7a34ba6b8c1411b36079c6b84d5b97e62e6c57080f91ab5357e24a867a9ab72b840218cc10ce2183c69fcd7d00d934be5f48ae100863304338860f020a01ba692c5bd0b0533d602f814504e23492660c68102e22ff624a834e8007000c0354bfb88b2130205ac0b5003d231e0a08d5e883310645f446a7892e35ca34dcd3d180510660b8859118010d3601280ff00d903161018171097606940cf80c517360424135834d07ee03a21a6c20302e212ec0d280c51736067c5708bf3069a03fc5b4434d808605c41b08495067a09ac084834d1b6d031657080f9018a0da4062835b15c200fc1018171097606940cf8bf3067a12541a68d5306a2300c1f1826d083111f63078d2f09810316570820302e212ec0d2819f018a095c23e8bf300c612dc1ac83f50c47300c0b8861f8b16300230ccd2f0c1d182e28a8cc088fb00fc0b8833d092a0d841a68d5306a2300c1f184198b06300423c8b69004a01b43078671180a1a9c2e484c10a462ffa1a6c17106c233d2062c03f16d2009405d80c517e6018c25b835907c6037c31286af0c1601a2062cb690176) (q (ReplayFast.packedGroup 6 0x1e40c88c1f01e2041c5c5831f181a2f1411f825b17ea028c1484c8d96d609fc5c98c3116622e2c0c88c0d03a206dc11f82510f89321e08d88269027041c4098bc482cb05941a74c01863e08525cfcb6b172630c45cf8185183e128c24e8c5718de2c7c1dc8bc516aa012c12d81dd02bd2e7e31e8d4b173e2e4c61884a3093a315c6378b1f07722f145aa81dd10252fee01581b719b12fe60278053020e2e4c6188079004200c40178c0d166206dc66c862f0cee336c5b4825701d22fde1f1835297eb012c12d8d8697df11e46384beb996e1a842604be7833231aa5ebc11b0f252f5602784a3118d2f4629684bd09812f3e28c84ca97473194242817097430ebc632439b894a0e6a5a4c1df1692315a5cfc185183d18d631a8621018d032e06585f2973b1dec3c082050ef12e6633c85c0972f151463a4b93832631140cb8b6b98d62d9e2c88c7083db07b405c4b59875a315a5a4c3b918dd2d161358b450c3d2d1e251804f03be32a2407c49506ba0d3c33e8cdb0cd61a7c40741f583ea12c46584b4582d203a206dc0bb01ee036a5a0c29b06612cee1c984f2967301245cd81e11b7d2cde1198562835b06b42394b1d883a10841de450983c21422418c46709e5204e0228d7a8d5b012c6be461d869e14840b244bd8d3e00a666d89d480130e0430e84bd030a001469b8009005212f44098055180a06040be8831000a011458e86ad01f632645f54b1d966e2f62418cb3717cd204e5ce8055180a2e6424a8049069e19f4335817d172a14b464744bd906212f40428b41167634dc59c80290332204a418c4bd0052002469b8b1d10612cfe07d8bd89063066459f8ba3168a06645e78d4d10612d160248cb517422f6259fc199010a2f9c5cc8b37824a20c607d8830963b065c25ec4bd0c391fde6c38d6906a1187669b8029001218723f5c6771b0d187630e8b38897b12f401480091a6e1fac3fb480f87a213041c98bee8fef18745eb47eb897a00a40048d3719d6064c5cc8b93172e35ac14487828d5b049441844bd800a34dc004802900ae34941ac848f097a18763c1880f019e1ed225ecb9d17262e7c02381e70a42058c31e86770d5a1a7c5fd85088053001401484bd1676015460281851a2112f669b80291672001400484bd010a2cdc05d8b4103322cfc07b87eb1692129c1df8c870d2912f66888b451a9e2d242c58b46805300a402a80091afd04f601980b3890a0d1a014c0051a6e18740148009027a066405984bd179d02ce09e8199032e00cc24287f7068e10641c98b1d008a2f6c6468bf7024a02ca3fbc199032e047c3fb8b1d894612f45ec8d4319f11fde5f38b1d01f61dd209ec199172e2d645b5825102021df2014c61d000a2d9c69b80290fee064c684813d092e128c5fa4b6797a20d745ea47f7800a187469b80091a4200a425ec0fb09791a2e0ee8cbe8c3b0024048413d824a33e2059c1dd0a5602cc1e9861d0d150246019805700f100260858091167e1fdc69b800916ce061409e8b4496cf2ce459d8b410216204e5d08b3e81231fdc0048d37012206146758bf9032e2e8a048c10b012205f46758005172e2e745ca831f0a5a1ed4400881319ca18b4408409182162fe45b380910f692d9e0248005172627541df867d1ad61ed4335825716ce339440883d5087e115428c8c0099cb04b4099879d10023026174812097f333ac5cc4ba380922e8c5c94bef88ea0d1a5ebcb93008e2e645d1ccb5172902466a18d4d04b602446a68497008e361c320866d13aa04945cc4ba184b635aa5b3cd431a7a35323fbc0091a6e015c6a78c03180a042c5fc87b504f2350c6a68d3d0fed18563fb80d9101d0e6e29e84ca80130014004839b1a22042c59b8b3f168e094412183bf167e1214252819709962cf429e831f06721fa21cdc05718061852004cba1001200bc242818508120d1c08582510736106469b8005077e13e427f84a5032e111c265853d0a2216d45d181250f7e2d9c3d7856717dd2e8e1288b9316d62e540ee87d697430e6c69b8005005204940858251000a10245d087b707921eea5d0c3bf09fe001469084f9088e2d9e3dc87bb0f821ebc1e7844b05161a5c3de87b30dba089419c85e10d9a1a1c3df439b801200bc69b80571a9e300c6028d2506b2117c1a3839b0782111c0858b67024a2f5a5b3cb9d172e163c5d1400980122d9a5b5cb59172e090c5d04b67823e10243ce8b6b10212c7658e811b16cd2dae09687b4964304b43ce408580ae300a004c0730012300c0198485068e0efc25284cb0a6e34fa004cd37000a021402b80550012344230acb4502162cfc09ec591168d02f64e789d1084500a65ce835d173100260858d2101e202f419e835d00922e745908bd516d6096c05d812500f600a40a080db04aa0022048c1251739021669b8005010a0d241ae8d11173a042c5b58d2104a2302409282430f5d02160198d37000a02140488d5b168102460788d5b17322c74684810b00f633945b38d210052046c18f81250122185409e4d5b980a354e085819c810b00140c980bd1a9e02145fccb49168a163c59f40bd97ea34842c88bf8810b00cc69b83591a9e3494235845f068e0e341e08447087e05f40c98033017a007c04282b517ae048c6a94bd784f21ee43d887c10aea2fc469e8bd6817b064c0be8279017a0acc11781231aa6) (ReplayFast.packedGroup 6 0x12dc3584b93804600f403543f398de090c6358b930a42319463a845301ba2f145518aa106f232e41cc83f318e21644206810918892e4e6a58d510d4a2e4a6a5c0dd178a028c58a8d210076350e0208043183e315c69ec3f71b1d348628480a3162a07b45988bef804601aa06ec50901462c540f68b31004600fc6ac80a3162a00fc28481ed166231bc1218c6b01ba31945f7884481bb3544352824318d631bc5c9852301ba30c25c9c50918de090c635849117de130206ec0dd181a028c58a803f0a1207b45988c6f19f22d545c98173183d33e63028cdb0a1231bc1218c6b09220eb467bc34f18ad03760518b15007e14240f68b3118de090c635849108f6211463280dd18ae19ec28480a3162a07b4598803f00463562422c0230922148431ac47d00d503760518b15007e14240f68b31004601ac3028617075a03745aa45098c6a14245e2463583da2cc41218c6b01462c541b18c6506c2315c63786b1096e0eb460f8b550082079c03d8dc71a2914260f68b3101462c54011803f108a028c58a824318d60d8462b836318ca2a8c55086050cee142431a8b45874e0fba284c24318d631bc031805d0a1118d60518b15048631ac1b08c5706c631941ad8c6f180a0eb4284cc1f1a2a2d521f7c3ef084507b61218c6b01462c540f6835b06c60d846328c57073e344465c847508be30343588c71004e2e2c5e2824501ea02ec22cc63502a107b6637824318d612440518b1508b2303423d8509168a010460f81ed02f630c429184c10d4a32366a8806e83db028c1218459034a028c58a8b45007a2d5403e8041183e00ec0f64b458a12090c6358459181a11ec6468c6f0922028c58a806d0c0e18146a88cb70cee1a943578151098206c428c8523186231d41138c1f02f6323c622422798de090c63584911a5a361c0ec8285044e0cbc6224509848631ac22c8c0d08f632346378491168a142430386051aa232dc33b86a50d5e054426081b10a32148c1468c3118ea33e46224b4581e233dc62b80a3162a00fc0208bc5183e041462283f71689142664680a300d62c5222ccc8d01462c5469e8b55007a01ac69e8b5518de090c63584910c0a354469086ab0d4a30c429184c108b2142269eccf718ae2a8c55083b69a43028c58a803d048631ac63786050cee05cc60f8d1583ce34b2688c36702e133e6197822702f607646968c1e99ef31bc0518b150086090c6358491069e028c58a80430d02183c0358c8d8146339458a461d89221872310c48506f605c2121c621186231bc0518b15191a315c0218cf704862cc40118b8b19f2181c3028cb70cee231c60f8179181a06dc0a6823f1a13060c6224cf99716028c58a8b31004636c267bcc6f191a315c3108c3119ee2d1c60f4cf798de323462b849b01462c540bc8d15181905c601b8170991b323402e8aa315420dac6018ceb876634a264cc48510250ede1d983b6918f12744634c8d8c4230c463780a3162a2d5464c8c4519d619dc6468183183d33ae64c8c4519d6028c58a8621186200f4637860500d601a467b8b3100f62e2c5a48c570936060c3458c1e99ef090c62b8b49171533ae0518b15004e063c6064c9981462c5464c8ce5804a2e2a64cc0a3162a18846188c6f007a2e843038605196e19dc6468c1f02f23034647cbe918e1323624e86c897d309045f44ba181462c540348103171518863108b31031606546068c4501462c540118ba1171608fc08180690c0e32dc0a8848118e12fe60518cf716292e4e24e802317252fa6240815097cf126c5d1c0231a312d665ac8c569743028c58a804102fe307a310c195188a2e8c637817f183e12740518b150082062c60680270c422e840b181e716aa0eb462b82431ad92e860518b15004e152a121c0370485188663780a3162a31940c5819502fe30346228c1f004e12745d0835f18ae2c7c5c58bc5020602ec11f8bf5018e188431f4ba198de05fc60f849d01462c54020818b181a009c0ca8c45173e2d5403e8ba1174601b4302867717ea2f1402c80b89747028c0828b149743028c58a81d9020a2fa25cfc49d00822e4e0f38b6b80d634140b14b59875a2d525a4c0a3162a03d458f8bc490270dac1a3424381462c541ad835f1745028e121881318ae015c01780a3188a042c1ba80789027028c6228813092a2f9a409c0a3188a2f9c121802f014631145c98c3117de204c009805500a2307c5aa86a70c7619dc65b869f070e31940c68c0d073e02840d88b8b005a1aba409c243005e028c622810b070201e2121c0a3188a060460f8b931862090c5e2804b033231ac24b818d181a2cc401581b70d5e18bc33b8d7316aa058c0ef8c6f196e1a845f783b918ae2e841c3c52d06ba1302121cb31014631145c98c31031a06640c08c0d18d6307c23d81b7092e2fec3178633196e19dc32986a10d4e2d541218c650a5a1304108835d1691090e1c38bf916b1028e5b5838b014634dc5e240a381922e4c61880a316622dac13f8191030a30340e88c1f04f206dc12d87c68147028c5b5838b04fe00bc0c28c1f0322326c5e2827904b631c45c582510812090c07b884685230c3c63f40a396d60e2c0518b55172630c45cf8185183e011c0ee8d730d1618f4320807b1a9619b45988813005e103403c83e300ae0d4c62b40a396d60e2c5cf8b9318620144646802f030a)))) (q (q (ReplayFast.packedGroup 6 0x294c00f80050946013c232814f068e18bc1ad85f49bbf0ebc08a8117126614ac6f089210372007c6ef87429bc3045408b8cba9bbf144405c4ddd9a0a01aa6edc115022e1cfc00f4dd9856e0b240e98115022e007c49d814313b6375e0db86ec9bab076405c4dd3822a045c6e8c145003d373e24a8d189b5b045408b8735003d315e0dc89208f6b0bc419d44e782d20a740d144e389c6139c239416f82de067a3c1c3db1b590fbe3cd812d0f6501c629d807083ff0fbc0ff8c5687df1e0c40042d587de0ef20ffc7830f6a102440081331021070616a8205038107ee0ff82bd03f53736043811e8d3b1094637869c8383069c0e04dc987be17a26e3c56904e9020e0b4808303f1329622085d508a90bde17b8ca5074216e2590c4270d0d1e0e3da878316411b6618886d8964330245904dc182d209e26dfc2eb0bc62b423c1c4090f0536f617282a1066936ee10381a709ba02340e04db98d36301413a4db78a0636ce186843b0b89369e18985d70669358e2f185b88f0730243c1446988d2358a6d1c42b0b6107b60d381ec9b43167c2b8822b0cf2170a298c2070a611e0e3c187b49b370b9419a4d958ade1aa666f86a8978b165c5e285c29b0b17746c24d5b861e356a6c7c6670c8a06fa3c1c78302521e726c0c2250c5908ee11d811c882b0f846c64397872e10542264d7d8a0617026bdc16903f135e615a82b1056605a40fc85c904e935de17483349ae317846b7c225067135b6215869c9ad30ab40d9824685570b5410586db0556322a6b3c2a9049110f621e84548bbf177c69d4d618602348621b8d209abb0c042e14b41861e2d026adc299066135662198b9698e30bd46384d4f8956132a6a6c5030b89324664885ae9a9710ec5cb4629860a10e406c8573024e099c33086289a8714440fc4c718bbe31c2690c56f0b852c8659088109a131b7c67cc5fd0b3133de1738219174933960a9824a991f0a9410f833898eb0aec12745318a0614c2236c46308d9076e0ed826498e313ac2dc4c6f8daa19fc2264c6b8ae2099a298c5310b8931962f28d3a98af1ed40978782988b19340f44c318dba1b343434c1f8626177419b4c0d993e16ba5fcc597178b17f436f4ba586220cda5d0c5750b852e5e18385710b852d9e1158666969317f43684b158da217f42cd446d88da13ca574c56904ed2b46187829b06690dde1bb8ae9009e01345684ae986ee2ba40258ad286ef00fc0208043174902161bb808481bb00f403440db8c6201ba051c0a3162a33945b380dd01b60ee462b80a3162a0ebc632835f169201aa5b3c0dd01b60ee462b80a3162a0ebc632835f16ce181c3028cb719b6275460f8179030630346228027191d2e2e67d8bfa9693037406d80a316922c525b3c0db01ba028c58a8b671693010c5a44b6781b603745a480a3162a33940518b1518d60d8424a8bf88cd311ec01386070c0a32dc33b86af02a234b416c81a70cd12d660138cfb07e519a624b80411a5a361c115830303d619343344b55892e11ec29684c096930ee462b47f787c6095c3fb4b31891a0de40b84aa38cae0922284c1250f61079623d8027092e00f43038605196e19dc35781510d9e34b46c3822b05b2078c0f281ed8cce19140e040db9716028c58a81ed188a040c2848c1f004a2d5401e80690c0a19dc06d8d7318622a8c5a48c6a9547028c58a8025007a040c0348b310c0a336c3038cb701ba12940c58c0d047e054423a8aa281b72d540518b15007a142460f8b8b004a07b4622810300d202ac5e284a3092e315c58f8c6a815718146da86770c0e05045fa825b0176116c0af80ab01b52d260f68b6718892cc65cb80dc829b08fc0a641ed97162d246358b591862028c58a802516aa00f40f6806b0c0e25b459880bb01ea31c45d08245030e30325d0c0a3162a00940634b31969231ac0518b150a12307c0f684971662315c06e8bc500c20fdc1b48d2496b3142460f80a3162a00945aa803d01ba1a9c3208d5100d201ac07a836306c22f146328c57095e1ac25a4c0a3162a00942848c1f16aa00f406e84a516b22d2462b84a3032a30c46b986411aa201ac1af8c650a7f14fc27e4b5981462c540c78c0d004a2d5401e8b9b18e114262848c6b16b234225cdc481048a01a4318815096b3028c58a8b59181a009c5aa803d1742181c65b8c8e96b314240bc8c6a9547132c0518b15007a0dac1ad8cf683db028c58a836103da315a284c0dd16b2315c0318aa3154214225acc0a3162a0d8424a80a3162a2e2c598c0251a3114261b48c0509a70ec469441ed81ba028c0f68b1487e711ec5fd4243892a0d84013822788f618d20d7c4d3035d07b61b183ab18c90376637824318d607b4598850907e630345f58c3101ba089c60f8b5917362d525accb59048631ac637850907e6303423d849101ba13042908c6519f234825accc6f048631ac28483f3181a037423d84910982148463280a3162a00f40218b5881bb03745e2850903da2cc40518b150d4a35445c98b5500b2350c0518b1503da2cc428486a51aa22fba5f5c47b0922148c5f58bfa844f028c58a8c6f008214240f68b31048631ac1f98c0d08f6008c24884c10a3231d469086070c0a32dc33b86af02a206c41134b9b848631ac1f98c0d08f603745e2850903da2cc463780a3162a00f45c988450c0a319466d8b9b18ae) (q (ReplayFast.packedGroup 6 0x42413a40938a8e28d2003c5f508ae288c4948039138e06f44bf803311e200840a786330c6e184c6a8849b143e036c50d839506c6024c003806a81b7287c4e3814f0c6e354447880db02de285c021836100d505be358863081b7287c47880db06c2285c25b819e81b7271c478811501b603c407a816f01ca268a24dc039138e288c494814f0c6e3544317867712fe00cc47880210022138432a849b142e12ac253804313de28c45b48d991a2e095c4d18a110212351a270c9291446271c0de897f056e0b240e98421058a0e9450d83951456094c1228896893712144e38a23029e18dc6a8862f08fe04fc4bf8655142e14fc19e8a230842107426a8a2708e6133424d84e08cab2c7c318c55f13451266318806881b7036c0a7445788ae17d401080390066315c4ed8905131a12642af89b30caa2a1c357862f0cee20ec037806906c2010452d8d3d140120ee08a80f10206351c0738a4304ae0fdc1358a5b16d2280232ac0210abe26cc58f8a5b008636c22afc03f01ea01a224cc607196e33642408a9c88af0adc16481d30bea115c019883b0376044c5eb88e088fb320c0a74457893211f422b892f022a045c1d58cbb08fa24cc2958457125e12642fa8021056e0b240e9811318ae248423f855f0c6618dc3298d51042a0ee448c80dd026a1e4a22bc47d093217d40108457123218d449b84a50caa0d7c29f89328cab008431a8937008601ac3038605196e19dc32a8179124a128c6b94655924211fc2af4457804218d449b83af12660d7c021806b1a32181c22b84a3196e24940bc855f98ae3364490447d893217d4010855f0caa219c23e8635075e259231ac0430a5211dc1b084950c6911f6021833d0376008403d847d0072275c4c4813f029e18bc31986370be6184c6a8808f017e01a223ec52908ee0d8424a847d1725219e01083ab0376295c29488670c0e18ec328821103b2260c1d7895d0d4e03744fa80f5020612c465889a904d628e2433c421022a107408b8cb7029e32ec05e46558abe06ec24c85f500420adc16481d308420e9432a8867072a29bc5298039000a04fc1f9862f0c6e35441dc8961007a227406e469986c60ee452b465588420e942af81bb0bea0adc16481d30f9a010c1ca8a6f007214a412180048abf06ec24c85f500420adc16481d30842044c162855f029604fc23f8bfb0c5e18dc6a88655074a1a6419e8043171601a41af8a7b04a6261c1228863112e022c05f85f28d3310841d2847f17f618dc6a886330c2618bc09f81bb00420adc16481d30d3201a444ec02102261f343c986ef072a022c2f980bf130d1a66003803d01260e5434c46558caa1262433c1bb056e0b240e98421074a1f3234cc9610772294a2afc499022a045c65d81bb0abe1956252853e8abf0adc16481d308420e940028505872a1f32270c55f0d31126624c81d90bea13842828655107700cc46d473b996e194232ac51f037608443288cb7029e141e01c803311d11416019890889c30b2415f849903f207f40ec85f50042378462b84e108fe3364319865304221464294851f151612ac34a44e18042108420e8c571242277c28f82110ca219543088d5112f2138403480070086024c05e8395075a0012270c11501e2040c07a89cb133609ac07244998bea0adc16481d31bc2315c433851f1bb2141447484991b5a270a24ccde11bb2141424c88e9056e0b240e985f510ce147c62b80210e7632c427081831396141c30486531801141e0108421083a141c0358043007e02f458f899a8a0f315c0108421083a0d6c28380dd00d2254c021803f017a266c1d68c0501c60e9400283951075141e081897889c3008447481a513ae09ac4cd803f09c201a407a897889c3124423b851f099a108420e86070c12354428386530d4a13846e884c1072a254c1b08005075a02f239dc48f096e12ac4e789d7008611dc1b086348c331864035450589320adc16481d30bea37844338c570a3e053c31986531ba2315c08b80b9056e0b240e9811317ae253224ccdd9056e0b240e985f51bc2219c62b841d08421354010892111b611fc66c862f0cee12644928041118d1266266851f124211fc0108cd9196e1a843178db51bc624dc2558183196224b4490813f00220adc16284851236092c239823f0abe1cec4488699093214144a485791139378e24884c106b60d844978d3d180a187c48d891f07c6095c6d4c03f01ea36a26ecc0330be937460f0821090cf315c4ef8941004210840a786371aa200cc484898f12d60e9453b839510cd25ae210841d01fe0374034896b00860eb452f48678226046c4334dad83be1274020821119e6058a2fac115022e32ec2fa82b70592074c08a82bf022e37646d68dd103f136b662b8dad1bbe045408b8dd112a9315e6f18c571275378e0db81bb13b525564aa81e103ba28124aac421083a25540ef896a9bbf045c05c4dd98bea0adc16481d3022a0afc08b8a231252289c4e381bd003e05140fc89ef1b5a079c05c89588beb0adc16481d3022a045c2fa8a23125237844e381bd1ba71bb400f45f5822a045c65d82bf056e0b240e98dd30bea07dc6ec8115022e378c6ef801e9bc7249448c892103ba06e46d64ddf856e0b240e98dd903761bb22facdd9056e0b240e98dd308420ebc1d283b9075e045408b8ddf0376376c1ca8cbb13f2) (ReplayFast.packedGroup 6 0x37e049808b000e075c15b82c9022e045465d81cd0a0e0dac60283e3028a007c0108281123632f458f8949123e00fc05d80f50abe18146da80df0306097c4964281822e045465d82b7058a0a040028987036e060c1258a3d047e1f12140c2810c3e060c15f82c5197a2c7c13b428186d6045c08a8cbb090612dc2a589df036e2f3c140454b86d6045c08a8cbb090612dc2928281036e27ac2a384ca85031f442a382b7057e0b140c1816904960ccc3e387c50f920a045274507822e04540a2801f1976236c47e89090a0e14940db88e1056e0b140c188f5049608fc44d81f58a8e24520ebc08b0126045408b81f511b623f447686311212077c24e8525197623a401581b7042219443278cb70d56075c66c41fd80d6341446341f583fa249404981f5022a045c65d8631163e03744a0891b123e03d406541fd83ea045408b8023197607f44e18b1f12f6267c01f80f5173628220fec1f50c62008c02081fd0a9632f458f8069155626d430284a104c61faa318c1f50182001a2a5cb1f131e03d44da41fd8592045c0458421083a0afc27f81f901720f02065c0410a96231a060c5371b11022e045808f0182024c49b80cb15160b2408a82b7057e045c1d681fd12ca078465d81cd13ae02fe0db87c28117023c0608a57011e03044808093126e001c1648115056e045c65d839d039a26244eb81b7027e010c19e8023056e044c1628a8f04a612041228b9b17f6225c43180bf0c5e022c2f941f5822a045c65d819e81830b2415b80c103e9119e44f8865025a220a1b7c36f08ce1f24103880888cf081410487d086df1f0c3f0820b0fb107d6003854909060e7427b846709f90596023868a81bb009c01189208197001c03882b7059203066f081cc811f001c1648115056e045c04780c11976073403840c1800e023c267816506b6024c1648115056e0b1408b84891976073406088db11d223f40db835d11f212bc69283f50dda3302060c2b70592045c08a816519760734047835b01260d8c1b089331aaa0014529813f036e0fcc1dc8d250c5e18dc4b083f71aa21bbc3d5807b007a26b406580dc811f045408b8cbb011e059404981170182236c48488e90a4606dc1f986330ca637441088dd511bd03061b183611266355453b800514a6148c0db83f30c6618dc3298d510422077c4fc8d3d135a157c4c3408f82ca024c00382c9056e37840e6836f06c2023c490892f004e0eb448d8919128a00f45cd80f101ea20ea047c0230922023c4ef83f30c6e263c6a8896a811f148c1d682b7058a0e74129808f12f225340db83f30e763742047c2c9057e0eb40fe80230226023c0db895300f600f40f08795011a22a406080c303e9030604680c10ea21d4c2fb408f8a46008c3188611196e0fcc4a9807b007a078404787330e6e224406085f68c63008c30386510abe3744108894f1a7a2552248c0230842107405e8a5f036e0fcc29186330c6e260c3298d5114c608442af858b03b2077c4d48a6719ea27d21b7c2b7059237840e68093000e0b1446d890911d2148c0db88e1121a094c12289150a9a226a135c08d0f8507d6303806882cb378424880930c620594291826b1242250401383ab1b9e24ba038c48900e1059624880930c62059401186b106de07d2358c4950086090c0358d510d4a130423c89e282cb248423d836f125e1254021816486df0eac1b74491812618c435889330a5a1242358c115022e32ec135c0930c62200430981f58976108420e80bd16b22fac020803d007e297c4fa895d135207d413581a48c270da40ff4493811217ca248c6b11bc2248423d80271146354435284c10922124c1b489410c260fd469248a380de01ac078803f107720ec48f46b1822a045c65d86b09003008c6e746b1924224bc121c04304850dbe1d6836f01260b2415b82bf058a07f43ed8955096e32c460286b107ea09dc0ba8299039a200410287ca913b108420e83ba90cf013c5ee471f80f62ce2318c8db0126001c1648115056e045c65d81cd11d206dc5f58909099e18c429c89148c63122408a811709ee0e7447e852d11461d0c1a0801e80e30e7403846139292279c5ac8beb008600f45558a67077225c229fc04100d50d561aa81fe82df12242fa40938126287c29f88670e3e008400382c9056e18c401988f106c60d8450d8a1700720e740e689c712fe184c0a886371aa205bc23384fb09ee153419d483b822a0fdc07346318a7e00cc0498a1f0a7e219c01088f1107618c4035486788f600e44e346318c0e32dc01080390c62271a41dc1150086010401f8a1713de268c1fb80ef04e209ac518858f14211c7e24480068a7f001c29f865589120de42fac39d068d14fe0498a1f1252045408b8a1b003e050c0a289c713de00ac23d84970a7e17d426086a1196e18c60a8861392fe091451545f586c60d744788a170c4a28ac2c58a308a7f024c50f8117022a007c25f8143028a067c1c081fe8127045408b8093003e24a40a189c7056e044c162897f1456094c122811b0e3d13862a484ca8937095c5b44457822a045c6d243858842107425284a90775036e2418549070a132a049c007090600e4019837f01b6024c26540db92fe23c424784ab0952129c4f78a17146201046cc89a301b60f8c0cd81091a8e095c5b4814f8c8219b41a940db822a0afc16280e701de))) (q (ReplayFast.packedGroup 6 0x5ec069ca01007a01ec04380d31532058c5c98d0501dd058e1e38421074a0d7c1b18a5b150e1214409800b1b22001a077c07b007a28040698a9901de26cc0a080231726181c30280ad03ba288c0b18d8708b617dc05d898c82c70764011825704b6098c52180a3032a2a1c0c389db044e14646b28aa481df280401e815f1726181466d89d514b6058c33b8d8704ae03ba0b1c49709422a1c550836b0d35057e1af836314b62c7c54340ef8c0a336c08a89d514b601841aa80ee81a7079c24e8cbe815b050430b867702c6057c056845b01a617ca113c363092e089a308c11700a202e22fac35f0d311526096888c8a3f11dc26044bd885e0b8c2d8420d81f2032a0faca1f06c2285a06dc35f17cd030650089b314b6290c53984a306be341a015c08911e200ac46f805b01820adc16480db03a600ec48288db037607d410683af11b624140dd842111fa0e942958395114d083629e891483eb23b44788909029b147c1b740db8182022401588df00ba016c476805911e20b2415f81f5041a24240fc81df0a4a053447e84a701b507d606080890056237c02d88ed00b2239446d88f1057e0b1425e81b711d2063c47a827304b6083447688f105920afc48481f903be07d445845078a920eea25ec0890056237c02d88ed11e200ec1b78909041b03041a1835b04190dbe0ef8d75118d083606080890056237c02c88e500b623b402e88f911e21b1c5a389111212129c29b86948183022401588df00ba23e402d88ed094623c448080c111fa0d74486847917a10306044802b11be016c47688f111b603040ef83af1211030646f805b11e2240406081a2829b239447688f9083a0afc162891104fa0ff41f28263115d030646f805b11da00ec02e88f90946058c31e8653029a241431d8cb707e623a4245805911ca002c08980c10362056c15188e1023603cc3ba40c191be016c476803b00ba23e425181630c7a194c0898211041a14b418d88fd122a03040a9836f0f2204e422987ba86df09fc095812f02661dd43d1829d0f2e10143cc822b0c521e82015c089005623e403088e511e2018c47681dd057e02a416481f7070905360dd8529042100ae0548421083a0d241de836f067a236c03d808900160b2415b82c5005605d4246865503a6093c0ad402b8112017c47288db11e200ec47488e1005606dc09f80bb0be618bc1f9814d1202060c47a4385824a1eb21b7c8ed011223c425188db00f600ec345434186620dba060c1130f921eac095879281172e743d581290f250226003808b0126022204ac465003d024e244803306fa17d2044c08b01120514047408985920afc08b8089012607e405c40938112001c049808b012a0d0415b82c9039a12f41c280c0817b108420e892f036e02f2060c421083a0ee449780bd14ae06dc2968a6b011e14e43a14089856e0b241a081cd0116024c2838089018206dc376808e8a9725940ee89fc8183270c0ee89528113024c28382bf059207dc25e82b7068207340038421022610742a587350e3a06dc04489cf1386254c02383c10162186c32080c113861a9c4eb454b8116023e08a8117011d141e0458115022e023c15f82c903ee024c492891903ba1bc225ec421083a0d241de8349056e0b241a081cd012a022c0498007097a22741c28115022e00cc00f8dd7022e275c29680b90a221c021c2c0070116120c1c2853719fd12f61a48421083a249449084bd126e0e0c1a183ba897b0d7425e8b548683022c0ebc115022e050c018801e81bf044c391871b02521c2a04ac115022e32ec499808b01260b2408a82b7022e073400281b70dda023e019801e8117022c1a088fd012a294c0218507012624cc04781d7084210741dd854b1b2627e40bc80df0009152e04580950126023c0eb800706b60d0a283c115022e32ec06e434186820e4c049808f011602540eb800708420b2408a82b7083a045c65d81cd0c210d0608a81170682141c65d88e88a0f02540458421083a0eec15b82c9029607340498007011e022c04a81d7090614dc2528dcb067e132a1a1c4830a0d0d060038093011e022c04a81d709060d041ad835f0686297c283c53719990d0e210841d1a650d06049808b011e02540eb8343125e045408b8341197624821a0c043000e120c04982c9056e052c01381cd00d618143048cdb0cd6152c4a085371b960d044ea89248687141c31882b70592052c0e686371bb60d0c4504637856e0b240a581cd022a045c1a28dd28c63024c045808f012a075c003842105920adc20e8de1039a02f4021802309062f9c03589df0c0a14dc6e58cdb0c61152e29283d08a0f141c3028cdb012606dc0d8808b000e023c04a81d70906152c5f38de113be14dc6e58631868227544e14341894a045408b8145003e0d0426546119b960eea2a5c1b7022a045c65d89ce8a0f024c0db808b011e02540eb8bef008601044fa8179139d075e49b890114de295c021835f0046045408b8cbb13ae037e6cf8b8a812b022c04780930592045415b811703ae037c49b890114de32ec0e689d7036e025428389891a7a0da44d78c0501ea100441c4507822e04544c48cbb13ae0adc162835b079230141ff8a8f04a6091444c4095926e045c08a8cbb13ae06dc0a2801f1312008469e89af0abe181c308811b0129037e00380c101bd0a06081823f1095) (q (ReplayFast.packedGroup 6 0x2c06e81e51b2627f202fc0ad011200ec0038421083a02f4245806514ae285c4ae892f00f607545c986050cee185c35389f500be26a405780b103b2078452f84cf0962342c0b68217099e00ec210841d077a0d540fa84f307fa0f5c30a4355856e089c0f8833a844f0b142b141d586c6294c1ad815e80cb022401d806506c21254113805f174612541b089190cf60752113c361011200ec06e80231252246465a892481bb12541b08d1880cb022401d800b000e287c49b89650046079403586050cee01944d7805f13fa128c3644065800e287c4b289370112002c0f2871f1516133c01d802300d6181430b8cdb00f602f424580ad00ce108415b841d01921b140328a930962342c06e81d903e20cec0fa82178a760ef20fac4cf0842107428b84f3077a0f5c2bc85770c2a02ba0f8c4cf0b9214e428b40dd800e002c0f2803b004601ac30286170c8502f605680890076001c06e807100d6181c65b81f114ae285c05e86af139d07c606e8007015a01c46e780890076037400380ad00e2287c4eb89371716120454740719a1a022400581f500e20d840f2c65506be29ba038ca57125e0d8c5298071092102b6044806700c6067c00380ad02c70d9c0af40ad8112018c02e80610076058c30980ad12ca0d8c4b040ad83ca0d8c4d6893313f2008c03d81dd015a261c302855e83cb24dc4d789fd0a96008c03d80ad0c0a157c4c441d580de2e4c0864163857e022402e82c900c607dc030800713de256450f89291346286c24b802306c62e7c5c98a270c0a354426784af0cee1a946ab8a31145611e426085190a2e172451a415f873a32e2092c32f0bd1043607c891e81530e8468d40a799aa1dd204ac115022e025201ec0511639001e0038a7306f2001c53980a7001607fc01e896900ba014402c8a5b120a26cc1b08a870c4224ec4c68a9d024a008c05d80f513b6023e240824508b100f60868a0103fe029c01d800b000e29cc16482b7057e0b14054808f1366014c030890514b60d8454386211276263454e8023024a276c0ea8253007a09140ca8a2303ee077462b8890824b188416482b7058a062c0c781d3049e2d0a047c125000e29cc047893b02261e4408d898c821b07fc053803b000e29cc031805500be296c48289b306c22a1c310893b131a2a7401180f502f22e6c4ed40d589422fca055c7c5011a1fb2053c117022a32ec4ed898d014e24ec15b8113058a2a74129824502361e5a053c00714e6023e01b839f1a3500f64ed898d1486040c1138068800f108420e83c7014e0ef4003893b006e00f41b6805708ae0d642008078807b001c49d8037014e25a404789db11b204344828027007a058c06a80ef140202ac0358b9f03ca2a646c88a86815707c45218007127600dc06a80ef140224140538969007a023c4ed802702be26cc07e898d015601a20f8c163120a085c1b181f0842f001c49d803701aa03bc500890502c6029c4b4803d011e276c01388d9021a01ac0f281f1832a2a1a06ac0a701a9058e047800712760b2415b80c081df045408b814500c6007a06ac41d08420f1c1de40c799f63362053c0a7018e288c1e380d300b6280452d83c7018e288c0698051120a0d7c04789db004e364a069c421083a045c05c81f10775029e003893b018e288c053811700ba085c05c40c7811e001c49d82c9056e080c060c1cf014f044c08b80370139023e08a81171976029c0478a010182296c06989b300a6031c4828a2313aa1a04307818700de041452140d381820f1c210841d077a001c49d80350226045c0698a23038e0272069c051120a029c06a80d303fd035607c806e81a7023c50080c114b6029c25186051aa2336c35280ef150e14b426084791539031e0608a5b014e023c500805919ce25a2060c06100ba015c482803b12d226cc053808f1402030454384971a0e290c0c38a230d9e19046a8806b004a2632060c9b312d2280416482bf058a0dac0c5818f144607dc521827303ba096c45640a7811e28046f0803b014e24141af836302be296c54389b300ba25a44c68025031e157c0558a42814f378402b8a5b06ba0644543408f878e108420e8cd11bc1001e04380d312d2029c060808f1402016c0b980068183029c1e38421010e0e941ad8cb8811f029c047890501a625a41e38087018e2a1c060818b000d0306020815d00ba01640c780c0818f023c4828023008201ac3028cdb0cee181c4b680a701a625a41e38421010e0e9408a82b7022e125c6c38cbb1972017402c8a5b13660d4420580d901a203544c68a9d0b7620cc2b380c6814f023c482802301a6236408689db02c62a1c1b1847b014e2804020884500d62d6433440a793b6023c4828163150e0d8c0698969010e016c003817b148604140378607196e029c4c6416381a625a40438163140205fc02d808882c70d54242808f120a0f1c2108087074a1074162835b06be058c1a38a5b09aa002c00884a9197a33021aac08f120a0104011806b0c0a336c0ff80ef86d6275452d408f81a625a41e38421010e0e9420e80510c22001c0f8808f0775034e069890501520f1c2108087074a10741de808f80ae00cc047836d08ca0d1a069c0a9078e1084043841d01a603bc665808881df02a41e38421083a0f040778a4301a6008c043816302e62e4c4ed82278c0e32dc5f48a9c81df) (ReplayFast.packedGroup 6 0x16bc11586b10cbd1d461bd8c9f08ad1cde64f85b08e6708ac358471f8626192a2dbc4bf03fd08d614c829f0469161e34a847281030c4c2d18019088e16dc2e780810b0d006600c801501711bfe0ce819b00ee132a0fdc5cf05620cea0f9c0b703f5038607081f28ceb19d4190464f81b2193a325c29f1b3506d616c81b5048208dc32545ad89b616b2377c1e718311b3e26d83568d93026408f46c5896633a2361c2a51ae11ac60d382d90bf516b62b385ac8b5f08ac14185ae8d570c3c14c8334847b191c2fd823d037d079617a81e48d330ebc69f45f7898e17da34ac01b002e02e2181c30316cd0b0e34a82c311891a561458285119108ce119827486e30dc403c468b8bce33da328c143028a0672156c2ad0452194233ec30f05320cca33dc4a908e50b0e14388bc84c307e414e82c304c107ce1188260810307cc04046698da20a34361465184ea05740f4464f860e15d469182268c9719bc36b85ac8c8710bc31bcc311a9518a600d8011013d01c603882528b8318a42e080a08c6315c45fc46298026002c05043e988220fa21d0c3a108c1187635d85ac891711142e941c38d76070a0d7c48b09e9020604081ae8c37140c54d4617993e17c20ebc4470a1a0e341ed81d687230e4405041f58616192c0fa4577862615da30ac3130bb636f2309c5e1066907ae28181ea8a6b12fc29a4611896616022bbc5db09c1144e181857688b3111c2e885cf0a261162305c5e10f6918260ce8547067117de261847283c709640f145f5805e01e22f9c4a70b0114ce25f85328be30c2c69041e3860609740f18b988b8b312c6238469895a11a42c045c1801e03aa2dcc21f18fd16be06682668b0b0b5c2d745778ae235f22b1c4bf0b35157e2b4860a8a9708a417844e18a1a1382298c4470f05147e27485b88a0f111c28681d683eb07d40f444f189b6069c0df44e1888e174205ac0b7016913560898491888e0e3424844cf85fa0bfc44441ad85860ad416481ac840305ac100422f845e007a22cc57b08b1124e25985848923168c21141ad992e06b41674481803203aa22dc4470b9911662bc8472838319240e0445789b2368a210c44307810f5e18585308557136c155409586ba02521e8c4970a3d0f1616c8d68873f0d7430e4387892a0e1a1bdc30b1a9902be24080ae86eb00942af42ed85da33921b5c0411a290cf621d833c844f0c1c113436785d6369a1abc2d7191505be245816e86ab0bac6b1413d870604f2031c06318090d0e01c8b42868316841ce83991a0616e219ec30d0b850bc6178824e84c305a46984227886e2e8210bc441062e173a0fec5f1195507d664085c50b82105c130866683e30e341ec83a483af075c1e041e589e216e20ebcd2b00ba0eea0b7c0350396056a08bc38d1a5102a608a8117015105b61fa8582821b114c2f340b1825204c43d140af848a054204ac04f0c3901c60c3824e80cb0e74279403d854a066a015c007005600f4032805706ea03bc04a84570112075c08684cb00b3354c03c403d80560da40fa402b80b2001c01581f10056001c0b7803d0126001a015c38100550196005802f0111017e02780b08077013c5e9402b80ca01640038113022e00ac01d8037074601c201dc90111f212540a2835b000e04540898117006e0e8c00f80a5007606c40e588e111d200b402f406586fe001c241816d1a9e001c1a1816d00b20b2415f81f9015e07940fa805112aa01940fe82c9056e1f0c0c881cc83fb0adc15f81b103320d02032c00703ca002c03241f580b2001c0f8c41900550796003816f88320222057c421083a23c40578421083a01441e2416d800e14dc210841d0a0d04360898117013a02b6276809e80b3001c02c816f06b60d0c056810d113902b602c8007084210740b6808900ba07941e0816f06b6001c056805882db001c0b6841883cb12a4241853706ae132a0eac2b7044e172419d416f80b20dfc0ff416d86fe0162086c007017a016406ec37b02dd02f60058037011102c62518ca8815f0f1416482bf03f2377a056c4a909061382054c143006a007a038c0a50396067a02cc07100b101ee296824280e3001c0898117006e0e8c04f40658842107405483ba80bf1abc66e834e80b3001c04480ad00be016c02c806500e224944fa8be7140901c6044805f00b6016400380ad00ca01c403d8497011200ec03586050cee34b405781df1a32285a057c4971a32297a038c0890076287c49b89fd1516008c0fe40658112002c038806503ca295a032c36103a9016602f83af0112017c02d80ad0162016452b893713fa008c6c94059815a017c0588089007601643208d5100f601aa02cc0ad00be019405880bd000e133c044805900b600ec15b80dd092a34641a780230cfa12244948933015e19ac29684ad03e20cec59d83d081bb02b402f8065016202f4003808900b2016c4fa89a91aae299c25681f114d502f6044805900b600ec0ec80bd14ae27d406e8d2c817b022401d833d017a24dc4fe802309462daa05ec0890076044c05e80dd1a5a27bc492899f0a5a008c37f87a500d61814304865312f6084405d849281bb022401d86411aa201ac0378023021902f649989f90046377469640b18bea29bc1b08a52815f24dc48f892512920d84363406580ca01ee01180251235019604480ad00be016c003853914d6))))) (q (q (q (ReplayFast.packedGroup 6 0xb040fc82c704e628544f989a71476291c13183e50b11017e15c82c10b42168c19885e8806316942d185f2803305dc0c4818d0032017c0b0866500620ae41638625091a093c0ad88910c4a238416382c104e60d6c16582b90b460d742c183e30d461ed451f84d703211a8e2c88a0b132a198c4dc466580be063446445ed8b222ac22c4c1df115d16161f787bb100e04ac3d143e18bda0d3e528858f156d0d2e1f08d270aad05860b080188427168c2c1419182e2074a02fc01900be0586018835b1935017e0c8817713fe017c52c8189031a290416082c704e626c435e825b0c7e19945108a4105720b042d08331063e161446585671521017e0c48191144205dc4ff818d02c2017c4ff8a411362096c16382c104e60b2c1a583b903f2084a1a5c9ff148226c412d82c7058209cc165834e82c306440bb89ff031a290400c835b03120b2c16082c70d362a5413a825d02c20d2c1a7c1f70427288452082b90582084a1a5c161032205dc4ff818d148200641ad869b152a097416382c104ea062451082cb05720ee40fc821386620c7c455416183120644510817713fe017e0ef81608033064400c805f0426296202fc0190322017c0bb802913fd084e0c881770312063400c88ad144105864748a8c8033017c66d8677031a06240bb86c70032084c35384970696269c4a8834f137a09745b481611356077c1dc89b6869f18944ea89aa8697125c5fa8d57149a18944ea8a3a842705dc0c688df13e5006600c848f11e100660bb8189031a017c36386770b4a168c00c82130d4e361c12b834b069e12cc1fd8588869f336c33b88c71b0e095c2d285a307f2162425689d514c10d2e02f8677118e06341a5895b148e0ee40148a3a8697017c33b88c719b6345c4b98aad077227545344213803205dc02f8cdb04260d3c4fb421382ee06344f9804911b500664768019009312cc478401991da05dc0c4818d00be1b1c00c804f04260d2c0ef804914c10d2e02788f505720b04198831f108604044c2421385960b040fc8049895a23c200cc177031a23d40c4805f0d8e205c351865319b60b2c16089f70092255c00c81d903f20c7c109852d11c900664fb88b50092255c02980190696039a45ac07703fd210e45a8077108523b60bb818d11da23d448288da86970f8c1a54905809e23e62c78a6891eb28ec02789f291db0b1c1608177031a09d430646c78cee1b1c4f8460d87ee1832363ca150d5a26942d1858f146618941fc8a190937126c2c1405f831a06240c8805f144228542c88a2c8a43148450c84af1451017e34f818d031205dc0c882c1058e205c52089ff11da296402f85690d8e097413a89b1020e262c52082b905820cc418f81011099017e0c88177031a1a7c40b88ed14b223d402f89fe91eb064454a88ed14b205dc4ff85a50b46077c5468d6b04ae3282478c5a70b4a050c246847291db06440bb818d031222b2474c1dd0772259a456c9ff1482169c165841f0b4a0b3420d82c1058e050c246836d0d8a11cc54a8275095e09740fc8a8d03be22b240bc5a7083e0b3420d8143102e123436288c891bf1644505481791be205a472c3af13f5238624a849713ed237e2d385a50286123423984ad1191236e2c78a0c9193232452688d98b162922464c5910b1e2ac240bc817112328ec447c59114c9205e40b8a47104716445544817892a148c2608479168e282a3daca45012628fa22cc2eb08b11cee66c873b042912c6258882309be205a258c4dd09b620621a9c4a50962067a026c04d07ca0d4a2c2c0fb1b15083e02781df118e33cc107451f99061af2277c4a31a1d13a666d835288b3178c19d4297845a0a5c127444b99be16121ebc21f05ce2d02040c08107dd0e762eb833a85df100405840819122223c1758081073a16ea0eac2eb0bc2147a040c4291122223c0408c950f250206214888f11220bbc3cd82eb09de112c374840f089206c446484d709d21e9446c83d70f52175c18984590f6a0754655808087af168426b84e90f4a236408b82eb07ae1e5419f86d908192366541802b0bae1ea410d83d70f292326448842905de1e6c17585ba83f70a2c0fd44ef89de16ea33cc30d1a41110e2cf81a70cf20dea070c29d01c102be01680ae85ab110c16a48c5860e368245ec04f17fd22a60308db891430fdc45044e3828a138a453c2b104ed228e21984350f810f0620d841f078122860308358913f12dc239489d806e0d1a44dcc89016122662198d5c911b050c44648978836107c1dd4891884e10a43d340b1889202c2447c429084a1e7a431c1df10c522360a381ce9113135c01544e3896e138a43dc1b9036e2cb2400c8010f55218e24e854090bf0a7c2f540b181621ddc09b8790816302c409687749077050c41d484b99720942422c46508de13ea41ecc890bb60fba41dc1450335152641d854910f520ee099813910bd15e615d82b104a508ce18b8579046520e63db808d0f210fbe1f782ef827204cc3c8422f85de044c64b822f059d20ce3d582050f59204e0118634900335b43df413b900204c409d87b290031ddc09987808c070a1c3bf453585121fd2240c013090113961e5853483f70c043018d2083ab1394277838d088e13e41e084af08e6075436281fa8fdb0c0417f888e87d30fa434347eb910a04a441e47838f761e8c09487888ea7) (q (ReplayFast.packedGroup 6 0x1482038c5a7083e0b3420d8a5514fa1b1467740298082000c011818700520d6c1b1836100e2055c0ac8041021a01be50e86a7118e01ba086ccb90082050c32a8b31009a1a9c46380dd07561a644af40dd8b4e107c166841b15522984362858b155901362d3841f059a106c0268a1880e301c40248a1c80e31a9c463806f009301241a1406f94f229541dc8962809300e416582b9009100ee23b8479153e29f40b18a648053000c01181870b4e107c166841b02861234014803b009b1b14678403b807623c424b8041143228b42d085a308f2162c2608a330a3212b451b8a290bce0e7c2298a1c80771a946a88041069a2602014c0410006125c4638029007629e42968aa9132211e4012806f098100ee00188f1008212b40268d5f17de01c406e803b0b16043454f816f128d043624685a70b42054c54f8947074613ea06ec00300822b840264071808201ac0128996809b23c425684af006b29a42c58a648053010446380030d4e23c401a869f0d4a35445f78029095e01341d7895e809b000c0208ae1006900a624689431a2200a453040358082231c47880390006008c0c7803b006a12b432a8a9a806b00ec02088c70d4e23c424685a70b4201342578035014614ec032404d91e212e40b18a9a807714a41e840358b1623c425c83af12dd000e01d8023031e006448189ff0082061c510800314e200d40268a8d077229646c98025131501362d085a3093a077c46385250a8218f418d866b07aa11242f58a96806b008c0c781871442006448189ff0076000c20f841b078205dc1de4003808200d452c83ab075a2a344b3849d118e19040b28d51000500d65a38ce7006a2a3201dc35b0046063c00c8903030e288416582b9091a00ec0268a5906be29c4084817102be262c49c81231512074c0dd80ff190d01364788023031e27fc00c8903030e28842578a8d1316009407f80ca807723c42468023031e27fc00c8903030e28842d382cb083e0b3420d82c1058e050c4d8804d14b200ec36284af068609f454a81f9151a0a8c13181df131603d4420404d8072063c00c8903030e288416585a50572168c1af8a71166219540e9898b03e20d0c07a8d99052a032c54a8ca115190126598865503a500ee0d888f1008228842578a8d007624e40e5814d151100ee47884af151a06c40208a2105960ae404381d306de058c2928a70806b0ebc4b3402391e2058403880dd13fe010400c81a3009a01242d1848f08be043425984ad07f2160c12b8d870c82354401a8939004601a4081898a806b2a3452c803512ce00ec1ad835f02e229c201ac1c7006a0ae40908d34821b01c406e804d031a2a5206ec161009a0ae416082c7031623c426184a7098a09d406e81af00be0ccc200810c835f0ae416085a300be0ccc0d788d1119e07262b78ab6835f168c14388d70ae22ada086cce1109e0a1c42840dd8286121c0ad80dd021a29a206ec35f00be00e416582b9058e2a1406e8621049e074c1a1416180e2013400c81431206062c243815b11f623c447784a3009e23cc16582c10b460b1c25384a504ea244c0fc890b1a2e09740ef864102c219b45fb419187f215fa0c4c4a3009e16942d1857f0fee16020adc5a70b4a19ea038c04d11be06240ad88f1003212ec0d1804d032212b415c82c700e20d0c11081c9038e208c0f8821301e2040c0d780db1239084e1b08dae83e3008c012891c835f0d842c88a7d132a2a7c1bc81030a3621620c8c15b031201342f683611b89062602680190b22243a0adc0190976068c0c4819114ba056c2a78a6c8323062402680190976068c24685a7083e0b3420d81430d8a06440ad854f069d06462c780a28313006425d81a3091a00e42d3841f059a0ae420d85a10b460b1c0a184d703121b141b4834700e20d0c110821f038e07c41f04189911e0132086c58d14c90136024810d1476013452688f109520622086c8f1021a29040c584c300be2942086c01911ee27cc02084bb06c2068c0868ae107a229140ad854f14a1043628c815b148a149c5288a3f012b16842d1810c80df010430c404d8b4a168c1fd84b30afd0126026806f13e60644526801911ee062c52080490082169c20f82cd0836050c24686c514762b8447884ad148e106c0a185a7083e0b3424686c5147600e400c88f7031629040248a49092e11e404a84c1147e146c32a8a4480930d840248a3a832301340c5806f03132364520406f809a01bc0c4818b031b163454841898b1e01ba0adc5a70b42056a0bbc4af11e1056e0e481ae80df01340c5806f11e212cc2f68a9480df23c400c8377009a062c16382c104e6168c247815b13fe23bc4d089f7141a0d84037860519b636ac1a8406f81fa0d84037415b803201340c5815b095a2a5448989bd14d20d8435680fd191a19020adc01906ee01340c582c7058209cc25c815b04b626c42c889b882b7123c0c58d870c8219b410983e302b626ac331898482b70d440ad83611362198c4c5415b8032239c33188e2809b0b1c16082730032106c0d1803111e2123c26184a509520ff4026805f156d01361bb82c1058e09cc0ad804d05960b040fc85a3143227dc530825d03be0582026c2cb058207e42d1804d1342281c12f83e502c2235428188d2809b168c68b825d0c8219b402689b702c2077c4d24161915e15bc459415b8596) (ReplayFast.packedGroup 6 0x259c03e8121014906260ee89ff00c60ffc693406f830a080c0bc841f074a032c0378a711512141449c406f830a080c0bc806f019604fe3e5836302ad032e001813f0196277209fc1b9036e24fa037c3490406000c00288ff126a0fcc020c62f0cee04fc020806e830b080c0bc80030b4e16942d0848909ea13ec271819e82f3000c16582b9039a10640e5413f94fa162c09f416586c607fa09fca8101ba27ea034c18300d1032e0dd892280d301c42d382cb058216842d181650952032c034855109f9032e25483b90a7a145c2f4821b03ed01a600182cb0582006458f8199032a07e403489f1139228cc4d2818911e501a616382c1163e09f40bc80cb134223bc01f802701f201a43038cb712fa02bc50540cb819604fc5568913004e0832065cb1f136e239c01380cb01fe25da09fc13f030a242c0c4c02701a90616250804b04c6361c13485a303be1d343a588b302b615ac23a84c708ba14044584179858e0b0413e800313c200144e289e9133a077c29282630e9622c4263815a82cb01c4035841f08360eec0a8c485073501c60c2815102ca29b40388a9702f2000c4f682cb0572168c4cc8199032a245c51b835f150a18844a581cd024606dc08d886a830b0594536815103120f8406e8a0f094606121f0c18900e22a5c0b28a6d02a22adc24f8183141e06160b28a6d009e26640c283d589d218ba0c4c071152e05945368151000627b41f18183141e062455b857516d218ec65b8ab3015e26620c4c5a50b46129c2bf417980e22a5c0a883d500e22a5c0c485a70b4a168c1f08aaf094a1214239876d07c616942d1817887c301c454b816514da05440ca8b47146d0f560c18a0e831301c454b816514da054400189ed03060664507891709de009c340860f0a7d01c60b28a6d097605442d285a300e2037450783d5122e06241ae8a850326024c51b8aa70a520f84650825716d218ec65b818513310f8600189ed146e2a9c0dc82cb0572073c50782c1155e07e42ab81df112906261ea891702a201c406e8a0f000627b423d816514da06242568aaf10ce064c51b43d582ca29b41a7c36103fd09c61ae81fe82cb006455b81510b4e169416082c702ca2a5c2548b1f090a27040c18d1308e626640cc8a0f04fa300c48b826301ea10043884185800627b40578ab282cb0064038c071156d05461fd83d502a229b40318165152e0fd41a7416587aa05140a88a6d090a00a20a8c3d5028a169c2d28151152e12ac242847282a3294400189ed030a245c013836108f609c44e081650c0e32dc1f0815084e30f54138834e87ab095c528800313da061448b802705820b1c507827504e61a6c5368b690c7632dc5f48ab2830b0f541fd81850323169416085a3058e09d413984a703210fee1ea8031156e29442c68ab287c3000c4f6824115650f5654b8a510b222aca1e8c45f0afd0ebe189848a870f0e1c2338869025622121d6c5a10b4617a2054c0a901110e7e0078d44870f0e1c096813310c90e1e42d8139110504de1c3885b026e20b21c3c12d0262209a1bbc3cf02ee0dea1b7c43306f50d6e5a786ef18690d461a58b4c869b31dc61181df186d0d2e60b81e718650d0e17386d8866705dc6ac42cd8616110a14ac1bd036e30b212dc003000a06e450e41cb8596072a11acc9f1ad9084e39b8db283e308d416741d385ce307a0e5c003039d072600182cb057208640e741c785ae115a0d7c83d09c106a66378686831f15c4051418d8976166a08ec1b70239062e2b78c9d0679061e16b8c9082f315fc0e441778d2611320bac5170c3505ce18881a882e318c45cb416f8ade028a0b2c03f02c9031e0218027018d05b623d84c082cb009c07e806c82c70b8426d84270b6105861e4854882bf0ce419882eb0bcd056623d838682af243c2c58019122505362d085a3024b1554092414194fa162c00c8a80821b155404a40dd8b4a168c25a826d0b0101c62c58ab280d7114c2d085a30aa2179a032c0b10f05012609d8789100e04bc3dd403b99da23fc1b08a54804b162c4874003804a000c0ba8179028612340148a3b14b223c425a88f88053169c2d2889e804b000c1a485a7083e169420d848d1a160eec001817502e60ae4163824f0091008e1988d26803316942d1803a800700a4001801913ee106c0a1848d0b4e107c16686c5141a162c5054019803200a44778023030e27c4001848d004a27ec1bc817102be249c4098a02804b282c23c836100860e1c3528d5100d600944be404d8b4a168c3084029809a1a7c33b80190046061c01488f30006243c2c5891300ca095c1378d4111cd01962d285a302da328447d8bd51215013600c8023030e00a44798003092e169c20f82cd083616842d18143091a013448784790b16130448989170d8a33b447f845310be0122026c5a70b421464296852911fe0194483403b89660fd42bf4029800600a401d8361008234ba01dc0290cee1a7c3208d510c76000c24b8023031e061c13f82b9028600e424688f1007601c402483790caa2cc414a829f1972048c026810d01ba0eac256803481bb14a424b814105960b042d085a303f20d2c06e81df099a1d6445c8875116e22c46cb85710aca1aa2086c5a7083e0b3420d8a9f14ba1b142c580a28077010423b84790076299454f836317de0da420c894680e301c41b184c10a5a))) (q (ReplayFast.packedGroup 6 0x1be37b806d82561ba2035c1df0b8d01a639c85670e89017e38785670e29016639c870b01861c6a028c71309b61c52026c50f0ba5010e41085710ff100fe25887cd0fa213643e9403b80762b545d8810316b900ee01d8ac901fa2dd201dc0f701ea2bd201ac2d303f500c6188821b18fd00a621f83d908a9009e22085dd0626173a011c5670516112a00cc0d31639000603880010032009c0ff8029021a008a014c4bb00060b04163802900621a6c13a860d034100c601482c1058e09cc02688c88053000c25d819d058e00ec01982c1193609cc46485a300520ffc2c140298b42168c2f382251a4d009e0ff807100020064013802902fa043401d402980e20004014805505720b041988d270066102403c402980e2000400c80270076008e038845300020ae41608022804f009c25b8063058e0b0445083f504ee187c25d8145005212242d085a30062086c10e85e880630b2c1608cb30ab2017a013c2c700c60fd416084b7114209dc30f851103de017a00cc019007e065c00c803f0002009c47b817f121e0644018858d1225009e00c8071007e154c00085a70b42168c0bf806b075a06442f3821f006200d40138a4914162ac454f825d0ff61ff426d87c6804f010c00182c7057209340138a4d04820414204877c804f009c2c689f3147e03544d38b1f117a28ea021c003139a27942c689e8807f006400080710b4e169401f805f107617da01fc01900e2000416082b906620eb42d085a30bd600fc1ff8084807f14f40358896806b120c01040258006032c4e4892b037a2892010c54709e900660008019000627645208a2105720b04198831f004200940dc841915110096510831f02f21f22010ca210006276416582b9127207340db87c88033000c0008071003206844818021148226c407e803f000627640138a9109322fa2010c02107ee018a010c00313b2240c0138a4114b2010c012802101e201b43038cb717d22a42010c0250042240a012c10d00dd008600189d914820ae4163824b0502262a00cc021003200cc66b4021820e0066038810d0032153c2a283c1151229c400189d9083e0144110821d1a5624e41d2802080330004038810d03fe26c4538800313b2290415c82c70496262c0908a91005a08fc00c8a59000627640be89ff0a3e2fa200cc9b100ce290416085a10b460b1c1a4862506ca2a5413b86830d0a097c64086cd1116230c45f88c110ee36cc28e84bc800301c42d085a300d2000400c8125004a240c01a810b008301446bf4035804a240c0858a2112ce0094481800313b20b2c15c82c1030227fc0fb81dd006a014c2fa8939039a02fa01ac967070a26c2012c5a10b4600940928a20804b000c4ec8027012a114c28c854d1a4e2a2418d81b908fe1cea00cc069000600641018025006a019c0cf4035806a01a400c802500fa01c400083ab004a0064020810b04060b2c16083ab03f2015c101800305960ae42d085a30bea0734091805900f617a42a680cb011501ee2f287bd0f4a04a43c540598596080c15c8003039a16842d185e700b215340654059826e1fac43440418a4614a40498a9a806b01c40008019004a080c0bc80350082025422985190a9a349c18d805902160ae4090806480b323bc4858189041d00d647d80350083150c04a4035806a27dc10182cb058207e453081df0082042c41a404188a6224c0988880806b000c4e885a1037206dc52e89310a9a0e82012c0dd030200d40128912806b01c400080190406010406e803480830b2c1608cb30c3e0a64063403583fe0d8401a4019800201a4038807b003227c402082cb0582114c69381ff06c2286465982990c3d0066001815d033e016424b85a10b46114c2f3854d144a042c20683e3003228640278a2d13020f5405740198216015c00c83f70bea28cc4d2892b08fa355a063c5a10b463724693407b80e205340004059800616842d181251391000600081fe80430e540de87cc800301a4000805900060ae41638021144227644ff819300de240c00c8027152a03544d88a910212262c12980ff048a1df2010c00100d200840c9803b02ae0d8c0a0402180420064678405980d200040ff817b00b101be01d8a7112060d7c52c4059944228741b18041830223ca010ca21143a0d7450c40018002107c20d8cd300d2000401982030006060402c4001840605e4034807100060104037807b0002001466389d913ba23ac4e880430c6a008440740018406000c2d180c7007622940cf80db0d421a7c65b8cdb0d5e00040138bfd11f5036e06d8a7514aa14a424a816c81b714b40ac816d0ada037453440c794e22a244818a5908fe0d7c063407b840605e42d385a1091213d429c889680df080c0bc80030b4e16840378489083213d428c853900f6001447589d11246036c4f0407b836e24e446e8243126101be101800300de062409f89dd151201ec52e413f8312032c01b8003037214ac4ec89d10086203a020c06900e2000c0c28041031204fc4ec81b91511062600188eb0372241a09fc20300e201a40c2804102ca01be12d8a7480830d24101800300de04fc00288ff004e0104357413f80de080c0bc813e80fb080c001819e80df01bc0c2800313b229c454489030a5611fc0138cd90c66194c335821504220c6c03e839307a61124693407d806e080c0bc82b90312) (q (ReplayFast.packedGroup 6 0x1be15e806e81a7000c4e440cd837a06d2065c1e703c5031e15482ac8187167c0fa40bf89021702056c2d90b59027e10586ce81170b84278406f859606b2036c2eb073900f610186ed007a01660378070807b00f43768145028e080c036808b05620b9c1798d4300b1025637b86e7025e1baa045c203195e051c0a181cd0022006c056888c80db00f4376820300f60144378807b00d9016602c874e807b00f4376406f85ea022a01ec03d195e014603780590e5500f60a3814304060b9c44681cd012a13ac276820309ae00ac05c81d9028a004400d809f01861c0c38286f90dea10ac06386950dd602fc02885371b661b74366803d00fa16aa063c5e50dfa356436e86cd19121a1c37940c38406356a04ac2e70406223426b802b017201c403d87030dd212f43658c811ab61c0404a8704817f080c0288b5703ba308205cc1470292168c18982ce80db05140088147028601b41738173039207341d18d1c814b11bc23583131a3d0276115864e812b144c37a407180e21bdc63e805880e331f437486eb00e204b437e407198fa178c03882eb0dd21684235814708e205246628705013a1b9c6df86f50b0215c455a82cf06220254378409d82521baa04ac1d90e0211bc23585bd0a06145c59a811b1719024e04d86f8811713ac446406d86220864049406b8dd61bf409986f680d30be464b405f879607fa02cc05902561baa02cc06d0e3100962b9859680430a84125401d803a0a7c0a18021056200740a4824a803b008418786f5004a0084188830f062611ac238858100d200743a482850ae231241928c78803b01a400e8025004211c4189830f08d616040a2857118f20d34192853d0ca1007600e8059004a0084188830f062611bc23584710a2e160402f87470eba081c3b9405f88de11942d484f500be1cd43ab84db031d017e0a28571069900760128021061e0c4c23584710b0230dc0a28c15002e0074131825d175230a415280e480b300940108311061e0c4c17c8017003a0164391872f0e4e1cc43948725034e08ac16c805f01ca1c24141808b0ae201ac32b8249018631f438c406b8b3e320432e866704ca105c035408b861e1ca414183130e62167c11582f908d611c42c08571145e2eac33380f31545016602c806980420c4c3824059804a0084188806901161cd402c875a811701a4010830f05f21bd42cf81110de61bb437385710ea501a6010830f0dea11c40108313061e11ac2c08111087601a41888017003602e42cf82f90636051437986ed0ae20a1411586b10dba197c28985c704ce099427f80d710c60d42034c02106221d6c02fc46b08ca05140a182a51ae21bfa02cc30f06221d2c3a4822b05f21c34066828300b2197c6354059861e0c443a5828304560b6432c8249018631f438e405189fe0d6c0f081df16950096010830f06260be4158846b08ca05140a1807d08b200943a387390e461cf43a085711ab21b7c330833b0b5e178419286ff0e15009603e8021056216ec03e847100420c4c187846b0b02135c158833b06260c3c1888459004a0be4237846b028a178419285cb00a21d943b587730e621d7416c822b050a081c0888435034e30ac6098c2714260abc0f382630c56049a028c59f086601443b4875f0e521d2c103837b05b204440d3823d0db9014621981430ae23564370864d00b20a14525805080b305143a48763034e081c1a581ea80a315c416c8285118a30ac0d98bf0804b1dbc39687670eaa1d8416c81110876069c46240218022006c010805100020164012833f1812029202cc0210b42000419f884480a331fc23280210b4211bc3a28069145a2acc02885e509ea1d0c54f84d90a561cfc1ec8a7c80a331fc01085a100d21d142d187471566000439c87410bce109c21984c90d0e1944365829919022e5c39e403d853e1942010c021028e052417580948043008401e80590dda027417282e9065602fc00881430036014426b8011002e017c06384db011606642ae837d00f1031e39081290e5d02fe1528058813b1bb402c803d0042051c0a482cf053e042c0a18017003a02fc14c80e500be02740dc897901e6266a04ec97f01e6268a04ac095059d016601e846b08ca0cc402c865119fe0b9439c874505d21c6c3288145028e052419c862d0bb614f43a08c930e8e07e436584330e6a32041858d590b86371c39e40598662008417282e900b1014604e805080b300440a1801b013a01f4028c051037a06ec5f04051964606e4593403d8042014406382e905ca050c01e805900d2017c0658b6f03722dca065c0cb037203fc57340cb81fe2bc202cc1431872303c02c8b8e818f014419b40bf8226050c515899313c601660dc805880a300840a38149017e0b3c05f83310226005c00e8c7f007a0a6406f80e512ea1c1c38a80510e221c3c38485db0c861c5a05fc32b107500860158c9705ca0ba416880210022050c00d809d0dd21bcc37682a50dce01f40618b1b16da06dc5b840218022006c19c809d0dd21c0c25e86d50c0210bc37686f308de11940a186510042031c03e80be818f2fb461281b7165102fe6178c0b047e047201ec145028600f204ac011002e006c089809d0111024e0a3814905ce223444482ce81171d8c2b3877080fb1c0c2b386f280f711bc232809b05e613cc44640718022006c04e81e50c51) (ReplayFast.packedGroup 6 0x4b43d287a70f2610d411ac40b041a07fa088cc8907de322444d82e5045e04b4150803103de04dc18481110f521e9c3c9859f1a420b840d386dd0bf608a4127422f991208bc11a83ee846f0454248423586ce0a8444d422f99120fbc44d821118fa04b421a87a90cf21b8c33f844d0c161e9410cc3cf042b102c0ff4211880202620cec19d0f09083e2b486a8835f14341df4137826e02620bacc090f3d04de2008142819b069c103813702c501c628681af107a111c03881750b9a0c5c06684928417109c214886083df082c0f7419187920642106c42702c60f3c637420b981207ea0f7c1ef026604e4644885c83df221c09681ee83f71eb4096879483c30b9c0f041ef991221ba0a9c2a302a507b62b987fe8387322441541778ade05da0c6c247029606340d241b1885e167416c808d036235b436586d50cce180411d41bf8ace165c35f86c10d1a1b341f441b189be02340e18d6c811f069c26d859d037e08dc04781b0837f16746c782390c3a06fa02dc05b077d039e57c80ff16ed018603080e6829b053461541e785be36ea0d8c20703d9029662286e0812b1e2405283ff18ca1e143c584590362079c3c680990eee1dd404a867883cf11640d8878d0132322421587770efa078e2b382dd002d06c6604878f0f1a17e418980270bba136427f8569080e06c40ff82e7097e078c19a86b704fe33e20d8c461001a079c59940a58f1206c40f783ff10a6029442b81fb013231c442a842b014e20bc1868d210dba1b343438c89109107ee04c80a510ae214c41b85df10aa20bc18681f7846a34820f7c1b10f121e1405383df0bbe36343c6842b0f1e0ffc64480990ade008c3be41c189be35b40e086d283d70bf408e41b183d606c205cc6790ade1b7c2fe80b883d732bc05341e3879612fc29741b183de1e2c3c287810eee07ac2d481b1014e0bfc1ab81e283df1e3463e80a683b715c414281ef0456076a0fac2991b0107ce1ff809883df0b6c46241eb84161de20f3c775011a1de20f1cc890ef9025664f809483c3087c33e41dd81a2033c3d841cf851a1fa20e6cc890fd1072e3c8808d0f55072658a8686836f13940ff4117834e081c08b8162836b109433f8671072d045e3698649022e1b6a0a1c143016105de21981770b7d06ce185859f0e6506c626c84dd107d06b61358794833b0f343c5413f860e04fa066c5a5078502461b68090811f1674066402585120092016c02d011d065617a84eb0b75032e16b80ca832310cc199418f8066067a0c4c21f05ce356a0c3c2e70dca073a0a9c15304a106160cf8353196105560aa819e8303117c418417d89a210820bcc445009905d61c683db077505ce0198cc882db180c3c0416b851e14d20b0c3cd100501ae0b0806b051e0a2c423416180d6213414688ba82b7015c1b84159862632b20abccaf05dd05362348c26829331d4313414789fe15a41d741458bc2323a0a1cc09027505063de81310f1504fe2b88d231ab1030e28181a701861b2a00fc4c7043a007c27341378d761b6a05fc0bf023d049e25f8598824b1764270411d8ace047204cc0990f721e1c0978129100a30243d0409988120262091c627054231d204cc81b0246206c60480990f41048e40281330f71026609687b880eb0f3c29940738bba32aa00fc07501c201cc00f4097812e026400f4117810e329a06ac117067e0002065cd6d040a19d2062c56f051a165a05cc4bf0b2502d665285d505ed02962ec8d3a812b136425e4093871a044c2d0842281070f64642407d862a020a03dc411081e15bc1f3406b850e0a24142884880bb0174601406990f6035202cc16103fd01462138c311ab1012e21f83d901890046008815a807b004405a401f8022007a00ec04b1b050046028801d00a20044204806a803b0254008c011003a016403d8093053e06c401e806900fa30e2034c011003a0c94034807d1459024e008801d05ce22340a281430c11014600881470286014400e809305ce073c1d18628812700440a381431b860072038c2bf083a1742034c11305e6325a00dc50d0a61005e60686788023049400880170dee0c8c19480b8802f04940388203002e0bfc37540178e020c6c0288c89002d0046092870100e2080c05280110292050c125805102261bdc379807d002e0a2c5248068802f1bcc3818123013e10ac04986ec8023049438080710e060294101846f08ca00440a3801700360ac415c80cb09ea1bb426d8051045e1bcc37b870306ae0c7403e8c42819702941798050814b0494052832d064e02e638080710e0611bc23584650436087c37884f50dda136c00380b9192e05d438240a5824a1c0403887030b3a11bc2358465028a11c409382e5066a0294187831306221bd438286eb0b0e1bc4281811118422d5c62380cb05c2087c3764127824a1c04038870308de119410f84f50dda136c03e8c72824b0894092821d0de1049603880510dee0bf438182d704061bac035812f0dce32243798123051610ac19086f90ce6100420a8c810df619e438241238e061bcc03e811d8516061a038c0710bbe01c4112806a821b05ac0f941098ade3424690410787c636a2075c45f068d039608b806281bf10fc1e140dd851a159c58a80ac81b70d1c06bc3990845003e007800b01d5035614a8b2480f7016403d408b840e022a026c3190099)))) (q (q (ReplayFast.packedGroup 6 0x8c09780cc822f08ac3658667034e1b6408640e781ce04140808acc812b1214244855c802f005c04a4043802e010a088c0170ff1043600b87de81cb005c40e40e1802e205206dc0170f75036600b87ce81ab005c3d140cd802e1e22058c0171041027e00b8810812f04bc3d7407d81ca32e2037c10f03b5007e00f821080b7187c02d8cb0803f322420480691812007a01ac56f061a2f1200fc017012e007c16180170ff21eec2b9843901b206fa00fc0970ace01bc0118017006a1eec145843905fe007c410856f178901be011809700de005c40e87bb05fe027c04d87ce80df005c40e8815038e1b2c64080170b5200d40fe87ed1a42208200fc50f063208740b4829d00fa08cc0fc857b0356007c037408782d2098201ac409006a3224034c0170fdd00d620480690162005c3ef8821006a081465787ce80d3102400b80690162133c066801700d202c43ef8caf023e1f3c04381d703822052066c0170fbe2074104809f023a1f3c215809b1029032e2b781ec8163102400b8c09100d025e00b8c7d103d01a663e8409009b005c40f4023900e005e0a18023002e0c6c2248caf0b09008e01180b100d1008e00b80d5019a005c17380cb044601a40ab8099012e04b408c80230f8207ec0d881230099032e00b80970b5201a408c802308921614065868b03f5032e034811919c601a404b8023025a1f0400b8157013210c417187510f6e10a41bb80ca812f01a404b80b1823202c204bc017012e03561a180cd80d204641f7409780d2033400b8119012e07ec0a28023025a1f0408c8ce30a06005c0ab8099086210a40bb8377079a07fc19f87b6819b202c00b87d9032a008c03481190222202428180691012008c08c8111002e055c04c8429089217bc0bb81e502c1032606286bf0d82320432c8d670b8501a60648069019a02c406a8799002e055c04c879101b204fc0a9804c81ab0f5c00b40cd8f3601a6604806881970cfc0ff406980d204ea064c0230f5230244064069995e005a011c069195e008c1f74069802e04ec011c02300d2050a02cc21b053235e46ad402380da008c06480cd02ae0264065889b0aee1e3404d8059084e10c40d4877c819b02c4065c1590193005c2bb80c90ef6005c3c68779022e0502064c01701610206255827880ef0acc45340758ade15cc46640698686005a02cc19d0129008e078814280370de406d40178036005c60480cb0f55006e205801b025a01a4011801b002e01641528225084e302402683390bb61ea40f1821080d3005c604879d0046005c604809701020bac2f081d50aee2b443cf87a903221e62011c1ff004616a400b8c09019101460348004804707fc00b801b054a10d46048ce3012e020417583670db21ea41bb87948037006c00b857700b2005c60487af00360894011820b0f7e1a1c3658c810f82100402880990f6217c434b830f16821eb427f82b51af5008e00b86c30037005c60480d505b2338c03a8023054a01dc1b3809702c61b4432d85fd00361eb4066833f1071006e1528367012e159c36c821b067235e400d87b08047005c6048ce303fe0a941b3809709b6058c2b380e10da21b4c04c85fd0bfe008a03ac0171812112415287c100ea1eb4188821b02bd01d6671836f0a061b842ff820700ea0852070c4310419035600b8c0900b20132065c12d0f2503263c887a50f4e10d410640978f7e04b43d3404d8f5e04b43cb4023897e0f3c2c981470a5d006e142822b0319005e00d87c9002e006c40181ef10160fbc10a8d6d0daa137c1e480e08037006c09980d5012e01643d7828b03de1efc40080cb0d961eb4640865d0192008c3d881390ad215f444c87c080470a2c06587ad084a0bec028809f0f821ef4222804d0ad2008a064c0c901c61ec417d80510d22027c3e0856902f21ef2070cdcd0369025e09981ef01aa10941f7809700b2047c04387bf0f5e07042b3828b0f5a157c22540d5802e04cc3db409781320fbc00b81330f8231f43db830103ee1efa00bc0170f92006e09987aa802f0fbc02c80d5012e0e341ed80e10fd20b6463e880b084e100408f80990ace005c40685070386006a070c7b3012f03541f7805902661ebc63e87bf084e025c41981eb0f59025e0998511043a043408f809701c213543d880510f8103561f78219101207bc40580d5045e1f6206ac219046a20240f7880b02c61b2c64084db084e01643f482d907de1b240898213023e048406a82b1056a0264100823701c2203411387f48403080404b421389fe1454109880c846b08643d94201807a0802117cdcd0199086609987bd00b21ebc1f781ef0f7e058c3698649023e021c15541ef98fa0fba0e1c237068a00f20d8c617164105260d3810f036104fe142822b027d04e614e8dc0826f15bc2b9887880b30164644808080b3322402c83ee82231ea409c880c80b3016444d40718ae2166202cc0590f5601c408886150f7a04dc218823482230444098c2a105ca08940a4411180b201c445187bd046a1eaa038cc8900e201643df860b00b21ef4150836711460bc411487910f8200c408782df059a07ba038c7ab00b304b409881330476070c644823b022208bc2248387043204b4099887f086a04dc1f1840b00e2152402c869c843304cc096887f10fa058c36a867f086a0864226423b913604441178c890c2a) (q (ReplayFast.packedGroup 6 0x2c43e287ab010a1de40948c890f2503be3d5812b0f26007c09787788163008405884090ef102c614680ef004202c43e98cc50faa00d43d540b1851a03bc01080b10faa3024013820f0f2502c61468d95016103be010856708b21f4a046c8190f4e02343e940d980a60362070c04d002d028e0dd8ab8809f013c23080a281b708b414982e5003a32e412540d980f20ffc00740d788a6008206ac1bd1575034e097880a819f159c0e440cd957a0e5457d40cb959609c456340c9819203fc0798ad8819303e45b040c786d20ffc1ac40c3989a22845dd40b981722c2a043c11d01e6021a060c021002e00a42ee878f0eee005c2f185e50f1a026407280c1085e078c2b786790efa1b7436f840705ca1b342fe85b7097a166426b827f022a0b1412740c198121dd203fc43f09f201fc67e405d8ac215fa004c009003b101c010400980ba002456f810b003a2f62004c00917be0d3c0b28bdb000a034c4e383a880bb00245ef80d3138e017456f834f02ca2f6c1d4800480bb00245ef805d01862e541fc80c081872f84061805d01a6271c5b280c917c60fc406340c98012162c5ef405d8186017420640c781ae03cc00b40c380122f7c002827117b61894060cbe10b162f8a00ec00917be16445f04009803a2b7c1c58021018200cc20483ff1a920022060c021010a03041ec80168183007456f819917b204045b240858812008200ec021003a001402ec45317c9007600e8bdb06fe0222022c3df0041007658f8b9506e6008404280c103062f340618be3003a18fc12a826309422b7c0228b3d00ba041c5b240c38042034c4e38cbd001610fc1e18c9881832b7c06989c717b2066c07e8063080a037c00b40858042021420289c701a6037c00b8b1f172a066459f4045963e2e540228d870c8235440cc8adf06ea2d9205ec79f003e005c09787b681772c3462f808918a902e65808395157d02c66048792805b2f2c63c8b91182202ec079802c815b13740db40a9887e0082044c35f03fd01f60968122809f135c0544039894600e200cc0190111011e02381328073013c0a781668007000c01c80ef06d201f2055c0ab0f2d029614781ce813f044c026c04d013b1ecc094879a811f040407d8b5e8117032c04c404982d605b2011c3ed08260faa010c0230042007c0244035887200d2043c28d0ade10dc064406f815a159c33440698812005a032c1cb0f6d016621c80cf051a06fa026c12f026a1e42021c315010d008e604802181b603542c2806500b20444010804d00460bac04585d70162010c08680bd0622189c198806904fe0274108404381b61614010804d01aa019402c80230116175c0588043067a1b7c330843b0a320bac088830503b2140c152808f06620aec04f80d905da01a4142806f0299027e28181d90a32043c16f81a7040e0b3405282590299023e032858500b200840118111009a035404585d701620a9406d8043067a1b7421d810f043e036416f81b3019a0b32045c51905d6044406d810f011607641528c8f06720d9c06c82030162010c16f81a70876140c16680a504b21712045c10d017a2e92010c059022201942c280d500420b8c217859d021e0a94647833901b2080c05e8225034e039434480c30d9602c4181871f00d1008606a842f00b20444032858501b600842ed80b10c6e04c4034402180ca161415285850b52179c18980e501aa0b8c2ce80db00b204441828065021e023c19880bd013e01a42dc80d90d12069c36586d30cce192411480210115027e18982e30b3a0444182810f1926045c65680d8811f03942d4859d05ce0b9419680d900d2030411582850ace1b4436b866f0cb60f14614405980ca161406d80d505360c3c04781d9017a0a4419c833100d20acc175804d018e01640af408f8b0a0c3c032829b01b6035409f808f01ca027c02680b905660b940348d6f018f0c3c14d85db192602c4365818b1902026419e80e315d102e62c2806501aa036c09f808f01ca08945a0409f85d6184a047c10d01b2069c16f8309061e0a6c0878207028201a4047804d06ce02c421d82cd06f6140c11486dd0dbe1b8432385fd0c9a079c0f480c701c205742b4827301c6026419f809f017208e4093408f840e0b7c184810f0d12052404785670da203842fe8563067e027a0a0c2e5052d00860a58020827f16141eb8064819b152c03440a5861602942e34023809a008c072813f0d86033209fcc7d0b09008e01180da8277011c33b8132804703c40118c0900c9008e078802281f303e4566413988c60f42099c49d0c4504b607f80f916c5048e56780f315b9030e26d80c30b6103963de81230f161024072411d851a0472091c12f1012302409487a4823b10dc2b781be818301343448c0901a902f610d810d017a086c22c87e2817b086c10f87c3018202f410d8203023a101c3ed87e507fe026426d812309ca00a43ee41238ade1acc35a86b719021b342fe8d210d1235b409382f9005209fc6bb8872823b17e4604871f1b0a13fc1e386b90812101c414886d10e212fc06e40c1817a086c2ee80c0822b10fc20383d9071a0e940008d9c81831f9408a80c10f59045634480ad0f2a32243eb40c18d96320433c81f2817b089410d87e0815300fc1aa80e101b21374072403d822a086c05e803c8113022405482c9056e00ac26b80c08047) (ReplayFast.packedGroup 6 0x3c0028349008a0d3c47f88fd0012037c65c4009808a02ec0d28009033d00161a48045019202ec00d802b069e23fc47e80df19720014057862f0cee162c2c8811715ea2c240bd813f09362baa015c01b008a0214007cb0114e229bc06f800f002d006e1a48045043a021405d80cb04e2022448080df002e32e401581a1003600ec67a858d161d00ae1a48045010a032405d82710112032c11280991202037c65c8ae3015e18bc33b801704fe05ec5768b6904ae03441538579024a322401580c28013162c08b8b0904da04fc2c14007800e0144044800903720352004c0a3001103162b386871692031205bc32f0239020e0318cb9018e038c0c7404b843e052a00cc0290106012c2e4863901be02dc00c40e780ca048422d40878ace0b74043406780ce0e0456d406780ce2b6c00e8164817702ec073834f04e22c12073cafd02ca313a066c553028902e605c827102ca033401a40b9800e039c05c803481cf022401a83951655016e02d80288197032c044816514b1032e481827111f5023e00b8101011d00ee01d80c88037006c0658c3b02ca30f2065c34f0112310201dc0cb007603d40818089175d032e064801b007603dc56b827115a5032606580c916f602245c040c9819605540b28b7880c3018407482311151030e56b8b0f15ee09bc2c140b38f5204a43e040578226047c6578423006e0e42023c141068216d419d8489056e0bd407584d1008a13da00dcaf515e609c457b401180ae134c692400f81fe2e02003c0110036003c0448047010a04345c18a75000e050c059811f1a022cb2008c00f0022001c52e8b7d01fe037c03440b3806e3674059400f8022011c0078b1700b70544025400f8036011c58180690166017c01b80ef01322b040788acd0192039c0a3811f0236003c3d4826f02dd011e00d8011008e2bec58182711615011e02381650112314a023cc5d069e313200dc011008e006c06b8c6d069e316200dc0850222050424280070036048c034805b0191011e06b8b168023001c061801101be030c02380119512121400840478152011c0038422808f32e406183b3076203bc03180e3180e2d4c6338c1d18d22e1c0238c83015d030e06180f307ee03ec064806881f7241c00380de81e7241c00380df00c62bbc483800719722b9456680a9076e2c4c2118ac3015e0ec4317813b1621030e003816501f6055c03180f3197205645c180f50185056605483a701d5030e0b28349000e29d460d800518c6030c1db80af095e2d443178c610cee0daa079c00701e5055e07d83f7019103ee0b2800700d203ce0918a7501bd023e00e801701f6041456280f316b6023c5ae80d716c503ce00b80fb020a2b14010c05700660082047c271027a023a065c0cb159100b60ab802d02ba056401980f302be09c464d8bb682bf00cc64d8bbc82bb2dfc1388b848143044c657811f1b3a0282016c1590066326c06b814100022ad4016848d003505660ab8159022f045c57f816518a1056606b8c5b01ae0d3c58c415782ae2c3c07f8b8882af2e2469b80f3178105561a78271159104de25480ec8243129407640eb8222108a063c095068d0086075802080b703bc1cf402b826e04d403a4025901600943f44015802a04c420c811f005500560a180d7002a31ec2448419023e0214279812d009900ae042804c802b00540158180802b0054230802b825a16cc0428121009900560428caf009a04b423682e701da035c26b8001043e0624015815700b6018c1ac819f034600540e2832503e1016e26b821f005633ac26980c71986016c0aa415781de09ea063c4f30a1605f2053cc89009b013405340038442068c00181a48043031c01040d981b2008203fc07f004101a6034802082a733f401040df81be0082092c125004101ce0398020816b02d4010404b80960082041c0830041053e2ef8020829b10f40104027804e0082014c0290041052e0e980208293116401041479b1a00820a2cd3b0041050e22880208283113c010413f8bb20082099c441004104c62f28020825b178c010412b8bba0082093c3dd0041048e1ec8020823b11540104119804210fc08c811d15262a541e1411d80420f6421f816514fe2a041e14119804210fc48889130785045e138834f160d045604e80a6822300842038000821b34e4010405f80be00d2085c567162a333a071cc03001602ca05ec6df0d1e008a017c02f023d017e02f80e48103019404084ca80cb1214651404383ea0082018c2e3006a115c3658c81006203bc34b8098806300d417184570d96320405e80430062026411387b08063010c05e8503006a0b8c22b86d10bfa0084201806500621eb2032c7b10f5e16dc2b88567050a1652021c0bd0a0613fc01a82e308ae1b4c2ff86d10bfa13642168119004201943d680db08061ebc2db81b70406033c00b80e30085033e14680ce80cb026406d8065002e1ebc2b380c480cb036c01a84d90a320a6c3d687af13a6159c006846100ca2cba05ec03505c6115c3658c81067a02f407ec56f013102f60948017080a008201ac7b7006a200c09580bc806b1edc0428017025205d2012c28d0ace008401a880308561a1c36885fd004a03f42cb4035851a159c083880d006a1eca083c415004103f606285690fea20342ec821681f302c404c80ef87fe0082058c0ef0f92))) (q (ReplayFast.packedGroup 5 0x4e05480030b7a03941c681230026002419f80010b6e00541de82d5026e0fd41fb8965152626bc2b88508802b00f406f4013800602a404280290b7a045404985e88013022c0044005800a0c3417f880c800b1ecc18087c08007000c0228085002a00143bf80130f32051c3ff80ef1912026404387e68027000c00280130fea021409a877e802702a40094005810a010c0268043029e0214002878101de32240128098800b021400a8043008a051c00d830101de026469086dd0dbe1b34347801d1912001403d8687012e1df200dc78f101a04bc3e04015829e1efc0a780850f1a000c3fe804301a5000e0548003002704c4022811c800700540a780850006005c3c681070f1e15c400d8567014e1df2001c015050e095c077809901a215cc09a80210026160c042801d191200141538c3f17662c7c06c8003023202fa010c09900261ea400e8d61000a02f200dc2870896103c0b8401581de02143c08045013203442b9801d000a008c34786df044e051c4064013808a051a004c0090016077404c4009801208942c180130246087c0a4804e802700242c1808501d2002c0098adb002a065c048802c802b00541c18bc0802b019c5de40138152160c00580b7020a2eca004c583010a03a44de89bb0012037c0094009810a03a406b800880270214074858317562ef40098bc10a5a0394098810c8027160c04280e9177a004c00e805e802713241128131000a020c5db401189660172007c30f00ee0cc2005c085018100260088bbf024600445df812700162f0c0088bbf008a021400b800917720d3c56e8cb902e6023c0238007178e2ed401f8193030d00260088bbf010a26fc4e0800f168a0024312815b179600bc07e80b28017002c0088bbf071201140cc813701da04840738065032e2ed419c8bb908be12ac5e48bcb175a0c7c0408ba703be01d412e8038802300a41e3801d00222b740b2808917862ee40a680e2802300740108bb904e204f45e1400f8246002e03e8068801304cc2d1862500221732003c08500020134054811f0226367402b4005813200140198007010a011403c83491a92054c20f801301520282003c349000a001c09e8085002e01140198d49035e0d1c09c802d07ca01e4029805502e6002409880e080130114042855d03260894425827900d62ed2003c0050692011404280a9008213e2002c349000a016c00280cd028a0014242889d1972011404c8015000e07440584005869201140028009019609c4044890101be02a4211838f0016005402b855901720ed401b807e801732e40cf81a5008a156c04a80c71a161444005818504da2cda004c045010a) (q (ReplayFast.packedGroup 4 0x9c0058569181201b409580e501f200fc230800d001e01bc59980db0155003e0018001001a118401f808d1665002e0018005181201b4189812b000200d4072800b01f200fc230800d00e6003c3d387e30ffa023408782df03ce069c49e86450606192c3f8400f80060004006803501ca35b459986d3035a17fc103801d0159002e0258004800f1e9c09487be800b0214002800118fa0382002c005000e02143c04007800a027400180050002007c00b803501ca202c26c8c890fd20294085801d0b6d001600e80048003007400080058636001a000c01d0006004c00080e50b6e002c40680ef013202143c08005013a042464480a48017004c00080850f02027c248400180360074091801501de02642b782990002002c01080110032003c13c817f00590066001800100310046187806304e6004413c402180060a64005830f010a018402d80190059005600a8825025a0bac355401580060394042878f003a16dc00a87a9085e033c3f982e5045a0a4c12740158006039400e85b70136322407c80dd0fe5004e0098015003704ac014401380361e6c3d987f5010a1e040778099002620342b980b5101601640e6401b8f660214094878080270074001801300361f6407287b31b6e1b7c2fe87f5010a01242db8070803716f400ac0ef0011) (ReplayFast.packedGroup 2 0x140a480ef0132001400585bd0002003400180db0011000e0018001000a021400b800b006a03940038031085603143cb40078002021400380168017002c0028001181202140598016801b3024002400b800a002c09581e1000600040028085002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23319 : (runProg 6 (evenMask 217) (s23319,get4 s23319 0) p23319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h72 h79 h80 h84 h98 h103 h106 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4849 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1200,Z6430,Z1200,Z1200⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7543 u122 122),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3337⟩,⟨⟨(R u65 Z232 65),(R Z5208 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z6624,Z1414,Z1414⟩,(R u49 Z2531 49),Z3651⟩,⟨⟨(R u16 Z577 16),Z6006,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1557 29),Z6857,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2789,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),(R Z6188 u74 74),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z7266 u74 74),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R Z3047 u124 124),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4897 u8 8) u72 72),Z35,Z35⟩,⟨(R u84 Z1240 84),Z6472,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2326 109),(R Z7629 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3417⟩,⟨⟨(R Z296 u72 72),Z5464,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1451,Z6682,Z1451,Z1451⟩,(R u49 Z2590 49),Z3794⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z6046,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R Z1628 u64 64),Z6953,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2846,Z4182⟩,⟨⟨(R u84 Z1039 84),Z6244,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1966,(R Z7317 u122 122),Z1966,Z1966⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4967,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,Z6512,Z1322,Z1322⟩,⟨(R u109 Z2411 109),Z7706,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3505⟩,⟨⟨Z465,Z5596,Z465,Z465⟩,⟨(R u93 Z1492 93),Z6726,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2651 u20 20),Z3859⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6086,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1751 98),Z7086,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2873,Z4350⟩,⟨⟨Z1119,(R Z6292 u64 64),Z1119,Z1119⟩,⟨(R u103 Z2027 103),Z7386,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z3233 u64 64),(R (R (R Z4783 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5071 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1375,Z6588,Z1375,Z1375⟩,⟨(R u113 Z2507 113),Z7808,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩,⟨⟨Z541,(R Z5962 u74 74),Z541,Z541⟩,⟨(R u29 Z1509 29),Z6798,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2757,Z3884⟩,⟨⟨(R Z958 u20 20),Z6138,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,(R Z7183 u74 74),Z1828,Z1828⟩,(R u113 Z2934 113),Z4450⟩,⟨⟨Z1158,Z6388,Z1158,Z1158⟩,⟨Z2070,(R Z7509 u122 122),Z2070,Z2070⟩,Z3305,(R (R Z4822 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4855 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1210,(R Z6438 u122 122),Z1210,Z1210⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7554 u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3353⟩,⟨⟨Z255,(R Z5230 u79 79),Z255,Z255⟩,⟨(R u60 Z1423 60),Z6656,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 (R u98 Z2554 98) 113),Z3691⟩,⟨⟨(R u108 Z601 108),Z6014,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1567 29),(R Z6862 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2810 u39 39),(R Z4054 u79 79)⟩,⟨⟨(R u84 Z1027 84),(R Z6210 u74 74),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1863,(R Z7281 u74 74),Z1863,Z1863⟩,Z3051,(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4907,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,Z6480,Z1254,Z1254⟩,⟨(R u45 Z2333 45),(R Z7640 u122 122),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3463⟩,⟨⟨Z300,Z5512,Z300,Z300⟩,⟨(R u29 Z1473 29),(R Z6692 u122 122),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2604 113),Z3811⟩,⟨⟨(R u16 Z778 16),Z6054,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1643,Z6987,Z1643,Z1643⟩,Z2853,(R Z4206 u79 79)⟩,⟨⟨(R u93 Z1070 93),Z6258,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2008 103),(R Z7340 u122 122),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z3158,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4980,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,(R Z6524 u122 122),Z1330,Z1330⟩,⟨Z2435,(R Z7730 u122 122),Z2435,Z2435⟩,Z3531⟩,⟨⟨Z512,Z5658,Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z6756 u74 74),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u84 Z2673 84),Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6094,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z7093,Z1765,Z1765⟩,Z2878,Z4370⟩,⟨⟨Z1134,Z6356,Z1134,Z1134⟩,⟨Z2041,(R Z7394 u64 64),Z2041,Z2041⟩,Z3242,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5097,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1390,Z6596,Z1390,Z1390⟩,⟨(R u113 Z2512 113),(R Z7834 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩,⟨⟨(R Z561 u79 79),Z5974,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1529 93),Z6809,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2774,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u84 Z967 84),Z6150,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z7207 u74 74),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,Z2999,Z4498⟩,⟨⟨Z1170,Z6396,Z1170,Z1170⟩,⟨(R Z2212 u44 44),Z7514,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3312 u124 124),(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4863 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6450,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2298 45),(R Z7566 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3373⟩,⟨⟨(R Z269 u8 8),Z5418,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1434 u20 20),(R Z6664 u122 122),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u49 Z2576 49),Z3756⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6022,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z6874,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u103 Z2823 103),Z4074⟩,⟨⟨(R u84 Z1031 84),(R Z6220 u74 74),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7292 u64 64) u74 74),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u60 Z3067 60),(R (R (R Z4751 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4927 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z6486,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2383 45),Z7680,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3489⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5528,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),(R Z6704 u122 122),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2614 113),Z3825⟩,⟨⟨(R u16 Z784 16),Z6068,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1653 u80 80),Z7029,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2864 u64 64),(R Z4250 u79 79)⟩,⟨⟨Z1095,Z6272,Z1095,Z1095⟩,⟨(R u103 Z2015 103),Z7345,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z3182 u64 64),(R (R (R Z4772 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5002,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1357 u74 74) u122 122),(R Z6532 u64 64),(R (R Z1357 u74 74) u122 122),(R (R Z1357 u74 74) u122 122)⟩,⟨(R u108 Z2467 108),Z7774,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3546⟩,⟨⟨Z522,Z5671,Z522,Z522⟩,⟨Z1500,Z6766,Z1500,Z1500⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨(R Z907 u20 20),Z6108,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z7147,Z1789,Z1789⟩,Z2883,Z4385⟩,⟨⟨Z1144,Z6368,Z1144,Z1144⟩,⟨(R (R Z2053 u8 8) u39 39),Z7492,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3261,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z5105,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1406,Z6608,Z1406,Z1406⟩,⟨(R u113 Z2519 113),(R Z7846 u122 122),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨Z565,Z5982,Z565,Z565⟩,⟨(R u93 Z1533 93),(R Z6828 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2780,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z988,Z6162,Z988,Z988⟩,⟨Z1851,(R (R Z7235 u74 74) u122 122),Z1851,Z1851⟩,(R u60 Z3006 60),Z4714⟩,⟨⟨Z1184,Z6404,Z1184,Z1184⟩,⟨(R u108 Z2221 108),Z7520,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R Z3316 u124 124),(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1229,Z6460,Z1229,Z1229⟩,⟨(R u109 Z2319 109),(R Z7577 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨Z291,Z5438,Z291,Z291⟩,⟨(R u84 Z1444 84),Z6674,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2586 49),Z3765⟩,⟨⟨Z671,Z6030,Z671,Z671⟩,⟨(R u93 Z1594 93),(R Z6883 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2840,(R Z4122 u79 79)⟩,⟨⟨(R u84 Z1035 84),(R (R Z6232 u64 64) u74 74),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1951 98),Z7311,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4956,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1311,Z6498,Z1311,Z1311⟩,⟨(R u45 Z2395 45),(R (R Z7686 u64 64) u122 122),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3498⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5583,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1488 93),Z6717,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2626,Z3829⟩,⟨⟨(R u16 Z793 16),Z6080,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1657 u80 80),Z7054,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2868,Z4318⟩,⟨⟨Z1108,(R Z6284 u122 122),Z1108,Z1108⟩,⟨(R u103 Z2022 103),(R Z7369 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3208 u110 110),(R (R (R Z4778 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5017,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,Z6580,Z1362,Z1362⟩,⟨(R u49 Z2491 49),(R Z7790 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3564⟩,⟨⟨Z531,Z5935,Z531,Z531⟩,⟨(R u29 Z1505 29),Z6774,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2748,Z3880⟩,⟨⟨(R u84 Z924 84),Z6122,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1815 u97 97),(R Z7174 u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2889,Z4407⟩,⟨⟨Z1148,Z6380,Z1148,Z1148⟩,⟨(R u103 Z2058 103),Z7501,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3298,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5137,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1410,Z6616,Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R (R Z7852 u64 64) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u16 Z570 16),Z5994,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1553,Z6834,Z1553,Z1553⟩,Z2784,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u84 Z1019 84),(R Z6178 u74 74),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z7257 u74 74),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,Z3038,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1196,Z6418,Z1196,Z1196⟩,⟨(R u108 Z2225 108),(R Z7536 u122 122),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3320,(R (R Z4844 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4850 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1201,Z6432,Z1201,Z1201⟩,⟨(R u108 Z2273 108),Z7544,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3339⟩,⟨⟨(R u65 Z233 65),(R Z5211 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1416,(R Z6626 u64 64),Z1416,Z1416⟩,(R u113 Z2549 113),Z3652⟩,⟨⟨Z579,Z6008,Z579,Z579⟩,⟨(R u29 Z1564 29),Z6858,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2796,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u84 Z1024 84),(R Z6198 u74 74),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u98 Z1860 98),(R Z7267 u74 74),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z3048 u124 124),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4899 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1242,Z6474,Z1242,Z1242⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z7630 u122 122),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,Z3422⟩,⟨⟨(R Z297 u72 72),Z5469,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1453 84),Z6684,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u49 Z2591 49),Z3795⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6048,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1637,(R Z6956 u122 122),Z1637,Z1637⟩,Z2847,(R Z4194 u79 79)⟩,⟨⟨(R u84 Z1040 84),Z6246,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 Z1969 98),Z7318,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4968,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,Z6514,Z1323,Z1323⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7724 u122 122),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3506⟩,⟨⟨Z471,Z5597,Z471,Z471⟩,⟨(R u93 Z1493 93),Z6743,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u84 Z2661 84),Z3860⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6088,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z7087,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,Z2874,Z4354⟩,⟨⟨Z1120,Z6350,Z1120,Z1120⟩,⟨(R u103 Z2028 103),(R Z7387 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R Z3234 u64 64),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5089,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R Z6590 u122 122),Z1380,Z1380⟩,⟨(R u113 Z2508 113),(R Z7809 u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩,⟨⟨Z548,(R Z5964 u74 74),Z548,Z548⟩,⟨(R u29 Z1510 29),Z6800,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2763,Z3885⟩,⟨⟨(R Z959 u20 20),Z6140,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(R (R Z7187 u64 64) u74 74),Z1837,Z1837⟩,(R (R Z2942 u105 105) u122 122),Z4454⟩,⟨⟨Z1160,(R Z6390 u122 122),Z1160,Z1160⟩,⟨Z2189,Z7510,Z2189,Z2189⟩,Z3306,(R (R Z4824 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4857 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1216,(R Z6440 u122 122),Z1216,Z1216⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7558 u122 122),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3355⟩,⟨⟨Z256,(R Z5235 u79 79),Z256,Z256⟩,⟨(R u60 Z1426 60),Z6658,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2555 113),Z3696⟩,⟨⟨(R u108 Z611 108),Z6016,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1568 29),Z6869,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2812 u39 39),Z4062⟩,⟨⟨(R u84 Z1028 84),(R Z6212 u74 74),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u108 Z1864 108),(R Z7285 u74 74),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u60 Z3054 60),(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),(R Z6482 u122 122),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2337 45),Z7641,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465⟩,⟨⟨Z314,Z5521,Z314,Z314⟩,⟨(R u29 Z1474 29),Z6694,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2605 113),Z3818⟩,⟨⟨(R u16 Z780 16),Z6056,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1645,Z7003,Z1645,Z1645⟩,Z2856,(R Z4210 u79 79)⟩,⟨⟨(R u93 Z1082 93),Z6260,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2009 103),Z7341,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z3179 u64 64),(R (R (R Z4769 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4981,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1354 u74 74),Z6525,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u16 Z2450 16),(R Z7732 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3536⟩,⟨⟨Z513,Z5661,Z513,Z513⟩,⟨(R u93 Z1497 93),(R Z6758 u74 74),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2675 u124 124),Z3873⟩,⟨⟨Z883,(R Z6100 u64 64),Z883,Z883⟩,⟨(R Z1786 u39 39),(R Z7106 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2879,Z4374⟩,⟨⟨Z1140,Z6358,Z1140,Z1140⟩,⟨Z2042,(R Z7397 u64 64),Z2042,Z2042⟩,Z3246,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5101,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1394,(R Z6598 u64 64),Z1394,Z1394⟩,⟨(R u113 Z2514 113),Z7835,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3594⟩,⟨⟨Z562,Z5976,Z562,Z562⟩,⟨(R u93 Z1530 93),Z6810,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2775,(R (R (R Z3982 u8 8) u72 72) u79 79)⟩,⟨⟨(R u84 Z968 84),Z6154,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u98 Z1847 98),(R Z7209 u74 74),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u60 Z3000 60),Z4510⟩,⟨⟨Z1172,(R Z6398 u64 64),Z1172,Z1172⟩,⟨(R Z2213 u44 44),Z7516,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R Z3313 u124 124),(R (R Z4828 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4864 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6451,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u45 Z2302 45),Z7567,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3375⟩,⟨⟨(R Z270 u8 8),Z5426,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1440,Z6666,Z1440,Z1440⟩,(R u49 Z2577 49),Z3758⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6024,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),(R Z6875 u122 122),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u103 Z2827 103),Z4106⟩,⟨⟨(R u84 Z1032 84),(R (R Z6222 u74 74) u122 122),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1924,Z7307,Z1924,Z1924⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4935 u79 79),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1293 93),Z6488,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2385 45),Z7683,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3491⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5531,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1485 93),(R (R Z6708 u64 64) u122 122),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2615 113),Z3826⟩,⟨⟨(R u16 Z787 16),Z6070,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1654,(R Z7030 u64 64),Z1654,Z1654⟩,(R Z2865 u64 64),Z4313⟩,⟨⟨Z1096,Z6274,Z1096,Z1096⟩,⟨(R u103 Z2016 103),Z7351,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3199,(R (R (R Z4773 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5003,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1358 u74 74) u122 122),Z6570,(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,⟨(R u108 Z2478 108),Z7782,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3547⟩,⟨⟨Z524,Z5694,Z524,Z524⟩,⟨(R u29 Z1501 29),Z6770,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2720 113),Z3877⟩,⟨⟨(R u84 Z920 84),Z6114,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1791 u39 39),Z7158,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2884,Z4387⟩,⟨⟨Z1145,Z6370,Z1145,Z1145⟩,⟨(R (R Z2054 u8 8) u39 39),Z7493,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3263,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5106,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1407,Z6610,Z1407,Z1407⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z7847 u64 64) u122 122),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3614⟩,⟨⟨(R u16 Z566 16),Z5984,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1534 93),Z6830,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2781,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),Z6164,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z1852 108),(R (R Z7237 u64 64) u74 74),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u60 Z3009 60),Z4718⟩,⟨⟨Z1190,Z6408,Z1190,Z1190⟩,⟨(R u108 Z2222 108),Z7531,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3317,(R (R Z4837 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4889 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1232 84),Z6462,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2320 109),Z7607,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3388⟩,⟨⟨Z293,Z5439,Z293,Z293⟩,⟨Z1445,Z6676,Z1445,Z1445⟩,(R u49 Z2587 49),Z3767⟩,⟨⟨(R u16 Z682 16),(R Z6034 u74 74),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1606,(R (R Z6914 u74 74) u122 122),Z1606,Z1606⟩,Z2841,Z4130⟩,⟨⟨(R u84 Z1036 84),Z6238,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1957 98),Z7312,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4957,Z88,Z88⟩,⟨Z1315,Z6500,Z1315,Z1315⟩,⟨(R u45 Z2398 45),Z7697,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3500⟩,⟨⟨(R u1 Z408 1),Z5587,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z6719,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2628,Z3830⟩,⟨⟨(R u16 Z796 16),Z6082,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1658 u80 80),Z7082,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2869,Z4319⟩,⟨⟨Z1111,Z6286,Z1111,Z1111⟩,⟨(R u103 Z2024 103),Z7372,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R (R Z3209 u110 110) u122 122),(R (R (R Z4779 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5058 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z6582,Z1368,Z1368⟩,⟨(R u49 Z2497 49),(R Z7796 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3566⟩,⟨⟨Z533,Z5954,Z533,Z533⟩,⟨(R u29 Z1506 29),Z6777,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2749,Z3881⟩,⟨⟨Z934,Z6128,Z934,Z934⟩,⟨Z1818,(R Z7179 u74 74),Z1818,Z1818⟩,Z2891,Z4414⟩,⟨⟨Z1149,Z6382,Z1149,Z1149⟩,⟨(R u103 Z2059 103),Z7503,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3299,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5139,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1411,(R Z6618 u122 122),Z1411,Z1411⟩,(R u49 Z2526 49),Z3642⟩,⟨⟨(R u16 Z571 16),Z5996,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1554 29),Z6851,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2785,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u84 Z1020 84),(R Z6182 u74 74),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 Z1856 98),(R Z7259 u74 74),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3043,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1197,Z6420,Z1197,Z1197⟩,⟨Z2235,Z7540,Z2235,Z2235⟩,Z3323,(R (R Z4845 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4853 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1203,Z6434,Z1203,Z1203⟩,⟨(R u108 Z2275 108),(R Z7545 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3351⟩,⟨⟨Z244,(R Z5217 u79 79),Z244,Z244⟩,⟨(R u60 Z1417 60),(R Z6628 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 (R u98 Z2551 98) 113),Z3653⟩,⟨⟨(R u16 Z582 16),Z6010,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1565 29),(R Z6860 u122 122),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2805,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),(R Z6200 u74 74),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1861 108),(R Z7270 u74 74),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z3049 u124 124),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4903 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1245 84),Z6476,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2331 45),Z7638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨Z298,Z5472,Z298,Z298⟩,⟨(R u84 Z1456 84),(R Z6686 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2602 113),Z3799⟩,⟨⟨(R u16 Z729 16),Z6050,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1639,Z6974,Z1639,Z1639⟩,Z2850,(R Z4198 u79 79)⟩,⟨⟨(R u84 Z1041 84),Z6248,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1974 u110 110),Z7323,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4969,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1327,Z6516,Z1327,Z1327⟩,⟨(R u109 Z2420 109),Z7725,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3527⟩,⟨⟨(R Z481 u42 42),Z5603,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1494 93),(R Z6748 u74 74),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u84 Z2664 84),Z3861⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6090 u122 122),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z7089,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z2875,Z4362⟩,⟨⟨Z1128,Z6352,Z1128,Z1128⟩,⟨(R u103 Z2029 103),Z7390,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3235 u64 64),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5091,Z139,Z139⟩,⟨Z1382,(R Z6592 u122 122),Z1382,Z1382⟩,⟨(R u113 Z2510 113),Z7810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩,⟨⟨(R Z559 u79 79),Z5966,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1527 93),Z6801,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2768,Z3886⟩,⟨⟨(R Z960 u20 20),Z6146,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z7203 u74 74),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R u60 Z2947 60),Z4466⟩,⟨⟨Z1165,(R Z6392 u122 122),Z1165,Z1165⟩,⟨Z2209,(R Z7511 u64 64),Z2209,Z2209⟩,Z3310,(R (R Z4825 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4858 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6444,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R u108 Z2293 108) u124 124),Z7559,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3357⟩,⟨⟨Z267,(R Z5259 u79 79),Z267,Z267⟩,⟨(R u60 Z1429 60),Z6660,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 (R u98 Z2558 98) 113),Z3716⟩,⟨⟨Z618,(R Z6018 u122 122),Z618,Z618⟩,⟨(R u29 Z1569 29),(R Z6871 u122 122),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u103 Z2821 103),Z4066⟩,⟨⟨(R u84 Z1029 84),(R Z6214 u74 74),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7289 u64 64) u74 74),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z3056 60),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4922 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R Z6484 u122 122),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2338 45),Z7662,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3472⟩,⟨⟨(R Z321 u8 8),Z5522,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1477 29),Z6696,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2612 113),Z3821⟩,⟨⟨(R u16 Z781 16),Z6058,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1647,Z7011,Z1647,Z1647⟩,Z2859,(R Z4234 u79 79)⟩,⟨⟨(R u93 Z1083 93),Z6262,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2010 103),(R Z7342 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z3180 u64 64),(R (R (R Z4770 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1355 u122 122),Z6528,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7771,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3540⟩,⟨⟨Z518,Z5662,Z518,Z518⟩,⟨(R u93 Z1498 93),(R Z6759 u74 74),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2682 49),Z3874⟩,⟨⟨(R Z904 u20 20),(R Z6102 u74 74),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1787 u39 39),Z7116,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2880,Z4375⟩,⟨⟨Z1142,Z6360,Z1142,Z1142⟩,⟨Z2044,Z7489,Z2044,Z2044⟩,Z3258,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5102,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1395,(R Z6600 u64 64),Z1395,Z1395⟩,⟨(R u113 Z2515 113),(R Z7836 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3595⟩,⟨⟨(R Z563 u79 79),Z5978,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1531 93),Z6812,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2776,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u84 Z970 84),Z6156,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u98 Z1848 98),(R (R Z7212 u74 74) u122 122),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u60 Z3004 60),Z4586⟩,⟨⟨Z1180,(R Z6400 u64 64),Z1180,Z1180⟩,⟨(R Z2214 u44 44),Z7517,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3314,(R (R Z4829 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4871 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6452,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u45 Z2303 45),(R Z7575 u122 122),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3376⟩,⟨⟨(R Z273 u8 8),Z5427,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u84 Z1441 84),Z6668,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2578 49),Z3762⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6026 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6876,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u103 Z2833 103),Z4114⟩,⟨⟨(R u84 Z1033 84),(R (R Z6224 u74 74) u122 122),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1940,Z7308,Z1940,Z1940⟩,(R (R u60 Z3074 60) u64 64),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4952,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R Z6490 u64 64),Z1304,Z1304⟩,⟨(R u45 Z2386 45),(R Z7684 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3493⟩,⟨⟨(R u103 Z342 103),Z5532,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),(R Z6710 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2616 113),Z3827⟩,⟨⟨(R u16 Z789 16),Z6072,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),(R Z7033 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2866 u64 64),Z4314⟩,⟨⟨Z1101,Z6278,Z1101,Z1101⟩,⟨(R u103 Z2019 103),(R Z7352 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z3205 u110 110) u122 122),(R (R (R Z4774 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1359 u74 74) u122 122),Z6572,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7784 u122 122),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3550⟩,⟨⟨Z528,Z5697,Z528,Z528⟩,⟨(R u29 Z1502 29),Z6771,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2731,Z3878⟩,⟨⟨(R u84 Z922 84),Z6118,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1796 103),Z7165,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2886,Z4402⟩,⟨⟨Z1146,Z6372,Z1146,Z1146⟩,⟨(R (R Z2055 u8 8) u39 39),Z7495,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3293,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5111,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1408,Z6612,Z1408,Z1408⟩,⟨Z2522,(R Z7848 u64 64),Z2522,Z2522⟩,Z3615⟩,⟨⟨Z567,Z5986,Z567,Z567⟩,⟨(R u93 Z1535 93),Z6831,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2782,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u84 Z1017 84),(R Z6170 u74 74),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1853 108),(R Z7240 u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3018,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1193,Z6414,Z1193,Z1193⟩,⟨(R u108 Z2223 108),Z7533,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3318,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4894 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1234 84),Z6464,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2321 109),Z7618,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3390⟩,⟨⟨(R Z294 u72 72),Z5442,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1447 84),(R Z6678 u122 122),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2588 49),Z3774⟩,⟨⟨Z696,(R Z6036 u74 74),Z696,Z696⟩,⟨(R u16 Z1612 16),Z6950,(R u16 Z1612 16),(R u16 Z1612 16)⟩,Z2843,Z4134⟩,⟨⟨(R u84 Z1037 84),Z6240,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1962 98),Z7314,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4961,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z6502,Z1316,Z1316⟩,⟨(R u109 Z2409 109),Z7699,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3501⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z5593,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u93 Z1490 93),Z6722,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u60 Z2636 60),Z3854⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6083,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7083,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2871,Z4322⟩,⟨⟨Z1114,Z6288,Z1114,Z1114⟩,⟨(R u103 Z2025 103),Z7375,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3211,(R (R (R Z4780 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5059 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z6584,Z1369,Z1369⟩,⟨(R u49 Z2505 49),Z7803,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩,⟨⟨Z534,Z5956,Z534,Z534⟩,⟨(R u29 Z1507 29),(R Z6778 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2750,Z3882⟩,⟨⟨Z936,Z6134,Z936,Z936⟩,⟨Z1824,(R Z7180 u74 74),Z1824,Z1824⟩,Z2892,Z4418⟩,⟨⟨Z1154,Z6384,Z1154,Z1154⟩,⟨(R u103 Z2061 103),Z7504,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3300,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z6620 u122 122),Z1412,Z1412⟩,(R u49 Z2527 49),Z3645⟩,⟨⟨Z573,Z5998,Z573,Z573⟩,⟨(R u29 Z1555 29),(R Z6853 u122 122),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2786,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u84 Z1021 84),(R Z6184 u74 74),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 Z1857 98),(R Z7260 u74 74),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3044,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1198,Z6426,Z1198,Z1198⟩,⟨(R Z2241 u105 105),Z7541,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3333,(R (R Z4847 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4854 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1205,Z6436,Z1205,Z1205⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7552,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3352⟩,⟨⟨Z247,(R Z5224 u79 79),Z247,Z247⟩,⟨(R u60 Z1420 60),Z6654,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2552 113),Z3677⟩,⟨⟨(R u108 Z600 108),Z6012,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1566 29),Z6861,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2809,Z4050⟩,⟨⟨(R u84 Z1026 84),(R Z6202 u74 74),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u108 Z1862 108),(R Z7278 u74 74),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3050 u124 124),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4906,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1251 u72 72),Z6478,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2332 45),Z7639,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨(R Z299 u72 72),Z5477,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1462 u124 124),(R Z6688 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2603 113),Z3800⟩,⟨⟨Z750,Z6052,Z750,Z750⟩,⟨Z1641,(R Z6979 u122 122),Z1641,Z1641⟩,Z2852,(R Z4202 u79 79)⟩,⟨⟨(R u29 Z1044 29),Z6252,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2004 103),(R Z7331 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4979,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1329,Z6520,Z1329,Z1329⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7729 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3528⟩,⟨⟨(R Z483 u42 42),Z5653,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1495 93),(R Z6755 u74 74),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u84 Z2667 84),Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6092 u122 122),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z7092 u122 122),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2877,Z4366⟩,⟨⟨Z1133,Z6354,Z1133,Z1133⟩,⟨Z2030,(R Z7391 u64 64),Z2030,Z2030⟩,Z3237,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5093,Z141,Z141⟩,⟨Z1383,Z6594,Z1383,Z1383⟩,⟨(R u113 Z2511 113),Z7833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩,⟨⟨(R Z560 u79 79),Z5968,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1528 93),(R Z6805 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2772,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z962,Z6148,Z962,Z962⟩,⟨(R u98 Z1845 98),(R Z7206 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u60 Z2959 60),Z4494⟩,⟨⟨Z1167,Z6394,Z1167,Z1167⟩,⟨(R Z2210 u44 44),Z7513,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3311 u124 124),(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4862 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1223 u20 20),(R Z6448 u64 64),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2297 45),(R (R Z7565 u64 64) u122 122),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨(R Z268 u8 8),(R Z5306 u79 79),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u60 Z1432 60),(R Z6662 u122 122),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2575,Z3719⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6020 u122 122),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6872,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2822,Z4070⟩,⟨⟨(R u84 Z1030 84),(R Z6218 u74 74),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z7291 u64 64) u74 74) u122 122),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z3061 60),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4926 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z6485,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2339 45),(R Z7679 u122 122),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3488⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5526,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1483 29),(R Z6700 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨(R u16 Z783 16),Z6066,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1650,(R Z7028 u122 122),Z1650,Z1650⟩,(R Z2861 u64 64),(R Z4246 u79 79)⟩,⟨⟨Z1091,Z6270,Z1091,Z1091⟩,⟨(R u103 Z2013 103),Z7344,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z3181 u64 64),(R (R (R Z4771 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4992,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1356 u74 74) u122 122),(R Z6530 u64 64),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨(R u108 Z2466 108),(R Z7773 u122 122),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3545⟩,⟨⟨Z519,Z5666,Z519,Z519⟩,⟨(R u93 Z1499 93),(R (R Z6763 u64 64) u74 74),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2708 113),Z3875⟩,⟨⟨(R Z906 u20 20),Z6106,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),(R Z7117 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2881,Z4378⟩,⟨⟨Z1143,Z6366,Z1143,Z1143⟩,⟨Z2047,Z7490,Z2047,Z2047⟩,Z3260,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5104,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1396,Z6606,Z1396,Z1396⟩,⟨(R u113 Z2517 113),Z7844,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨(R Z564 u79 79),Z5980,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1532 93),Z6813,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2777,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R u84 Z971 84),(R Z6160 u122 122),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u108 Z1849 108),(R (R Z7214 u64 64) u74 74),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u60 Z3005 60),Z4706⟩,⟨⟨Z1181,Z6402,Z1181,Z1181⟩,⟨(R u108 Z2220 108),(R Z7519 u122 122),(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R Z3315 u124 124),(R (R Z4833 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4872 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1228 84),Z6458,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2305 45),Z7576,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3382⟩,⟨⟨Z282,Z5434,Z282,Z282⟩,⟨Z1442,(R Z6672 u64 64),Z1442,Z1442⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6028 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R Z6877 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2835,Z4118⟩,⟨⟨(R u84 Z1034 84),(R Z6228 u74 74),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1948,Z7309,Z1948,Z1948⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4955,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1309,(R Z6492 u64 64),Z1309,Z1309⟩,⟨(R u45 Z2394 45),(R Z7685 u122 122),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3495⟩,⟨⟨(R u103 Z345 103),Z5582,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1487 93),(R Z6712 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2617 113),Z3828⟩,⟨⟨(R u16 Z790 16),Z6078,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1656 u80 80),(R Z7039 u74 74),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2867,Z4315⟩,⟨⟨Z1107,Z6280,Z1107,Z1107⟩,⟨(R u103 Z2021 103),Z7368,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z3207 u110 110) u122 122),(R (R (R Z4775 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5011,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,Z6578,Z1360,Z1360⟩,⟨(R u49 Z2490 49),Z7789,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3563⟩,⟨⟨Z529,Z5716,Z529,Z529⟩,⟨(R u29 Z1504 29),Z6773,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2734,Z3879⟩,⟨⟨(R u84 Z923 84),Z6120,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1798 103),(R Z7169 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2888,Z4406⟩,⟨⟨Z1147,Z6378,Z1147,Z1147⟩,⟨(R u103 Z2057 103),Z7499,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3294,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5115,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1409,Z6614,Z1409,Z1409⟩,⟨(R u49 Z2523 49),(R Z7849 u122 122),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩,⟨⟨Z568,Z5988,Z568,Z568⟩,⟨(R u93 Z1536 93),Z6833,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2783,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u84 Z1018 84),(R Z6172 u74 74),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1854,(R Z7243 u74 74),Z1854,Z1854⟩,Z3037,(R (R (R Z4734 u8 8) u72 72) u79 79)⟩,⟨⟨Z1195,Z6416,Z1195,Z1195⟩,⟨(R u108 Z2224 108),Z7534,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3319,(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4896 u8 8) u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z1238 84),Z6470,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2325 109),Z7625,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨(R Z295 u72 72),Z5459,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1450 84),(R Z6680 u122 122),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2589 49),Z3793⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z6038,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u16 Z1623 16),Z6951,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2844,Z4138⟩,⟨⟨(R u84 Z1038 84),Z6242,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1963 98),Z7316,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4964,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1321,Z6504,Z1321,Z1321⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7703,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3503⟩,⟨⟨Z460,Z5594,Z460,Z460⟩,⟨(R u93 Z1491 93),Z6725,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u60 Z2645 60),Z3858⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6084,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z7084,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,Z2872,Z4334⟩,⟨⟨Z1117,(R Z6290 u64 64),Z1117,Z1117⟩,⟨(R u103 Z2026 103),(R Z7376 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z3232 u64 64),(R (R (R Z4782 u8 8) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5064 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z6586,Z1370,Z1370⟩,⟨(R u113 Z2506 113),(R Z7805 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3574⟩,⟨⟨Z536,Z5958,Z536,Z536⟩,⟨(R u29 Z1508 29),Z6794,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2754,Z3883⟩,⟨⟨(R Z957 u20 20),Z6136,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1825,(R Z7182 u74 74),Z1825,Z1825⟩,Z2893,Z4422⟩,⟨⟨Z1155,Z6386,Z1155,Z1155⟩,⟨(R u103 Z2064 103),Z7506,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z3304,(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,Z6622,Z1413,Z1413⟩,(R u49 Z2529 49),Z3649⟩,⟨⟨(R u16 Z576 16),Z6000,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1556 29),Z6854,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2787,(R (R Z4033 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),(R Z6186 u74 74),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 (R u98 Z1858 98) 108),(R Z7263 u74 74),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,(R Z3046 u124 124),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z1199,Z6428,Z1199,Z1199⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7542,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3335,(R (R Z4848 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23319 ok23319)
