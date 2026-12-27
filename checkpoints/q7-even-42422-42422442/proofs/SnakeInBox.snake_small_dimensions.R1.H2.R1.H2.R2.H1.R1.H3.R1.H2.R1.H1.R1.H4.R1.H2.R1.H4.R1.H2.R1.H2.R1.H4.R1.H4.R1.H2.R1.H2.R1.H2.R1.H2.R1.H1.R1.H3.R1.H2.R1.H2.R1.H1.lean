import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38651 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195149) (lf 9002983963562884136974) (lf 90117)) (node (lf 990895282651873420) (lf 85771570872336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105565532897432) (lf 139653010145376) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810643) (lf 140748495478820) (lf 1810643) (lf 1810643))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 9076545771971115532324) (lf 7305658333200028598407)) (node (lf 1400875) (lf 918813496337596432) (lf 1400875) (lf 1400875)) (node (lf 141300197695665) (lf 918833287546896436) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 3506557) (lf 8707908129171172032550) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 98966515908636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564270217) (lf 698140414741495816) (lf 14564270217) (lf 14564270217)) (node (lf 130307497500845) (lf 8559919828922833928200) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256632912558071889926) (lf 15033983072) (lf 9003083065844430651448) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 11543740460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1130538755930636302) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 9003056017858387312648) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1204363) (lf 3473693) (lf 8707601874500905631764) (lf 1204363)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 1564843) (lf 819749695819005996) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1071947981182058534) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3359063) (lf 9002839860469435924516) (lf 7379382255801213173892)) (node (lf 90671650296583557193433100) (lf 8264843990133075312664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115943860034904130) (lf 963870383332311094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1062958374113345606) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 774708755769425936) (lf 7969876242132420296752) (lf 3288473609)) (node (lf 3288702993) (lf 8264916049926136627228) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285601103884) (lf 1044920334828765192) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718383) (lf 8707529810309797806088) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870385950048390) (lf 107213927350316) (lf 9076843027138708570180) (lf 963870385950048390)) (node (lf 93696104703966975552176150) (lf 112162266251316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 1062934734143586324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 7969732107153134878732) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9003056024455457079316) (lf 9463472261)) (node (lf 1368103) (lf 774698308261478416) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 1008900882853265452) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 1130531061630828592) (lf 8523604055) (lf 8523604055))) (node (node (lf 80999653353768227677749252) (lf 3228003) (lf 9003056033251550101540) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 774702704428941336) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 1008911877969543232) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 140751985139800) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 810737553325326360) (lf 9003056039848619868208) (lf 14161191059)) (node (lf 105564995960976) (lf 8264961085922410414108) (lf 105564995960976) (lf 105564995960976)) (node (lf 1630351) (lf 747682759690207244) (lf 1630351) (lf 1630351)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410057) (lf 100066497560630) (lf 9076897071433748742214) (lf 3825410057)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1130512368188047382) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358887647) (lf 8560172032700990390284) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 8560181045397803286550) (lf 1543626759)) (node (lf 7046832167) (lf 9371756716550672252944) (lf 7046832167) (lf 7046832167)) (node (lf 8523341871) (lf 1008901982364893230) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293049477) (lf 3252619) (lf 7305739406784581795878) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 8265042148516679974936) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13490512069) (lf 117656066375764) (lf 13490512069) (lf 13490512069)) (node (lf 128108541542600) (lf 1130537662727225452) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371656237060) (lf 11678277678) (lf 8560181064089500958776) (lf 83418980840616371656237060)) (node (lf 64325255864341) (lf 963856089681149980) (lf 64325255864341) (lf 64325255864341)) (node (lf 123158994157712) (lf 698140415144149006) (lf 123158994157712) (lf 123158994157712)) (node (lf 8523800631) (lf 8707691939896383438856) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850667668) (lf 10939760724) (lf 1153052362060709992) (lf 972878684850667668)) (node (lf 4362543157) (lf 117661435084876) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687640) (lf 828752501791981604) (lf 123159866687640) (lf 123159866687640)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 3162383) (lf 8781695092272004923406) (lf 286731)) (node (lf 6509797401) (lf 6715317483540607893520) (lf 6509797401) (lf 6509797401)) (node (lf 499755) (lf 7084333445201925619756) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 828753601303609382) (lf 1827027) (lf 1827027))) (node (node (lf 40133852274697) (lf 3342663) (lf 7305703376888051138596) (lf 40133852274697)) (node (lf 15772000427) (lf 79173159387152) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 98963563380788) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 1071964473856475204) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745222791) (lf 3408255) (lf 1153049059096592422) (lf 11745222791)) (node (lf 1450033) (lf 112160655638556) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 747682759421771784) (lf 1663051) (lf 1663051)) (node (lf 130307833036972) (lf 6124958618387998687240) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10256777044238889312262) (lf 1597564) (lf 1153056756886061112) (lf 10256777044238889312262)) (node (lf 9002839869819446395028) (lf 105564793733166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 9076861008551869251592) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1597587) (lf 3178789) (lf 9002803822876323872788) (lf 1597587)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 864785694777147436) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803498022609028) (lf 3277145) (lf 8560172045895129923620) (lf 900803498022609028)) (node (lf 90673421238059478307602444) (lf 98966247473176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 1144014369366868022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130538759688732742) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015049) (lf 810737552788455440) (lf 1153029268558086192) (lf 97316511015049)) (node (lf 62125695672337) (lf 7379481341585722294300) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906480325) (lf 1071941932593037320) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913457) (lf 8559964864919107715080) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 107214061338670) (lf 1153051260133146692) (lf 31337759301653)) (node (lf 105015777091735) (lf 12080513076) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 1130537656821645332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347548) (lf 7969786150348663422988) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 1153051256911921172) (lf 10000375941)) (node (lf 127005875364007) (lf 7527055287578597376016) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 7084360467899201519662) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 1071953478740197424) (lf 1827031) (lf 1827031))) (node (node (lf 81000834017453136398098436) (lf 3244397) (lf 9076861023945032040484) (lf 81000834017453136398098436)) (node (lf 8707709976289488486564) (lf 774702707113295896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 1008916274136907848) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1071984265065775208) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 9076861030542101807152) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7896107269240841109532) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 882790748511567884) (lf 16040648847) (lf 16040648847)) (node (lf 7852679253) (lf 9002758780282980319240) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122774184073) (lf 918844288233209928) (lf 9076843038133824847960) (lf 84122774184073)) (node (lf 1515577) (lf 123158187999296) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 1130531059885998102) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099197104318) (lf 8560262104693537964044) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 1153040261929697302) (lf 4764917767)) (node (lf 3825606693) (lf 8264961079325340647440) (lf 3825606693) (lf 3825606693)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 9002839861568947552294) (lf 6346382602072256233604)) (node (lf 97318524510351) (lf 1008889885857841176) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012103) (lf 139646433460308) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1130538762238869612) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321931657349) (lf 12215148598) (lf 8560262128882793775160) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 9371954881531346681884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130500273023090702) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 8560172030501967134728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 123158389555296) (lf 9076870070726705397868) (lf 1286299)) (node (lf 4362543129) (lf 139651667968076) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 9002803819577788989454) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 9076861011850404134926) (lf 1138821)) (node (lf 4362280977) (lf 8264843985735028801552) (lf 4362280977) (lf 4362280977)) (node (lf 417835) (lf 7084360466799689891884) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3457357) (lf 9002803831672416895012) (lf 84122371432583)) (node (lf 1417261) (lf 79173159616528) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 1008905280899776564) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140973581) (lf 3539327) (lf 1153056755678101542) (lf 1140973581)) (node (lf 62125695688749) (lf 10469900316) (lf 62125695688749) (lf 62125695688749)) (node (lf 1925323) (lf 828747552714588168) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 8559928836122088685576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879239) (lf 878297596391964716) (lf 1153030369411907652) (lf 118207768879239)) (node (lf 31339772796951) (lf 117659421818926) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1130504671472320532) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 1153055654153191432) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8560117993903508357140) (lf 1409359877)) (node (lf 99517413499013) (lf 139647641436176) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130504673351368752) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624254603) (lf 3408225) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 95119232770189) (lf 112160387203096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1026930679425286276) (lf 8265060184905422045248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1130531064315183192) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940489) (lf 963849490866135056) (lf 9076689893756261417008) (lf 9731940489)) (node (lf 62126769446929) (lf 783712105391308828) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171696) (lf 6493992579054663139336) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5972893719) (lf 107214463991860) (lf 9002983994349209714758) (lf 5972893719)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 140754333892628) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852565098911132447113276) (lf 9076590794773249785868) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 7305703369191469744150) (lf 13221666949)) (node (lf 1035927981061849222) (lf 6715425569931664982032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 6510338137) (lf 1130537658700693552) (lf 6510338137) (lf 6510338137))) (node (node (lf 95118293049483) (lf 3211631) (lf 6789194543922755797030) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 8264961083723387158552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 1008918473160163404) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1108013062084804712) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 1153055656837546032) (lf 29139004497941)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 1679505) (lf 1044920335097200652) (lf 1679505) (lf 1679505)) (node (lf 68727329169461) (lf 7305703361494888349704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507017) (lf 109964250021960) (lf 1153051261475323992) (lf 119307280507017)) (node (lf 3825655861) (lf 112163608428616) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 1107970730551590934) (lf 6510288921) (lf 6510288921)) (node (lf 17249059008) (lf 9003056020057410568204) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1153051257046138902) (lf 11208302727)) (node (lf 7046897701) (lf 864770298930003984) (lf 7046897701) (lf 7046897701)) (node (lf 4362543153) (lf 8265006135112823734324) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 1130534360702631992) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3539321) (lf 7969876236634862157862) (lf 7527046286980775231620)) (node (lf 131403519221927) (lf 9371909843336049639448) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 1144037459111149664) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1108016360619688046) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 8707908139066776682552) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 1130512367651176462) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805189939383) (lf 8560181037701221892104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1946329101) (lf 83572547584016) (lf 1153055660998295662) (lf 1946329101)) (node (lf 106115288719541) (lf 1015892) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1044925283906158628) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 9076626824669780443150) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 6493992585651732906004) (lf 1138823)) (node (lf 1297071878934036496) (lf 94567664025616) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3391829) (lf 7305739405685070168100) (lf 110510650499205)) (node (lf 59926672416805) (lf 6420169582758764707864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 972886381565771846) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473615) (lf 9663963152) (lf 9002839867066505691184) (lf 3288473615)) (node (lf 35737416622097) (lf 6715389547731715719196) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 891797947497889800) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 6493920521460625080328) (lf 16040943791) (lf 16040943791))) (node (node (lf 963853893275631750) (lf 918828887084204067) (lf 1153040265016705092) (lf 963853893275631750)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 972862741596012564) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338057388088) (lf 6789068428839538032652) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 1026919682631049378) (lf 7379472327789397770256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575901) (lf 963864884029325356) (lf 4362575901) (lf 4362575901)) (node (lf 123160135041180) (lf 1130512369932877872) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 24740957921293) (lf 3514795) (lf 9002983975657512042532) (lf 24740957921293)) (node (lf 97318390243469) (lf 10201464856) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 105560633147456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130534362850115672) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 107212048400400) (lf 9002983982254581809200) (lf 1204243)) (node (lf 106114751766673) (lf 7379517370382741323804) (lf 106114751766673) (lf 106114751766673)) (node (lf 1958091) (lf 698136016963354636) (lf 1958091) (lf 1958091)) (node (lf 7986913395) (lf 8707601867903835865096) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410069) (lf 107214464319540) (lf 9076843028238220197958) (lf 3825410069)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 792718756635082774) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544365527102) (lf 8707691942095406694412) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1153018271696814102) (lf 1006706695)) (node (lf 2617548809) (lf 810727103401459728) (lf 2617548809) (lf 2617548809)) (node (lf 4362592303) (lf 8265042160611307880494) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 140754334122032) (lf 15101305049) (lf 15101305049))) (node (node (lf 112709673787525) (lf 3441009) (lf 9002803832771928522790) (lf 112709673787525)) (node (lf 61026184060943) (lf 864774696976515096) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166948361) (lf 1008918475039309900) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 1071986464089030764) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 89620667662364) (lf 8560172056890246201400) (lf 46732801187861)) (node (lf 31339638579237) (lf 9371864809538799108124) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101173961) (lf 1098963530625744908) (lf 15101173961) (lf 15101173961)) (node (lf 134706416615604) (lf 9002803816279254106120) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007061) (lf 117653516222499) (lf 9003074085033454960744) (lf 119309428007061)) (node (lf 466999) (lf 13422690376) (lf 466999) (lf 466999)) (node (lf 123709622509721) (lf 747687708499165220) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 1153051256375050252) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 7969741127546529169444) (lf 13355835527)) (node (lf 7046832137) (lf 9371810759746200797200) (lf 7046832137) (lf 7046832137)) (node (lf 141300197744817) (lf 8265042163909842763828) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 8560262118987189125158) (lf 9961448974183116652550)) (node (lf 131404458746023) (lf 1143997876692451352) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 698136016694919176) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 140754334679156) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 1597524) (lf 1153049060304551992) (lf 810733704834072708)) (node (lf 101716973625493) (lf 11543412780) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1062934733740933134) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 8707836055084459556872) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 121506572181645) (lf 684626313834856464) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992472) (lf 14362312790) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 1071946881670430756) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 7969885230639977381902) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 9076770939857856561166) (lf 90119)) (node (lf 8117414155484147122316) (lf 6346382602065745772560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532881048) (lf 1015920) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635))) (node (node (lf 1122313) (lf 3227975) (lf 1153012775078117412) (lf 1122313)) (node (lf 3154485291) (lf 918813497142902800) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 918833288352202804) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731956871) (lf 3539325) (lf 8781695105466144456742) (lf 9731956871)) (node (lf 8781505959783715651726) (lf 100066027552796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15638012041) (lf 1130485978969063432) (lf 15638012041) (lf 15638012041)) (node (lf 130307833233612) (lf 8707493781512778776584) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10256777027746147745798) (lf 1335408) (lf 1153052358839484472) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 698140415546802196) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913337) (lf 9076842994153359736840) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335435) (lf 3490077) (lf 9002758786880050085908) (lf 1335435)) (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 864785692092792876) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717))) (node (node (lf 900799099506311300) (lf 3424599) (lf 1153022670682914852) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 702645112269930520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926090784102505085681668) (lf 1008906379606097974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130533262130511942) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035244958226898321416) (lf 774698305241579536) (lf 8560172052492199690288) (lf 10035244958226898321416)) (node (lf 7583703085) (lf 774704905331245084) (lf 7583703085) (lf 7583703085)) (node (lf 13758980293) (lf 1130531058946473992) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712696983726) (lf 9002677715489687502856) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1253401) (lf 94568939749420) (lf 1153049061109858372) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 12080283700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 8560027917512914272268) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 1153049057888632852) (lf 10000343173)) (node (lf 3691372583) (lf 774698309066784784) (lf 3691372583) (lf 3691372583)) (node (lf 4094009373) (lf 9371954890327439704108) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 1062946276330831899) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 9076843009546522525732) (lf 81000833945388945089052676)) (node (lf 130304812884133) (lf 7895981166252251250712) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430036103) (lf 9371954901322555981888) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 140754334449752) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 107212584943640) (lf 9076843016143592292400) (lf 12013723795)) (node (lf 105564995944592) (lf 819740902410338332) (lf 105564995944592) (lf 105564995944592)) (node (lf 1958111) (lf 792718755963994124) (lf 1958111) (lf 1958111)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972893705) (lf 105564055928896) (lf 1153055658313941062) (lf 5972893705)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 972862741730230294) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099734106334) (lf 7969885229540465754124) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 1153030366324899862) (lf 2617368583)) (node (lf 3825524745) (lf 7084369458605781860368) (lf 3825524745) (lf 3825524745)) (node (lf 12953575607) (lf 9371954891426951331886) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 972878684984377400) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3309943) (lf 7969822193439333613606) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 918817892505059352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147973) (lf 123152819290196) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1108015258624950299) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657363) (lf 13087653934) (lf 8707755016679445807160) (lf 86321931657363)) (node (lf 64324987297813) (lf 9371909845535072895004) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1153022668803866632) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 13087244372) (lf 9076897090125446414440) (lf 972878684850667656)) (node (lf 3825639449) (lf 123158993305676) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 1130504672546062372) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227907) (lf 6494001589552452780046) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 9003056021156922195982) (lf 286739)) (node (lf 4362313745) (lf 7084252365015470014480) (lf 4362313745) (lf 4362313745)) (node (lf 499739) (lf 8264925065921484406828) (lf 499739) (lf 499739)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019))) (node (node (lf 4899086345) (lf 3457353) (lf 7969786163542802956324) (lf 4899086345)) (node (lf 11745452171) (lf 1143993478645710864) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 98964368687156) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181))) (node (node (lf 783705509597364358) (lf 3441023) (lf 9076861025044543668262) (lf 783705509597364358)) (node (lf 3288719405) (lf 10469670940) (lf 3288719405) (lf 3288719405)) (node (lf 1679563) (lf 1130494775062216712) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 6493893499862860808200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 17046986878) (lf 7969885260326791331908) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 792718756500865044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 1153051256106614792) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7231952420594004721684) (lf 7158066364012550996100)) (node (lf 1351717) (lf 123154966773776) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 140748629696550) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3359067) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 97318390292645) (lf 100065759117336) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026932878649893058) (lf 8265042170506912530496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003074085041038983332) (lf 140750777180230) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956873) (lf 864780748316999696) (lf 7969885249331675054128) (lf 9731956873)) (node (lf 4362477585) (lf 7527055294175667142684) (lf 4362477585) (lf 4362477585)) (node (lf 13758931085) (lf 1130534357481406472) (lf 13758931085) (lf 13758931085)) (node (lf 62129722695729) (lf 8707538817509052563464) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945346069) (lf 1008901984982138926) (lf 1153055658179723332) (lf 48929945346069)) (node (lf 101717107859607) (lf 12080611380) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1107970730417373204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 8560081960708442816524) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 1153055654958497812) (lf 11074117765)) (node (lf 819750800901554310) (lf 783705505637187600) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559213) (lf 810743596075876398) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 1130534360165761072) (lf 17114587351) (lf 17114587351))) (node (node (lf 86321394720907) (lf 3309933) (lf 1153051257985663012) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 783709903683698712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 109958679658568) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1153051258790969392) (lf 1220629)) (node (lf 12148170899) (lf 900805695703154716) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 891797947766325260) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389566549) (lf 1153012773199069192) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462613) (lf 963880282359513160) (lf 1153049062452035672) (lf 101715094462613)) (node (lf 35737953558581) (lf 12885819456) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 1062934734277804054) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 8707836057283482812428) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 9076843001849941131286) (lf 4765048839)) (node (lf 3288637449) (lf 819734304535265296) (lf 3288637449) (lf 3288637449)) (node (lf 17114325175) (lf 7379562419573154644020) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1062950677531951160) (lf 1990885) (lf 1990885))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 9076626837863919976486) (lf 7526974222789667537028)) (node (lf 131403519221931) (lf 83570400591896) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490512009) (lf 9371954913417183887446) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 140754334613612) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 12886237248) (lf 8707836081472738623544) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 85770229383196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 828747553117241358) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 8707745983091911983112) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269907) (lf 10939760752) (lf 1153052362329145452) (lf 1269907)) (node (lf 532537) (lf 14362001492) (lf 532537) (lf 532537)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 7969822180245194080270) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 7969669061156398088212) (lf 1204357)) (node (lf 6509764625) (lf 702640714223419408) (lf 6509764625) (lf 6509764625)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 110510650499207) (lf 3490125) (lf 9076590807967389319204) (lf 110510650499207)) (node (lf 26941055131661) (lf 1143993478646038544) (lf 26941055131661) (lf 26941055131661)) (node (lf 581699) (lf 9371954894725486215220) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 107212852977692) (lf 7969822198936891752496) (lf 26939175854093)) (node (lf 4362477615) (lf 10469998620) (lf 4362477615) (lf 4362477615)) (node (lf 1663115) (lf 1130504670667014152) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 8707502788712033533960) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 810742501865848876) (lf 8560262135479863541828) (lf 118209782161559)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 882790749048438804) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 1153056753664835592) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8707691946493453205524) (lf 2483101701)) (node (lf 125906229502117) (lf 6641602564839673528336) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150015983770) (lf 918828889500385324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 882802294390292528) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 3440993) (lf 9002902910864219226148) (lf 11476787339)) (node (lf 130303739125925) (lf 10201235480) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026932878448541828) (lf 918839884616663104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1062968269717995608) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879456909) (lf 89619862257680) (lf 1153030368069730352) (lf 11879456909)) (node (lf 106114751783085) (lf 7896017197248293535772) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629901) (lf 1130538755527983112) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662138928) (lf 6789140484234552836104) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 31337759301641) (lf 963877534721294388) (lf 1153040265150922822) (lf 31337759301641)) (node (lf 135801968418983) (lf 112162400469046) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 738675561106538518) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 1153018271025725452) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 7969786155846221561878) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7084360451406527102992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 1107982275759226928) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112710479093899) (lf 3285391) (lf 7969786164642314584102) (lf 112710479093899)) (node (lf 1433647) (lf 819738702581776408) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 112158508220492) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 1153056756349190192) (lf 46731190542357)) (node (lf 16308920467) (lf 8265060165114212745244) (lf 16308920467) (lf 16308920467)) (node (lf 1843401) (lf 1130531059214909452) (lf 1843401) (lf 1843401)) (node (lf 16443654372) (lf 7969786148149640167432) (lf 16443654372) (lf 16443654372))) (node (node (lf 119309428007063) (lf 112155823800355) (lf 9076897081329353392216) (lf 119309428007063)) (node (lf 4362543159) (lf 13422461000) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 1130538756467507222) (lf 5973286937) (lf 5973286937)) (node (lf 141304291655872) (lf 1153049057351761932) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 6494001601647080685604) (lf 13355786375)) (node (lf 7046733833) (lf 8265006115321614434320) (lf 7046733833) (lf 7046733833)) (node (lf 11806208975238779568176) (lf 864790092018352180) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1130537659237564472) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 8560172046994641551398) (lf 7527046286980976582788)) (node (lf 105015240155279) (lf 1008889886931681304) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270277) (lf 139646433460336) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1130538762373087342) (lf 1941613) (lf 1941613))) (node (node (lf 702645114753925252) (lf 13691543628) (lf 8781695115361749106744) (lf 702645114753925252)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 972862741193359374) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050111280365782) (lf 8707754990291166740488) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 4093878285) (lf 6346364587667236257808) (lf 1153056760912593012) (lf 4093878285)) (node (lf 101717107974297) (lf 17046683732) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 1130531060825522212) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 7231862348601457147924) (lf 1204359)) (node (lf 1297089471120080912) (lf 95667175669776) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1548443) (lf 810742498443296812) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3424597) (lf 7969822192339821985828) (lf 110511187370117)) (node (lf 33538393350157) (lf 7379400274593406222360) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728707) (lf 1008906378532257846) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130522267014070342) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140957193) (lf 10939924496) (lf 9076626843361478115376) (lf 1140957193)) (node (lf 62126769446959) (lf 7379472334386467536924) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285601153092) (lf 1130512367248523272) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718439) (lf 6789068426640514777096) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386017198226) (lf 918828892922937388) (lf 8707908145663846449220) (lf 963870386017198226)) (node (lf 93694038668630720082395158) (lf 100067638165556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1130522263658627092) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693417238545760312) (lf 8559955859918876213260) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 8560262109091584475156) (lf 4630618117)) (node (lf 1026915284114751620) (lf 7527046280379342618640) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389140541) (lf 1008900880974118956) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 972874286937866288) (lf 1826911) (lf 1826911))) (node (node (lf 42333143965709) (lf 3539297) (lf 1153040262869221412) (lf 42333143965709)) (node (lf 130304007577765) (lf 10201563160) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 105561438453824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1098997066737025112) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 10939990040) (lf 9076770958549554233392) (lf 1543675923)) (node (lf 105564995961004) (lf 7527091322972686172188) (lf 105564995961004) (lf 105564995961004)) (node (lf 1663119) (lf 698139315498287116) (lf 1663119) (lf 1663119)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972893717) (lf 1144021519816441908) (lf 1153049061244076102) (lf 5972893717)) (node (lf 135801968320663) (lf 12214730806) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1130500273559961622) (lf 5973401673) (lf 5973401673)) (node (lf 141304358953199) (lf 9002839847275296391180) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 7969822184643240591382) (lf 1543577607)) (node (lf 7046750245) (lf 8264952072126085890064) (lf 7046750245) (lf 7046750245)) (node (lf 8523358271) (lf 8265060175009817395246) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474265) (lf 882806692436803640) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293082253) (lf 3457393) (lf 9076590809066900946982) (lf 95118293082253)) (node (lf 61026049810471) (lf 8265006119719660945432) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 1144026463994773580) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 1130534364192292972) (lf 860233) (lf 860233))) (node (node (lf 83417800140907063963435012) (lf 107212853706780) (lf 9076680890955053170744) (lf 83417800140907063963435012)) (node (lf 64325255864371) (lf 1008892084881096732) (lf 64325255864371) (lf 64325255864371)) (node (lf 13758963857) (lf 1107970729880502284) (lf 13758963857) (lf 13758963857)) (node (lf 16443539636) (lf 1153018270757289992) (lf 16443539636) (lf 16443539636))) (node (node (lf 119309428007049) (lf 117660831105108) (lf 9076861061328427384936) (lf 119309428007049)) (node (lf 3825655833) (lf 13422788680) (lf 3825655833) (lf 3825655833)) (node (lf 119311441666201) (lf 1130494776941264932) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 7046897673) (lf 8265042144118633463824) (lf 7046897673) (lf 7046897673)) (node (lf 106115557171377) (lf 900818889842688052) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315))) (node (node (lf 1215997189231337478) (lf 3416479) (lf 9002983976757023670310) (lf 1215997189231337478)) (node (lf 131403384938639) (lf 1143997876692549656) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 1130481580922486792) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 140754334695542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733705035423876) (lf 14362001443) (lf 9003074058645175894072) (lf 810733705035423876)) (node (lf 134702591025317) (lf 117659287601196) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1071941932995690510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050110474928310) (lf 9002983960264349253640) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 846763051944411276) (lf 7895891089861657165840) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565532897460) (lf 139652339056726) (lf 105565532897460) (lf 105565532897460)) (node (lf 679963) (lf 1130534359360454692) (lf 679963) (lf 679963)) (node (lf 3227913) (lf 8560181040999756775438) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 1153040261392826382) (lf 155655)) (node (lf 1946361873) (lf 6420169578360718196752) (lf 1946361873) (lf 1946361873)) (node (lf 516157) (lf 17046683760) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 792724804284579878) (lf 2056413) (lf 2056413))) (node (node (lf 4899020807) (lf 3260743) (lf 6789194542823244169252) (lf 4899020807)) (node (lf 11745468587) (lf 9371864802941729341456) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 963869282075836468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 3359103) (lf 9003056034351061729318) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 105563585773596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107668906121) (lf 738675560167014408) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233580) (lf 9002641686692668473352) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10256777044238889312274) (lf 1597552) (lf 9076897063737167347768) (lf 10256777044238889312274)) (node (lf 9002857885867424759972) (lf 98967723868206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 738675560972320788) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 1153049057083326472) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597579) (lf 3522845) (lf 8560081965106489327636) (lf 1597579)) (node (lf 1368227) (lf 112159850332176) (lf 1368227) (lf 1368227)) (node (lf 2056383) (lf 8265006130714777223212) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1098969578946330662) (lf 6510321693) (lf 6510321693))) (node (node (lf 900803497552822404) (lf 3490135) (lf 7305793448880598712356) (lf 900803497552822404)) (node (lf 90673421184014633310388236) (lf 94568200896536) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681079912863791333380) (lf 1008906380411404342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1130534361642156102) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 783715955024183312) (lf 8707746005082144538672) (lf 79724190736521)) (node (lf 35737416605713) (lf 9371720694350722990108) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906480331) (lf 1062934733338279944) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946281) (lf 1153002877594271752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 819750800632234030) (lf 9003074065242245660740) (lf 1677910037)) (node (lf 101717107957927) (lf 117659824472116) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1130534358286712852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 9002749775282748817420) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 9003074038853966594068) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 9371720687753653223440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 1144008871808729132) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 1062946279485440048) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017446539126980612) (lf 3342691) (lf 1153049058962374692) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 105561438683200) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1062977065811017832) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161207443) (lf 107212585271320) (lf 1153049059767681072) (lf 14161207443)) (node (lf 1466419) (lf 9371765730346996776988) (lf 1466419) (lf 1466419)) (node (lf 1826959) (lf 1130500272888872972) (lf 1826959) (lf 1826959)) (node (lf 9224480056519836713138) (lf 8560036922513145774088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5973155865) (lf 107215269625920) (lf 8707908156658962727000) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 12885590080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1130522263792844822) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106302) (lf 8560181039900245147660) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 8560262110191096102934) (lf 4764852231)) (node (lf 7046897703) (lf 7527091316375616405520) (lf 7046897703) (lf 7046897703)) (node (lf 12953575599) (lf 95665834033198) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130522266074546232) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3375481) (lf 8560118003799113007142) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 918817895189413912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 110514274869385) (lf 123153624596564) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638249672) (lf 1108015261108060268) (lf 15638249672) (lf 15638249672))) (node (node (lf 99516071190675) (lf 12080930868) (lf 9002902921859335503928) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 1008892085954936860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 7305793433487435923464) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 972878684850651272) (lf 139651063988308) (lf 1153055660595642472) (lf 972878684850651272)) (node (lf 466997) (lf 13691125836) (lf 466997) (lf 466997)) (node (lf 1008925627905540248) (lf 882795697320525860) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 7969786151448175050766) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 9076842997451894620174) (lf 77978150488493595035746308)) (node (lf 6509797393) (lf 7526974222785304559632) (lf 6509797393) (lf 6509797393)) (node (lf 516147) (lf 783720900679024684) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415))) (node (node (lf 4899151881) (lf 3375437) (lf 8560081973902582349860) (lf 4899151881)) (node (lf 15772016811) (lf 1008885488885170192) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 1144013269855010868) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852630117) (lf 1098986071620747332) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 3473791) (lf 1153051258119880742) (lf 1187857)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 792718755695558664) (lf 15772262603) (lf 15772262603)) (node (lf 130307430383788) (lf 6789041405042750504968) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 118207768879251) (lf 17047249022) (lf 8560181070686570725444) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 112161863598126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1130500273425743892) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 1153052355618258952) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3309861) (lf 7305739396888977145876) (lf 1089541)) (node (lf 3557138469) (lf 9664593936) (lf 3557138469) (lf 3557138469)) (node (lf 1400987) (lf 918828887621337132) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3318163) (lf 7969885242734605287460) (lf 9597722763)) (node (lf 97318390292621) (lf 105563317338136) (lf 97318390292621) (lf 97318390292621)) (node (lf 918844288368394372) (lf 900825486912454720) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 140754334302278) (lf 1892455) (lf 1892455))) (node (node (lf 11879456911) (lf 878307490117713936) (lf 8560181059691454447664) (lf 11879456911)) (node (lf 7583834161) (lf 783712102706954268) (lf 7583834161) (lf 7583834161)) (node (lf 15906611405) (lf 1098963530357309448) (lf 15906611405) (lf 15906611405)) (node (lf 1657386792662171752) (lf 1153003977105915912) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1677910025) (lf 95668451278894) (lf 8560262136579375169606) (lf 1677910025)) (node (lf 135802102669479) (lf 139650057355316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1130538756333289492) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 8707655913298387664908) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 6493992586751244533782) (lf 13221601413)) (node (lf 1035927981531652258) (lf 783705508321542160) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953559197) (lf 8264952088618760306734) (lf 12953559197) (lf 12953559197)) (node (lf 2089183) (lf 1098975073886666779) (lf 2089183) (lf 2089183))) (node (node (lf 95117487743115) (lf 3342701) (lf 1153055656032239652) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 8264925054926368129048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 1144024264971288648) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1099005862830047336) (lf 16577781959) (lf 16577781959))) (node (node (lf 29138736029715) (lf 878296495806578716) (lf 1153052358302613552) (lf 29138736029715)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 1679561) (lf 1130512367516958732) (lf 1679561) (lf 1679561)) (node (lf 8389566517) (lf 6789194527430081380360) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280507029) (lf 109962102440008) (lf 9003074076237361938520) (lf 119307280507029)) (node (lf 3825655861) (lf 12885917760) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1071941933532561430) (lf 6510288969) (lf 6510288969)) (node (lf 141304358772929) (lf 9002983962463372509196) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 1153049058022850582) (lf 9597689991)) (node (lf 7046832165) (lf 819734305340571664) (lf 7046832165) (lf 7046832165)) (node (lf 17114325167) (lf 7527136372163099492404) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1130533261190987832) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 1153022670817132582) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 1143997876692221976) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 1144031961552912470) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 1099009161364930670) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 13087801408) (lf 9002983986652628320312) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 95669054717996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771729391762) (lf 882790748645785614) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310323383) (lf 1153029265873731592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269899) (lf 139651063988348) (lf 9076897092324469669996) (lf 1269899)) (node (lf 4362543129) (lf 15033172052) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 972867689868099620) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 8560117990604973473806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8707538824106122330132) (lf 1335429)) (node (lf 6510092313) (lf 702640715028725776) (lf 6510092313) (lf 6510092313)) (node (lf 1564861) (lf 810742496564248620) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 972868789379727398) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3539277) (lf 1153018272636338212) (lf 110511187370119)) (node (lf 24741897609229) (lf 85772107743256) (lf 24741897609229) (lf 24741897609229)) (node (lf 1614019) (lf 98964368916532) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 140750642962500) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973577) (lf 734172510832263184) (lf 8560118009296671146032) (lf 1140973577)) (node (lf 3288719377) (lf 139648446742556) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 882790748243132424) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 9002650693891923230728) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 8707836088069808390212) (lf 118209782145171)) (node (lf 65424767508519) (lf 11677859886) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 891797948303196180) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 8559928838321111941132) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 7969876226739257507860) (lf 4630585349)) (node (lf 125906229436549) (lf 6715389541134645952528) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575925) (lf 918828890305691692) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1130511270421233712) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 8560262117887677497380) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 117657945423896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 918839885421969472) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1130533263338471512) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879456905) (lf 107212048302096) (lf 8560262124484747264048) (lf 11879456905)) (node (lf 97318524526737) (lf 8264952078723155656732) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854107422429315212) (lf 140747891343368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921200) (lf 7969732104954111623176) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 48929945346057) (lf 98966986162228) (lf 8707908146763358076998) (lf 48929945346057)) (node (lf 135801968418967) (lf 12214501430) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 747682760361295894) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902529086) (lf 7969822179145682452492) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 8560081966206000955414) (lf 7231862348606289805445)) (node (lf 3288653861) (lf 7379508356586416799760) (lf 3288653861) (lf 3288653861)) (node (lf 1564735) (lf 819750797209681966) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1130538758212337712) (lf 15101321433) (lf 15101321433))) (node (node (lf 86321394720901) (lf 3375473) (lf 8560081975002093977638) (lf 86321394720901)) (node (lf 26941189316623) (lf 9371765728147973521432) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 1144026463994544204) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 140753058881640) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 7305793459875714990136) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 918820093407363100) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1646737) (lf 1062934733606715404) (lf 1646737) (lf 1646737)) (node (lf 134706416615604) (lf 8560081958509419560968) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 112163272949836) (lf 1153055659521900632) (lf 101715094446217)) (node (lf 4362543159) (lf 117661166649416) (lf 4362543159) (lf 4362543159)) (node (lf 103971162662587912732344344) (lf 140747891458070) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304291655872) (lf 9003074034455920082956) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 6789149506826970382372) (lf 10134610055)) (node (lf 3825606665) (lf 864770300809052176) (lf 3825606665) (lf 3825606665)) (node (lf 106115691389105) (lf 864790092823658548) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 1130538758749208632) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3219847) (lf 7969885243834116915238) (lf 1171471)) (node (lf 96218744414351) (lf 1008889887736987672) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012101) (lf 698134917183275016) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1130538762775740532) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 810733705035423890) (lf 13691805772) (lf 9003056044246666379320) (lf 810733705035423890)) (node (lf 103916265447589) (lf 109962706092076) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 1153030365385375752) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 85837127663780156267462668) (lf 6641512492847125954576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 123159664394326) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 1062939682415673380) (lf 1007711) (lf 1007711)) (node (lf 3383707) (lf 7969876223440722624526) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 7969732111551181389844) (lf 1335431)) (node (lf 1297089473536000016) (lf 98965710602256) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 2056381) (lf 810742499248603180) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3490133) (lf 8560118002699601379364) (lf 110511187435657)) (node (lf 59926672416781) (lf 702645110390882328) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 1144014369366638646) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1044943975603830854) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175837705) (lf 9664225296) (lf 1153022671488221232) (lf 26939175837705)) (node (lf 62125695688721) (lf 7527046286976412385308) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249124496039062568972) (lf 972862740790706184) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 7969660047360073564168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026202252887867526) (lf 918841537910636588) (lf 8781695121958818873412) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 105565196386356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1044920335634071572) (lf 135804116164759) (lf 135804116164759)) (node (lf 1024123) (lf 6493992581253686394892) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630683653) (lf 3522857) (lf 8707836061681529323540) (lf 4630683653)) (node (lf 1026919682161262724) (lf 7895981161854204739600) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074925) (lf 94566322176044) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130522265537675312) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3162467) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 103915728511117) (lf 139648178307096) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504384708614) (lf 8265105220901695832128) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 13087473688) (lf 1153040263674527792) (lf 10134659219)) (node (lf 97318457409680) (lf 819740899725983772) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827015) (lf 698140415009931276) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 9076861042636729712710) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 12214829110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 882790749182656534) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304358953183) (lf 7305793435686459179020) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 8707691947592964833302) (lf 2617319431)) (node (lf 3825606695) (lf 810727105280507920) (lf 3825606695) (lf 3825606695)) (node (lf 4228309039) (lf 95665833803822) (lf 4228309039) (lf 4228309039)) (node (lf 17248821469) (lf 1130511270958104632) (lf 17248821469) (lf 17248821469))) (node (node (lf 112710479126669) (lf 3482023) (lf 1153018272770555942) (lf 112710479126669)) (node (lf 61026049777679) (lf 864774699660869656) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 1144026463994871884) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 1099008061853302892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980732527781374738436) (lf 11544059948) (lf 1153029269094957112) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 85770229153820) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101173905) (lf 140754333827084) (lf 15101173905) (lf 15101173905)) (node (lf 2023543) (lf 7969822176946659196936) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 123158389325908) (lf 1153051262549065832) (lf 828746454143238280)) (node (lf 4362543157) (lf 139651399532616) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 792723704772952100) (lf 123709622395033) (lf 123709622395033)) (node (lf 3187075) (lf 6493992582353198022670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 8707610890496253411364) (lf 13355901063)) (node (lf 10920940896786848202760) (lf 918813494458548240) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 141300197728441) (lf 918833285667848244) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 972885282054144068) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 3441021) (lf 9076770953051996094502) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 94568469331996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 698139315229851656) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 5239505895649074839560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 14362894422) (lf 9076861034940148318264) (lf 1237015)) (node (lf 134702591025301) (lf 123156845821996) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 1130534357884059662) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9372058511608756486326) (lf 1153040260990173192) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990878240020267148) (lf 8264825971336519286800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495992472) (lf 15033303136) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1098968479434702884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 1153030365788028942) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155659) (lf 3293453) (lf 8707908115977032499214) (lf 155659)) (node (lf 4362313753) (lf 6641530507245635469328) (lf 4362313753) (lf 4362313753)) (node (lf 499763) (lf 17046683772) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 1130500274633703462) (lf 1810587) (lf 1810587))) (node (node (lf 1677860873) (lf 3293511) (lf 7231916400593078714404) (lf 1677860873)) (node (lf 11611234443) (lf 1008885487811330064) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 1008905279020630068) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3383707) (lf 9076843010646034153510) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 109961632350236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262138234951729288) (lf 1130493675550572552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1067481769849749676) (lf 6051171642093026263048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 1335420) (lf 1153055657374416952) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 100067235512366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 747682760227078164) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 9003074032256896827400) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335443) (lf 3277089) (lf 8707655917696434176020) (lf 1335443)) (node (lf 1400995) (lf 9664364560) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 864785693971841068) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1130537658029604902) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803498022609030) (lf 3211609) (lf 7969876235535350530084) (lf 900803498022609030)) (node (lf 90673421238059478307651596) (lf 95667712540696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956877) (lf 878297594512916496) (lf 9002893910262034235440) (lf 9731956877)) (node (lf 62126769446957) (lf 6715398554930970476572) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980237) (lf 1130533257969762312) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946225) (lf 7969669054559328321544) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 864786796906020910) (lf 9076861041537218084932) (lf 13745439023113)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1098963531162615828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329366077) (lf 6789194529629104635916) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 9076861015148939018260) (lf 13221568645)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107741) (lf 1144008871808827436) (lf 8389107741) (lf 8389107741)) (node (lf 17114603743) (lf 1130533260654116912) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000834017453136398098442) (lf 3178861) (lf 9003074047650059616292) (lf 81000834017453136398098442)) (node (lf 6936768500368374268044) (lf 774702706307989528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 963880277192114248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161436819) (lf 10940022812) (lf 9003074054247129382960) (lf 14161436819)) (node (lf 3691421747) (lf 8265006121918684200988) (lf 3691421747) (lf 3691421747)) (node (lf 1958031) (lf 828747552983023628) (lf 1958031) (lf 1958031)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 1144019869408149568) (lf 9003056061838852423768) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1044920335768289302) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 1153030365653811212) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 9076770944255903072278) (lf 2617434119)) (node (lf 7046750217) (lf 819734302656217104) (lf 7046750217) (lf 7046750217)) (node (lf 17114341567) (lf 7896026217641687826484) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1044936279022436408) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 3408249) (lf 8707691956389057855526) (lf 112711552966797)) (node (lf 97318524510375) (lf 963853888913047576) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270279) (lf 8322416724) (lf 14564270279) (lf 14564270279)) (node (lf 15638233288) (lf 1108015258960576620) (lf 15638233288) (lf 15638233288))) (node (node (lf 99516339626131) (lf 13087703092) (lf 1153030368606601272) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 1008892086760243228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 792718756098211854) (lf 16309215443) (lf 16309215443)) (node (lf 113039213249465437307715638) (lf 7969876220142187741192) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 237595) (lf 117660831416406) (lf 1153056760107286632) (lf 237595)) (node (lf 3825639449) (lf 13691224140) (lf 3825639449) (lf 3825639449)) (node (lf 123159866572952) (lf 1130511269615927332) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326211) (lf 8707655914397899292686) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1153049057485979662) (lf 1106053)) (node (lf 6510092317) (lf 702640712344371216) (lf 6510092317) (lf 6510092317)) (node (lf 516139) (lf 783720901484331052) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971))) (node (node (lf 79791760533807327459983364) (lf 3391821) (lf 8707655926492527198244) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 1008885489690476560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1597507) (lf 1008905280094470196) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1130537660042870852) (lf 7315693637) (lf 7315693637))) (node (node (lf 9346855575561) (lf 3506559) (lf 1153055656166457382) (lf 9346855575561)) (node (lf 26941189365777) (lf 123155772080156) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 1130500272620437512) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 7969633025762309292040) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 783720904101576748) (lf 8707755023276515573828) (lf 100615582834823)) (node (lf 1499191) (lf 11677630510) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 828747553519894548) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852466233) (lf 9076897037348888281096) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 872488965) (lf 3326245) (lf 7969822183543728963604) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 9664692240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 7896125292435443646508) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 828759098861748272) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3375457) (lf 8560181053094384680996) (lf 11476770955)) (node (lf 130304007577771) (lf 109961363914776) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 918839882737614912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1044953871208480856) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316510998665) (lf 918841536031588368) (lf 8707755012281399296048) (lf 97316510998665)) (node (lf 7583703057) (lf 8264925057125391384604) (lf 7583703057) (lf 7583703057)) (node (lf 15906480269) (lf 1130537656016338952) (lf 15906480269) (lf 15906480269)) (node (lf 13577312605488510992432) (lf 6125057697579801018376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 98966985932852) (lf 8707836089169320017990) (lf 3825410071)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 140747891441684) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050138345532) (lf 9002803818478277361676) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 8707601875600417259542) (lf 11074183301)) (node (lf 1035923583015338118) (lf 9371729694952907980816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058221) (lf 810743598760230958) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1098975076504469552) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3162479) (lf 1153056755543883812) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 8264952076524132401176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 1008916275210747976) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130537662458789992) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 9076897059339120836656) (lf 29139004465171)) (node (lf 12282388627) (lf 918820091528314908) (lf 12282388627) (lf 12282388627)) (node (lf 1843405) (lf 972862741059141644) (lf 1843405) (lf 1843405)) (node (lf 7852433461) (lf 7231916385199915925512) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462601) (lf 109964249923656) (lf 9076861052532334362712) (lf 101715094462601)) (node (lf 31339772813337) (lf 139650862661696) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 1130537656955863062) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249059040) (lf 8781695091172493295628) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 9076861016248450646038) (lf 10134560903)) (node (lf 3825508361) (lf 9371765723749927010320) (lf 3825508361) (lf 3825508361)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1071957876786708536) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7305793449980110340134) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 8265105198911463276568) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 123153624727648) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 1130537662861443182) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 13423108168) (lf 9076770962947600744504) (lf 99516339626117)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 891797947900542990) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 7969885227341442498568) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1153055660864077932) (lf 1286173)) (node (lf 466969) (lf 917588) (lf 466969) (lf 466969)) (node (lf 761883) (lf 1130522264732368932) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 9002839848374808018958) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1153003977911222292) (lf 1597573)) (node (lf 6510092305) (lf 9371648630159615164432) (lf 6510092305) (lf 6510092305)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130522264866586662) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 3375445) (lf 7231952429390097743908) (lf 84122371432581)) (node (lf 26941055082509) (lf 6346382606463792283672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 8265006136212335362102) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 140754334285892) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 878287698908119056) (lf 8707691961886615994416) (lf 26939175854089)) (node (lf 7583703087) (lf 6641602571436743295004) (lf 7583703087) (lf 7583703087)) (node (lf 59928551710789) (lf 1130511267736879112) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773485231) (lf 5534689829625983565832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819738705199775878) (lf 900827139401121836) (lf 9002983993249698086980) (lf 819738705199775878)) (node (lf 65424633258023) (lf 11677958190) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 1130512368053829652) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 8707502790911056789516) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 810742502000967812) (lf 7084324422609508073488) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575917) (lf 9371864818334892130348) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461))) (node (node (lf 1155085) (lf 3490145) (lf 8707836070477622345764) (lf 1155085)) (node (lf 103915728511141) (lf 123155503644696) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 1008911876090396736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1071975468972752984) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 89619862355984) (lf 8707836077074692112432) (lf 792713258540826760)) (node (lf 106114751783057) (lf 810733703155580956) (lf 106114751783057) (lf 106114751783057)) (node (lf 1663175) (lf 140754333794312) (lf 1663175) (lf 1663175)) (node (lf 1990771) (lf 8560027915313891016712) (lf 1990771) (lf 1990771))) (node (node (lf 1677893641) (lf 98966986260532) (lf 9003056051943247773766) (lf 1677893641)) (node (lf 105015642742935) (lf 117659958689846) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 1130494776001740822) (lf 6510288983) (lf 6510288983)) (node (lf 14093884496544902398014) (lf 8560117989505461846028) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3359031) (lf 9076590800270807924758) (lf 1105927)) (node (lf 3825524773) (lf 7527082309176361648144) (lf 3825524773) (lf 3825524773)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 140749300785200) (lf 17248821471) (lf 17248821471))) (node (node (lf 95117487743109) (lf 3408241) (lf 8707655927592038826022) (lf 95117487743109)) (node (lf 61026184060967) (lf 7527136356769936703512) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745221) (lf 1008918474234003532) (lf 57730333745221) (lf 57730333745221)) (node (lf 925801) (lf 140754334580840) (lf 925801) (lf 925801))) (node (node (lf 29139004465157) (lf 107212853608476) (lf 7969876246530466807864) (lf 29139004465157)) (node (lf 1482805) (lf 918820094212669468) (lf 1482805) (lf 1482805)) (node (lf 1843345) (lf 1071941932861472780) (lf 1843345) (lf 1843345)) (node (lf 16443654324) (lf 8707655911099364409352) (lf 16443654324) (lf 16443654324))) (node (node (lf 119307280490633) (lf 112163273179212) (lf 1153056759033544792) (lf 119307280490633)) (node (lf 3825655833) (lf 123158724870216) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509769) (lf 140754333909014) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304291655872) (lf 9076861010750892507148) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 7305658340891777351716) (lf 11208351879)) (node (lf 7046897713) (lf 864770301614358544) (lf 7046897713) (lf 7046897713)) (node (lf 141300197744825) (lf 900818887158333492) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 140754334187576) (lf 1892515) (lf 1892515))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 8560181054193896308774) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 83571206127640) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490495625) (lf 1130480481410842632) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 140753864188020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810731505810817156) (lf 1335380) (lf 9076843020541638803512) (lf 810731505810817156)) (node (lf 103916265447573) (lf 112161729380396) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 1130531059349127182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280234678) (lf 8560262102494514708488) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 103914386137229) (lf 7084234350616960499728) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703129) (lf 14362214486) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1130533259848810532) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 8560172033800502018062) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 8560027921910960783380) (lf 1597575)) (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 1564851) (lf 7527091331768779194412) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749))) (node (node (lf 684626317392527492) (lf 3539285) (lf 8707691955289546227748) (lf 684626317392527492)) (node (lf 59926403915789) (lf 7895909108658213191704) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412161093) (lf 8265105215404137693238) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288473613) (lf 13087408144) (lf 7305793455477668479024) (lf 3288473613)) (node (lf 4362477613) (lf 7895981168451274506268) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601153036) (lf 1130522262853320712) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386017198214) (lf 94568939651116) (lf 9003056050843736145988) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 109963242962996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1130531059751780372) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 7231862344203410636812) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 9002983966861419020308) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8264916043329066860560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 1008900882047959084) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1044931880975925296) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 3195235) (lf 8781695104366632828964) (lf 42334217805837)) (node (lf 130304007577741) (lf 7084324427007554584600) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 1008911877164236864) (lf 14430052551) (lf 14430052551)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 8707908134668730171440) (lf 12013707411)) (node (lf 864788446912544912) (lf 7896026204447548293148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1958087) (lf 738675560435449868) (lf 1958087) (lf 1958087)) (node (lf 16577880275) (lf 6494001586253917896712) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 900819991971561526) (lf 1153051260267364422) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 139650191573046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 891797948437413910) (lf 5973401625) (lf 5973401625)) (node (lf 141304358953151) (lf 7969876222341210996748) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 1153029266813255702) (lf 4764803079)) (node (lf 3288653833) (lf 810727106085814288) (lf 3288653833) (lf 3288653833)) (node (lf 8523341879) (lf 1008901981559586862) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 891813891691561016) (lf 17248821465) (lf 17248821465))) (node (node (lf 112711552868493) (lf 3506545) (lf 7231952430489609371686) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 900803493995544600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12101532535098123517960) (lf 1008923970718318676) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638249700) (lf 1099008059705819244) (lf 15638249700) (lf 15638249700))) (node (node (lf 83418980840614172431630340) (lf 13087637548) (lf 7969885253729721565240) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 1144000075715477532) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101141137) (lf 698139315632504846) (lf 15101141137) (lf 15101141137)) (node (lf 8523800663) (lf 8560117987306438590472) (lf 8523800663) (lf 8523800663))) (node (node (lf 972861642219094152) (lf 10939662420) (lf 9076870068527682142312) (lf 972861642219094152)) (node (lf 35737953542169) (lf 13690896460) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687688) (lf 1130500274499485732) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 6789140487533087719438) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 9002758795676143108132) (lf 13356032135)) (node (lf 10920940896786848186376) (lf 8265060158517142978576) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 141300197728433) (lf 8265060178308352278580) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 1130522266879852612) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3473789) (lf 1153040263003439142) (lf 9731956875)) (node (lf 8781505959783715651750) (lf 95667980976156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15638143177) (lf 1130484879457419272) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 5460866824533992112136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 15033720928) (lf 1153051259327840312) (lf 47832447000599)) (node (lf 103915996881045) (lf 11543642156) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400518164) (lf 1098963530759962638) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913385) (lf 8707908112678497615880) (lf 7986913385) (lf 7986913385))) (node (node (lf 990895282651873428) (lf 684626315713904656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717040857240) (lf 15033401440) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 1107975678689460260) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8560262105793049591822) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c740c3531f8d4a4afa906c4952419060e24984bb03064c769858884a6371aec2c484baa633074403780a4878b1b3403984c687870f0c20f83c4a62f0104092877aa62b01840c153138d321b8a988c8e110194c3e2ca84c6a61b004c0078196a617234c40e438d8a0a029a1c4c38d082e0e22984c649097e168292cc07f24b149962369264a60f13d434d86dca60b4c1463a844518214c1621d8435086e30720cfc6050bfe11ac3e3419b833e006c0cd53038446012c11b475b827a05c23abc75b0cd61d5a386c02101a64842384c70d0cd21c22980c5010cc14bfe3ce862d017a4a7c37d82a725fb23fc422c8dd10894bee3a6874f19754be63758722a5ef02b407452efa5de2ae297ac93b042225aa977c2111795400623483bc9fdf1a040154fbba0023fba7dad2ef1f6a3eec7db52f38cce4bc633487229fdf3fac7f6878b1fdd400697887910f1a4002978cfff0f1e402a977d2ef1f9a1e347e452ef8f221e3c7e84fbb8f163eea976c13d02ed4bae056810a8ef702b407647778eee19cc3bd52e99572084c5fe4253844a1b3c12952e39622081455c452188ca14820bdc17b25c524464888863882621c4431485991d6216256ac7630ebe2b52973c6c70f761dd2972c4950d4a12ca971cab725c3081458752dfa5ba4b7c10b8aaca5bf2adc96ec21304222f2296dc7750ee60eec2d152d9875e168a100c1e904014b5e96b821104162a5296bcaad040a2c1296ac0ad01d54a560f681e901d5444e8899294a5a7089c143802aa5a334b43c08d1ca59f119424151d3803a1a0a8c2c6bd0973124c25c44ab892a12aa8b7d1850f1a1e2c8b75185a30a1e448e952cd892601ac25d52cb869210ca964c7830f0245a2963c2250d961a0a962d2c514be1d2c52c52c58e9a1d3c544490591ea1fe243fc87f11e61fda44bc905120e225a961c28505f94b0647e889b91d6226a902c79d24094afe24a84fb257b011c25852bb8d061e8c39f861aa5731afc36f473d8e7a1d4a927c21f249e08ba95bc45908e523a647e87970fdb1fb447452b5862e090c86a52b38c461ea2252c49109494ac6479887e8f571e743d552af9be2095470c47a98f3a1ea2956cd831a02069467e4d83836e06b46c152ab8f3a11043d552a98d7e1b72853c26d214d4a9e0f88a9c81e706ec2b88ae881670a14059810a81df03bc00880f2a54b1e84325876f0f8d4a7e22286fb0f5d17b6323929e8a430a1419983028a3b14742f68520a547187c2e08652a54318b437a9204a53f1e843e6848d88ce1f220bdc213041a2a520bac175002605ea245c223008a1a9c1bd823c8153123420a848a814f02a400780a6a53b01bc053529b80a212b23f0c5690a82168a3efc00d0fc21f7a293c0b10a4e03b294cd1ff115d4a5e1999240a52b44d488a87892285444e94a91130f0e44ea94ac7910f0a446a949c46d0f954a4634d84aaa51f1a74370528d844a4a3293cc49724f14a361d58250a5170f041a48178a51313a43725287844a1b14127528581660bd408552838d321b7a940c351086549de24b84e90d86131a87ed0fd21f21e2488350fd8f221e1c87e500d86920efa801c1e924ed3fc6940900d20061e447f85281a5023ffc3c38feaa5031e243c28fec8f971e843e548cf892a233a93fc4950446014c01548cf89661534258481591ea20522cdc8f3119d14f629b853d0b36186a6bdcd7d1af6186a93ec6a900a612ba43dc8ad10f549ee39d8778a4f3165427384c6905f04fc21947e98fd220ba05ac1ed01690bb617682e7086522a646988a8a4ef186c20e8202a4eb150429f8302a4e7181421952718d9e0942937c22504a549b60a18196a4d704f40cb48238c6a208a934c6790ea9499e1428302a4a707a492952658f42193439087c8a4c708943688252a4c31134244525f90ee200e4708802a4a307a4928525d90f2205e469881690ab1cec3a947f38fe6215292dc8f510e9496636882509193232447088769143241c450484191f6210292bd20111614956450890711ed229645c88a491471fb445152538c6e49462268200a49f21ec456882ca49b112c91b48a790ea23d445351f78c6e47da40fc85111d6207a3e2c7a10f89492e3a684410f59492636b822d2119491e375870491b7236c398524590a223ac47e48f9850a0bfa373c6670ee91b9637286670dcd1fae47c86f70fd6235c39a48db920a241c46a47ef8fde236a911c4432445490e8ff88f6a483112c2415233887e48ca91fc3f723f548f62138306a477038c1005239844e08a42195237850a0b3291ac6d70e65483e3ce920e8feb077c1b881e2873f1fd442b839ea4671e74318874d0f5948c690d8472a45f219c427c8fb109d48b624c849b0c3548ae2d985650af548a62b2858aa44f480c39a52258dee0a9a911c6310dee1eba910c349243f0a142278432a43b1e741f0874d08e61eac90dd20110cd48665838aaf173e485e228921582d607fa909c20b1445484610081fd08a205da907c6310f59483635284b0917b2444239886f8fe621ba3eec7dd117a1992905c18f03c5212e46e884aa41311b423287d085c70b8c46a8849920e2122903c13d0055481639887af2407235c900c8fb11f147fe4838904a3fb105c1df51fb8892120a8fcc44f059147de0f480e71047114c10047f18fe2208a0ffc1e903fd47d6378842d0c35) (ReplayFast.packedGroup 6 0x10ca146c28d0d05501e0a4802a903b03ec40e8188a80b075c0b95403815e0a3a07dc06101f550063c89084a7ff1e2c848525f8d1e02ac01d829d018a497c25253fd8d7e4d129fdc26121694fe631b93daa7ef04ec98a53f58d324ae29f9c58514514fc6169833ca7df1b049a253ed836216144fd53eb88d610ca9f4c2bf06794f9e2408340a7cb12041a153e38d26129a9f0c21517ad4f7e023869b095d4f7636086e2a7b711340ff53d9807a4af29ebc04101454f5603880a2a5ff4bfc84e907504c242129e9c63703f94cae99584baa7a301c497053cf87b22ec29e6c07324754f2e34d9368a793143c05a4deb9bd237ac30d53c7a61600329e1c3d907ca2e6a9dec06f03314ece36484c6a73f073c052535d8d4212ba9abc0cb00554c6e31a81fca5ff4bfc132827720e54bfe846825d20f54b8617892db8d96093a964c2652169056e0ad92a1902e003294fc6970db9492e36884c6a4771b0c263522583564d72911c6cf25b5060e0348182a4231e7495051f583d24842483c6c7273d23860dd88e08ecf01a43b348fb888a4bfa47ac7a523e923ce222922491d712549e148dd80824ef2469c72726ad2316249931a91871dfc96448c184264b8245cc79d253d22de31b923a8f631e743d8422f843e08ba0fac1e703e9128624884a08947124425144a9892212a2122c221048912ee24984ba8f6b1e7c3da47b78f3e1eda456c79d244522ae3ce924a8f5b1e743d644bd892612f23d7c79d0f5d1ee63cf87b890e3135c9d9485d90e2217241ec871107920964388824913b22e445b489391722272432c8b911251f9e43287e68ffb21943fe4887915a221a403c8ad100d224646e889091172374445483b91ba20ea408c8dd102121464758850907323ac41c488f91f6223a2fec9070bf9215e4838856904f234c413480191ea20023edc8f30fb51996462866490c3230c33247e5918219922fec8ab0bf9104e4308412801b1f9400647e38fc600323edc7db00191f9e3f3800ca64b1a7c99253c58cf21c129a7c065269d0e360ed838c878b125c1e248e389a6238a8c2c06b23094a6e24a929aa52f119494b448d8f421232948c49525214a3603d928ca4f301f493c528f8d8a4a3a942c0772509208e0f48822829307ac0a447458f461d12147c227051d1f0e3d087c28f8f1e843e347c98f421f22127c225049d0936112824c83f707a40fd41fd83d207f2101c1e9040508fe111823e847b088c11e4239844608e211dc2230475092e112824a895b125425644b3892a12ca378c7a50de1131e24b84c686ab08a41aa456d893615b211bc223046d483e223920e895f1254257527180f649c29c7c64d271d4e2e366938aa66b01ec99a535580ee4d52952c46b2549498e03f9262a4fb125493e53c38a5612ba9e0c42708420efa9dfc02b0cea093a9dec12f013d4a760e7929ca77703fc01542d180e20894177824e85970b2c20c82d0a7731a942d453b78296078240ec81d11a6203a990c4d726414ed605580f8a76700f499053b1804203a29d7c6eb0e054eb61be87568a631a84298522188d248829d5c071267d20de4328836818707c4061539b8d8e4e6a938c225077649c29d4c7df11014e9e30885aaa74b0b4c07c53a3875601ec93553a1844a0eb4367824c84a30894128824f074a0bb2386c6370e194cfe112933e913323ec44c532189221a2c990539389264e4a93dc6cf075a49ea9cfd3270ee54e762ba84a78922129a9cdc7bb0ee54e6634f8854a72f1ac425c5391844a4e429cac10700554e4e2c284baa4b308941d69258a7230eac92c533f8d9e4cfa9c7c72125254e3609d81ab030d4e060ea9380a61f01f4987538b892e01f42cf84c6800f001c07c538989924c4a9c3c50b0c354e1607c880991e620229abc29d0d1e14649ab535b83a64d6a9c1c1d72703010c05253318d364cc2258c495009a12c29bfc105014d217e483885f082520360d8880ca6fb04ec0d58571007a057a9bdc115011d4de69b2934ea6eb4dd40475377871e06029bac7fd10ca222425bc493096d4dce0eb804301414dc63388702a6df089492c536d839202929b5c043013d238601d813b0ae207c40ae480d80ca124c2c284bb0306220c00388e1101a03da9b4c49509614d9e25c936581f24c4444153638d821b7a9b0c6110c1616829a3c69910a921d643a88f500d64d1a9afc463077a105c241535d807a15c409d84a7030e21cc40cc8f3103114c624a804d0a614d6e2cb83af03354d66169871286ef0ddc1b88432a6af1ba437e530f8d86125c276930ea6ab0bbc94353538cea19dc01545318a6212ba9a0c69b26814d4635b8712a69f1adc25c534d8ce61d4a9a5c4810fa14d260c981e291c7017c99743b987660ee421948bf91ea22fc33247678d76124c98d8589110e1d9c45688e2920b24140475347910246129a2c6970dbd4d0e3758706a683138c36e533f875a0942998c49526614c8e9918702920b241443a533d83ee05e299dc03525794ce634c8758a663014499853378d8a1b7a99ac6c525194cce1128250a66313e4258532f89261aec2c184baa65b076c05342ad857a0ab4219532ba4b62202994c7770ef21b1c2f653278cf21c8a992c705264719e43a952bd89221a4c2b784a68b53125c27292bc8b4f169c30485a8a64315c4253531d892201a426685892636)) (q (ReplayFast.packedGroup 6 0x13ac8de47e3a39e140c8ed815d82b6452413b826d282100360ae906f239e1f8c04d80951232411c09d8037001924660ad91491dd23b940ea917d04d209dc12e90c91037476c498910a801b02540d1815b2292044c0558061016e206c82381f112322474500800d26364c2c5158a270b5e4c52498c6c50d3a248e999824f047a488411d481b834601840ad914903aa45f448c891d04ee09743ef91db2216206c362937726651f8e0ae815b2292044c83791cf09d646f42d393ec85271aa411e415d82b6452408980b720de473c0ae82930b4e01cc0508045008643241659047052e06ac4f942939446174c2dd89fa82bb056c8a48113016e0574823804303aa45f42388a2105260e46225848305371084166429382b64524089906f08e228843f190c91dc63b9c50c829b05260e4491f823687231154232846308ce286c50f8a3105b20e4448887b48fc7044c05b822b052e0b2c50c415d8346056c8a48113015641bc03080b7027600dc9db81f102ba4324165821f052e248c06088030fc50576837813b239e011424580a323da01cc2b991bd0b4e0574249858512624a820adca9b221601c49908135244a469c0ad91cf09ae132c8ed8815a51246f20adc81520224c842648a9b221601c409a80a300823f5c05580452192087c91291a70922029c0d1802d282a411c99681d122fa41bc1ae81f100c204ec0ad5321a8523f5c40a9011026a4c848e785010222288a990ca9b221601c409a9225234e505482394291fae00dc40a901127a247a49e391bd269e220492d85712642129c8ed868528631b14a16c5030dc150a640a90111536442c9e891e9278e46f49a7888124b601c4a0a9047008204bc05185030a0213dc8ed91cf10e2469aa12c6a904754f1e54d910b00e24f1c7eb8041025e50929e3ca9b22164dbc1c78071282a411c40a9011015600dc09a84eb2496028c0538581008e01140d18193234e43248378491043e018409d93c7030d2a6e09a8a9aa57f011c2564a9ba86a476c2818a9aa53b0ae411d4a9b953601bc051929d008a45f412b90c8953750d48ed92bf282a411c8378a9b237a01cc2789429014e028c8d3802d008a01048648fd70d2a50b4a184a9ba82a411c54d91cf035604ec95f86bd287316140c154359536504a9d4c13b015600dc9d4542780de073c04f53a989264ea49c94a9b8a024afca0a9047284e04bca1a917d03b61b948ed8a9b034a41bc98c804504b6432254dd0471fae07c454d825b03f643242298451286f011411b54358dca09948ed5427a57e0904996917d014e074483783c307262ec295fd2bf286a432295fd415208e4afc8d3803d0922132409a9427265a45f440a901100c6088402280a3263201cc83791bd02760e4c266818123b6206c34e87df047602ac15c8fd6a57f509ca1a90c90d524afaa1ac4c9026a509c996943184ae45f2a13c1350992473ca1391db09a2135c8de91a700e6011c0515427a39e04d426488152022018c1109415208e509c8d384cb0ae246f403986c301461b8402280410d3243247eb91ed06c602aca17906f253a0e240888a58a85f00f4248813b25424df2a13c1350992205480880630442505482380470d3650a447586e100e601bc7eb86ad237a41bc0558037092604ec2c287e7111212f2a0ac135282a473c0eb9427014d50ae038809ea84f505428091cea82b010ca0a906f00de072409a809ea82b05f42d68043026a509c8de85a70b0a50548ed850327aa029c88581d522fa0f0c1c98bb6a82b509c8de85850b5a05f42d381b1282a2ad2a13c135008601cca12541789e2028a40ac06d025220548d39225808e13dc0514815825201b4a1584c9285e45f4912910b286a027c0ea81db039e411c8e7906f102a2204a138879102e23847eb941723b613c48de86bd2725509ea17917d00da04a4a1a809f03aa411c0ed91cf10e250c48ed4815a85e45f40368129286a027c0e7906f03b6473c0ea90472856132492d8815284e23847eb5435a44a442ca1584c9005a011402190c9208e1a5412d91db0a0a13c48e791bd0ae221d42535225a85e45f4a1584c9025201b49aa82d105de476c368824b0d1646f41c783ab20de489404f94338022042a912c069092207540ed9047239e1614912542f825201b47748ee5285e4324022943123b6099488582d105de199c125823b047a0d2415b82ab0866118c1a054318a0650aa0b0c16110f150ae094806d014e028c01680450086010486490471fae1a54a15942d22fa50be138825723b64d54885542d83b64a748e7906f0ae2238492e84a6a85701b409480a3008a4324053942b23b64d54885825722fa076c8e7941989965062a15c27109ae45f40ed91ce82c3205c0f88160a853011c27e80a2a84f00f42b884a3094e145434a931705724322a12c4eb0145508e036809ea8430bbc0855417815a0104094806d282e027c86482b9260603b4074941f82d61144a0ec63703fd505e036812904b6505aa0dc52b095950662a091bca82f442c17792eaa82b1e440ea917ca827473c12d8265282343248be848b281f1e2c8f6540d8fb21f3c23b87caa8071b44082824e85f70bec365926e83530bec96d4181827606a40c0539380d24e4a377c3f509050ad615a86ef280512162318484a6cb01949a782d926c9502e1a48382a8131b3c12742f785ee) (q (ReplayFast.packedGroup 6 0x21fc80882ef025a042a179c68b001a3e2426d8273219209e48a4827b22fa099c8858ee91dca3b9c9c886d1202241bc1288059021e069c15b8375011e08e43fc86a724b64e748f642c1a3d200347c48ee91dca0b047eb82f30752432440a91db04ce09ec13c84d5221645f48a4937723792a6e36286e2902b132437243a9801a3e24139825923b6442c3628815001a3e242679307234d0bce0068f8905e62a6c8ed83a921920964137910b22fa4cd4498c1ad20dd0ea60068f891dd23b9434e823d0476113c98a906f1262442c131825f22fa452415583a8926301ec49843a9a62a41bc0d18ee91dca0dbc21984750752100298ac00d1f1206cc0d3917d06f2411a54dc00d1f120bcc04381a3005e3ba4772826704f609e4139910b22fa45248648a9b003601fc03d8077237a41bc80881a701564d3c823888106f2200411b8171052207bc0604a9ba6420944333823d04760dbc15582ed08660e9c12542f3801a3e240178ee91dca2a6c8de82f320220164087808f0fee202498a91db04ce09ec13c8273221645f48a490c926ef01fc368825126430adc1ba8236a62b00347c4810f0156016498a90c904b2442c03f93a5250d4c56361869d254f13a437042f39dce0bcc8ed4ee780f200347c4826704f2442c8a482ef16931b441274a9b801a3e247748ee510fe404417991db04ce09ec13c8273221645f48a490c900ee0bbc125824f074a0e9c33389fb847a08ec1ba891d855610ca179c00d1f123ba4772891d229204b49aa910b04b2098c864917d0d3a08f411d82b705560dbc21982f308ea0d0248ec00d1f123ba4772825f04d6442c8648077126121fe017810f05e91f8e0ad84b8858347a40068f891dd23b9416090c904e60964135826f0066476c885914922fa4d5499a86c5202241bc48e82bd04a201fc8de87e310fe045417a47e3801a3e2426484cf0fc50bd602c82f4923b00347c482c121920964885826b229209cc8ed9355202209bc8be933520de04540d68133001a3e24137917d04d645244f88a19045a28741fb834290ff00340d68f8881f74c4407d42c1801a3e2448e917d0582442c133825f10fd24760068f8904ea09ec43fd14923b60ae477142c1801a3e247748ee50582452413c91db0d3a4cda160c2c1057208ec98186670cd20dbc12882ed0032093414783a708650bd69a7815b90fe023a006c00d0a02056a160c3750581056e0ad800d123a45f40ed8131014d056e006815b2292140417a80712216098437291da85eb003448e917d03b61404053812b2022043417a906f1fae056c8a49381014a411c02281a50432432217ac00d0a0200340ad91492632011417a90c8923b056c8a4891d04d2432248ec91d02b645247748ee51dce0974885491da3b6056c13b9148901b1a9c11e4805869211a41e0400d9dd23b948e78805219201140068073101a476c4fd910b26de2474368824f24422a6a48ec80d23b620148648045239e247411e49fb901a504c8ed481b8bfe1692406c00d100a432434e84f10eb71b0c371415d831a0522006c15d0eb646f440290c9001a473c40684cb234e154493e480d9dca3ba440290c91dce442c022869d047a1d6c006815b22922034808806d024a02944fd8fd71036113c3ad91bd100a43248e78379039e411c0fd906f0b4e07c42c28b48901b46f47728ee9100a4324773910b0d7a01143ad800d021a473c0ad914905aa203412e906f22fa4a26037939e9dcf011403889309dc71a7411d481b900a432402291cf04761a74353940f23b51d6e8de88052192011400691cf0992027440d812b0262140c8088fd723b602ac3ad8a9b84762476353940e8eb71ac48d38fd7007620148648045001a04348e78291123a08f435391ed257a21cc43b92b110064e4c060906f03de07c43ad9046923b3f5c8d388052192473c0ad844f1536122c1bc91ed208e07ec2ba891c9537452413b917c93f709748be491d83764a9a40dc4fd02bb05748ed4805801a04ac0ad9149100a0bd48374805a02208ac006810d239e056c8a481311fae0b2c14b81b10432411c55281d504d245f210cc0ab052e00e403081f101821ffc4028809104e03dc1898218801b206c00649198ae2129a475c06f013d206e037815b22923ba477282f521920114a13917d04ee097440d42f584da095413491db22164cd48be406780de028a006c00d1fae010403391bd00e60574a0b91da85830b0411b415d82ba473a033d06f00ce40440068fd70082473c17a88eb27aa442a475c58500c201040ad91490d7a09848ed88eb110a4c2c12e917d014e068c0ea93f7208d23ae2c284bb09961f8e8d3869b11d50bd60ad91490a06476c17a826122150bd6264906f0b0a4044030850323b61ac425d888124b601c427b91a710e2411c48c809e80cf00347eb804120de473c0ad914900da028c04f84c905ea442c03387e3237a161435e84bb1102496c12e917d03aa411c12a815d2192476c24584fd23da4f648d347e382b64524278826123b50bd6036800d1fae0104051891d00da06a48f4800d1fae010405184c9015a41bc8e7815b1dd23b9403485850d6e12ec440925b02ba476c27e89310d8a469c864824f0d2a00fc25282f50a2a03b496a8453059100368e7800d20221f8c03680b702b645240518047008a469c86482cb052e506408f8a38923b) (ReplayFast.packedGroup 6 0xdae1b594eb173e47dc5e88bd30c4e112c22087510f5a23f442887ed12de0f241fa8bb1068e0da40a581ff0c6a2f5c2e194e892df25bc4b8836b29d6112ca76833901b6537c09b81fb03c601d40b48163277553b68fb8bd117a6189c1b594eb173e1d4422087ad11fe1fbc22594ed029653c41848bd928d653ce36b8734a9e3120c2318bb1068e0f44a5154ef8e224842a76c36b089607940fd806783c2010403354eb88960fdc0b581e503f6078402080db00cd0dae8fb81a303de112c1b5835702d648640fd863501b61582a73c63f288d0dae5e98b9f17b61d441b58b9f23ee2f445e98627089611043d694e7029607fc31a8560a9d30f243cd94358dae50d2a73c5ad0c4e23f444d857b0aca2f542ec8bd729cb16b4a71c8fd1202226c44e94e18af617c4329436b973e47dc5e88bd30c4e112c19c80db03f62f6c0a581d908821d44241842108c61eb41638bb111fa08ac1a3836aa9bf114c06d81fb02c605a4a088603012200ac96994ab025202d2a6ed47d0f59536e2b285b30ebe15ec44b87b6a76f05f49db54d986121b5c39754cf81ae533aa6bc285066a0414390846d060553561ee832d08e5534e1f58472a9a31c443dc54cf819a00aa07fc0ff0169533691887aca9970d1c3a894a2a99318a43cb943b0f59531e37a94c588e6486c3d754c18c6a5302a61c17d03bd530641181ff009203440b1802aa97f0d1ca51c441294552f6365824ca97718d40ff54b9917e2202a5bc7610f6e514c3ca54af88a652baa5ac25921a952ce43788f0a9631d7c3db54af8c6a5042a55c0db295552b63ab9140a95707ec16682c702d2529aa54c2c7294f1a8c11e54a58dae090c88454a386d22144a50c8fd0f59527e47f87ef293b1b5c1978734a9371bd4a4cd2270f51525e3e780a8a92b47dc2b0544f88960ccca2754938e9e1e5a1b5c85106d55246121839ca91f036c0fd548d829607faa45c6430bb21982a44c6d70f29521e38888daa90b1764a41c4c30322169a9f1c66b27c552063228660a8ff0f943a786d722e951f6480947b913a194aa3cc629115551de47e94758fda1b5c3cd48db91b61ee2a39cd2f035a373aa38c88f0a3d51be5578211144551b65838bc1040e2abaa35cbd90dea2f42a34c6f7115a519e97e82a288270d1c121841310960b7aa32c4611715518e220875102b20da442988510fe223f40fa87b1016e1bcc1665461a48a0da2a2fc909240222aaa2ec4270591516e23387cd09115166314874b0f59515e3a5920e96d71bec5b554558f2e514e3f6890aa8a30cdca27c465091151362328302a89718d49ed54498eca1edaa23c45f0ec21edaa22c34710bd510e21e8627017e51060ac81f4a87f1b14126543d8f2a50ee3f688fca86b1b6c5ec5429914a243aa0dc865120150663538238a82f48cc3a6941591fa1fb43cd54138e964732a08c0db0401503e35093f7858e4fb61448702a7c719e438151fb88c60fc48fd53d9809e08da9e6c69d04714f1e31a9250a73f08e411b8667001e093a9cec63504014e1623183f5090d4dde34e933d808a08ea990c4f127994c560248176a40f01d490351db827e0d5217dc07705f545f62ba93e2835301dc0d4510b90be20fc15350c98062136448c4f898d52014c11d43a5809608ea15ec479086500360068f89074a442c15e826723b50af60068f89074a442c15e8259219113b627686e4857b4c5415e5149809e3f5a1d2d17d23b600347c483a522920af498a826b21914c5634e92b8a2fb00347c483a504f24522774c04926790be602684ac85ef0be417b43a78d52014c25943a5857a0bc4365824d001a3e241d386690e46193423587c7074a476c34e90c904de45f49f389fb8aaa1b921d2c2bd05e21b2c127800f049a00347c48ee91dca09ec139917d21920e942409321123a0cea1d3c2bd05e21b2c127800f049a00347c48ee91dca4c548ed827b04e645f486483a7074a27ea98ad2b905790bce17782f2a61f13cc9b45277809e0e0440651ed86f608f28f4c6a900a64da28e7c5370b2316442c6861aa37b0134a0d506f8a2a12922a2c5450c3512c634d84f50961411e028920c9faf1a74773c379047924c634a84a48fc713d4370450d8a1a1bc21d4c34907810bce096833c858313e4371425180fe094215ed1e9001a3e247748ee50582003c17991db102a0ea47eb804b21920964135826f221645248be86c504a211ec15e813306850ea617991db005a003c0068f890752452412f827504d60474885917d21921b1499a804f0d3a4ccc8379047071e016c0d3813b011e1fdc40c81870b0249dc8de8585239e1ae627f86e287530bcc8ed802d001e00347c483a922160964864804f208e3b9c1d4910b126246f435c800d1f12017480891cf037a1f8a808c4ff0dc93b9e006811b1f1124c60068f891262043c7734931a02200347c4805d1262023a8d3c6c309da1b8a808c00d1f12069c0de906f261e473a498c7f7101224c4773c541202124c60068f8900ba02ac16e80f8875300347c49355250e404416980590156043c9bc91bd0752023c9c287f6875300347c48931001a3e2499a930f22fa071c8e742f3805a003c008800d1f12099c13d827904e6442c8be91492192014c027804b234e411c7eb84db05e646f402f83a920de0eac12582d305de4044055810f26f10ea60068f89034e)))) (q (q (ReplayFast.packedGroup 6 0x1c3c5ed836b16ea1bdc222874d06461b5c3d592030e5d40265ba86f7088a40245c5946f11ce51945ee831105061bdc22288ff108a0a8c9e78bb108ba53e2a7ec44d29f7052c0fd54f985060c4447f88450546119c1e4822d2a022e7c38783f70bda2abc5eb864d0dae17443e5875d0f314f3e1f893cea8cb2e2c18886f7088a5194388946f12121ee42f495010f5d51be37b84451082480485f87af115a02dc3118b07278e2f5a5e8c36b16ea241c5e094fd17a251bc241846508ce53e45ee4bd1920e2f045ed836b16ea1bdc222844d08922c1c5cf88ad11fe2114191822d29f60aa451180bf0aa22f42a81c7110f6953fe1a383d106cd53f61b58b75120e2f045ed94fd17ba53fc47f87ef06121bdca7954ff88ce1bdc22287af115a188c5838bd7089a1f3424354fd86122f6c1b58b750dee11144838bc129fa0cdc5c594650e2254043d788ad160e1134a7f5501850623dc47f8849108a1fbc16f82a304b61cbaa7fc61d0c5a080406e8bd0a9fb2f6c1b58b750dee111480488ff0fde0dac5118bdb16ea1bdca4e54fb8dee111411694e9160e53ec47f8845055202dc05e925317a153ee3a692aaa9d31bdc22288ad017253a2a7cc36b16ea2e2c5ed86f7088a1c44a3294870bd24812a7bc61f0b86194aa37c3090622120c2328b8a912703749294853810e3e12426c5cb0f2d17ee1b4884d10a6217c44985fb0af5486619b923ea427170c2bd50bf85060c44153490786d642fca378a232426068c10b8b0717ae18d490c83e1120d53d637d862d0f61538e31688b8912b21bc44a490796ea288c1929119120e2f6c37b8bd8920f2f6c48392aaa17f42fc5ed484390a2210a85fc55717ae2f4c1078b07217e068c1b58b75086e516447f8903108a21bca718b9f243205ac228863703f62f4405b86fb063e10dc15482a70456103c23983c907aa0e0c1a48bb0a9c70dac5ba843717a65164481886f11fa2144a71836b063e2dd2a78c437064e23cc207921ca9d34bf415454e3886e0f74116875108e610341b354b188e651b62068368a7c315942d9858aa79f08b45cf51198e9e2f4a85fcaaf042a155c5eb50098f5e18a45e94907886e23f447f890310a221144378473081e103415380b7273a4c6c228814b173e1d341b4436b86d611bc483946d28de2abca5793e0920f0dac0d19119120e288c9098217160e2f5c22991f70c6a2f445e981ff2432189c0a58bdb0ea210d41e494b129d1241e1b5890717ae083c58384532822036c5e9861d03f62f6c3a585c3029610eca7187ac920f0daca578b07087244641e48bd9201210542278b9f17b642fc3a688fd11fe240c3f687ef10de4f3c483846f065a1b5c37291450f2a1cbc3e8875d0e1e191c3e5500986d652bc583843922320f248048309066a2e2c95b8867240242fc5ed500986d6402488c54e58fe623c2804cbd9295e2c1c21c83c90dca0cb436b8e411c7e2f6c31890bf120621bc23992b7081a115c5c58bb1050a48848048b9ea17f52bc85f8b06a23344645ed546b913615ea07fc51301fd40061239000a2330dac5ec81a30876539488c8a2324260cc4583845323ee18d45e8946b17a648640ff862d0e960f8490e814b081a528a88cd4e506d610eca578b0722322f4ca2b890310de2f641f5832d08e64adc22d845717162f745d883350f4238bc9105119a9ca52bc583836b08762f645cf9233120621bc9e7874d07c21d5c1969118a9cb0dac21d846f17ae1f6410782170c462c1c511845323ee036ca358bd303f61ebc3a585c3029605aca7294ed8eae4752a58c903294621bc206832b08e5529632094b0a93f1d1c90754638ebe116c3db53cf86120cd45c583dd256d4e6e375869f0e05241e2ae946a86d7527c5ee8bc108960dac583890717ae0824557820d14460ce43778bb108be18fc3b087b71212480485f8bda8ddf118c377490797b6155c4835173850a041417e51038e9a52fa804d46317a5241ea4f8bdd06d62c1c5e08a23040a2abc4838bd90c62112c804929709062e2ca3284630e222ec43b087b51212480485fd45717a540261e483f507ee2ec45cf86d70ec21d34a1e88aa920f527c5ee8bc117b20ccc5c5871106d62c1c5118205155e112c37286d7279e120423c94a51762402485f890706920d445cf874d07ca45d49798754920f0ef41df8193120d42fe7658ec922e6440c1f28257173e42fc1a4891ca0132f041998b8b293e2f745ec87110dca1b5c24094a5176211e41b58b0714460814557844b29da0f945cf834927363b2c76482ad08663f3c942811120114e6e36592e127a21c8c0c7867903c60f042ec939aa9db45cc0d493d11fda04547af54a5871e090c1ec90e5297a45ca9e7cb8b270a2ec49e78761048645e48f393a12211527e1b58b071782112c233949f17ae516c3e6864706720ccc24387c717b2288c5c593a1040a2abc9c28bb10dca5292a4fcbc108ce0dac583844b041208343128aaf14460ce4241923f07920fd45cf8bdb17621d341a394a302b22f4a1b5cbc1089647dc1b58aaf293e187431a8bd717b62f4c10985c51446036c0fd814b28d61d2ca7192b2a9d751f4a74547ba8f6243aa74c4410ea21eb2a14d4290b1551c646d87310be651c446b549f8896504451191f717a22f6c5ec946b0c5a527c3d493bb8e962f4a1b5c36b17b525be329889d11dd) (q (ReplayFast.packedGroup 6 0xb342118d6505fe355c0f4860f0c2a1fa4ab28d4904da09a47408e5b27564cd41c68e911b7a39f42d28587163e30bc05d8a3c8fd310b42118d650fc601146bd86070c32011c29a80430e4e1ba417f82d3005a106c166860f0c2a1fa469f88d3118e166c38986b724ea37aa3f4c727083610a413682690fd214646a88d3b0a061b1498988cd9ab20e2c2ba836318291fa634786e903d22c7437e88c7119623342cd887b0fd21c4c254822f0d5a1ad40ac93331b1e0eb46d54d578c3207a43038d571a520a7402380430a6a3a246d185192aa955a6216842324ea3462ab2d56500a6011c68255659a2a01146f2556387564c329dfc5411cf135966b293bf2ac65592ab3cde5099e37a2ab2cd052ab209e412786c51be1558e9df8d652ab209ac136824f0d8a3482aabc1f114054efe6b293bf1a7e09b412a8d51250e3502aa9c1ed2aad4efe30386190fc6011c29a841b085a0b346b295531af6011c3939563277e3792ab1c04704da0954ab185191d024a1c70655638e4e30caaa9cdf904da0954aa9555d83d255526b2c7e3083610b4166861903d607a430381ed24fe013c29a8d651d12355c6d18519053a55560f88b1caaa738849438ec89acb181c30c81ed03d649fc29a87e3008a106c21682cd1aca33d412f8d41049e1b1413c8d509acb1c9c14e8d65277f14646194d659a2a097c706824f0d8a09e474049918b260f023f1c41b085a0b34aad87e3083610b416681eb084607b4aae95551af6264417f822512be00aa4cdc26b1a4926466bd81eb03da2644aa9899b1db20b5c70e899f844a4efa4cdc991133614644cf861903d6183c0f68d65044a00acab0c4970a95267e0f581ed02161554ab1802b0cde267c2579560aac712544d095618e4e3a22aa9c99103d607b46aa8d570e4e0b5c6a08225134200aa6bdcd7b2aa63552aaad55d0fc6106c21682cd0c3207ac211860703da14d424a802b044a0bfcaa88d65132235ecaaa8d549af70a5c14e8df49acb359416c82d51c41359630c860f0c0e18546b282d71af555460f69550aabb1f8c20d842d059a18640f584230c0e07b47228d431c923774ab0829f0a6a1254015822505fe38144c882dd1ace55462a8810a8fc7106c21682cd0c3207ac30381ed2aa239146a1955d1bba558429a84950056089470286770cde096c3f18e3eaac3377414f81eb03da266c28c8e33092a00ac112866f1c0a12bc27b955f84b23432aaec41b085a0b34aad55559a8234e469f82d505322642aa8c41b085a0b34aa885470846555417e955503d607b4aae829d13220c5c4d0899f0055556e0f581ed2ab555766a0825504c234fc7718d50aab708ec111866d0055266e0f581ed133626740155559aab209541358d08aab3376412f8d04a55f4abc13682611bb1554620d842d059a55540f581ed1c3a554401582232ab1554620d842d059a555470e95512ab309546fa55578256042aaaac1eb03da0894015866d2aaa555c11d8df4aaaf19b4365826d1d8a09ac37085031a4955563038619092a14d4aaa8299133a555caac826d1aa1556633692b8aaaf19b424a85192aae4ae4740555785321cac4d055558cda1254aaa829d133a146411d8de4aaab08ec69f499183d607b44c8898f0055554e14c8d3eaaa319b411d554b842e552a154c37b04710a96154840905494e9e32493a70a95553e31f8bceaa9b2884aa5c20d160955262858534aa8f100c1e0458f8b1e186aaa2c5650b6a15eaaa1c86708e554fe0b58388a48b10dc186953e86db49141b652698d3e49a438255418c92130c2a543058e420c06182842106015426228950891731884a3e88b8aa7f0a0c15350258ede4092a9ec19103c5514e3db945329270f84a49553b88da1f22a9cc6d70646489c456489f8c6a485a3f9c62b02b21d3c2d985650af6227c3f9950caa6f02dc0a5931aaa6b119c3e6951eaa671b3c12655318c4622aaa97c283061e23eaa96c569029154ae232833caa5308b41f286d72492120484e5521887a0c8ca905527a8fa5162a92c1e12a47010c0515521845a0aa2a8fc44907ee121aa8ec0770495546e18882830df202fc15355198dae4782a6cc70f29b1545e37b9008aa2b4e2c92583beaa271d2c2b2946ba8d623f2812c19307813eae36b8323249208dc981804f1f5607c48125511a9ca1e6aa87c8ff0dae1fbc39a550d887a08b41f2836c8a27144c05a550b88ca0cdc241550982d607ea90cc6a304752096232921886e3110ca218751104a240ca7a413f88660dc409f8176a64f19cc99355058c5a1eba885c283221549261919248a9f70504a44c73f0ad94eee97e87ae95bf170c56f51db8622521a5eec74123b52f46474920e97831e5ca2987b6976302dca7d483f90be20fc1514b758c9a1232421c07b04950d9621e8347079a08b41b288430551241e84a914b10a71a8c11c436b97b20dac5ba8bdb088a241c5e086f717a20f244298bdd2a0a2e7c1f88bb10ec254243f693bb2911542648588fd288e17a43d75505879251be37b84450e9a1eac47e88ff10a22114a82485390a651bc5eb55078a3e17cc3295505864608b415194f988220d9aa37cbdb06d62dd4a32c6f7088a188c9e7c7af11fe480e3f79009864653ca429c90717822f6c5e8836b20121f349018b9f08920fdca288aaf0dca288c05386d710a5480e4838bc10bda) (ReplayFast.packedGroup 6 0x1ff40de808e8d731a5c35c87e38a9a1b8235cc42d08461afc36286c31c92381417f8e3700ba0534aa88d6701560b749bc44f98186000c27c8e3b0b37141437244f99c66010c6c585710b5a1a5c30786150a061b8436186c11c6e394c2d084cb0b06331a160c6970d71030e001869700a6011c0288ddd1a1a030c6c5414d83da0434087810b1acd030e307861504de09647178e05267e4cd436293331ca636e41c7805b058238ec2d28587271a4c2c44288e31c6e138c91d4003885a106c16687e3029a39146a180031c66014c0238ddd1a1a030c13982591c7e381410fc69b09f22a6a061c0471a1a01446c58e3b037a014c6ee829f03d2183c30a827304de096471f8e2f1c0a4cfc99a86c51ca616946dc93330b0e2c7c5618c3902b20fcc60b4003829a350c72287e3005a106c21682cd0c3207a4303849d0d1e146429a821f053e3774022804f1a1a362c0018e3b09b206f4864857110fa2d3c3fe80b9011e29f402f805d00b238dc70294031acd000e0278d8b008a343401681e90186166c252887710fa200c3fe82390d4e393c2ba8c7d169e02e40a880028b37136c9e68e3e8187011468682350186136c2678e3f234e38da061c04f1b160114686802d094a21dc43e88030ffa166c08d8003811e000c061459b809e362c02281b71a19087e3038619093a14d40a68d431c8a14643f1841b085a0b3410f8045009e34342cd87e91c5e09ec1318e3f1c0a1b149c48c2b09fe362c4668e3a8fd3166c6c5837b11ea304a2cdcd8b1332393a10fc6070c32127429a814d1a86391428c87e3005a106c21682cd043e343402a87e90b360df46168c151c9d1fa66868ddd04de38ba2cdc5190d1e166c0d181d9039638ec6dc84d900b6046c48284a48b3707a40ba421f83d22c7402181f11b1505363f1841b085a0b3430c86070b3635543f485351d0a20ac69280451af637d4463814d0a0609b4762414d9d4201140a68d7903d204ac10f8a39163602ec615421f9bea132c2668eb31d8a0e341348e6a829b3a840228df50d2a087c0218da1092200b40f480ab022601940f88a030182025c3ff8807152e1f6c416814d045d231e29f859b0fc620ac6928045118e37d24cdc11f0433069410c48c7885a183c211861504aa09a41368e1d1cd63b143629391049e4eac2789321060616940ed937e9057166c41582791d8920ae1358df50d3a097c99b8e1c8fd3014c023899b1be9166e3f1841b085a0b3430c86070b361fa44638c2f1056011c29a8d3b013230ccab2850304da3a02619c29d0a3228ec1978c329a77181c02380430c3214d4463829d1a761464aae8d991bfa14fc6ca4d3b808e559413686e51d0120ae20d842d059a1f8c2cd87e9118e20ac28c95651a2a28f46d1482b8fd2166c3f1841b085a0b344638c2f1a7614fc68c8d1d053a00b46fe95651a2a014467e8d591056200c062854719f103160558113018937f630c8607093a132c29a8c2a9a771f8c2cd87e9083610b416688c70c32181c6fe849d0a3214d469d4dfdaaca345427a8da384da348269dc7e30b361fa420d842d059a231c14e854719f2044c09b8a3a985f1fa420d842d059a1f8c2cd88c7053a18643038c2f093a146429a8b76985f106c21682cd0fc6166c3f48c2f118e0a740f48d1500a233f408f81f11a76280a6b2c26d202234826acc69104560a74117955904da0d8c3658d21262634b269dc547026d30be463829d03d2011c0218c2f2aca364c08f81f11406025c54b825504d209b40d28e0d1cb63a0499a8dbc985f181c30c80470a6a010c14e85192aba146430386190a6a140429f8c2b1b2a1334465d0111b39231e67a8047008a010c6bd8d3f04da354446588c6919b15c461648cb8d7e140c98948c79a7634fc6a4841b085223323f4c7e90b3609e46a886bf1aa209ac4658d3e8fd3166c3f187e9185e231c13c85471ae9231e13c88c71d02014c6abc26b1be1231e08e84cf118d30be29f82791d391fa613587e8982b1d2c61a4a3d8d7e4c1a47ac1e9163a056461647e98fd2020caac829d0fc6106c21682cd0c3207ac30381ed24fe013c34e853504ea23d4154825f1c1a361c7128519133315d461648f584be38223f4c2750b361afc3f488cb8d3a1b7a463c51924bd1fa66f0933f1bfe40449fa8ded0f0237f239bc4290c2a4cfc60a459b8fc6005400b841b085a0b3430c860f0846181c214861511ea359417f859b04d609e413a88c70e6e37e476487e91cdd231e21486151a7e35446a387e98d3a1b1499f8c2e8e6f181c30c87e30c1e185447a842d0846359417f859b04d609e413a87e90a6a0c0c0168015002e106c166811d0e6e231c28c93be918f0a740828a3a8e6f1cdc740868f11a61464267887b919621ec25247378d6e124c14e86e90d8a28f46f08e5b0d3a1a3c46985190d06231c4cc87370fb928f636284290c2a4cd499f8a3d0d3a30be3418c1585521d1251ec60f096a18542d58de51b6637fc28c8589185d1fa600a8017085218540298df1147a37822cdc42d0846359417f86070c1e186430a88f50fc6005400b84290fd2166c24e956504da09a46908d11147b1b1434d933f0d061d1427a93128b371fa467a841b085a0b343f18d651aae1c9c37482d31a2a234c463859b26a255a23f4c42d0846359418181050fc601146bd86070c32011c29a841b085a))) (q (ReplayFast.packedGroup 6 0x34e2061c003023a044c0614955aa9a29ca4a8cd491aa213346a5494d89ae0daa496c36b100724b440184cd09ae3a62496ce791d02134473e4803a4763a72089c6a1008e13dc40140c39fde030c4968112922f151c17f4113823a2534021804502263fbc061826d1a7e36144a8811d0186047c0f8836b0132245a4a8d2af133226a24a6cfef023a030c0f581ed005619b44a6809f123e0cac4ab896c929b044c06181ed03d600ac13b866d092e3fbc08e8003085a106c211812b12aa14044a6855f013a0b1c11e89511406284c241893d040e08245e44a1389160de450981f11a9e15c44bc4a139b321e2c6d34a039a92396c0f883791b2525561308277029a02941b589a9047a280c2668e0d12aa396a501ce1112aa397a4d4c26d1d1213346f44957829a106c211923f0dde08f499992ae92ab0fcc999494d8cf619b42ad8706822704744a68c39022525367f780c3125b088c11292ae82273fbc6a8811d0186000c21681eb083607a40f689a90a8e35d44968951058e37c408982971b3a2534021802a92a310b40f581e9084607b43518045047a05340158957062e0cb44a8895505fa47ec999411382264abc6f886cb04d20864733928d1b8d245e08e80c3085a07ac20d81e903da284c48b83230056280c02282c6925b151c6ba811303d6106c21181ed03e23674021802b092e3a7492f8935013e0cb40ea84831259497e0218e8103d607a40b9809d03ae0dac91dc4cb1d5d26a67f7811d0186000c4d4925f085a108c181923aa4bf3fbc6a8811d018607ac0f481ed0256497c01580a30a9a247c19789570176275a92fc11d02563fbc6a880c3085a106c0228043058e37c46ce8297023e07a4aab523b823a186430795531692152a4d4cec91d0210b40f5842303da386417f82d7255e09743518045047a399c015848b06f23b346ce8575135141be0f88d9c9fdf04740018619085a183c21186970a061b8435f86c50d860bfcaa9854a9d133a041368de49c9f0114aad4e338086078261cc1eb03da1254023802a9587088c022802a902b07c450641a9a7ba169208ec0c315862054690811d085a06a421185410606097c5a48e18823b2b0c40a8d21018635440d4842d03d6108c0f68e9d18720bfc7198ec91d3a1adc690811d005e3a042678e4e9ca707ac0f4804f06f207640b84e4f80be12e413a88891cce1ff404781a3036e06b46ce93a31b8d392613a8e6698732b0c40a8d2103523b246a880c31c923a042678c391aea1cdc1b54e49818607ac0f68e33a4fe355a40ac815035218643078e330d86152a719c8150352000c34b92a71a7537f672f84cf1cb5205640a842d00061a5c0d4842306d61cdc99b82fe9a771864307854a982f28dc1888a748fc745f499d8d988e6f07b42aa810a8353000c0d487370d2e4d0c35f87e28e6f000c0d48ac301861cdc6904c15899e34ea58dc54d06d51cde375825f04d609d470c8df11cce089436586a32ab61cdc00b86828353000c56180c3085a106c1638c17182a35443518b1b0351368e283836a9a7714fc74e41a983521b2c12f8e18835314fc74e805f023a368c76886bb04be38640d4824f1aea0b4c69d4da384be09d470c933f1ccd34ee0559366982b1afc001841b085a30541634c179586000c20d842d058e348435f8c158d461b7a58dc1ed03d649fc264853f16364aa46904b1b89922c6c26792a91d392c6e26492a91d012b0e001842d03d6106c0f68ac31636305c93f82c71829305e29f8c2f09b6135460b4c2f9a32133468a4b1b818609e458d8c2b018523d635088f496372b0c061842d03d6108c0f6927f163634542668d190a820c0c1308b491a112b0e0618279158530563508c14958734d40618c2f158634741308d3b1a1135662aa836a9a7734ec13b8d109a77197c307933f281930e6055811326c930be0018d35185e345467a80c3007614fc68c86b1187234c435886eb0d16151c67c877f00ca34b425c869f11021c0c92d906e98731bac36387bb0a8e1c8c67c82d30156044c619c06526cd30be06181eb03da49fc615c26d1a09305e29f8e78982b14a49a14b1b84f2030a561c0c300061e2c3c282791a5a4e646984a97870205e251cc6eb258d21de24a84970a0d13e60f581e902e5030e27c80c31c7e000c3c28e530f1621da27cc0c31c7e350c71d84f9147238dc54b8d0d008e38cc266882c952f00b4139827b09aa099c02f8ddd1c5e3814027933f1b16394c54b81a303a636e408d815b82b6231254bc05f005a046cab18db9118a069c0ad4a39818638fc51c8a971a1928e627c80c31c7e01146ee825b14712a5e1338a399c0a2666368824f085a108c93a48f58a5212aa466c1eb0b2a0662463c231058d21de9cc8e4e8fd3017c02e805b1c6e38149c88db889f307ac0f687e9005619b427c482b84f609cc7178ee71bb913e671d80c31c7e000c4038e3303da07ac3f4802b092e38dc266882d1a1a20ac3a98e4f04f6099c7178e05267e13e23f4c0c30fd238fa416c50106d520ae0f581ed0cfe3fba403c6a109e6200e29484ae8fd3088c11286b99bba096c70244f98efe394a061c0c3029a4d14001414d83d607b49a940c380061a5c6a1842d0836108c01680c31c6613e468690111c76136435c93450ce21afc36286c30d821c1c70282ff1c6e394c163805d029a238c02788891b16) (q (ReplayFast.packedGroup 6 0x13240f5800310e64ac49c987851b963b943c8806f1cd60ebc0e78196800708642b98d250a063b142808eb3043e3a140018df50d2a00fc26481eb03d224646d0804302e607544c74573800637d410c85731d6613fc98345738ae63a8402f8083043e3a140018df5007e086426485ad0a0e2a5c6e581b50ff2023c12c826b1c3a39149aa81151af11fe610c80830ae6087c2d685071d423a1426487f90fee496c958933b11c63b749a38ee4952f08640418573043e16b428380031bea09641378e1d266a39aa39bc54d01dd15ce0018df5043213a49834003843e3a1410c84c90e6e003c016804b008a013c0018d251b4215cc75084e709d23acc76281bd10e2355443e87fd04ce023c70e805916920bbc6bc45738e6e0114692821f1d0a086402f8a971d6613fc76286b11a9215cc3fb4d4984322a5c75984ff1d8a355439b80451a4a017c0278da1005a13240478d4904f6068c0d38e6b2ac6372a6aac737008a3494007804b00063554086810f277e35e254bc737008a349402f804f1b42012c6aa802d043213240de8a970236023a54bc7370432011425a821f0b5a141c34e8d25152e1fda39bc2190e6e3b1427f8eb31af61a7411e837b1cd61e2442a8ee49af7086439b8ec50a0634942748ea1043e3a1427f8eb30d3a132476e933b10e62a5e95888e326c63b9239bc2190e6e34942808eb31af6086439b8d250a023acc245898e8e6f1b4c39b8ea1092e4d446a44737843e3a1401a80830da6086426484b50a0e352413c827b1c8a39ac7298da1152e3b648f68edd22fa21cc958934f1af201dc1778736a3db1a9c8f64a97843e3a1497086cb05e201ec12693a11b960e3c006813b034e4c722b9d2b126cd087e10c84f509ee3b14692821f1aaa4dfc09982791c89087e10c84e11d4213dc692805f09ea3b1435884f31d6613240f5860f0c2a07b410f8df524fe014c3548a971b42352413d807700f639ac6bc8dcb0b4647b42c293a91dba15cc4ec4a97843e37d4029821909e63acc27a8ec503d607a43c58a971db935ee3c58edc931f1e44735421f843213dc69284f5260d08664c7800f04323a141b5821f1af201e40368ea11a4a13549e58ec4843f0dac4c7821f1b9601bc03e8d251d4213542698ec520223aca10fc0f5043e387410c8e85131e003c216841b08464d046929343271204c409a8e4505fa0b3416a94251af62db29c4c17d043e387410c8e8503d2108c214937f014e355450081f11b42075473583bd0726287a9a1c2191d0a04349bf81111aa94d0610f817d131e03d4041808104323a146a491a78d864d0210fc36b04323a144c7807f00e23a8469284d509a63b1410f8eb284330dac10c8d2509b6133c26c8ec51d423acc8d3898f003e003c9a88e1d04b237d210cc98f001e1864307806d00e201cc0378d791d4213342658ec51d6608641c6c69d2552152a10ccdcb1c3a37d410c8d5502620e3412b8e6a843337d40f581e9043250146d04219822207a410c81f11c8a04d4500498f883607a421486e51d8a4d0c6aa800327124e8c742898f277e35e41b584db09ae34947598043008a4cb46d08df51cd60e0c0f8811106ba281a9dfc1ed02160bbc70e826704b634940228df4931f4e249a180030dca3b140f6898f02160bbc70e8267014634924c7d3a31d0a4e249a18d550dca3b1421681eb083607b41b584cd09b63a8469284970a7e00ac56182cf1af2089470e842d03d2108c76c830705ba24944a780b9131d4e8e3728ec503da07ac93f8df5092a4e8c015822504b638729d1c1ed03d649fc6fa86e51d8a011c1398d24a7134d0c00186e51d8a07ac0f681351a4a0dac26d8e8524fe09cc6fa53438dca3b1421681eb083607a40f69389026204cc692836b09b63a1493f804d0a564d0a9c4c6e51d8a4dfc7429389008234949ccc4db06d54e263728ec527123a8424b81eb03da4d440158e1d0446096c6fa53898dca3b149c4836aa6ff01349bf538989aa13346928e8500824dfe2959294a6f310b420d81e903da03ac077804b05914d9e26784b8a6cb133c1b5535382624f5a9a8c1eb03da089403f802aa6870b2407851a78d3a469a983c2731d892b0e0f581ed15854a9e02881789a9338741338ec492ab07a46a481e912a94a8631884470f5d395e72b825f1c55497e71f84d51c6d48ee0898073014e076c4014fef89b6137473e4fd79c320b747644e9980fe2d22744cdf904e63b226a4ca01041e28aa694cd291c0a09e470c4d2984be099c71f4a0584ea38224d4c0c3001e26a467c80771d12106c2168d29059a28146864d299d12030c4d48cf900f201dc03a86971a123434216842327fa34a417f82d726c63522744c0c3135233e403b8da79a1234341308d209acb34642688c2f100e34726a4cd011a12346430784230852185469883c70b5616241cc8c5082bf4a840af4a059dc655624d4c0c313523464686807f1a120b5421180f5085a0bf450249a99352347407a8cf51a1a047420d81e9084604dc5008d6503e2341467e8e53090634442388a20942730bc6904a0581ea047409b8a1a935303d467a8d0d023a030c007842d03d2108c09b899900f6342417e82d5140a5564130825d03e234846888fd719f926662d684b50c1e185468089578b464fca08ec0c3023a350c08d81111a1a01b46b3411d8242047c08c8cf500da) (ReplayFast.packedGroup 6 0x12aa69ec36b01824044619c6db1a41254606086a30ae60aec029804f009608e41a189512022284a4a8c1e9011602346fe901107ee25444f786db20dd2a7e06086190c1e2a7c35185730576014c19e86e50e0a1bac2a582ef14262b0e13d82631c312a7e06081990dca060a168d5671a090666138827b1a09060e690826f1be1030630c860f0332030403893d103061b4409a8a990a95060e0cc8183018201c4561836b03562a7c9e886190c1e0b44999854b00e2108c2148d491a952a7e11280711872200c24b936f1a964d440218b4909df064c0f041ab8d8a4a7a060cac30182066454f818303561b942774ac38182066454f8183158606ac28184ee958713ac0cc93d100e204d469d8a9983da5082060c19903062b0c69e8a9906d603042758e5f27a239bc73386af026a0d041a182d305de0afc6b58c331a8d2a667338071044a30e472d842308522a6426b936f1a96398c6a4c595132103062758d4909924f4430c860f1cbe0304177854a81832a7c6f08071044a30e472d803f27a239bc0f6824f02160cf40a68d6b05220afc021934f1a8e363c44080ab022207c440080c09a9301c420d950b013205341274d3d8d2e50c2561c199153e060c0d587f91ccd25560e4809e843f0afc0744199830610b4211821f00da01c417e8955012206647178d6b1c12046416a8a1a8333087c4aa8091030610a4211819900e20ef4007841b09062b0c35c811c95872884525c3d3143d255610f807300da1864307854b0846060c20d848303d24b5c10f895514961afc94f4a4b8846060c20d8483043e07a496b8955014e155c1b5811300e601c40cc8a99149606bc55b8a95041e2ab24aac0930aa6255254cce671cbe133472d498f8d460b1411d421f8186010454c81eb03da263c01582251a7a087a4c7c0c30846060c20d8483125a04c448f492d83d2263a0ccc4230306106c24181eb03da01bc06180411532352410f822524e230e40158497033224b435c4199892e01bc0f5860f0c2a066405285a10bae2b0a496c1d1013a24b26a4c06f018634f62819352958707a454bc96d1292083c4c04a4b9b6a097412b8db9153e36ca277cdf104ae38620d5c1ab04e209946ec41ab9bc2096c70441838c1e18540d581db039e13bc0c18225267e30e42d281a91496492c4964a4b844a07ac0f481ed013a026c0a6802b26660fd448f898f92da082c4a448dd83d2552c4aa46b98a5e4a520d4c697266d060e0d581cf03b6183c30a81830d721a5c27881a926411ae62778183092e2b0c0d581db03aa10b4211821f0d72044c46e813509d64d4c2a0836b0a7e135c1838ec91c3236746a88d7505ba15c40888a4a8d731ae46f648dd931e3832094c1250252030a0c1c1830ff3140c372418389de06ac0e781db03aa068c46e84c90136044c0c185731532030a0c1c6190c1e181c30a87f91b6637c46f58d851bda376409d85850d66060a3fcc6150c1e168c35c87f91c3236d47088d870d6204eca1c47f9952e1fe412d898f1b8e15c42c28bea91bb06ac0ed836b0226200a277c1ab012a0dac0d5809500da01cc277809124752336268836a89df183c30c88cc8357186430781ab09de34f4036807100e601bc6da8db904c2237269ec4ef01860104098809e95330b1472744ef835607ac54f84ef1b6601bc0cc8197075e183c30a8135014e13ac28085a089df13bc0d586190c1e01b4038807300de36d412d88dd9b8e23369fe854a89df06ac30786151532237469e84ef075e23342d08501169123360d58a9911ba34f427783af119a18549848b4889df183c30a8dc704b636d499f85ab0b4a13bc5a44d3d83d6183c30a81971b8e096c6da933f26de16aa46ec8dd03d606646e38d3d04b636d411293d1267e30e46e68dd11b7a1ad46a58dbf1a92133412582d305de30cc6b04d4b89d6492a6a4c225187236f49e88dbf099a0dac6a482d1049e35841698c33815604446194d498c32183c0f6814d04920264085854a953307ac21184290d2e4d8c54c81990dbe352436283c69a9310042408dd4953f01142b94a998dca183c30a84f10a0a16820d5c1ab001e0104061804303d2183c3038135014e2a7c280930115321204692d2d713e12d2609a80a68eb71a5c3ad4a9f808602644658501153306c40d28d98919707a40bd89f08d733abc12d8e14843f4abc35c8e3e8357044c5a48131026a030c049807100e6087c351823d06f206aa10fc6e5255e0dac71f8e05131e133454b41ab969204c409a80c300e601c4049812b02260f24351823d0356087c6c38d8b04c2232a10fc17d03d2183c30a85e30b564f741b581a512a207c454a41ab884610b417e80c300ae05f40f4860f0c2a168c10f82210356366471d8d731a9e0b540f881a5153106ae1ab81ab1ade39e46ca8d4b015650ba0d5c1ab1b260866265836a835716140f481ab0432280c54f4b49822605f43078615014e027c26485010a0613ac02b806d00e2168c27c821f16921a8c2b9823b058a34947408d9d1d3a08647574d2584421acc1308d671a8638ec71b93a91b152d2630a860f02fa168c3fc898f152e08646f6825b1d5d2a5e74e825b1bd1263e6f2825b1d011fe66ce825b1b0915ce15d9218843f1854307817d0b4638547088e0d1b0e08662c2857103562b9a001c2190ae634942758ea10a063b1435885011d66))))) (q (q (q (ReplayFast.packedGroup 6 0x12e435181a91112030c08e8d430ffa003c017808f1056069c6c541bf837e09ec13c8e2e837f392471f4183a7de4d1436286bf03061a5c0d480c1135206fc338821f0dca183ca0685590e05087e0c180c1035226a49a286c51cad06fe0df8a051c0906fe12f82631c5d06a6025898e830703040d4802daab23814aaf8ddc800f000c003802d035206fc3ad81a9037e030427986e50846183c9f781830e1e1f2c24085530fad06fe34b82bb268a19c438381998a9a1b920c1d3fd035200b434b80851c42201c75b8ef104c60aec73782a90f023bb20b0c7390ecd00ce0278572805b00b434b8031a69a1b7a016c0c1010a1a5c9b192d11a61001e00180850182060c00386a30ae60aec027804b055200b4029823906ae00c40198d211a3a1e2c6964033806606646ce8d511d9a3a040de85710d260584864419984ce3fbc6a08d871c4a383499d81bd103900ce75782671c2900c600180070d460aec11c835703060aa4042857300a6013c016800f009608ac060860f0c2a06640da933f0b4a00c410f80331aea35cc6af8d7f1ada3fbc0df933a843f371c6e187851ba100ce02c80331d5e39f46a78d991d763fbc08781a7120a1f8a019c0330b0e3b447488dab0d1643240dfd25d26f900ce4bd81bf1b5600cc6ad41bf837e1e146ce41bf80661e146a8403380b202aca178e810f163a32018c60f0c2a169401695651a3a33f467a8d0119f234c4248937d0ae204ec05580610b0e204c4ec87da800f060c04280c105a2001c690803100663472018c18301820b440038d21006206fc007807f1aca35620dfc0c1010a066468e81bf00fe266468c41bf8182021468e81991a02183c30a933f1a6216942c38a28836b01dc1794031818204340188cf900ee2a62018c0c1010a34740188033a67e1e146984031821a003c10f811119e9001e042818301820b440cc89510062001c0078077158600cc086810f043e3542019c08503060304168819912a200c4757800700fe3a742c284d31be200cc0da805b26e9001e042818301820b440cc8951006237c40198eaf036a016c3078615267e3b442d281bf000e1fdc04784c909a6492c74e40078b0e06d402d92b1101220644718e9d1d324dbc16982ef071e2b0c0038186837f02140c180c105a206644a8803103d2043454c8ac3021e354415f852f01dd06660f5860f0c2a01ec93883ab272216840d04031810a09cc6f680c105a2060c0cc81bf1b0a06f426e860f0c2a05f4018800f009a4cfc9708d3f0b4a3a2417a8de909c2492a17ac87f1ac60bce0968a988063016c04282731bda03041688183033206fc6c281bd0062125426e82250c3207ac30786070c2a07b49a8802b1bd601dc3588ac3272622243fe808f021a043c10f8d3e837f1a840288529096506661398ded09ba0b446d1807f267e1e146ff4183818206fc0cc81831aa9066668881991a4106fe06086b9010a08ac35185730576013c025800f005a014c11c92e106ae0bcc17a95651a2233f467a8d211a3a06fc438881d8ae2058217ac0c10d722074465805914063abc7338d511d0213640e380ab021e023c17a87f71d3a20249d28e98940701647f7827b1b1e351c72d8e63037a21c408789048d731ae46908d0904ca3442465ce6f04f63b2240ecd7504f635aa279c4f31a0a342412b8d10843f07a40f6821e900f388412c8df88eb7380412c8e2a89f3014427c42d1953a30cc690408585a21554403875b05a204b4099810d11961a8c2b982bb009e404411c81ed03d649fc0f4836b011a0214133827b0db2136c26a8e0d1cb6280c73c936f07e62a8a042c36b011a02140f681eb24fe10b40f484231d0235446ce8d75182a133c0f88e9d153e399c154881d1d9a3f5c18385751659232e403875b05a204b408680c10c32183c8088183153a3554970836b010a0234a1a881d0a95201e3ad800f0ae6201c69c9011153a01fc1b588cb099e13547404d398aaa0b42561cd7504e6358a4a8cdc704e636ca465ce9d04e637a23adc2d10aaa34f235ccac312a113ce279826f04c63762279ce0904b23782168c0c108360b4427f84e709e6232c3ad800f00ee01ec35c85731a72060c6aa8d6104e634ec6d982f1297a4f9c0d68341270a27c26b0cd3903d2371c6a881ad13e228040ec906e8eb7232c3ad82d09aab399c1398de0830709ec0c14d39822a046c69c48cb89e60b4427f8a9d0ae60aec0278d55001e232a6aac4ff153a1a8c11c841b08524c941c34a9d953a386412c8df0953b099c1398dd892a3399c1338e0891970aec1a186a3047215cc02781eb07e20fdc0cb8d830e12156446544f385a213cc27f80c103d607a46908d1512a23424132825b1a22341435185730576394c154804b001e08e41a18cfd1a5a33d41f883f703e215d40cb92ad1539254616884ff018234843ad800f00ee1ae467c8cf502221b5c516475b89ce18643078a9925c2152a168c2d112a21d6a619cd0904b634123adc36b0eb60304619495185a21d6c54f88f512a12a7e2118429079209ec1318e190da24dbc03f92791322131a4a8c36b0db60dac046808b010a1d6c21684231cce3a0440e8e1904b237c415d833d182a1504183481da7223a64368936f00fe371c16982ef098e0e3c6ba858110390b461b580c1153e254469e88f505a209cc8088d4b9d3a133c7404d498d42) (ReplayFast.packedGroup 6 0x172c3a59414a48b1bec66b458b8bd6162a91dc28b01a64f22914c69d0d320e2267eccfd184a0ca465f521f82fe2fd233cc6790ce21de290ec6f70f61217642e88f0a4271b3c3bc45138516144a8f6d2fd0f55476e32587caa3a70e0c812823a8e3f1a8c38247198e321c7c341517d8ce21c1275dcebb060545be2e58cdea2db1cec3738752a23715a430d50c98c821d943fd85b50aca05fca1443a5a04a0e941c14fe3a9c64bf47f1506f8ec235ca812c3830d4e0e1a3d8c445054e4bf43d84d839106360a7f7c385086608ac14082a29fc702f437d82a49fbb18a43d44fd78b92127c2fcc5770bf2146a797c6a3248d057e230884902bd3c3603a819685b711748ff885705b6217a785c79f0f3a33c24fac6d50e69220e222888325fa27d2784c45d08c2329a783c27121a93bc62308c009ddb3d0479782711e893b962f888990af5387635f8e1c9dbb0c74230871128e13b66975800f25a93b46195832f197d3b369b7854a9d133a2484694b51ea93a26744826704e641ca764d4bd21b93b1615c83829d771c7c99982fc9d6f063c8004eb387d60fbc56d4ea18ec21e5a748c32b062a315a6dec45d1b793a367ad90dd04b24252744cf3104b63cfa742c3d907de2b4273cc6cb0e4539ae32687c90f8e1c545614e6796ca1c445974e63862a0cbc62f4e5f84ea09e412f90e49cb71c841834c9f8ebe327a72bc721271e1b3c69c4e539e963d6c1308f849c9f0d241de4e49889e05bc07081fa9c8b47fc3fd4e3b9c5e344c13b8d229c6f17fc301854a9c5f343c718827b1c8138ae3b1911a9c4b142c2a54e1d8d821f2a70cc24307b243426e5cdcb1e9538567838f0d04e23c42708ce771dae09c470147c58dbe4ae436087c49c1b01b4a1980a28de31c3c3784e098daa1cca475d30d11d538162b6861a96eb1c3c5ba4e0188c252921b9c373086537fe227823102de0e0a6fec06f033937d636393270ee937c623384869bdb10cc03a80b28e8b08cc3a24deba97a54cc3e24de980e250226f2c0712665378643288ee9bbb316c1218c989bb319044964dd18b6a48a26e6c07b274d372e79e825b1f09371e1a5813d070531866308ca49b8710ec3d64dbf8ede1f2a6dec7612a050b6e16d87b49407113c50183829b730fcc2774db58d7e1a0a6d9c6d50f351bc63ae87ca8a23144438a86f09b571e546d0c75d271d31861218c609b3301b403a81de9b2b064426085a69b27127c28e4d8f845235526c5c7a5051210ca0afc15f05bd361e03680a29a9f039c6a74d858c9a1f2213fc08b0db609fa16dc41105b60e726c1d41f196135fe08493949af707ac1a5921e9af3176c0f14d75846205b41c44d738e96172ca644d6fa5d6003c3bd4d6d80f6093a464c753070d1bf646486fc9ad7059c0b7802a9acf1a9c3a94d6587aa2ee2146c427083210b41464d63884e10641c24d6182ca00aa6afc4992ac1356e31487ae98631bdc6184d578a221bc26aac34b005521363a5884c9a9f18dc1014d4383520e2a561c76d158534e617f8d39060516663d092930c361b3439f85990ef134c60ff8d3104010a3691c828d086534fe22b8bb89a7b012c7714d3b80964bda69cc077266534c602480ec9a5b08040ff80490ef5346623692669a1b19ac3338778985f280c1c5491d889e30ba1b7c44f06de2472684c73f0d053416038824a9a03104416f4cfd86620c9461f4cf9a28a50fc86e4c3384620b2a617c2c918570dbc2194c158c521bdc3d74b2d86f20b2a561c7690d0527d637d89f48a1b0a242864aa38e1e1cc254fc84524892a76025929c95331bd49138a058dea5412501c427059d27d605e82a693df11440ff49d988c2476a4ccc44728d1263e22f94b692f71fa4a6f49518dee53c2498c61f2425094636882508e1b0044386492d88c253423adc63d0eb5246602f9366920b11ac81248dd87ca51ba179c2f3185d00f601e89188ff7117c3fd466380e6198a465c64f11b9231601f8930916f136499d4889807a45f2441c44529e921fe2299410905701a4462481d8876487240cd16f0efe1e1c3c2916c901707a445b44b38d4a12ca404c4fd27bd201e03f924a900353e41504531a4fa14c416347fb8c8251223fbc45329811fa606d95088fc71f649324397889e07a406d92210c0a080a0afd1ff0f721ed42fb839710bd00de055803702bd1f7e18d92b68ecf0ce4244475b8b5e48a23a2c44f28ba0e12350c43b28b10e8e31b820087430e8c20683a08cc713ac9a944b380a212ca2b9cf0904aa3c1a270cfdd1fc60964785408f83d607b404744b98d3e4c8a17ac65f0f9d0bce26a84db1cf104a60368128855324b448f421f81be1c0a0dfc00f0082030a0c1c01f23a5045e1078a94818b03144fa8153140d03160ac815513dd023e111804b005500be3b785aa800f000c0038183011e34a406081a9018601fc0c1808f018206a40618d2900ee00ba060c0c11c7e09cc6ee40c184f2355a017c08f0c32183c017854a811f060c06089a91a1a34840d48c2a805f1bac0c184290c2a34a436581bf251a087c13c826b1d3a35d46e38df10926017c08b86a30352030c6a8801f001e00bc05592c7047a08ec1bc837b052236743a281a702764e8416980f910164c4440087df11061fec062866326ce023c28a8e81099249f210fc183037e497c6dc8e371c7e1fa413986b11bba)) (q (ReplayFast.packedGroup 6 0xce419b8bfd16fa2e4c5ff822d050626626eec6f9017e0a926a1c15f14551f165478a5b11ba28fa1dad2b90d7e4bc2170c92d248628120afd3e905c211443e292df242a17fc0b59509283e26045fe8ed103d2057c08692650682537c73183b5083e37ac86e8c611bba1bd48a584b91a8537ae9d094bd0f850ed63e48deb0e1e43741da8c611bba090c908843b18ad398e0af82e103d24fa422887c525be26040b594df021a49941a08ed128d2398c1f590dd296a325aa6fc7a108d60d241f99239204a39aa9f4c7c502be3b440869265068253c2731c7c51da244723e2c2e102be11342338e63090e1224a8f8bff07e24ba436b8bed0e96537c1998deb27d2443c3e29108a9bf057c23382e1089a537c24453e99772090c5c9521fa6064f640fd4e6382be119c170844d0912057c23392651cc637ac3d082e1089a19343e3810d067a47dc90f875717fa4fd45ff910f23de1bd46ee521f83d24fa415781fb17ba10ca731c15f05c21134233848902be1934170848d0e1e4994731810d067a487c1fa91f7174e4ba45ff8be308824842a78c75727ea45425bacb751771512636a836aa8071a9c3aa53f5a7ea500c64853f58e9a4fd2a02c43b15314e5694283b8a43f057c170844d1be13f86a028fe10d05314ea958f0c96eb487c55b485b81c220ee0b481fa876b325c65294491931050e1da8142873b4e5462942e191aa53c40af84670896121ca27848907920c245c9817b17fa1b5c9c2951f17722e9c1a3845d04862dd4170885b073a1d743b187c70c962fd2170c83b109609f408a82e096eb2dd40af553b8ea2056479153a588ce4e926fed33b1bf954ae010801b021534269168d090c353f860c180250215385670a827b1fc13fb67ef8fed04e63852a82c64d0a7e1232a81c64b2a75050e0a194f4a9e353c446a54f58e820d52a78c17b02be119ca8f8ba729d32ffca788b7ca9bf0434932833c82bf057c6005441887e18aca204d0184860f646809490a8d3092c682807b03b9486e0f38b0e9d93110454c42e5a29a090c764415f97fe2ff40af82e511aa47dc90d843b066252dc5f1521b82be2f2267ec3e518e10b960af8bfd05ca235467e810d2436116c5be86f729be2df4a0f9469174d517631b816928b9486e67e810d184a1bdc90d94df8e120d0c8a5521b99fa309437b88d5021a507c6388343045a241a46acbc904162c3a172c15f25bd061690d92b682bf2ffc172815f289e2ff446a82df030a47dc5c98be30e220c7431686f51dba4844398811108120b8a0c2c3c902f62e4c5dc83f7174e061458748d587ea0fc45c9817b1cc61c448fb8be3242211045d342e582be2ff4225848708c6513c5c98bb907b2090c1728863a97a43b20afcbfd11aa057c1fb8bff29be2df20afcbff16fa23545fe94f510c6057c232951f174d057e0548309088a057a431d4f517fa1bdc0548309021a0d5c19e8465090e1134116886329d20f345a054f591aa118ca8f8ba729e323745fe506fa5fa0a9246acbfd16fa2ffc22288d529e22ee455b83c920dd53c61f894df91ba2e9a46ac44502f6113424380a908c61194184815f97722e4c388879f0dee0a0c0af88d50e6153460c8806d03c5353e2298d4ea993237467854c1888252de36b8a98a96b090c62b535184ce43720c2d351030a23da9e4c151279151c61168c3ea8df54ac2434863a2fe214c8514295887a0a541af835910c5104e1418412a8431bdca104369886a0da2a34c6f71039517607181fca89310ec908543f89860202a1cc43b0f5d50ce026877a830b11048ff81850bee511aa18cf531eaa13447a8542f8ad20524215861aa5771b3495d54298eba1e5aa12c1552a8950863a687aaa82314049b953078c924c1a922cc3119b2310437c8cee9863491437a8c30a48b491461f54058046007408554038e9e33929fac74b190d4fce326868315861c6c3e553ef8e8615a41aa53e786a20efa9efc021002603aa9e8c02101d50b6e3a8862902aa528a0c4c7cf289d06161a382da800b06240028184a79305545ad441188822812150c411068a0a8240fc159103d4efe02080eaa7631bd476e53a98cce1c8a9d3c34f07814e96225848885b71e7c3b082daa7471dbc9c7539587c20f9c56d4dbf88d636fa784c1590e9e0da2361c6c30d053ba62b2857898a731c41f68ace8fcf01249d88ee885bf3c24629845f18c50a861df824105bd055e20883590541053e0a781570fcd218e43189030f554d9e16386a326cd4e2612382fca6ff0a1491b82c900964dd634e823ca6cf011411e5351a4662e9a172c71123050b86172840f05c11f1634c87c4a69f490ca52534d8d321b7c3398754a6871fbc91a4fe184de3f829a0d533297a1f2a99fc27322f10a4e0298292a45f48bc1b34c69a67e31a41ee8c96a67f0f341e98c70903f207c1b4533b8026006c04f5327859a0b24406c04b101933ae02580490705327e6758c9f194d33ae3b0876319d54c8e21b82a2a63b1d84a2a53078a9612fc2b042a7886e0a9a376c6ed0a954c060078172a5ef006400780eca5a3009400b80e8a58f1b5c4c7529d80824f52933c4511991497e8e98045070533260b583a52a112b8657085d30b963322570cae90b8e2b8292ec445248f1b5c9239458a0df41bc5f6451d8a3a506ca7140318d3200c2766cecd060d492e1328f4aa48f) (q (ReplayFast.packedGroup 6 0x1e1c3c28e649ceb1e443c28e74abb31e1c75f55d79d3e3a0c2678d228d131a2c3448e8ea7d701c49f545918cb21642548d5d715221bec54055d78df21bdc54155d5889a07ea7a6c4691e99551e9b78e9927b211a42909546800b161400255d3806a1a3c25344a98d2a12a2ae8c50126a520361bd880ca6db01bc021936ca0970d741af904aa59b04ec01b4d3d857234f2469c6bd259921ee28c803b10f6234aae7d2b1097957360af8a8eab9700fc11755c987ba11caaddc6f72b7551c6a388c8e9ea33d3c2658f50ab8f146414f8c12ab8b083458855bbab7647baae1c7c52a454f5eacd93d6ab83570479c8f6104ae3d1aae0d5c104de098c83e55c1a13e0964873524f9b0e152a254d24f095156fe038824eab7b45fc865825722194c0600d9300ab7747442b791a8ab7318d410155b78c62194c92b920eab6b1b5c1ec879aab230fdc91f946b815217f623387ce8a2f23a46e1440b8b861d2c316879d0aca18f4a7b88af1162226490085770f5a1ea420585170bf923be1938472914b2294477476787c21d9a488c79f050624444964feda8f21d44a354e159c2a3fb294ed59109b6135488f470d846e08e400786672665144e0f4870c825f04bc94e4107820e144aad9c42d000e1bcc20d82ccaa030c5ca804801887a2002a6dc64129b552ae22994aaaa2b01f4a8a545388b6514aad8c66d0dc556be4a4820912791d1634c8744ab5b1654ace55ab870a411c1c155a9888a1eb249dc2151275569e5d787fb179d5586ab0896aaaaf08c4aab55a58b862c2a0aec16502b9568e4b6820f1291568631f863d17f5567e31f8a30994f19242d146098c12329aacec07d098d566e00c800f01d156663688682ab2f2fe42d78bf0ab2b4bdc1005593a4e21682ac8d123099e44b2617cc2f0959550e3d7920108b6550a7b7d18b1ece3dbc7bb558f9eaa3d3c2668f50ab1b199c263558b8042004c0765585828205ca71dc2232b0938be71d8e2ea59f11249674381889e0ae41c081fa9c7738ec13a82791cd1562624d867f0cea1dd42d055879ad607fa8c5d18b2326133c8d65585844e0b22ab3d18b1ece3dbe2668f6ea317135426d918aa2e745cc1959566ab071dec0fd55818de6001a0aec56902b93cfe2e68b289cbf397c79f557f8326393a785cf0b14310e2693e84ab25361a941c4557d8d321a741c2557b8c7e22e27a0cf41095930be0298c2eaaf3193c0bd89f12aef08245004b3f8ec22cfaabac5b70b862faaab9c7ed0f312756310861f13a93d06228816f009a07ea72fce5f2ae6098413b8f40aae7397c7a2825d1ebd55c62288d8f070e0e141118d6aaadf02ec57e40d981b200aaab6c04514054cf6351933c82bb0d2c0ae556b9bd6083c2db8b0caad3188c312862116ad559e50c831f22e555963118621150555861078946aabf188c312861f16b955765e1820f1611556e2598384822f045c55682091609045e10a81169ac3010c6b080a4aab311ac3b493e6aaaf05b402a5555a6f2030aaa9c5d1182d554603993eb808a028a84ec0bd01722c227a6cac30f95305e2db8c16985701146c3437586ea30aa7a1c7a106924faa799c1df06f2078a776cf431e9a3ccc12d82731dd93d367a1827b04ca3bb2799cf3304ce41d27a1cf431e9a095c1378eec9e9b439412c8f5e9e87427483d82631e6d3cd67a68f3504b609cc7a14f359e6a099c83c4f4da16a3ddc12c90f8985f113c0268051185d3cfe7a690d121aa09ec79f4f4daaa23d541328f4caaa3099c1319114aa9b131c339856caa8b05940b68d7eaa570d2c0b28148a9d301d403b8e4ea9bf552c510820f1401486e3118dc2920f486c4834d5588a207a4604d2391aaa10ca483c90718120c8452354c98ce6199c3a954b58ba2170c55954a78e7a54faa48c5c317e14fa636d879aa5e34fa419592f0a7d3286c1898a20a5e30c545c443a381ba0e8a3d8c74b0df61ec290dd21b16da0c6450c521b861a0c9450d52158b86289a8b9cb73064228827dbc97512be538c4c44f0ba9c628ba768c45d2921334e31186210c3e334a733c5c717d537ae2db8bc699f3170c5ef4cf18c9e4b7c4f882151441329e308854a98870e1c39d88c8982f170c5734b698fda26662e887989193409446447798cfe19d43bc4907862a305a45ec4451ae51f1600d800f02f11d9e22d88bd29491d6633f866d0eb1104e22d8c0084832e9c1208d4308ce104ca74458b9f6e07c4818441388961d9a16fc58b115509065d38241089a057c16f841314550b7e5fe8241089a1f14449921f05be08b45be47c582be1f12209c0db067207ec9308421058e0b96166804f294d0b7e9228709219509065d389991a860b7c5fe82e5194e37ac120944f18c60c5c36b8cf8848309041218c6308ca45ca172cbfd05be2664209944f17722e4c18b871105c9104e5fe82df120e350a16fc9991a86486c1848339066e0b7c5fe841316d2310c6318ca7087e08b414183471e1633c437b883e8827350c4cc830906720cdc16f921b0f3e3b445a08b21165e399c21e84129da3350c19b8b93087e350c4cc830906720cdc16f8bfd0f3e486c3888b7d08262ee24ccc999174d398e1fa80a893332ff44cc8d431cc6112c483cb7d045a0c8c4834e639332118c2444907920e15449224deba992310a4cccd4306722ff44cc8b6711ba2c824cccd430612) (ReplayFast.packedGroup 6 0x183411182350302372211ac60d0f4a185c3d18223046a060470d42358272109421782fd0f4a1e8c306842b0c26088c11a8d771ad21a7434186c10d7e0f1c2d58d8105ae35f211ac7a50f46088c11a82d505ba3904725869d1b6908d6212842f05fa091411a8e40848b181420e820115fe08d46a9814f03e20de46cf42358c1a1e9430b87a30446060209cc605083a0804212842f05fa35c47098dc11a9a38e416a8aff154e07c40d782611b2e39848a48e9e800b00dc036860d003e00243d286170f46088c00281391d3e060634e82f50d0504e601b800900e2384c1328e6103b604e2002c03700e2001426884cd046a0f24132841d0856385c70781d7030108d620e842b0272076c0eb8e5d03034c7c1c34139801213248f495e2800b00dc048806d0c1a01bc03880570012132430287a1027208d470d8dc9071a0b4c0028e69265a0de41fb89ef0fa21984af340058d7a068c1c98245106a4c2c00281811d62075c6cf438d9b92386c212860d0f4a1e842158613071a1c8c1a086c707ee0f1c76985ab1cd216241ca8bb6871b183430b854a846b00dc03680090992185c306838c827300dc048806d0c1a01c40048617027208d417ac6bf0a9508d6212842f05fa39040a783f725e1053e70d825d1cd104e6212842f006e01b403882fd0122007c3d287a304461a0c34e82331c8248fc4834037808a00242648037092a19b433a823d0272578c3708eb11d3e132c74141398992029421280a30cea04d491f841d0f4210ac0ed823505ea4c4c76b8139099a398413b8e388273125471a8e5d08e225b201bc4c9008a028c2178617006e018e9a9812b016900de02284c9014a068c0518009085e1074212842b0c26088c01581390d6604d49a9812b0d6a0d5c6b08149039e062c92f8ebb059a51a408980371c7a399412e8e16806f053c7098d4d1ae239ec6cb822100c612442b88036829f132c7078e3504ba3972004c4c90cca053caa8813509920024332814f0b52011403980a52aa2125c2178617084a10ac30982230cc614fc0958303016a3a6401586b51ac205740a483c5039e154493e8c548d6b10bc20e8237047a1a8c16646b3a6324e0c0a445a980ba16a474146658cca017400495ef1d05199600484c909ba47a4262c7a30f4239fc26296031d2513163c3877f1cba0dec747414f801257bc68b4009892e1e943d18223029e1a0c26282230f461e9424b814f0d061b24356860d0c0a185c21892bb2b32002426b84db0d16124426486651a1634cc695854119f60b7435982212be61c7c69386e90e26234445f87391a5e09941bd8d128d67098468746658446125cacc842f0856184c02295510476199498c9383029200aca6780fe8ccb04d471e82611c2d08d69c181db070d053e00484d709b6132403fc6a70d461a2c2488541029e015c03e807f00e6340c6858d1f1a4e34bc67d86b30a7e34ac37482dd046a581c699423584421ce41cc8665106e09120a7c6670a821a9c351868b0922127430b841d0c0a131c29f86b5008a013c02582351a3e349c6978cfb1a5633fc1018cf70a6a56b42c986af0dd215d428c80ab1a0634cc5a78c7d13a6018439c814f0cc91ad633384c70a821a9c35180fb1a3e34bc2c9877f1a650b660888a2481f7125c2178617083a088caa88663014a04d405a82cd0056057411b400980ba1324217841d084a0024691955101f61a8c763853f025604c409a8ecb1aee354c7209275059a0a7439382d9181903ee02e80091a46132403980452aa2125c1119599047a386c07cc22106ae02940d18491085e185c2158613025604c46bb8d53016a018c0158d61027205246cf8037263215c4758405d84461a740e6400989b212442648eb12bc20dec767869300ba00246e496071da64dbc70d8399085e109429f85411d960c1c6bb82dd170d0026b03842508560e3c1e388070a8214fc2c08d77022a3b2c11195990d463b1c37496071da61ad46bb8e9905a637241bd8ecf0e72002407d87e4801335dc74c82d31b92016c2158009001603e4407930b030e068c0d38d9f06f2551a02ed6071da60dec76787390d26124403e92790b2a4e449d986ad0a82386c7658d770442017416e960d071e09144188833117e4c443748ec70352354c08793b4ac1b074c0cd55e1899239a43be92790da226461318e1a8efb39a43d18425085626441de95e10f461e84366877c93234dbc4c88806ab331e943d184972b31582e3d18d66ac131e8c3d086cf0ee5581e3d187a12c0558162668888ac071b342c98772ac033a9caffc78b1d3557f6753877f1d5157ee3bf8ef286f71e8c1bd55f98f463aa43bf8ea706f70deca0155eb899257aa361c75f1df507363d287a3092e1b0a0cec13d039a0672afbc497257557d63d187528e3f1e9438f55f38f4a1c94693871f85761c7aaf8c53f1a5557be26491e88efb164c3be55ed89aa136c73d55eba3d2575a16bc3990b120b5aaf4ce97099e34da628cc511a3e3a6c2678e7e98a3314468b84d31cf5314626584d91a350b5e16b8c508b531aa42d455e7a9be235451555e5822e2adc5e48207161d576673b87871df539d673a95d898ab10bc21282ff08560efc7498e0f1cba38d474583950e520b5c62a55d9abb23992af1d5e3099a134473f55e39d36135c73d55e19da61e0caefcd671d9d57763c88e9aabb7)))) (q (q (ReplayFast.packedGroup 6 0x398470986b5a756122cafe4689894a3a7c38f82791c71129638f8e390d460b543fc8d1b04be384c2a6928e81f3088c24b805d094a3a0c76386a30e3e56647208e1b04be348c022807309d6554407c823c894b129438f86890e3e198a344ceb50f16582c770468589d604d4aa844a5885e10940cc8005094a381c13382d910551296002826104f2342c16cc4eb06d506f62178425033349d474c400b83320b64741800b0b5a12d40de8507000a582c76791190f1e15bc3c08c771cd23b4c1bc868485b306f400585ad096a1e8c30687a10c261e2c3c2960b1a5e3bd413392231c4d06f6b05800b033206f47418ecf05b21e3c73444938262080216cc56f0d2616b425a80050c1a184c16c8d9f007a21cc43c92b1102e124c2d18dc90b0a4df43a68ce089270114002842f083a1094302806f0366073ca138e1b014a04c409a88d30abe080435a858103360fc4af241bd80160114002842f084a1ac434481bd1d1e12949c98dcf092606cca138e27026a09847284493837a124c00544a5800a220492d803d1b520b64249c7911ce50b663598379106e1a8c0c093d8837b1e2c00541b380e2509c1d5812b026a3aec682400b894a1c4c00581b30f1a39920d9c00b0e2612940c3c0090f1a39da005c1bd03323b4c7588e830e26129400287a3084a1e8421582d90cce1a8c3b987751d8e16042cb838f1b920ef4005882d1a45002e418800b05e23b2a005ce69036600d403486930926001435b86e909762204442888724b64c2c253818700161d2443042d9837a066476984a51d623a0c38987a50c2e1e8c30282230fca013c11d88330d9e1a0c0c186651a4620c438f8a9d25c23b1c29a8d531d960b6428c89d6906739a470d82631a4616a441847e59cd21d1c3d287a3083a10ac1118387047a005c02286831a461b3c4c8471383321e8caef8833094a1e8c6b38e7304f6099413b8d2f1c4e1c4c72844a5837a066443a837b094a3b3c77a86c91c4e099c1308d2f0fca3942252c875037a129445fc0091df51e0e002882c8d931e8c3d086cf075a1dd2252c875033200143d187a10012129434286b10f061dcc3ba85810b2e0eb43648e0f1b1236dc444806926551e0e43a80090d9e38b443a80050332002425286850d9321d41bd800900d600149cb888124b61b22342ce831b3e222443992b10d0a1b3c8c28e1a8d0b1e8c3d087730eea16041d688d31c3512960cc80050f461e84359837903b24f6434286670d460ffc3b983ad0b0222fc3c18e831a463b1c70d803511a6097c4408e4124b60ae425285191aa522fe2808181014d21d60de84b5000a1e8c30687a10c2639fc75f837b1d7a21d46cd86b30cce1dcc96c877490eb12d43d186130f4218349118e1710ea222241bc04506f2075441ad33b02ed20ceb058ebc906300144168e2e8e27140409a93ea837b06f416b468d8efe002434641bd8e2600240cc84b51d62141caed848b03790bc63d287a105e239e2415cd270e3e343a389c1990e263b5a3f2c5010f0f076c5a447839a6e099c71647138eba128c1bd95d88d933be474b96051b611ace0278ee68d1b0dec75e46658a02075c05242d98de6185c30287a10e4e3b5c720865f0faa0ce415c8d530a6a046c16c466380123baa2d4c50103ae2d22251ced70efe3be21c6c24f077d06f63bf8ebc83330b5c27f81990d3a00140de85a92bea19941c68e7f1d7a128c6cd91490f063992251c88910e64ac441586631b890e362d48781033216a416b84ff0eba1a74afa878911c6220492d80051d1e39cc1c691490ae236a21c6c0352ba6128c1c6851505a9199671e87811ca1198e12f82751c2e4cd473245a98d3a06f49b1869d0332395436f86c504be38a20dec2d709fe1a7438f86df0d8257d40de838d9dc23ad417ac781001906f616b84ff0d3a57d40cc871f25721b7c36082f50d5a4cdc24986e9037a3a3c73f8e0f1d261a3411088e30e7252e20dec69d266e1e840de8ec31c2e1f4424082631cc906f634e86df0d821ab499b838d1c4e06f48a482631ce50e3645b8873256224620dec60d096a184c2d080830f423bd477c8da90b061f442b881bd15ce12040f242f5800a3a2c75c8edb1de600d434788e31102496c95e803d1dde49dc6d242d992721bd449742d7800a0daa0ccc69d05ae066416a42d785ae1a7425a86170c1a140c9bb92a9030230ac2a54181885e10740c042d78d3a0b5c69786e50dbe13fc3608d1f0f0234ca16bc69d2be90b563d28702846b00247564005899247a400240098cbe04e2002c235000a00248088c50848b185c302871f1a7a14d211ac235000a0024af54235800a002426491e9029f57b468d84cd1a2d04e63d087ce806f05ecabc8a2a800b0024264842f083a011401b800526ea08dc149823d0d4604e474f95e3029e029c0c0c131026a0b320a7c0711c26076c1328e6082730014149804526ea00dc03884c902721ad409880a7029e08d4741414f899a132c7208eb103b6053a09cc009000a0a4c0229375047a1a8c11b803700da01c430b8605026a0ae429a8139099a3b1c6bb8d530a320b6209cc4c91d06383caf1932d04ca3972002c03700da01bc0388009099210bc20e8005014e04c409a81390302133411a8f8902260b3211ace0f04c238d20c0c009006e01b4038806f000a13240538131026a007c3d286170f46) (q (ReplayFast.packedGroup 6 0x19823c1c783023604847d647839eae047c781477d8222045478147499e26046c7cb473983d218d40e3471f86664932389c00324591ad60028df71d8e09b4723468da2f647643c891cc89a313444eb86fb1341134637a86f7133912962a98060891709b412a90f8830f061c89540f78c86168a030c36b0077132433a866d0dba03dc01d84cb092a13440308e83092e200c252848a891f1084241403b8d6a00ec24b8495002e132400f868d1006028c24a8497231a39ec33a866d003e005c09a911f091e4294491826121dd1bf61fb92ce891f125424b826d223d00ee24b80f709ae3a7c24a88030d1a132433a866d003e005c01d9161014604d4896826904ba42bc49190f68277119496140ab802e007c051403b81ee135c34684c9092e007c00b80a3026a44b424b812b026200ea030c0f70b9a171c4ee403b9ff6125c7e280ab007619b4247801f002e0294944938120c240e44708061027607c44cd8813215e1f6c11e95091225122e24a848b099613448d1448b892e12548c884d72375088631a866081f356bc4c040f7899219d433686e301f203dc0028017003e19d43368497092a200c49182212326098487842218d1a005c00f84c90146125437e812b26a603dc002866d0cea125c401892301f2029411e83570346123c26690f91f923ffc110806b04ba45a40e7848b06f241948e3903b0aea4b3237ec01701ee001400f866d0cea125424b8803124603e48d6826121e903e600b801f09921a340518497092a1ad407c8135225503de26486750cda125c07b86fd0dc646b237ec49701ee42b400b801f0d1a1324051813504da44aa07bc017003e132434680a3092a03dc35a80f9826a44d4266912081ef132433a866d0dc61a3400b801f0992028c24a812b26a60c2408680a50cea1bf485a8fc904aa09a487c91692666093c0e783f505a603e4ad180f68dfb133485346e985321c9c4d046bfa242133c895468d892a125c34686af0d6b132433a95b08d5f462c26984dd09b24632254c4cb09a23da201fc03f09511ab64f1874f13711aa62ba836313611a36336867509921a3424a84972ace1b747bb468d8cda19d426484970d52132c34646a9892a125c26486750cda3d947b384d10dba3da2353c4d71ee11a3626b86dd1ee11a2698e94468d0f19b433f8752898b1ba437e44a78c8a186a252c4990936195c32e861a89230fccabf437b866e47ea16cc74b2b6d09de32f91aa848b112424442358b6e276a10ec5d11285086e31c922c838f1e84323922c830f44ec2c4905282b701c49c0405b80b6056a0c1c1830242046478741839fca04547a94181a53a563a087c4450dee188c3d740fb8b76399a07bc1a31ffe02ac832806101ee203c413821b043a07c4238903b03aa45a207cc0711ffe03ec052804301f210540fd40fb9f9244d4a84809701f652ac11b90b504d245a49c081cf2076266c83240fb88320a140fd921f03aa42d4134916881f301c47e48fff226a011402190b5207607ec134899b083245a483283ab1d7501fe37593a90e05017636b86db199d016618b948680a700fc2534005800a002e02986a9119d001600580f90de601fc00280591d3e09dc69140598d3a017468d850326ee4aa40c082d91d49001603f80f90016001402c8e7b1d3e1244347869d01f645241bd8d971d4e222443986df0d5a1afc36086c51d4a3aa470986e90e7208843ee40fb8016398411a8e9b01f61b043c48ea881f7002c73080f904461e8c3d2869d0d06005c7718029004a060c0058e7b04ea098c71c8e13048a4d5454e899f1ae2353419a8519021e24ba02cc07f00ba3a0c07d84a51cd2098c70d86d1030e017474c82ef1aee016411195990d4e3b3c7348035000a071c45b887d0ffa4dea252c0fb00ba01fc76b82f18f424d2a0c3ceb109ce49e43be40fb80fe0174720825f037a386a03fc00b00fe03ec73d853f1d1503ee03f80fb030d0b5e0378954830f002c0c382d71a3639843c195dc830f061c16bc2772be1061e1bd800b1a363a9c3c195fe81f701fc369800b000a020c07d8ea5030e0b5c1bd82351d4e3a6c283856f19950b5e0058686830f03e4005872b1d5a38e41788e13030e098c730418780160dec004960081f701fc07d837b0a7e3bbc0c382671c45061e9b783ad2bf503ee03f853f04f639c203fc0fb00fe1a2425280f90d1a131492d81870d5e139c16b46af84f639747328e7310e249dc6c8418781f203ec344807f094a1a34262925b030e1e3472e88b71cc9061e07d807f030d131635787250dd22344133827b098a382a346cd130f1a582c697407f8d12129403f44c5a6b23a6203fc37b092e1e9430b84310c1a1814111868d0e261e2c35a92bb2c0e1b2470b826700fe1312389cd2f1dea099c3648e268d1b0dec36984a30f0a1a3235ac8bf1d7d1a26252800b1a361a1c1338e130d9257e2343c27b1cc1129600582771c7204d416c85011d3612943c88e60894b002c245878b1d4d0b66022870f0c2e18349274277800a0b6207dc0f90de609dc252804500e613acaa8812b030203ecac6823a894b129413c8d16894b09dc07c8687000a21ec252827919ee2034697877f1a66098492c8d0a80ff347c273807e894b0c243698e2e84ef002c13b826104f2398470986b51a3503e600580f91d461c7c71c84a51d3e1a2468d827704c2) (ReplayFast.packedGroup 6 0x4dcc0ff414f892a125c0a7899713a21bdc4e74831802e009409380ec8e1719ec336870b09a2198a3f2c60d005e357a39cc0a3029d1296252865f0e71086e217821a8e73129432c87388f8311d423d8337119d1ce6336867f0ea6191402947138c5215940aa8fec80a7014c3f246ad84d609541368f448ccb434412d91148cb7194c1b585ad007518ee1fa9296893717fc2d5448588921212078d09501bb43141309082815719d400f933323ca443c12d90cc813f3db43898f74805f02ac3d089130b5a126424a809f005e126c32d80f113022a5c43d81e90cca48b431d86ad01ba14d2356c9890c46194c45892011f6d19964c486870c6e13448f7874b12f103c63d087390c8e196400b80250cca03a42ae80f0843b0874356465b805e02ac48987c11062196c3ec48318f4248b40f4865f152d126e04f849a8e2713347c2402f81561934017449b8cf619b4382402f805e20c40558713013e1e842a8849a9063155c389c02f013e02ac38989128ccb19ec33687050932125433247138cf619b438292d10f42126424a88811302191c32c8665a45a14d42688002893719ec33687050c72134438942a992be1bdc4c4402f815611340f48467013e1e84489867b0cea19b4014801f002e00943268721106e0a3c219823b0dbe267c01785550a020cf4418402f8e72113423380290cfe15842f385df038e00bc099950906a9071e014867f0dde48fc1aa409f813e02ac0e384670e72114c48982a901b6155419c81fb0bce076447042a9922602ac04f87390f42193441b856113020aa42ed88be855315844c0892710ea26220e3c0ab013e1ce44c0887b01561ce439087d908a6244c33a866d003e005c06d85550dba179c2ef87e9254a07ec93783fb047a1994776409f838e027c1548339152d0aa604f8555038e02ac4c08913092e126cad180f90896119c9d284830f761f0449741c78aae027e055891312320aa43e6864d08ce1f1c225866d0cfe4d8c04f85d9270a4ca204fc497003e005c24a809f0aa619641b581c705e70bcc44342a9855219640e347dd862e48d22a1c44b28b50bae45f89808437001416440ab8cea19ec39189130a86086c17585530a9e196432f86750cda125c24a87dd126a48b405586dd029d24d633d866d0e06000c154944f09a313444c448879a96284a175c981043619d433d8723122600a433f888708ca220445f81e9089a1f3c24384892a3e4e140ec82eb06aa49cc0ff414f829e575a443c98110f6086e33d866d0aae15542a8821b0faa1c0c1b589751312221c37a8984843719ec33a87230aae086c20d8922843719d433d87230a8615442ab821a925f074c2d585de8437248c20e844d0435248e3e79450923f18fc4c649139226263433a867b12261c8c252898100c2155443d89270a2a19b4381863f1246261448f897d12f226242d7832f0dea22e489b833312bd21ee43d896c924f15344ba4923894a260448986490936125c2d180610aaa22fc0c9958882770ccc09d491991022602489c0610aaa12944c0867b0cda244c4c2897912ea170c381868713121bd4a094913894a260445f88810f4220dc31b91f7242e1f043ac867b0cda1c1424a8985131225e4add895e910322044a448e1889a120a468c43b1409233e33d8025091210cc19c828e917f24f4109891e911325f44bc89670b5e15947f648878cea19b424b8495235246fc26686e123b92206106891e90fb193441b487b842e247a43ac979081625f2430d4f724ae1a82017c64b092e126c0c9802e906f07a431b922c90670fc424348319d1220c44938317126920c619789848c5718ac416c74f245520ae0bb81fa904f1d8c87548178cea19b400f80172a16120c12783390dbe08ec7764813a9661e6a242c3f109090d8e2248362901f1d2c34947fd87b2090c87546c3a12241fc12f8f3a8d5311241fb951f0152107c19c91d28d2710eca664493888248c4a3c421d8e9608721b1c34907e20e1a11ac34907e2118c1de41738dae2662029c053245a124c1b184951d2a07a4014801702e608d2249c4951d2a3b042b7897886c71254029922d1d2a125c755841b03d2108c1b181d703b234d424384cf152e17741b54363892a3a5411acdaf0aea25e210ec74d1361014e215841d000a0874029823506c6001470184951d2e1aa46d84363800a380c24b8ead092a075c0ec95e91cee0d7c1b585db092508d61c581d90709014e3d086750cfe014c11a87731df61d2c4f6875f13cd08d6029821d046a175c20e8005085600a400b84951d2e15d46d88177070a1e8433a867f0e9627a44a283630eea0fc410a89c486c71074002842b070a380c24b849b0b563bec25193350a0a38b412c8d36846b00a400b84951d2e15d46d8817306c61d2c4e84053892a3a5c3498005083a10ac0148017046a26c41c5838502e61b0c02984c906c5014e2c084951d2e001470184971d5a19d424d805310e64ac44698e2d0d924a342d546c38f42279433a867f13b61dcc36144938f4226ec33a867f0ee61b0c4d94363892e3ab424a841d003e005caf48493014108d60028e030052005c1ab836302ee36c210ec4951d2e1294761856f13ba087476187a1094a277424b849b046a56240c985a28fcb126424d8ef71df2186a3eec9c9139e19ec33684990936274438186f500063bac30d47db8c1e))) (q (ReplayFast.packedGroup 6 0x29a178c2f100751aee35d95e28e1700143d0934b1bbd00f6136803c8d932584185895c8d77183430993ab0b4a201a0d5c2791a0d04be130800504da376a01ec2551c3500ee0028e030e163ab40d58ed70e7636c435d8e970d2a201476184cb007a21cc958803b1c5a01ac469932f0b021dcc77d403b825e1c2c75681ab1dae2014761873b1b62001470186bb1d2e1a54265803d10e64ac43648d370ae24cd43c393ab1bae00ec66346c9800a380c12c88e31c5a1b2477d48058356404476b46bb83563b5c80880170e163ab40d58ed7025e1a6c9ee8efb0d761cec6d880051c061e943d1860d0c263b0c2d08583100a21dc4e588850d064c2c3628e2d04b201ac69b80472512375c1cc938c900b3b0c0d58ed70e163ab426988049053573c41447738f461e8436087728f0f1834309878690ef234c25d8e2d00d24cd46eb4787a66a1b242d541ab8f0e3b0c0d58876906313541b54787825e0014701826d04e639643c38d368e1704bc0028e030c1a184c41886e51dae09b412d82731cb238b469b8807272216940ed870a90ef1e1477d4831825e06ac76b86c91c5a00147018259100b1fe469b41ab825e001470181ab1a6e4eac12d8e2c835700141398e02825f39dc0028e03025e09bc69b412f9cee0014701812f04d23962097c1351cee0014701842f0c2e1074302842b0e76384412b8db1070638b41ae812f00e206ac6ae92251dd60b3c29a95c71d2d0286021806f039202823acc6670ee51cee0028e030e7639dc137825704d234dc7168e59008604d49ea473b800a380c39d8e590eb234dc13986e51dad1d660ea8b488e770014701826b04aa34dc0ad8e2c8e170014701901116923b5c1398d368dd3023c164467f802e11a41428349244235ec0f695b319d600aca7493888cf7119c8ed4675884e10641c144a5894a2df206cc017019e0362336c01701aa4d5a32dc0170d4628e2047c017011e030a268c73b27cd1316aae8be2894b2bf41078b72892f2bf41048aa485d70fcc402421d886a535200bc4a5002d00be3af9452802f005c33d866d0cfe260410e855112f225d44c289890fb21c0c3a9802e843b005c43d40618e9618a4a6d4053850a0cd4181403b8b123bea017c74b0dea47ba00fd47b1259005e10e803b00a60ce42258467090600bc33a866d002e131400f923f12c6261411e86df062e3a2404e81db00c1087601784a51302247c175402f807612940178485003e0872175c98505d622bc8ff849685d712944c0805305d6155432d44c5894a08764c095af0076014c19c867b0cda036c44995d50e0608741c844998b8a194a24bc98d125a258a175c053007612944c0861d0c46189443f895a843b1acc16540ab863a1184a434053894a260401d805305d647dc4ea844b092e17fc90b81ff029602ac32584c48157125c2ff9217094a1d6401d844b0cea19b400b821d0f9e4e1436f823d0155125e017803b003e121433d866d005e19d424b84990cfe3f842a5423f88c608fa014c3f12019009631f892c803f00ec0178675003e119419982850c7634e200fc029003e005c012899e890b119419988f8838f036c16340f9a8f6539a01dc03b038e129407c423f87e20ea201dc6e90076224c2aa870a8077129433d866d0e0a113433a801f002e1ba444984d100761f3ca28823f090a452c937910d04760954865403b8dd200ec9ed8497005e224caea88311c6d00ee374846711c207a40e3803b005e19ec33a8029003e005c012817723f60ddc99986b5051d1ba60e382eb894a0baa11fc66d0cfe1d4c33d8705005e005c11f821d23e2454486686e923dd1c2e252802f092e158409681330e1521d66e5825904e6442241bc27b04e23cf2332d2ff0cca09a4136825521c9199633282571e0d1a1e2d7947a85534a64a7b41c7838e005c336823b094a26041548687102e08744c4862312be56a4480889d131a25e431f94f6902f0fdca9f42a98552014a3bcd46f0151071e00b866d04760aa401d84a5130200a433f802508ce071c44081e9089a1a1c3bc84832a7e205c1748433271e19341aa876f106e03b4aea814b10e9205e4c0888110fa205a43ac9890c4622223bcc4a513020aa444081c70cea19b436f803b002e00941fa938f0c9a1de441b80ed0ac257542ed81d510ed071e252898108ce0aa401d867b004a0a3c19e888103d211340e38432902f00bc24b80251c6e34c23f2c46112211f0645585b728f91ce637b89d885530aa439c848108f211fc09a88168e73007c0148017004a0aa419b899f026a19b411d803b0cea1b7c014867f1dda0b441fa83f706aa1f02385ce3724a11ad608283008553155415489708d1f188c331d47d021d0aa633686750dc219ec38289850db20aa489f832312bd13164448988892b1134377414f8df22762029c4a5123100ee029803b16361e84252867b0cda1c1426887cf1dd5014e30686050cea053c27f80092626014a0a7c67b0cda1c140a7870b0fca181424b801f002e126424a8535024e1ad426284c90e71131628a8005005e12542628e8b1c6a379c741872505322682262c02f0cc61a3c0028ecb1be6390439388c505321312331c005003e198c6ef82732ba2343a331c00504da09e4ae88d06829f053c33d866d0e0a198a0a7c70b0a9a1f940968499092a1c2c30286f30a6a4b4420e801f029e) (q (ReplayFast.packedGroup 6 0x11244ae802712b619bc3408755002a088c0118299026203a223ec35d044e00741148433018604c44c9429d8cee19bc36f429985320a7c14e909085333e9414c8fae86bb009c23e848908920d74112822312963a3414c8f3d04be420a244c48908fb089c114847d0866088c112802c88fb11f422482250d02088c332933904460894361c95b02e1009e0039239004e1b0c23e867d0cde089411187052b811b0e224835d12961b0c191898c8d8708941118e8c86bb19bc3408755044a088c0b8c6c3130a436412c8f58804f19dc337942d000e48e4224844d12a60d7423e86dd124224a44d1866f044a005401386810eaa1d344a0809d02e224fc811902904c241024a0c9950db6479249bd3fb20f124a611680f1844a088c07849218892259236ec6dd12411b8e860826120fd1b76494866f0d02088c3aa822d126e43321aec35d12520f9436e435d86ba1b7633e866f044a088c382909f21ce095488b435d844a088c332867d0cee19bc340870526720d7404e86e286bb19dc3378015004e05c41ae89590a0a1b721aec223037225041ae8361218d2566111903d12b207144a04959a06641141af902092a7001c91c8449089a0054011810d01d219bc340875512a6265c4ac811f131a3f524cbc67d0cde1c124acc9530cde1a043aa898d228d254e33786810eaa0054011810d01d219f438289971f5a451c4a580b912a61d344ac49978cfa19bc38286810eaa047c194894b1fa9264e00a801d004607a407480c29323089c114844b1c765604219498d936a1d344f54937926e1d344944989aac225fa4c2c26b04aa3d224c0c9810376070c0e28f1a930326047ae81b91e3926060e081b7205d25f64be8981035a06dc809498192fa3c740d28f2692fb06ec0e181b11e2d11ce0e081ad20b50a9e47f8903108a21bc153840f08e525ee22980ec92f325c44b54977845a432a4b1c225044619dc33786e1021a005400e80a31dda0f241688009045225d44118309055a25ac22a8963130d25d633e866f23ee114c3818e3a92e3082c4a3496d930e1df637b895c8e931df43a449678a7e169a4afc015004603a4a0e80ec92b7257c4ad89b692bf1d344af494b93261d344d1493f932624fc0a8894a92c72594249897692bf1d3c4f0495b8e9626ba4abc0bd01762c924aaca911476290437a8a4285b3170c16c46bb86061aec17e4949a6de12124a2c4a91ec9250e00c800f01d524f61a49000870f0d241f983869273171c24f86270afd24d63138fd68ecf10d43b3492f8e9e536a493d47924ae53da290c7210a41247e3a7857a923312fc653465b850a0bf491b865b058d244e32387cd08ce1f1a488c7211a3123e624f851a91a7192c3e148cf8e9a0f8428b42b385660b0c21948c5813602540154017815a012400b9206917f005c7a64889802e561a443c0172ae1220600b8d8e90fb005caa2487b802e302243bc0171aa9201600b8d6a8fef005c9f94719802e1c623c3c0171cd51cee00b8d7e851b005c146470b802e2b0a35dc01714711a0e00b87f6884b005ca674393802e25ea178c01725a5016e00b86828057005c0154035806a133c02d40638f9e057a01dc12b1b0d002601d800900c50a5e9a786a084d315940dec6291fd9044ea0483c10495018e0898063000a06f46f782711cc906f60de811300c609a43d1860d0f42184c9118e7484d3044c031800504d21e446f14269837a044c031829704d21e441398d12852f044c031829704da38c214bc791022509a6403936f169204d40c98e3327a906f60898063000a09a40de8de284d3001413882651bb506f6138825b1c1506ce0d981bd18261bd460d41bd8df61bdc64041b39906307437c8c9482271b9408941ab97ce11145bb41998d8a3792089c063022600146f98e6904d23902089c0051be6018c734811304de348a089cb490076018c002841d085604d40cc8073001206ac089838302da028a0d5c073026a00146f98e6906ba548c6cf41139d6204d420e86052a4a07246cf81ff02263a0c2b88ba28333002474f8135000a37cc734841d0c0a10ac758819903920e0c6cf81ff06ba044c74184cb0ae231da089cd9f000a37cc217841d008e044c2568ec70a56354c16781f1053e2c5a0ccceb11d3e00146f98e69083a1834212842b0c2637242d181e106d6161402184cb27aa3a0c1de8e1b208e0e4c1c28ecf06be319a031c03b0f421b9403181ab26963a7c0cc8d23036601b4095873b03b63ac41b584cb244a3a0a0d9ce410332348c0028df3085e10743028d77036604c46a982c704020a5c0de855702b506f60028df3039e07546e4899b1b3d06ce72081b31d3e0664691860d0c2606f40e781db1b92255c75841bd8332029c69141b3823235da0d5c03b0f424d2c03186e5000a37cc72081bd007906663d08199269639020ccc00504d637ca0adc49716f9018e031812f00c600ec0ad800504da06aa0adc1b302b61aec3d085570f9d018e01d82f10e16381c0cc8d0f00c6056e0e795632511018e0d986050c26183403893530c2e056c8018d8d0856052403186bb814e076c35d836a80c7005c6dd807126a63514112842f0c2e018c01581f1034a025c54a41b3802e056c0388225085e185c212842b0c26011c91281b300c6501a0ccc42f084a0dac26a81991c711dce26e836a8e17096c385473b8256) (ReplayFast.packedGroup 6 0x5ac0ae9509084a064404881de8f8f02dca7e430d8fb21f1a0c2d4e3061a0612477c18b031e1092462c75f11890e8612183a0918b0f9c3cb48bf8012186a444d29b05f256e243ec5c706d521de25684ab001e5632402c55306d51fde1a483f312091f9e18c92b68fb71dbc2d347d78dea4a823c3c7cd0cc117ae22492ca8afb15f42f5857e8917122c49b473ba2f23e14131910889b7136c8d184cf2375136e26d84d5232113f602384fd27951c6621b88ee8e17188ca2f94e68ddb3d6c13190dc8dd70cb488e46838ac204b471b468188a6080233fc629079a532a33bc41f247919be37586ec802b00543f34017802a005a336c0151189199600a867e884b005433640d9802a03621e5c015117d073600a81cc873300544444393802a342214fc01510f90a7600a880484530054afb4227802a1fda112c0150e31088e00a8786843f005439d40f1802a1c2a02dc015187100f600a8424805700541c94027802a1a0a011c01500b500760158015804600f40138921053a08a4011821f003a005411180f1044a3a242af80a4843f008c01e80270fad03c610f803d004e24ea011c023007b08a41128223053a1992011c29d04460894114866f12c63a240e781db053e0fcc013803d013a008c4e686db226a171c4ef403d84520f2c4ba89148047089411480f112c600f433b8015044e007434080230dae435489a905512520e648a187750f7e21dc3ed8988925326fc2e389c0922b257c1e5466f804e270c3378323043d19be013829f07e619bc07889bd13861b5c48a89a708da08a4112822705fe1eec1118e8921aa450c0e7839920a924561148225256919be4de82290cee089434089c70eea1d8433789152286096c86d49158cde089412a826d220d19be11482250446424c861826121010a7e14f8027845219dc013844b125219ba14fc29f12d51b0e84890d904b64502337c0f1045211dc48a429f845219bc112868104460a7c3aa86c2853f075423780f1003a1f643ed931b02624d4c2ac829e92c70c7c10f494184d63d2a49fc25f1e7915ce2b9825f04d63f6a49dc31f12d503c611486770cde1b7c078481d8fb2452a3ebc7d712d50f2e4b883ca8faf24ec4bf46e188a20e8a114c6e1026a08a2370c963045219dc3378225044604b42ab85550dc23bb424089890fae1e844a0893f103a0cea49fc22908f224fc19d4963845219dc3378225044604d42aa86e110e9258612b910892bb45e4876825b2145256e87f90bb04b23df24a3c44529c61beca33487590ea372c841826721892506112822708da396a48dc6f7240920760f484532471203e31194ea8efb0fac4074723889e3d0a14fc635002a008c0ff897b263508a64c189870452246c4bc8229053e246c4a092f5113e154c4b146c991fa240c428886f296119f61f0843b103a4aac2069460853f0d0c114c66f0cfa08a4225870508fe11ec112822312da56f2114c77d0d92251c91c822912c2262c14f8722928f001c0f4891b0dea25cc2a789468efb19f433783330e0a256c3be800292b719bc33e83330e0a1b241129239053e1df44ae429f89020a7a364c46508ce118c23c86c913150a7e33b866f044a38b414f825b0dbe3b5a391c67d0cee089411187b30e461c444ad92391cde388412b8df892b7256c73882571c4525764ae8e6d04ae387a4c9c3e52141257e228816b12be5422349c3e10d251f0e9b79592876f52f4a9987c287630edc1d8843293230d3ca96451d8df614724c6c6230e9a23a4455498587ea1dda2f2c65f09fe17923f3c1eb084a56ca0fbc1f70fcd25a63f494aa8567001415949658c7e518a315c1590c5512a626984a885af010c16b402988c600a216ac69705a91a5634a95ca851b1084146421b883a086a286c6ff0a1925760028df692b700146fd4959800a378a14fc0051c050a5614f8294929f117468042a1881a0a82499c46d1cad24ae6a48c2e911311444444925887a50823fbc46b0fed055e203815686df00141b747458d2e1d121bac00506e92356aa588d48f0f11ac3c3428d885e0a32490d2f51235087e495895d061225d4499821f12b624844d6832f124924ce1848975044a089c20a844b12660bf4082830912ea256a499c94f134e083c3ed89aa92572574499895906260c54495495b92821f6c4b549599266089c1118309038e26241848223044e071c3ed8317138524ce2258309043e0c5418b89328453089c11487a108ce10ca4a9c46d0865071e22981c6843f19f4337822704460b1c10f8e3a81e30894078894b21ba096c8a2494b84aa09b488449159322009a364c67d0cee1c8c33782250d02088c3ba86df0d921d84867911104b6479a364c9a50e2254621e5c6c912290da61e5834706d1251e4bf820d128d02ae31f80aa928325ac48d821712fd24fe20a8227044624fc09982ce927f11e42ab89890cfa19bc8fb8702925338ec9a2803c9243112c11284850666119471d899127fa00f23edc9470aae1b2236ec6070fb51b26105891a89130954136910488fb18a43a585b30a2d0b6e1a382da86bb16fc3b18796804f009c233898b0d02009c23384630cee1dd41ae84650d921d8411290db048625821aec02708c625a214cc22d212104be37b9498804f0a74013803d844a088c01e8e411bbe096c703403d844a088c097803d1be5009e1ae847d089a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188c45588f711fa23fc8ff87ed0fde009458a89eb8e9a0f9436b92350f2a1c3c3ae867a93c724c44fc414393c6050c8fb84530c9e084c55892e913d32aec4f3c931156527969bf8e1d268924c62e189308287050c4f1c45323ee26265128a2d144e170c4c441438286278ca27863b0666193c4da87ce93c7085c22991f713c32f2c5e28bc30b8624c45e649cd943a1c2c50f499d8d4228ba28bc18d0039050e0a1851723ee28942298a2d296a289c4c4ca2f126318843a586f5256623f447f89011136224444e86530be617c428f8bb112611a261ed86888f8f1744a3d4683939a289a28bc51723ee114c32789af0f8e485c0b583f702ba542430085ff01a20074399819103ba01c403982350b56310c20f834d247e547c97386828f8f050c3e3493b87ca51d2469c74f29ce1d841e894548f8f289c50e874f143647dc5129565145e28b437a8317138d10260c6816303c1050e28b91f70426050c2048aa715622acc55d864f25d20c744c444099c9247dc32783f702ba542406887330ac1050e109851702862aec8fb821315622aa455986211156240444e88ff1122193c2e194f70be617c40de814b25d2575405b84088f734d0c48647338bb6234a0a1c5170f72192c0a18b9717562fc4601831507ca1b5c2e1874f0f36239447688570fde1ccc3878dbf0cf62ef43ae899c828747dc0a18ba117be2f94a3c87510b8615de1f294768287050c5f78b8f17460c74a6041438a2e47dc6698143170a2e542e188ab101e23fc2f985f1112215da0a1d1f719a6050c5d4874b063a24ea2bbc4090f8e06f20a1c51723ee334c3dc87a108ce51e4480889d11fa226c3a889af08a607a42e194f70be206f42bb814b093e4f6c1b586010bb612fc9848ca7028606440c6892785e210ca3dcd1f719a61ee45cb8c0717e2170c31f8653115e47fc0128c028f7347dc3dc8be917422f7c31f89268f73145c8fb8cd313c218fc3dc8b8f124e2e124f0cbad17e6170c455880f11fe17cc2f88891037a052caea80b7081230123dcc9c317de270c5d4863f101e16b43dc48d3803a19b4a9e47b98c9247dc327863f138611845d49479101e23dc2e091ff06d61edc3dc84bf0eba1c3c9b085a11b2a4c1c30092eb0d01145e67891f711a6559442d89e1242e0574a8486010bfe034400e81911442289c51785c30e96370c480889d13c6130c2d5875d0ede292c28b49e3ab3e53da4f0c8d313c247dcab28a1d1436116451792f10d25278651088d3a3ee33c442d864f11a6485c0ae95090c02034400e81910986329c4efc5db0ac1234e10b8bcd042e2e744ef8bcf0c9647dc5e18bc51712193c22094790ea223f43f68bcb063a48443878dbf175e1f6446985c307a250a24efd1f7042e2f0c5c48bcd042e270c5e549dd858e0b2c34b93ec93b717c40de43cf87fe238216dc3cf05b525064a0908293af006c0078176906b010c41a49d5aaa645bc57748418b8e1d3c3cd48138daa204a0abc84102ad274e070801c939f1fb46d5491f8b96247a4e6c74f02aa24c239fc73f028a15b24e5c5e1227903b60768a29065e2fda4decced0ec232824dac28513791d061dc8741242504be24090cc81db2fe4097854f01d926b633593c4934701bc0d040ed81da2fdc22389ca81db04bc2a789ad139a268c0768b5116c226d4a608b32936b1bf458f8445296d03b609789cd134626b444f89b52896058c0b4844d278e227c31a81e908ca191410f855305f2002437289cf01da0a2c05884330c361d0c2b649cf8eae0ccc94b813b2282449c0ec81d5100e0dac26b9566934704bc2a7812f139a273c586812f139a28a49e380b7134509de13b919693a31b5454c49cf92fe2c324e6c12f178e153c5fb843b139752dc5f0412f825e2fd24dac74d0e963212097ca29041a2fac3a5862317ee26d436b812f16f5216e229885a936b26d458649c9915a23ce97e88f2938f1b5ca4c49c581c6494a4dad1f71369270e37a80aa9383490ca3c49bf8f42142c9c7864d2912186a4dac9b517ed1bf619986fc937b1c84499848493772cfc5b149b98dae0f943cd49b784f6492a15bc2ab056e10ca4cbc99717f526d65fa8be117d62626311898893671b5c4ca49b182d607824d7c16901c257524d6cbf9156a0d441088a28934b1e8c9404351956a0d444d249ab8daa1e62072c0e5043d269651482051619102637a851e85c71c4437a831d24221cc4204840505c50d465e383510a9e26924d3c445182926961a8855306a2512c2f18bd50ba62f545fb8be10dea2fac94d874b093e465c25c919493472fec5fb8be11722268631693b0933f0be494d931a8af317c42bc499d868e3b424cdc5d10cb70f9c4c6435197ea28a41098ab4856748dc163865b06a20aca4cbc761176d1a762e5874b282a515a01fd0e51c3a1b7c34b86990d361a7487390e921be41d437a874d0e9600fa4cac74b29311a4e3a6869293171b5ca8683e52a2126263a5893a930f2274a7b4983a47600724bfd44b0c6a07a43d086470bda244c29c94fb0c3525eea2c924329cd247e0aa891e92f3112c7a183f101e208cc6b14975a40224924b9c7cd24c925c605b82a49077109441d496d8a9a00224b5c46b12c71dbc186495f8d4a12aa49dc6d7293524de3ec815e861b1934186420388a6036c10149298986038e06980e3003924862618ca6922b) (ReplayFast.packedGroup 6 0x188445588fd0fda1e6c36d8d58893308243278b130ba22c4437a8499148a0c2419c8afd2a1e538a522cb03162219ec18b86d70486434c80890d4893330743878cc702b60ce48fd8c2f062e484207cc0f9148a12645c64a4581f22fa23e3c44512f5171651282131561126624c80f91561126607c863f17ca0094487889d19a612645ef40f981f22e6407c8d4b0b8a03e455345c581f218fc5cb85c516da291445c45c581f2218419c8d4481f3171407c8afb15f221843e3844d12622bb207cc63f0b8a03e40a18aa5029e33863278af7a5d228b207cc6210c7e03e4012890f113a194c569c555136903e62e28af70c7e03e456388b90b9a356207cc5c510c21f1c310833915d6193c3e792610b8603e42318ad28b8b17143e3868910c12196310889d10ca541a344cc07180a11344988bf28b8b084c2e28143145a28bc6a68a188b8b18fc3108ce1180618fc43087c70c9e1f3c2e2868911722dfa344c33924c22fbc231874b0d122eea3e3c7c7157a18fc3108ab919c3338401247c7841218845888b15004a18fc3e34d4d8e22331a6a5caa70426286a6a2ca450c7e2e5c5c7874b0d122e1c8fd880f170934f61048afe9a57052c8814d1f917228625b5c6f916d533ce37d8cf285cb113406d81c705ca575268dc5d11575346607c8b709a2f02f4ab74d13972e343e4988b8e9a17300ca718b7e93d327a455c4b2d97de2dfca98874b01b62ea43d495d50de62cb2684c2091621341e07c8b86985f111c6174d03a4fa027a38dc4670e3534063658d6c99ff020401e4c2f88822c02599c20916252b2637a86f915912b7e37a86f917011c6e61783f107521c6c6b64a458ba22a9a4abc957142e02fc52249b58ba2173456f40e788a6039a4d8c2f1166520ee19989b48e7707aca17457387921cea270c01310750dfe2b984e086e70dfc1b9471387ee26c22f5c4630bd516d62da871299f70ccc9674c55821a31521bad297050a119419995b308960dd214ac79d05290a9e21b82a680b3118402c491d843624721aec3db06b91996227866499ef11645c64ced88b22e52650c6f528711cc637c873090c3328410a811715622a9c55d8ced157a18fc4308ab299db2aec327896b15560f540c28aa508a62acc4988ab899c3243c665c89d296a194a0c2c43b0309331e2228311242132863278cf1155a57942e887d917862f343278bcb0dea321438491d1192b15542f34c8588a624c45e2473186221cc2640cbaf188f174407cc63f01f1311662286f5188d31de2328333050a248465389491d7531460038c512b652d2e50e9531145d1bb640c91c684eb44f487f82552175097612e911d21da097c7b1425d8dda09d412e483388c620ca493d4f5124d14c693e853105912c7e13c825f2211039e6a780e71695159e2b385a68d7b145c58f469f906e3e121c5c69f071512f635e84bc98cf01d49364c55800e0474628c6f326f130e645592b30e962e8a1bac375058d30be3b780288fb7064c3ed4c2b8326259a0a4c42702920bc260ec64b1b7d1b9e33586e68acf159c3ba4c1b850e02d24c8cb972a622e124b3c6491b7e1dbc4b34195832a264260ac8ab17e1065e9868943032d304e2d3856725cd2cfe245908b21a6096c89a45a588662cfca7a85a4832f4f440cb4c09a1ba451412d9094964b18545924961808e4b924aec95d12c20994138908292c325848624bf586660a1422594a90e3d182e2ff860b0a692f5633393709763185459f49498a922522417c1eb105d2d8e9fb82ca95cb188c3108ae496c3498ca8e94bd049654cc6e64b519d8a07ea12ec25d1e952d2e16386b316930b3435182c6934b269437f4b3f8c264fbc2194b33803a274c05a4b258ace4fbc6c58022857b001422582ab05792c7e2ed891896374884531492b89561a944954b178b9a2d2a573c76f07852b0e023935c953b07ac88d4a97808e01440ef45c5957217145f740c5818a283c4fc815114b1254e3d0828512a52a4603a926a9497114c0ff4a41971e1a845cb4a3ba5f631d43a58c6e9037180440d499d944e267451046ff8e021bfc01149b7a6ea0a4c283473b936e1cea2bdc74b0af50dce0028372813f136c04f4a398c12329a4f7c0d10a2d0bae0c982ea8a2f064428b49d381a2274a340c1910b4601cc0ef40e188a618042b4868103fe03840bb49ed996a32bca3c8c6c93d7170c5e2494f8bb63652431c75117bd1ee63b0894e8287193c0a195e7006e218c3dc89cd866618ec4da47b98f7228bc3dc8a1b0c9e050caf38863006e280451689eb07ee287418b89cc93d71ee450d864f0286579c431864b08ce00dc5008a2d08960a4424183090dae273450e8a3b143e0f64121803f0cf752f4a99867a939b48cc47e88ff0fda1fbc4f548638f72050c5178a310c9e579c01b8a01145a112c4f687cf06664e1450d8a1f139a1c441ec824307ee218c8c149ed8dde287ca7389e592124804a2b8a268f73083432781432bce112c01b87b908ca0ccca2786fd16022c4419786d716260a1432786230e9a52643e786f30c96279499391408f7308340a18b13041a050c57f864f2bce00dc588831d052227b458083f70f72119c32589ef161228e451dc76f032608fa51ccb110dae2bfc581824307b200fca8e94bd24c638924f7c6d70c460c7437a94990e962c2a3dccb11162a009438887b893db)) (q (ReplayFast.packedGroup 6 0x2644514863d0b7218846708a1d145e2916a3e8410932305cc23380f92aa6112c31089e30c7a51f44ec8d4506720a444c88a4514a3188459686f51871278e5fb8bf912622faa4bcc0f9110f08243108b6916222c4c31e85b928fa30ba33ac2ab0ce901ee23587a1089e0d240f48433050e362c1f88dff12f2221c11f807b2019276619c88e08eb71d3ca1245e58516357a0b9c215042605cc51081730bca084c51845e582e603e42f280ec8d13294453685b514cd179610985b90c7e28bc68f8621042616e431f8653115e47fc3fd8a1f1162480445791ff169638044308a1a84930924242417393c605cc3448bce8567480c45a417381f205cc159863f0c422f1c2dc8653175e391445742b382e6278c07c863f0c422f2c5e385b90ca622bc45a91ff0fde00945c4810505662dcc37c8105056640245b9417393c605cc31f862101f217943ad85b90ca622bc45a91ff0fde00943fd8b871a562dc437c8d188eb703e43108aae8bcb2eec5fb87fb0eca05fc48588a30eb62fba0b9c9e301f2193c398844d0c7e18845db85e50b72194c45788b323fe1fb401289d92a160f240b949d98c42194c45a87ef19f62db22f2c44d0c7e2dec37c832313b22e4419b945123f62e9490f822d249217442f2908a976f193c398844d12462fdc5ca8461294a24249008d0a955f311c5db41738ebe05ca398c46306721cc24f1c9e301f256845b481170c4216e41048b110ca622bc45891ff24022abc0128aff066e47ec5898c2f985e281232dc75f0cb5332e2f0906693cf1fec4f34b6984122c32569c763177d2abe3fd8b0293cf38045c340f986162ac410a80f906162f0a07cc30b15620c2c07c85c4933308b419186f7211d03e64f380f908ca0cdc47083c906162f946958b77155e2fa45f3810f11fa1fb436b8da113312abe07c864f13ce119419b92610f661f3a4f3c30b123d1c5e37c8cc4881f2da4459430b881e33c420781170616279c07c864f15722ab455d87d90876540c38787172422353c1938aa493cf0c2c2078abd15762ab431f8621157232846658900881f0c2c20789f115762ae410689e6881f0c2c55d830b1572103c55286f9021e2abc05f89e7952a11344f34aaf92022b4c432440f81f2535c1858abd1ad227c41068a95089a2ae455d830b02862a9437c89f1065218fc1068a95017a188445c810f088a147447d8a990b5a23dc902840f09ae47fc38787b7155e1d7425f93090c1218046964d6b90ca237c8044d69861635a45528abb157a18fc56988b89ad303e46b3c64f03111cc63e7926086170c2c1098cf10e6255e26b0cb7f0df6300a6afc4692595357650080bf14312c6650480bd16310c2e10a830a9a9f114c06d8335246e1c0c642c453050a036c5a44c81850a071a185cc850616188407c864f19021f8c5e74c85842a3212417c82f02ed3216642830b0ba2188432787d9254a553c3294c85842a22c46a7830b1aba48045e694e3190a2dca6aec30b1795355607e810100390ace23481e908a60a1406d83350566014a1cbc39706e6071a6a9cb110dea2c4a21cc43b08722c4a6a7c30b022d35365e688b916e534668048d1886170c2c6a680f9066e119447092610c9e1f3c082938f0e420c143b5855526de4a342f38a389a9b03e419b846524c203e432793a30f9d351619b91fb050a0b92695c337050a0b9468dc0db06e90c2e1858b3299f71be480449e384122c52430c3f119f50c2e07c83370c9e0c2ca6b85d10412056c5b594e312022194082938f060a4e8c05b81370ed63792185c0f90c9e1f3ca2785d10412056cabd8b1481f30c2c2e2830b1562218407c89e30616193c5c68be519a62f9c2e88d1b16ee06ac37b810f11fa23fc480889b108a227485f80b72baa052c5ef874b29c1346e5f38be5171a119c3d0833911c22f7c1e4874b1a362ecc16d8ba10cf6351268dd1fb17421b5c687d4151155278e185891f95620824584430b90c20c2cabc844d0286352c48f8aa515763384a9789e2923f084c398c44d13110c2e430830b154e082457f8b97172a11346874499888602fc37c873086170c2c4308499089a27a2423c9f506d51c6e37a862107ae22aa2fdc757228d126655d8a9515721f5c37a83d791fe1fbc1e7c31729e50c2e43080f908ce1e8432784990616300c68d871b177a0f3c33d83171a8a1c2456f83d6879f218407c830b0932346c38d8bbd07b61174601862117560d1c1e7870915be2e04141843d0e6202dcaea814b17e21d5c3a78edf0bf51cc64328847217d0f3e2338339079d1c6e3b78c1d0e1e1c6c6018621175629145c0873111ae237c44c889d0ca617c448f8bf0948b2eac601833917e21d5c3a783170dae44e480891408617218407c8499089a119c3d0864f148a34aca5a867b06161bd418b8d450e120f5c4988bb487af090c1eb8d4c9a8b11340f4833901b6392447095d506ee0de40b389dd05e20c5c59f8e890126179a185c67b17762fbc1ed874b048635143848b7f0df60c2c6a6d0e7221a120486b4d4597761134233833901b62384aea837d0cf60de412189dd21b24414136907e9a57113431084671a8a1bd44988d2b16f2538c188950e9a570ce406d88e12baa2ed45d183c91a5535165dd8ba905b62fba522c76f183a1c6c60e870f0c42291437a8c3911fe331e3f787dc948b17445d4874d07ce) (q (ReplayFast.packedGroup 6 0x68c1f1917f07f2069c865822d192231fc6388c93260a18b4aa141a7a7b24f34a1b904923ba3e2c0d3826720e20eac886428f8026003c0d042598966077a11ccf61036e40ca11bc667047105860b0825b04e63d220b0d10504b23e02006c135001900d601a816104e2095c8804161a17a099483e4035a2e2427c12d90e6801b0e7419c8237279a30cc384924500060cdc3d087b3021a570494386c51d3209346b68019071e090423f86e5266e132433486990d360a3c1dc800d006a311c1378f871ee605847954c47a2f6458c0b0905c806b427c79c90b1209e42ac0e08034846f30cc1ce8339248a1c2419b8c39047208dc333800f049e30be6178c4704ca09ec7a34c47a202098c7bf4c399872311c13782711efd311e7b0827322e130e684f90bd04f63ce2619c407073b0edc0d1839d07c61f64201917f17fa2ffc37a8be2985f45c47b0826721cd307e2e485bd19bd2ede02884ae96e33dfc0e191c492bb2df41168ba687d307ec31c439d873a0fa41db40998132024c00e43e98346100a1cec709066a0aec1db8bd503460e721f1c3e307d231c21cec7d9073a4d14851917912ba09cc12780711ec52d8e9fa91869697035c6194b3f82260ef2189cb3f065a0c4c62f4b3f98ae0c5c65f4ad983462b62112c105044a0c02452cd4911492cb60f081dd013a177a57dc18f031600f23dccdbd062e1ee240fc81f108353944204af986721bba3cfc6d707ca1e7a576c3f1069255f436f93370d8200a2575c4432a35217e188910a9093497c0ee479fa22a4f3484242a18f3e47fc424885f05421ed2203c48104810e7e203839e95b316fc4ea49ab8b7626aa56bc09d1af12b2e3af94551c011aee213834d0d752b260ee859703c90ede1db8be292d30cd41428968957f0fcc54f43b797922ff41db845b065a2ffc21d862d0dea2afa563c103003927e601e8136876f27e409f8ac71986535c5648cbf18ae325c121864d0fb21b5c1db89fb22112b262358cbf29ae315c18b8cc10dea1f6436b8d850e1e1cbc46b9201254210445a387e918e1207e21f8f088a2310fca20874f103d0a261448510958f330c38487e3184a315c65f83110df21f6419d914a9583226c3158cb693f327e45608bfd0dea2ffa560cc0117fa535c1968bff172610ec3168459157f0faca6249f998022ff43f189f8955f024400e4a9f8692499a4fcd2450e1227e24ffc0b72a1127e63ec833b065a452a4fbc103287d0ea6235900d075234043e5471990de0f8438c49f3886e27da3efc3e10fbd05960b2816d00390a1e14380fe900b309405f8b46827f2adc40289f315622acc313813f13fe2aec3a586f50f5223fc3f7949d13e104fe5588a9f0aa627c41b5944b278e002455d8049016e11340f48aaf157e2bac09f89f8957f25fc37a8ab8955f2abc5758ac10daa0ca42228a98955f127c4bf851d0dea2b1a09fc465252e0a1409f4a9f84422bb457c93c7016e154c1b58afb0dea25fa528c6410ebe4f8492a945893f327e41718aca8f731c443dc49ffa5c627fa2bdc5650af50a5e22d8296928b1bec4a294e293ef0c7ca694945953e23fa402cab7100a251456b85571a4a208c05b8a5115ba1bd42a9836b15b225fe316874b1b26506c3d449459562155c4a28a50912f529444b897e928b27c4198855306d61b54a028aba8cfb1d3433e9537054d201655b8abb13e629445588945157e27dc194844515321b5440249458c5a328447f87ef128a2b244fa880494a34bbc4ff49f38aae2ada4eec49f0b8e44a432f91209217189c49748598266452a425c19b20b10b8e31686f505c6044476e47b9921a212c48588590f7127663ae9492931b0cd491b497f8b663ba24a2c327066227ca452c3a7059d1d6e7b786af1289163e23089dc84431f3448986470bda1e840f4863512fe088429c858e87172d8c213838a8b6b16d40b980f917c218f43ad8bb317ce2f7c3b183db1ba2229442647658ec626323adc17f176516d60b987650b6a1d6c398846b02e603e432783f10b8a2f9c4ec85d10bc22f943848b7707de1bdc8b545b582e603e45f08ba10b6a2f9a522c0b7123f1bdc08788a3a5fa5482150c75d054116d62da8bde8e6305cc3988be88ecb08545e1473182e608545e181730c7e03e448f85c517c21cc45d987fb02fe1d9448588a31ba22f7a398cbe717ca193c3988b77021e23dc8ff8025171a278e3e7868893bb1c44a80465b8b72196a4c8ca650172307a4bcc28b00391d6e0b9891e8d131134a284173842a05ca207c3f1281505ce10980f902e6103c5e385b90c7a3532207c0f9081e18f42dc86890eb6112431e89791313188432988b9116a300c3f78cfa92f32e04443cb7f12622de23adc2090c9e056c45c8b128d1303e4207863d0b721a242dc863d0c42194c45c88b1175622643ad8bf08d1318845c08b6f148a2dfa207cb69089a278a0b9c17301f22f345e2840b178d05ce0b980f90c9e119c22589790d12103caa985e11312112c19c8d1b01b62764aea837916c62774333824d167d103e1048a010896119c19c8483079208243108b6916062c4431e85b90ec61b5c20786528d1318844438991145218f42dc865311661fb434492c506b9264622584670522188419c89d9296a278c31e8653116222649008a5117e21d6c5d54979889625e48fd8339131255da4bcc0f912f2) (ReplayFast.packedGroup 6 0x237e7298b1f26a24512463c5810eee2b5432785e12aa6475a45ec9791d7520ce1a4844905da08d22b3c5670b451ec619a8285089e231a0b9c05902e62db2154c63d28f637620b9c1730f6218f455e8ab308c20aa4a5247b182e61ec423384490b6e1e8431e85810c9e2ae441983170dae2aec4438aab06920fc48fd8aed06722a9437b8445021e001c47f88451fde178499291c4910f188c36b85b70c7a1d8c1ec896f0f3120ce55c84492af22acca7b88b124022aec498810f156247dc69e47b18c9e33c408b88a108a216e64f48ab0874316043bb819b0b72084c3278d1f143e1d7c0bf8cca82e705cc22485b9042608242c0864f0b6a0e841f887b111262bb458883ef0dae17848b447b18c9e2bdcabc8d2523ee494c6a68a18874316d40b985b904121ec44498b1116061b5c0bf83a08f6316d410995791a4a287c8fb876307b6289c45e8a1882e708543278cf1114205cc5e1428985120f3a397c44910651bc63d0864d270d17f65f7810f16f1032e5b48ab480b3032c1eb8b6d17ee03b402c8be10c42346c2fe8b7b067248fc23395a117f60094487889d2aea194a2fec5fd161a02fc4798bf88bfb54246a68bf880b32fdc0768893161a082455a83f70bfa0ce406f8391247e1bcc23395a100b22fea2fecb7b062203b44498b0d17f222b437b88f711fa23fc8ff87ed0fde00945fd84670c9a2facaba86d70e961cbc378879281970f5c5b680cb1a8910966bf8b1486174a8c6ac40cb8a2a0c2c1fb84490c9e109406583391afa17f424140cb884a221c28a830b07ee032c32787cf0f6202a2443c51506160fdc0658467247e1ec618486210f622dfc5c08b7915be26ca3d8c6210506221c05f88df18061ec45f748df817e12644799490910f2c4458986d70fd510960a184251af235dc5c187d7041a23fc50c8865908a2baa212c1430a2a0c2c3109509016e35bc43284251806301c5178adf1db9219628a830b2a1202dc90b860302861124233923f0612219444388f32a5e28b2432c1430a2a193c601949115be219446f8aa3260d35fe57e8b1316161f1c5814d7d9afa050a5c1ca0115fa54bc589466995fa2c5458884610cd110962128a1911e628b2212d52f16fe270c5c1403f8dae00fa065c15d02d6542406580d5084a145c04881dc9afb0ce40544d4587ae2db46a28d7d0aa22f946bf8be9004a243c44e8be90c7e334c67c86529aff2f941fb84670fee48fc5d98be70cf60ce412183d916ee1c2437b90e68fd71fac0874d7d828635f45128b77041a2c24a848be7016e23cc5f24d7da83e050c1fb864f1af235fcaaf87cf1aee35f40544d7fa83e35e40a18467247e557c6bb8d7d8a9a0c244ca836a9af3571451649958daa35e41068a19132a289a6bccafd1616265637b89949aef28bc6b8c20d16252abe04b8aae802f005c0f14d698b862fba6a7c74b17dd353605b88f29a8b0f5c6a28b6c96672ccc55d4d459a8a352e2a880f89a13342455c4d45aaf2050c07c84490c9e18dc10080b71a4a2bdc4798d3d954a084c50c48f385060c44479810e9a4b2aec1098a2e9a3f28c41098abc9a3705cc55a4d19841e2c32680c5c316f10f0e74c83c2991f16d455a4c338c46187c5f843d796da30cc1eb8215041e323c5fb8ab5161a507c2288beb17c224c45fc4c8f87ae083c3278c8f1a022c42647c3d7041e193c3ec8c8f162610ec311831b08b2154426286f529de531458a83d512d62c0a1ebc3d7179534063ec8c8f88a20e8c07c815d2a12245406a84250bb612b4048836b0dca130c04f43d78c9e2f346478b05088e154426286f507ae2812647c45107462f144988bc29867193c0768143067e241c67894df283e1c243ec8c8f229625545ccc21713d52db64bd8b849483170434748ef869211440b5950911de21224bdcc33172e290468084491a322db457c83390fd22e1c91f8aff08ce111c5cc897b171d34665c7844528b223fc3f79517172934062248771283e3402685c143081603b2680c771171a2e3c4988b94997f485c302816b03d20fdc22484630692125415b940a994316dc0764a41972e30cc5c48217041e286c57f95090fd2507c5c78a41016e2db45c685c31927240437d88648ee32bfc1068a1a85131bcc078c3490c9a0ea43ae87930e8e0e14144823301e11b461f981930ee20f0c36885a6991f193c0a18907067e277c89e4c4d8e1e3892619cb8518662a9c6a585b5112634f22c7c6230b1d311e0898234986733c446d85b5154d236e32788a18dc257923a1d47d0fad0d563a1835490bb0cf491f435d8f5a50ec1ae43a18ec60f641d0885d0f3119a6188866890bf1d8c537482787b2090c413483f87b63a82055c6f701551e760a98a8a8f2f0f5423e46698c7e1c4437c88da8b1f187c62e447d8ec611f21f1d47d19410ee60248043026d0e76384908e85bf1d343cb88e511ce228490082de834f10f4a7c81a686db113490f435b8f9e09021acd4790ea205641b6429583164e9a133c2830dee1e741338359052a217a006c5510019099e3ce883f06b6069e8f682a282c3058479d90c104ce41fa006c00d073a0ce45be400d801a0c241488709248a069c19b83b907c6324463f8c4d191e324c222858f29c50f8e14892450e1208b43e790ca877350dc9cf8241279a120461743b7a196120484f41a78522491438483b70faa)))) (q (q (ReplayFast.packedGroup 6 0x1bdc0658b9d043a0d7c05b952086bf517431b93d30402058c20a8419043e0d0c18142678aa2032c10b8437143a28b41938719067e286c22c8283145e188c08786f711fe531442282672646390c1af92691c991c662a88217145a28bc513810f11fe21141938551042e032c50e8437043a1d4438c80b712a11c6647e885128ba18dc9e98201020e052c0b184170d920da400e83c91d6e287a2bfc75128f24b042bf45fd8196043c3d685fd0ea22ea2357c7df10da22743578652843b0874a6f4669817e28d22fbc5cd169917d6ab988d887431b646ac421d8196261c32784a5043a20844a5421d8d5e1544aae88c72abe193c2528437041e032c4c388950a1e1be410e8aff0cd20a0c22c87190ca617cc2fa85f70c7a15541d0836b185623e4447944511190876287864f094a1be40658987043a194c2f988250aaa26ca10ec0cb130e22cc45d87ed10de26743bc845b0439225644a85510196193c25289872aba208658288c70a1e02fca2186f910422114a904895918e032c4c3864f094a10f42a8955d041e55a42d6850f0df226444d58aff0e32194c2f9863d0742176c1b587df112a23e238cc459130e1c6445d49abaaba143c37c88c7130e55a42d689ab0ca617cc31e83a10bb626ce1b5899d1bc223e24d5c8c7130e16b445987ed133b27649c749918196261c2d68990878f11ac1e34991aabe20943bc850f0ca6116c45d886f0439261e5ce820f160125ee4ab8a84922b0f443b189aa8b1f31742c787c0921f052c0de42698b6e09a23b2c75f0ec62d12159c66d0bbd09a61e88764835716bc13440fd8b5e203a065c0cb0c3e188407e81ab05661b8446dcab30426289a159d55f019506ae2da8ae281fb032c30e92172abd032e06580fd19e203f40d585b501f22a9455a8ab10c7a305c45c8aba835703f406588da81fb03f41599509121e20dca0f81aa90b318f452041ab8e1202dc22880cb11d221645e18be703562ecc5ef8be5064e51641ea86f7054d216632787d9016e216464994e290b3300c5e686f9064e2162487c5ad122a55d2474c9e917011f8e3f184988d9f1604ab542b38d9e0acc32780cb094a03f42a8850f2aba1be4aae836b0b9a143c36a88c7093e1b948e28d492325223e5d7820f16050ace32780cb094a03f428788e90aa2143c1b585ad2aba1be415990090be6235c44788f9118d23a62d685db074218f4159894a8ef31de45e748c79616083c5e248278ebe2b4a412c63f2a9e1de61078b148d9f155407e46afab4a083c4f5450f9622083c5e54499979a083c58943a19a322f1a1ccc105026d0d465e18217144908ee10b8a1881fb032c1ab823b00b2160431e957501f908ee06586cf0196035431f80fd02b72e6490a40fd8ca622c4900899d042e2f345b988e9178903565e782171461032e06a84490476032c44985b50b71032e06a823b0c9e056c5998d4b019618f42a885b501fa22e455842d98d5e3fba11dc0d5296a0d5c0b98d3d0c9e2bdc191823b07e20d4469286f724ca4e3c16c84810bc2343433c8705226d0d461f894b50c9e0b642f080ed0eee0e84287913b0902231a16cd5790c9e03e41cc9253098615341b585e7014e1b9429584a88477193c06a8af72af252d41ab81731a7a1194224846f090e34943e7810f12022274390823b06a218f4329423b86ae05cc07c83990a160424aa040d589321de416c816b2baa035405b8825106e507c1ab80590b0225ec1fb84490c9e27a448788f3108608ec5dd8d0d104d0e361ec8e2a85b30fdc1ab8779104a01644c884990892193c16c8b11130e119c4d98bbb071a2fbc0a5951328ad26ce1ec87631a9e2f424c3c5810f9e30149c2875f0eee2eec1ec918885b312643bc82d906ae209402c89910cc718f433142d986ae209402c863d15fa0b645bc49798fae1bd4913491b888a246a3bcc9b302d612641fb83570c9e1de402c858112f11de690b86030bfe18040b595d5283e0fdc224864f08ca4b3c3bc8cc9153e0c2421389e9088a2aac4c385ad2aea35a467c871324221f0c3878aa2955718f43908ecd01da0bbc551d293060e4c5c5644987930e22e45f24987821e22e4480898717bd27a65bf8b7912622dda4d9c9b3093235e437b810f11fe1fbc8048d7893672bf41068a1889331264a0f8be7170205acaea80b72922300c56f8d6a893335dc1ab882500b226444bd8b8118062c4c24c855117cd26462c0957491d31114a93484991d256a21c6c349104a0fdc224884906c6310c0c794c90719260e9999229006925e64bc86bb0e26077428085de92f30fdc54f477987ee112441287cf0ef1252e2a8955c85671be41598652921f0fdc59648ef988a30da41bc3f311dd1f8e5e2945716091ec668b909d16ed1a7ea738bf28a274dbc289933284df09bc34f8f6284df09bc99f90a284df09bc41b90c48eb70d2475b85e502c91b3e32787e28bcb07b42f2423ba3a608eca5346bbaa12507cac592f703411a9e05d8990872f11a419a828503d20e5a287c76315550a2e3d0846d1af6113c19a80df051656cc4a9428b889e0a1419a80df016a1ec41668b490d4e007207ec0f90b6e323a05ac28b01fa143c06780b48d4f040435d45138d9e169a1ccc6370a260e62123c2ef048e260a06ecc090d4e0372357c00507091a9e4a58c0889533dbc3ad86af09521a9a073c28501cd) (q (ReplayFast.packedGroup 6 0x438a357c4350d5d115e3ad882487a72c343108b010fee223c589832d07a6115c44ac43b298d1b3e287882501561544aae94d715fe193431e86210d9e194c45a88b30fde1fb43ee83eb0dae1c3c3cc875d0ec61f2c2358b02911b1b948c94825960a1544aae850f104a56941f18b128eb7535c055457f8c5215fa071c22d01c500be2d9802e8d4f0fcc3ad443f821a1a9a1f1c62d07c50d6621f835890c70be4452484188922bb22bdc6290af520de31494ca85cb0ce417240c9ac120322410cd7917f9173e2e78c1e856f001415b47df886a1f7a3f9c9b515c11fae3f488368f8f112c57c4741866a3212398c33519010d56572813e82e70d5c0b9405986ae01620a3c14706a90a1e0d18730819b033414345b5834616d2364c45316a103262138740818f10d436440018192000406347178c7a1f02331cbad180e1d34455861f8db60f94a0a45fd8cda482c00e45f18e9a53fa2e1c5cd0c7a25bc48a41138dae044a212cc051806193c3e78e630e162eea1b6c4a906d5007e31f801f1a0d044e1169529218902ae08980ab16f1053e0a7950a834f0f949f440ab8226032c5b780ab034e11346808b810be223a20d3c11301962dbc57e81591a021a7c5c0411381961d5c055842502262e8c6198bf1182a1d3447e885106da069c5da436d9746113411683e507ea487c850434582c626fa097ca85125a2922089c0ab084a11341b6861f0226032c3278757025e11143a585fd11fa214438b85c31ad2198c07685db23aa0d143e746638c7a203a2e1c0ab0226109409780cb0e96187c1b6844d0e2e1d5c37b86630bb6170c34f91cd02961c2429693da8cc703b4aba86628e2f2ea4498854d174104be0658757015610940898a2f18062eac194874f1756113490f810f100204bc848468fa8ba494c0698732884b044c065815b1af223746bb43dd8e9e262a1b6c36b01960db405584250226193c1ee868e8d3f276c40745f1901e18dc2f8890f03fd1a3e5d58ba906521b543f5436d8196044c2e180ab06da10921eec561089a18dc1ee81fe86db113450e836d145e28b42f88931037a289428dc14b27f110961b584250c3e044c1068b1316220ca44ca44258226032c5118a01108228721dec92924a50db6516868f145d0d9e58c8b3a82b728741068b00802f005c0f2414f8832218a089c14f0fe6170c089414f8226032c2e18ba28227053c055815b02260db444983672a6223f4428834486cf111431180cb03661ebc47f87ef175233ec5d043458e9a111411683e511ba069c1b38bbb068a0fd4482436d8196053c1b68717029e032c1b683bd2a6223f4428874d02b254321dec8dd16210db6a328ba8829f032c0558bab0eae053c449870906da0ef21eec14b07b90ef66018bf117ce043c3a786f9218d053e0ad80ab01962eac6018bf1111a2ef41fa819315ae0dac589884117e1044e05580cb0c9e044c449844d13c61c243e7938506da193c3e788950a36053c37d8976829f2f9c603863f029d044e0ad80ab0196193c3e7842507ea064c23193851cc6105c19b83bd022602443e281dc884b557c06584250f8e110c41085fd045a4f0c47b835923fe1a7c5da489597562e84abd8bac911b1d3c0d394e52b69218e082944c90b318fc00f484182b20f72410cc0717e2234c5de47c797562e8c5d687c7173517ce11690c682b720840ad89890c7a17ca410c15b019620820a7cc071806053c5cb482190422e9228dcbe717d21c2c5d9415b8156056c44980cb17422f945ef8be717c206ac0a58a452ba9056e065851b02b520061f2822d0dae42849e691748a37146c3f9cbf10e2f23745f7451b8a361fcc2f9cbf911ba2fda28dcb1111ba2c4a0adcba10ab6056a22ac1590355056e5d28bab17462ea442c8b9e8157056c0558b72881b0f941168321100102ae0ad8bcd01562f0c37d80cb0c9e1d5c51d840c87bb1d3c1f286db108254321afc63d178d08ee37d8716834f10f411694fe830b25ac3e9415b82b608ec6ac815b01962dbc5c0953111fa1fb43a683e10b9a4fa20adc18502b6032c10b8a1d07c228bc78586fb0e9a23f44289173034d06160ad835f07ba0612206c7090fb247ba1eed4e311fa214437d83e10e9a0c7c0d3c22d034d06161af818507ba2fc4065810f07c2032c2e1874f0eae10343cd86db06d6176c04e81df27b242e2206c3e1086e239c478884f10de0d9c20689f287bb0d7c0c280cb03262ef422b834717e21d3c1f08437021e48bc4f9435f82b606140658bab29c6240c437864f13e6115422d8457175a258c5cd421d8c42127c95185f30a35056e06580ab17ce2e845ef815b11fa21443a88437063e08b41ee8367081a124a0c2c0cb015608741af957519a6218c5d283e117f2233c0c2875d271e2e42431c0cb015620843ab863d0c9e22e45f8874f0e12300c3ec86f923dd208631e88b917551c666d08a1a86bf2e845f0957519a6193c5f38269119e2ecc3ae827f88d60c32133c6f719b90876ad080ab0196334caba8653115e22c48ff920102b6301c4b28bf882b7538c90d88631741043e1168baa81c70c841f2827e81ab2a7407140ab8aa202ac11d8b728157099c2a8821d0c6e07a40658b9d14422f2c5e6810f171202ac47980d5016e1bc49e98563178a052c0ad81bc821f099c5e58bcd021e23fc422855114420ca4311891b0e1e) (ReplayFast.packedGroup 6 0x87e10f835fa71e1c8428740fd8c7a03f2186c32506622dfa13fc42515b903e607c8143015509a613f826913361d742da81a300b2193c67883a3082a0c3213fc26900b21092134c059075209a413f91f706bd09fe02c811684d3016400f83a90286102c07683570882115410b8ca10c46233c134875d00b2193c13f8a1e88ab007c0a180ed0c7a188c6f58a3b29b9102e55d840b003e085c517440b80b22f321d4c289015633c402cc059051315441cd424988ce0a2438e824880b30ea402c814301930ccc225938f0e4201ec2428c510192254a1d4c3a907ae084c0658a1c87af02ac0658aa887530ea40d185b504263384abc9253145e47dc05b891f1a790f2e0558aa4875301641d48355139a02aa1aac0f915760d5438b80ec8753016403d80ab19c22aec46e8d3c85130a14199844b0e3e56cc4d2407b850a0ccc22587a10c9a14849c7872102121214286893307964e5438086e880b301640d185b502e601ec449828904122c02144c3a9051201642da807b11262c442e883d68753082402c428980b208242da807b11262c4a03dc07b00b2068c0b98213143901ee02c807b0512084c2da863703d254c447e889b0de2158c3414289945e084c02c407b80b2068cabc40598b7201ec2bc814301da18f402c81731576188c3e08aa880f701ec02c820f152a2acca5a81590d3d01ee59980598b72007c0a180ed0c7a01648fb8cd300f62db42c785af101e194c63288b30e9e24ea03dd1f719a6007c0a180ed0c7a01ec20582892aea194c45a87ef23ee18f43e0888707525272205d1f7003e112c2058a251262289a205c01f145901ee8fb8cd308ce007c0a180ed0c7a300caba807b0ca50ea637a8bb3197e2e82144cbef08162f9203dc8b511661b5c3f787ed0fba193438787cb0eba1e643c983e507b21d1c5d5807b1779016600f87710b82188c00f85b9028603b431e844b0c9e208402c820d0f8216dc44386d702b6194c58183f7116a22cc3f787ed05110166225801f0c9e208402c85b7110e1b5c50483f5270a1bbc32683d702b60ea43ae87690f7603c40a58a0f0af61d2c44c88e70f2503c61a49025281619d411382bb1aad016600f864f104218f422585b7110e1b5c02c8a1f144a0fd49c2864d08aa056c1a483a90eda1da43dd86ff0a1a03c401188e704664804a4f838488ab115451345c1803e35da2dcc0ab0b722a9c055857915762a9455c89f111e654bc05b92530b8916e605580cb1552125c59988dd1a1115e6449839a8a1f032433b44998c7a18fc578443f8eca26ea1b3c43f06cd07f698193d903f9117650d821717110e8e1d195e488af127c1b54425842a2f321bac0df06e90f5e3a685772a610e6e00f85b507360f5c22685b887af007c2da80f915622ad460b8a950c7a2ae402c8aba8737007c1afc5b501f22ac455a8aad182e18f455c83e31575083e0b98aa880b318943a1401f8aaa0dac00f80ab29ae007c10786e50156119c19c923f00b20d7c5b68ba917561b6c18b89790aa22e821afc5cd01560ce4225846709060f243e3805906be0e6c1eb86d5282e2ef45fc8317048619ec86a43d780b21734601874d0c3e48ca1cdc0ab0f8e0164312863d0736170c3e08bbc87372eec1348c0286bf173402c8b950daa505c5cb421d8fda36ca107c5cd00b21894107835707ae18f410e420f80b2083c2e6801f03de193c4c3850f0daa12643a692332b6e23f41af87ed12d61e6c1e8888e803f0dac02c80ab003e115c1cd87c70dfa30145df842517590e6e1cd84578156007c32784570896248a22bc63f00b218942e6821d8ca622c490081ef041e1f8a00fc01f043a02ac19c80590c4a193c2e687cf01520fdc33144258daa0f441a3881f17e5007e10e80ab0f8e0ce402c86250c9e173400f87cf084a02a41fb8ba8843b0e6c02c85cd04390e6e02c81ef0ef10876312820f179621645c440598156087419c844b07362c4410e80ab08960ce402c839b8056036c0fd89af04fb04dc0b180cd158d016622b80ab043a1f1c02c839b04fa2c9c38d8b4284fb0e6c3108059068e0f4422e827d1625117622b8afe87370164055821d0f8e0e6c59d8b430e9a54c42ad88fd16721fb42e689b8873715e402c8457015608743e3844b06720d1c1e885c108ce120c2fb862304fb1d34a9894a311ee23f40a5885710721fb422e83170dae090cada827d073616b404194c28bef2d5c06f83170dae090c2ad86e5162e44d486a81db2a3a04da2e0c05916261d34a98870b11fa2d643f695b50ab617da2bcc05908ae02ac10e87c716622c9c595874d2a620f4447e855b0fda3cfc6d98b2880b3115c055821d0f8e2c4c5808b03110e016222bc0ab043a1f1c225864f1076248a1e9c5690d790c2e47f87ef13e908762a880ab07a6114c4f083d30156036c22981fb02961fa42a8821d0616300c5f78d690d3d0c2e05580db0fd225a422981fb043a10d40a5887f0c3a115c6898459063615541b595c910ce21b444c9201113a23445f885c1093e15e4185445797ce2e3467b831b0d2508765d08ba317522eac37a88d111fe2404448889d043a35621e9cb05104a1544aae850f0d9e2c341e9845715fe0c6c3ef886b0fde194460e870f1c12155458346518aa25574310850f104a1b3c1e9845715fe2c34357865107c20d5c44783fb16c2090c36b90e52022))) (q (ReplayFast.packedGroup 6 0x56c44f805914be18d422991f703fe295c9628a59029618b43d682898b660856960857a82b7007c0ad8b92841f007c539820f150d056e02c8215051205dc0ad801f07ee05ac2c08777031251a43fe8bb8851302ac109c2770426050a10ac15b042a11343e79384842b007c02c80ab02ee11440b5834907e60e1ca058bed003e1d1c02c817702d611440ad8ef10c52310c10a8dc311ee47fca528c00850f007c5154215803e1f4c02c8cc314e608543af8e910702454a13fc01f192109de00f8bec8483007c672415b803e056c5f6421d803e2a1a10bc01f196d083600f8c8682b701640ad820d02ee02ac109814308ce2172106c15b0419085600f8c2514e631c418782830e96360a106c059157e05da0adc0590b0202ac10682130286119c4d7817702d60fdc91f950928d21b2415c80d106960d34440881702b61d4c03786991dd9084e00f8bb91aca11f2107c01f0f2e29a2106c45303d205dc0b595090e460fcc158940a82ef007c5d34157864a1d9a017c641005d01660ab863502ee01642a983e10e9a08345f78b8f17a61f7c2dd8812841b0f843a6820d0d4216cc22c8ced11fa08745c5420d87c211bc0b984930296292c48341ab8ebe217a0c4c01f193d05de02c815702ee2e24a258189171d05de0bb815700b20834a2582210296083c0d5944b0296088402c82130c8224b40b9890912ea2de2109c17317e506aea25814b044201640d5820f980a2fbc2308060835747dc02c944b029611040d5864108c20b840308bde8357512c0a5844102e606aa106c17702ae01645e5820d16e60a0c18e874d1106153c5e1420d8c6a082622981ff03122f120dec283243906ae18e822119aa2a6436a8553199906260a5817282ef055c02c8a21143628b41108a27146219044e0892c82af007c02c874d17fa055c5f641738aca16cc0de415babaa07840ee80d10565055ea3c85b30aed01665cb80590156300c1f087df10d21fb45f8874f0b661e6c36a855317b504be3a785b313710166097815b0c6e47dc9ed814b00b2319462e8117181d016602c8461025e056c31b93db0296494c05b91f70c8228bc6018bf117020c7449685b30e9e24bc21e8909159617bc0ab87e482b72e5c02c812f0156512c0a5846117ce242c5f8412f825e153c0a1c01f179104be02c8357019632d43d98cbb0aa632b44cf849f0fa21d5c51d91aa8197007c66040598196007c02c854f1981045e2d983dc81fb007c12040f9803e057c53940598196016419f890706ae1c2465a8c29047628ec2fd4059803e016465d8ce90442339202cc059019702ac1108c068157007c5ff4059803e114c1ab8cc1196a4e742a98cad05f228ec3ab849f0b6209da012c01f15260884547401f8512007c0128215042e27c200fc025042e007c0558143145201645188a27052e28ba012c02501f207bc0b984971a1208240ad812f022e032c55488dd01f905ce0ad8351022f009407c81ef022d056e01280f9041207bc1078173025e0e6c07e864f0e9a15340ba8757296a2acc2f38159207d04be012812f01f1009600f80ab01f207bc02c864f2bce00940c48770804b03e40f7801f1af203e407e8059041a007c51889e5004903f607c80fd03de2cca097c1ef2af103f607c801f03de35da07cc0fd01f204ba065c39b06ea032a097c2892af103e607e827f01f204bc2bc805919c2056c143821323ee494c50c80cb016e247c50e415b8af233840bb815b23ee494c52283ca82ef0164327818907ad056e2bc8354825f03f41448cf081f304bc13f80fd00b203e4143863727b61134405857902e605dc02c8d1f0426196c50e40f981f218dc9ed844d101615e40b9850b0356056c07641ab81f218dc2bc93db0296083c0d588da82ef03b4285815b8c9205dc4b68a9c81f315e4107805901f2126407686230f8104be07e8cf1073647dc28680592a9e09fc5e58b890e722dca07ec27f05c603f400f80ab00b204bc37e863b02b62c543858b02825f2c2c00f877100b22c54055814301da188c2d782a91af103f617183a905c609fc09780ab23ee007c0a180ed0c7a188c02c840b17d22f7c2d780fd0ca62e844578cbf08b9102e02c840b17e62e3c4e18bee88bb47fc4f3412f815647dc00f827f028603b431e862300b21174540812f0d0e29f222ec01f144e09fc205c0ab003e342a171c01f04fe0b8caa58a0a85c7007c055814301da18f4311805905c62f142d780fd0ca6102c45791ff2b4d0b8e05591f70a1e143400f8bcb17860b8c22e450f8156007c465814301da18f4311805914f229d453885af101e194c52988af242e47fc302892d0ff62c6c523427f84fe143c6b882131576043405591f70286334c0768bcd0752300c5cb9597055109fe290827f0af228ba2b1c8c511ca239c8ff884f28da1eda290ca15003e2cca13fca77003e09fa254c4a91b45143e02c8c068a1b01645e7445581be1c7a212c45313190f8e0f483e288170a1422981e904d22e741f1c16b07e6502c0028d5e875302ac1a8c0591acd09a61998494821707b4085405984d201643278351003e22841cd435184d2032c02c864f0286579c07691f7075218f410b8351145e28b451385af07c50ea632795e7019647dc22789e084d30ea400f826908160854554440b84d201645ce43a984d201645ce821714390e8e53688d114c9) (q (ReplayFast.packedGroup 6 0xfac67e4027803e32ac1f08c788043038c4d7802f01da114c010828508ca09a45d88bf501a2145c63b91f7005e03b42ec89de8043038c4d791f7005e03b401085d9004e08840c88553095a1b942619485006a37d40648a38806b00bc07680210bb2009c07191f7135e154ca4284c30dca00242568823044207a4231849507ea0c2415682bf05720ecc10f803505322fc43a687a71912312c64694ef18f90a663a5874f1755087e372875706d61b6c104d1b7233e132c8e340218042038c0b4c01f06b5008600f821f02d2038c4d791f7005e03b43d084670ede15843ab93f50042101c22981e908121ccc00c8926804300bc076876f0c96038c23393410f4226bc22981e90412249c01083d28413082404a8170852f048408c8f1482d3038c01780ed043e05a40b1829713a64944300930929290a5e10f802f290603b210fc02f01da176ca4a42138322075c03981ff0c02126a104c4c1012a26da0b4c85b08a607fc0fd89ef103504be0b481631361038e0718285034e00bc07686430c6a1764330802710b6114c1048009005e03b40c8801b03d21f44904812f0b49082600d80190c861764330894f0e661f443b783fa821f44e40908f7a81c7069c31a802f01da190c2ec8661004e1f44087812f0c8618d42ec86610fa21e84229875703fe052c4118027032247dc0f48553290a2484444875d0f7e1dac3dd8bdd0c222ec45929541055a0ad415894d10d560f2436980e304122e8c109821f0e961e5210fcc4f1906322c63d831913b9084e47388f1240221bc5d5843b0d421f9c62542098412083e3a7874d17e1082621a879511ce23c4427886f06d21f9c5c340e388a647dc444863503fe052c0718c4918da31ac6378c73063a2772071ca3b23ee1e544738899240227b40718cad127232ea097c19112cd043e0d3802f01da190c31a85d90cc21f44229875703fe052c013819123ee208c2a99485124230ac444875d0f7e1dac3dd861117622c94aa082b50562534435583c90da604bc08792c50f2a239c427920106d20e8c535412f94a629dc538883714c50326036836c80b3007ca78402f805e227c064805908a2507c1fb86fd157e1194a8f87cf02d65754933858103d21aec0ee931706bd0326064802f113e02ac55f8212819300bc44f845100b20a141f180ab041e031e00f8936805f03242a780590192031c226944b02c605a49e3802f0c6a04bc69681fd25ee1c240d982090aa61194a4086e5014630e41fa8481117908262ee938303b21b9461c412f80b20324063844d08ca512c94b833303b20754142855324ea218c08bc6e506d9043e41180b714be295c52e8a5911a21bd447f88910aa6364c52a40c78192153c087802f018e045c09781b317562dbc5d08ba3173e055e05e897e825f06cc52f8a5714ba28cc52a88d1064e0c2a08bd30514a631d46368c73182231ac19489d0821f031c01780c90c6a114c0ff814b068a2e745d68ba117462e7c22d849f0c4e225a071c9ed28f2104465c40c78aa60322017c02f00b203243ab944b029608842c080c70eee038c3a68173021e0f44a5f85e917de4b1c5f9410f8e9a2eec64e8a67065e23743af914f06663082071cc03180e2fc45de86410e9e1b5c1f2898e818f1d5ca25814b0c760fd4063874d02e62fbc4008b78818f300c5f88117170100be08780c7005e038c5f782971809038e07186a1287604ba087c0c9018e00bc3ab87d11476110431a8209179e28845e58bc516e61d7c0b985b30c52516419486f71092052c47f904b263621144b8402f979a031c0878bef005e3012087cbcd018e03240878b81145e055c603410f8c6a114c8fb81ff0296043c071c0e317e60cc43b3410f825e239c44c882d0c4e2f9a071ca8b065a1d9a063c21f021e031c064805907c21d34187829916fe0aa45f2855901c62f6214cc3e106620a6437b867d12490a663a68b790b6615dc350421f821e031c064821f0e9a110431a8cb902e651640a588fd11fe4c6c0ff8851108a02dc229840d184d087e08780c900b20c3c46e874d08820b8c611410f8532031c064858100b2087c3ab8b81064a18d45f8874f068607f408790908533032466280c700b20c3c61483290c6a1d5c51d834303fa0a62063c0c9068a0d2c5178a2d14320f843a68925064e1bdc1539537018d0d2e53b8a7511ba28da1a2c0c900b20c3e2c0821f83d2114c013885b12a6006c10f40c9819205da17cc01f19362eeca3c86f71145032600f830f034e1d5c9fa844d0192487c17c828702be0c8411690910902264a187c30f003e1f3cae6430f819201640d3858103d20c3c31b834527b50c3e00f844d243e3104384924527ea1d5c2f940c980b2069c2c0944f01921f3a17cc01f088230fc61d82e38b6615dca2c42e1803e310467793f50eae2002159c01f17c50aa619286fb017a0a9ca714215803e2df20d3c01f0fb2350a071c5bb01c6069c41e88f081f31f6407c415b803e2a3a02cc05902b6227c5c2815b00b20854159944b0296088444f8bad08c201845d1421582b6227c02c82a91756085444f8b9c842b08542a78ba12a5e2dba10ac635113e114c0ff814b174616cc10a86a08567056c44f805917550aa60ad889f00b2294c154854f14ad0aa60ad889f00b2297c21d82a9146618b44a294e3016e23f498d889b02964b149158a588553) (ReplayFast.packedGroup 6 0xdac0c6853f030106360c68f451efe18840e9831704860e020e9c3b30dea0f4a0c6c25f21e6133c29f90f68313017474486ad20f6097c79b41498f9e1934a06413380aa0fdc3ec8133029227ec46f414982660fdc02a87d9019a027455781cf0dca0174a9580dd228a15ac1198225062504ce1fb83f300aa0054066936f025e2abc0e78d051bca54ac08286cb0c1104be4fd87d9025e535c0c4877723ce3e4c13c9152825f1f641899145025b155402e40558aa2003419a833907e61f6402a81db025a4dbc125824d001e40442aa8667095e19ea096c339001a1fa41f9805503b20cd42a8812c80ab0ce400683f30fd20cd42a880550396210c096c7d9061204cc2aa812d0dca01747e990432212403c0f88621080e0e6c1f183cb08760b749084055867200343ec844f0aa2155409a8f3303be1b9402e8009025e3e1476a82512536136c1b540158aa2033400a81cf03a606340a48555083e015493e811680ab073c0c68191039601520e3c44f169608c4a0795568293033400a8517039e064c0068335067208c45b087d90aaa04be3728874802b03341b38015001a0cd419c83f316c21f6401e81df13ee059201ec7e90aa2176c31c892b0dca01740048ed506d6473c04f401586ce19242a885550292077c00a84c30a6e150420f812f0c72002454e401586ce05240ef80150aaa19242a885a30ad24a6c01e81c70596049c67f41c797aa4a7c1b6403d8c92168c2b485a7075a071c01e839904a5071e2d383ad0c92168c300887f0c2a184c30881df02061f14aa0844f0fea0bdca5e4149802a15541b380cd03b2052420f8055020602042a88555001e12b40e382c10eae404410d42c187e647e41428b60838f003c2568bd5058212e41664055807a007416588f500a905262aa855103d6004c00d815d0ad254b416484ad0eae05242158bd50582071c31c91cf043500561b386490aa200141a9801b002a0b1416181370a761f8454e81d907d10d4e1b3841f06a6077c7998ca7009e05e4300887e883f130c2a089f886a740442a8855524fa0d9c0668353002a007425c823104350d4e2aa8103026e2034166c21b07ee19f210dc05d0ca2014e8cf91b726ca3e0200ac5510aaa49f41b380cd002a00f400e81371696013c082854103be40443ab8676802b005410d86490aa215a402981d902c618e465385370c35014e2b4815d002600542a8855524fa086c1b386492a5a05240ef8417083e0d4c1669011024e036ca0186390e76473c29c80530ced19f63ec867b813e0daa33bc65100ba08ec8cf91b71f02133c1ad442f9f02097c88242c98ad254b40a4841705910d9e066809d01222abc9c0815d001a0d9a11dc05d0ca245020ebc02b0aa218e40668aaf0ad2025c28b836703ae329c29b8a9d083a10bc11d821a86cf04c42b48097012254b40a4841704760b32153c185054d0d6e1ad831706cd19d621d94c489af135c43888a70b89007e00f93c88627007c189400d803e003209fc01f027d198e00f880480c7007c031405d803e017232dc01f28e1194e00f8b7482bf007c0af4651803e4fd2209c01f0825193e00f8c308c97007c922463f803e31a231ec01f1d0918ae00f8eb28c4b007c7784623803e34fa310c01f18c103ce00f80f28c3f007c55b45fb803e2b122fbc01f181517ce00f8acc8bdf007c54645d5803e33ba2e8c01f19b1173600f8b668b8f007c53f45c5803e17522e1c01f19bd170600f8b408b73007c64c45b7803e325a2dac01f194916c600f8cd08b5f007c5744599803e2f5a2c7c01f161d15e600f8bb88aef007c5fe4565803e2b6a290c01f1961143e00f8c188a1b007c63f44cb803e296a260c01f159d126e00f8c708933007c5774497803e2b42249c01f15e511f600f8aa088bb007c57a443d803e28fa21ac01f1881105600f8c248823007c61f440d803e30ea205c01f1641101e00f8b4687c7007c5a943e1803e2cd21eec01f16b50f5e00f8a1087ab007c4fe43d3803e316a1e5c01f165d0ece00f8c5e8753007c62b43a3803e335a1cdc01f16c90e1e00f8ce28703007c6514375803e330a1b4c01f18c50d9e00f8cce86bf007c53d435b803e31621aaca9709590c2e18588d086a3003c00d882a869745a412d90e2868b17740f1433f8cbe141a092c7d128961f3a056c0ad024a4efa194c94326a50c9631a921702ad0c7600f855719810c662a7929a861f1a5c9d740238f461e94011430d821a0d9a14dc41505350b8e03984c6857f007c6004297852e0c3a158c01f1725082600f8209168e32f400f8c71198248cc56088fc847704c49b342098412155c3ec801f001a0cb402c420997ee300c104823b246623f444d862b17dd08ee00f855716c9082600f8557174d055e0d3854f034e00bc07685d90c8618d433087d1056200840f4899f18561b9410782e30eae055c1b5830d04761b548a08209067e14fc29b859884772eec5f28c0316fe0f5415441578e120dac0ab86d523b2471c2e382be82af32cc65c8cc5184e08ec0ab42e38e121d5c962895523b246944a691cc841f083c5d1874b17550ad615a82e2861f3d6408a8fe885c71bb440c91750f12478a15fcc230df232ba15ac747118620648e4878f22ed0ac62a981a6854f00d4134429983262b9a134c01f0eae2d8a10fc01f1a85038e05785a48193007c4ae4035803e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c4298c2f05de1d22042c333066e021421e85ef0dee056a042c033066e132c1999419286e4f649e68853000a30bc38682e7010a45fc824836123dd0216001830908fe049c1d881dd07a900ce1158337066611941848033010a17bc21e815b0dee1114001813707ae087431487af11fe211415282a3016e0a041b995d4826f0cdc042815b0bde0ccc21e822b06121bdc95088ff108a1fbc6ee85c70e6a1b642a6835e810b08ac19b83330612021405b81371042040420585cd0dee1114152884511fe356c1ee41378456085405b80ab088a3f8c094941f25d21bdc152884511fe1ebc31482768253111432585b1054a18a49dd408580660cdc19984650612021409481e92baa494c1b98281042a02ac47d82b282533e2411583091042040420585cd0dee3f8c3a483e30c161a141ee8629189a246a042c449066608ac19b846506120ba4042837303f62084080840b0b9a1bdc22283dd0c524f3a080c129042a1bdc055403388ca11242438033035207ec1999219001e004499e86a30de600144d681011e5e0a340a6817b03ba001c09b864915921f2c3e74129842a04a4055414d86660c2419b822b0de6112401981a903f6053438483d702b615341af86d90239053620885ef0baa0e6c094c0b920de4a8208ed227254104262df88c48203199c8be40fd92ae02e45ac40e591de039437c826681cb33cc66d40d9963a1bdc5ab40c395be2ddc37b8be6818335845f2408f96462dac5aa405b810a016c0f5841b08ca023c6aa81010252030c241804901b204fc9568f0d07e20eac016408f810a07ac0478c5101ca56ca047c085000e1bcc02d81e9011e030c0609378811f021421681e908ca01dc036959b05fe26a408e80070de6186430389550a6a28f4694408580b60cdc19980850902001c047895503d203062a78036810b016c19b82ef0666030420d84290212003c07e86b9010a1b92084d423031103f69b5925e81830ccc177833700b603040f4818d014e154c01b40c18902001c04789550a9e03f2047c1e90c1e181c0af866120224b8c36b8ed4810b154c0f4803680b7016c1fb80850182120407e402d805a071c007808e8183016c1fa8181085a119408482ff1a7201dc9b7814d0d8a030c02680c106d50426042805b07ea0fdc0c082fb0a920dac372805d018238fc14992ae810b0604042836a8183200c0ed82f2810b016c0c086e507ea07ac0f6808500ee0bbc9b7801d0186023c0df804d0182284a042c05b03021b941fa83f7010a17640ed82d10212252403c8237098d0426168829305e5021602d842d0c1e181c23286610902245a02dc181083611942a08487252e120c0da80850cbe1b941b588031f1213cc036805a810b119420d8483036a4a5ca8581810ac2042404281e90c0e001c0c686f300b64f5caa44085821218640f5841b0c0e10a40f6829f07060e9492f927f03ca021429a4181883611940c08483020a0fdc0c081eb03da19b40ca801d00ee071e01693751a52369a0cac0070de6003c061854d26f1060619b82ef066606020c4c4f31dc61ae20c0c1eb03da19b40f48553032a057c2408189030215343d84195887a17bc00386f90a9a171a0c6c4f3279a1ae20c0c1811a82098c6a3418983d234ec279418183d21cdc67a4149885600141c141379abe0a3c43d412fa82a1ea2093c09f0902409c0db8f5681f71d2c21a40df86f207f206bc5b30b5d027e11c81c103723c8203dc28508960ccc03d80df058e08ac449858f0156111c22a86f3254223f4428944f0f9e0a2c12481770be215e203dc28700f6018a04bd1f7006d00f61f5803c80570d24015403d804e0f242b2803507b216dc1a495e7005700bc0b5845124ce542490b80ed032a310c30085ff0326274c2d5807303b9009e0d1862a802b03ec0138097005608242aa844f012e00f401380fb002a154406b828529ae14c43ea825d06d6201c097809e81af155404b803d01f600542a88313024e166406b813715f624ac0f181492022397a0a4ce99030204be3a28a9a824f03ec04b803d004e04ba06bc44f019a040c2a0812702ca071c0ee81e5003a371c93e90110301025e2aa80fb0fb20cd401e80150aa21b9402e917906d615cc1378e991a0500f607d8015013a1f64372805d001204d48bc8035228a0c4c238866507b216da013c0cd0c92009c557815d001a075a013c0d70056005404b8ad70aa2077494d80fb0fb200f4328875700b209a48d58471004e131424f8216807b005404b81e301f600f206bc015012e078c07d800d007b1f6401e4097802a1544066851701ae025c006816d1aea08c425c8a02812f033400a8517012e035c0c980fb0aa2071c09dc7d90c7e09a2099cbd5253d03ee19c844b002a51ac24140558752090c2db402b90b600ac06d845304fa07ea00ac01500aa04cc09d80fb2742074c3e380fd297a052209dd4d712d21f3c07e820881f704cc02a80150276062404e81db00ba1b943ab86510476471c07d835a82770a14082813b05fa11a41fd41898266015400a855113f6074c3e380fd031a1f3c32685550312086c42d823c84370f2402e81890d6608f4025828f026e077c2a385ad281a1d743cc88e724020766055858f0aee1f5c15941d38fb20c4c02c418d93f604cc02a80150aa21f1c07e8d0d0f9e11dc32687cb0aaa01740c482930d46) (q (ReplayFast.packedGroup 6 0x9740198193031615dc0768dd9057e210411380292ab21eec078816d02ca0bc40f68722849f1bf42bc824b049d00fe233864d007e15da127c015050e1bf4158824307ee094c148824f0aee097c326803e84bf1bf415887b9057d093e18a84791c31084e484920101a2084c2c742278dae093c1dd92e10ce6199c3388227057e1d7c38891de84bb0d242318c46842702aca2b8276807f0f6401f80aa81a300544d7825308960084017816b2a12485c65f83f701da0344301815d0a2e007438981dd042601b4621834d25ce5502129c15f04a3005414342498892103a06ec0dd1751091e2ec81de848b198c29040bd817a0aca120c62d220508c6325839c844b1a044e9421ba7e200ca015c3f3005506ce99b8484833f06b479041898cd61d6206ec74d01b9053e36b83e50f2903763a78ce680bb155c02e837b02d1017619b814f0152053c02e944f066e1dbc1bd83ad1cc60624a1b80dd0dca4d8c34b850504622b6413a414f80ba0cdc3dd814f075a1ad20a7c05d066e1eec0a74151844a143a089c3e507de130202ec11300ba02aa089c11300ba300a089c55f043601741fa837b033e054436b86e50eae044c59b8c7b011a224c695944b0e1206cc4eb93811efd044e1b585d30dae044c3a791c70cbe4792089cb5d089a34ac90f8113187905460f7821b00ba1b5c37283f506f62eac0a8875702ea08ee1079040833f157409f418991be4f340cf8e8d04aa24fa02ec21b0312155c1bd83f50792017411d813e80bb1d5c1fa855b0dca017211dc23704731a7413b42378dae15da0c4c557046e1a241bd8189289e2bf211bd38f0f9d08ce11683230f3d08c6260845d0bf62664249422584fe1bdc5d4421d8c66142c253421b8aae0cdc9c7949680bb19442f387f300ba471a106c10d2a12055a07ec29101fa25ea104c1b7035a405a0fecf25034a3cb20ebcf8b0e4a3e320e9cb3d0ec22d7a0e3c1c7075211841ba41c788b611641b441bf8fa61944a7641a982a608320cfc94121b904d62b884d682671f4c1344117889e009c5a5823107160b1a081c027248102062c1858520d5009e2ab802703523252013c13503520ce4013813f0a9e47dcaf240278aae009c0d483392bc9009e0df81c701020de42aa94af0672009a040c555295e0ce404080278dca009c3ec805d22f1020606d81c7019a06fc14e810310fe180c2ff8601295e1b84227855503520cd419c81171242074c0408e992742152ca5e87d9033d0206040853f03ae1084167813306d6173c79a41d78fb21f220e9c7d50dca1fcc02e91ca822f071c06681bf053a1b842aa8f4100fa045a0e3c1bf089e523c0d483390aae57920dfc1a906720034a578175080626020dac6290ef906a62ab8014810b172c042419584da431a0c6c6470f0d03d61f380f483030cb41918414828f051c20a831b0bed05363e78244828f0c4419383a8826f04dc7a88f52826f1afc26c84d3223d04a6a18812922561374896412989a6135489a41278e9a50f4919412389023d7a042c3db010903d6320875f0b7e0b7a042c76108be1d2c41f8d73073e2392019c2b1066604dc10a818d010a00cc19b83330612049c0a6819501ea048c13f85cd045a0402091c1770dee001c0af847f08ca0c241168fe30246044405c85c107c60f344ac83b71fbe149429682e90866051c2a241238dee548442288ff115a062207ac0f508ba04fc26084970dee494c05b812281eb0c2407a81c682470f34116830906ca0edc0a587090a664f6a07ac1a9005e03b422286f7025208340c0862911fe204442288910fde0a944fa836b0bb61024347850d24222a6428f870f04e6142498380f5024504a611682f906ca146c09441a9816e02f492995d50ba214342d885b9029619fa0cac14d024e06340428333061206a40da8195037e02f42e888dd0a1906fe0df81c785c209fa0dfc445025208b4a5b850c82533f8c09441b588ba237426041a9829a049c1998309019204040c485cc829b049c0c68085066e0ccc18484930cb62ea42ea8fe3074605341c08821032b057c23f8337005e202c31b80ed27b6058c123829900c505362ea83cd104218dc1c393db029620da093c18d066e0ccc0a68493024e192ca0f8820824f00cc042815f08fe06342498127066e0ccc410941f2a12205c0b5926729921cf499292f71305049e09c8126829b057c23f808500660cdc0a681390156111437b8037024e15e403183d9032a1d2c13b41958dae1eac4e788fc829b057c0c6847f010a00cc19983090272053436b81950c7a0f64a0f9217102e16d4325861d0e8e52620cac61f283e205c0b592670c961c2439e922922e1063619981a3042a4ba405583ef088a491c13b4189873623741f04181975209fc4d3820c829b21040a6415b8a2209da0a6c5e528160d240f4829d10660bb40378eec826f0ac419b8286824f1a9ca054085866e0ccc0424033866e0ccc01980858902057c2f7843d0792056c222808507ee0f54923821c810b10f446e84ca80670ccc0199303279a4f64a1b808502be11fc90f8127029a10441cd8ba9017204dc0ac8386829b5064a1b93d9279a08ac0a686f70816143c20683590ea254ec0ac827b20810536a0c93cd029a143ca3f840c829b50dc9ec93cd260609fc2e680b90482056409bcf9b1f3209ec77f4127810a0ccc0199437279a) (ReplayFast.packedGroup 6 0x192c38480030aee0034061834904ee0c2431484450f5e23fc42281d90fd60fcc16490bf048a112423182d90e8e18a40de42c9804e154432582770e1200cc16441d98aa209dc2228577031e04fa061c1d902860fac013855101560c2413b86290aee02ac06186230ce90b262bb87d90e961b5c8f7803123b907662a8800d004e00cc2bb81a903b20acc2c7821510ca23fa144c28928b10b16223844515f90b063a5826c8477112c9c241d589d6169a0dfc2c9030b06fc1fb81db0dca0be4a24818503aa21f45d141d58eae083c8e34185830a06fc37282f928920fdc0ea81db0eae512c11d8b0b0e9e21f48e3423b837e1b9417c944907ee07543ab823b030a06fc37282c505f251240ed81cf03aa0bdc1fb82fb17e6083c0c281bf0dca0b1417c944907ee076c0e7875705ee0fd48f281f109023f448a08041065e0bf48f193ab0dce08f416042fd8ec204c453342fb82b221f481d42f9837e076c1fb86e50eae0374a1a91c710fa2fba17bc5ed031a14fc30080f6858b06142a781850aae06fc3728185039e076c07682c509021f344c2828b286a020489a88072aa2122a179d44914590b160ed8185037e1b941fb81d50eae0bdc3ab92bf28960ca407686e51c1a0bcc1459005058a28b49629449238d0b1616281111f92084c7df42f792e626140ad42f38eae1b941e2815a85df206ca4542e983da07ac33642dd8dea5272166c62d112906fe0df82c98aa606120dfc2cd059206fc0ed81d506524afca1a87f905b90b8622b919885bb0b7417082e708ae0b0e1618a2685cf28941058bc285c340dc0f88fc085bb0b748c98b0b08ae2c2216ec87d16150b468cf91c7043246da166c55703090b262a78184858f0cbc5e542c59f8604447fc42c384162f1215fd123225a086489a4255a242233488f41bf830a0c940ea8131263506160ab83f5030a02740d34199897e1f6a0c2c15707ea0fcc0ed8199030a4a940df887d04ed0666162815707e6076ca1a87570ca21b948e3415783b6055c143809d057e00fc1fb9437001a0b0c3ab8651286a0b148e3819904a90b1643e828b0b850b0e0ab8287057e0fdc006803f286e024404e81cf03b6144c37287570ca21b0c160c4890dc5095685c90fb04aa44e215fc157050e0054112c1430c460854055831f036a09da0abc225021a055c08680f8844b08941978576844b04341fb803f286e0a1c2bb815f0902032436b820d8ff242320abc1d503b60afc2378287041a055c0179217283e03b430085ff007a057411242bf88de579a15cc4c90b890aa626484a0854b132425d42a3899212da150c4df06d50a7e26c836a8117022c1b542998ba60daa146c5bd06d50a2e2dd836a84bb134c1b54213899a0daa040c081042501862d9806081fb255c07e420987e209720fec20903f909f6229835080571fac015415788de055a13cc10d064909d606d842484df003c270426d863a29da134c59d0e7d052620e8148826f1184150402380460e4a094c36b026e4a4409442678676009c1a042638b920daa12fca212bce098c1b5854f144a1bd412f42638aa6579a12fc32d061508e61058d53161104be01f861f01561b5c1f782390b1e09dc3a585cb0c5204bc37a8253a3ee0aca11cc03f0c3e02ac1f786d70471093e143923f02f5061e0c385850b06415a040c08120ca16248e4422ba0a2061c2c39130844f0a1422584650865084e83091ad0b0e46e2044c08906d506f637b89c680c301842bd874b0c52101444d94a08183030c060403d837a00f4103c1a90aed00f608680f901560acc10a803d055106f646a83f7042a0acc0b6952f015503f607e8c3681a34b5c0688a20836707944c0813e828b05040a280eb83be03aa0d5c1ab1451007e3f985e70eae05d4328801f207d0236046836a8353085413b81a9056200cc23288e1247e0f2430f925d015506a610a81a90af202ac1888277088a18a41ec874b248e06f44ff861e835347ec1a483f1042a0a0c18882d304ee113419e8abf1126187c05582b30c9e251ca71822b11fa23fc1c2889b11221d1c49a8d58817b02dc92980bc82db00cc96782b081d30f9c2df875f0c82158a025c45f02d90016002804b057203a40f680af0bd5063e1f792468317153c09f416d87b61d8441f8bc111ce17a4772415b82da47940ad91f282db05b43bf878b23ad05b68f387812395056e3c291d4824f1ec46ae8a2481e3345c5a780b9185903ae4be813e803f007c23e84c102b216ba00fc01f03520f82068c207140102ee199844b26fe4ff434b81b280f7163ca208276807f03442c78577002a0a1c075817707ca00fc158863b00f615e415983470176056a01fc6d701d605dc1f2803f0af2118c078870f0e220afc32687cb01561d7409340f181d605dc3ee88d7240248cc055403f85a6005414386d7065e090c3dc82bf04a6119c1c780eb052219349a0803f0902435470e92830ca24362075c29107ee1bf407582b10af2090c2bb80f1057e119c3269341007d03c637e82b101d61ee42bc40eb81e2112c377818f006608fc2bb875d01d60afc31287110f6a331c48640eb8896034400a82870dde15dc37e80f1031e08fc12983f7046a01c40f186d710823a6423194e90692003c00c87f70f7a1eec2ef854d0a9603ac30c82bd1c2a04540888f0081e3005437e83f704a6112c109824f0dde))) (q (ReplayFast.packedGroup 6 0x50d478883291f29005e0368099023e0484095830900d204346cc86450a9e315413086e5286a005c1548fc9244a150413b40179b3202b496a8ed9002e03bc9ef8d2303be0a3c23283f7089602cc1138949176253d42d0406d8132047c090812b021a01b403a81db04c2548c154c6e5286a3c02130c5530255076e024854f25a901d6095806d0aa60464090810d2a461b94a1a8f1080db026408f8119024204ac034810d0036003c036817907ee54d403a86e51fe245b47dd4075803600643368efd0ab2250a036c09900d201b403a81e307ee1f1204cc119024204ac1848069021a07a4226944b0c6a227c01781630042076c32180990eae119424181bf039634bc78a85a51a5a4a142ac8f490dca09847c042a590fa02da13cc2591f9209de7e282191f81096612c8fbf04263f0a12cc8cd129a3ef2118d4c90569076e19780dc825708c40954069821a01a42ee85db005e579c03485dd046101a603481db046300fc1908214805f00bc07641db80d20c2411881db0cbe02a2118c1210dca50d4106c65f1f09015e02b8bca809b013429592d4839f507c01e41b1865628ea095c10d065603e2079c10d05ce09dc5e14099865e0c541908c0c81271d8c3af8ca880d30cac086806904f203e2034c2c70662015e1058b1080630b0c84580571e6200c43b9825d053e423484491a7210d00c602b8f310586422c0e182c32116024c8498781212201a4018908c8127024c034908d09ea422402b8f3105f2421a049c069211a073c02b8f310586422c27190870126424445b856f10f222a415c409380d24d1c846406980ae0b0c84586d30f221e14842909306160b0c845878521261e2c84886d300ae0bf428340578586422c1068503211a500410682c3211606fc02b85590abe04fc049901905ae01a2049c20d037e015c2ac813f058606ec8454057841a06fc27582c32116015c049855b025604c409f81b10376413480c813d277a49ac04c83af26c2306c1184057841a06fc02b813f0a064234161908b01e61e1484983af00d103ce0df8057027e0b0c84588eb00d306c482640578a2a0834281908d09d64224358825910e64ac402b80f3054a01a4035904d075641ca079c2c32116160c2c282f72125015e10684eb21120b0c84580570b0216146fe904c80af0834281908d09d6422435884f7210e0b0c84582a500ae4dac079901884b30834281908d09ee421c34582c321160aa4438856f203242441be8834841b0b0c8458259211223341064259841a0b0c845894d210e4ee49ff41cf8586422c14585bf039e423418e8791210a09640df82d484b30b0c0e7908b211a1e1484985bf0b660bfc2d741cf8586422c14581cf0a060c7a0e7c2c321160a2c19382d9039e41342c2908909e20bec79841cf8586422c12c8f31039e42143c7934721210b66161908b0516424c2c182d8864f0b0c84585bf03150c7e161908b0b7e16cc2d7831d1e620b0c84582fb05150c76161908b0b0242343c2878b0f22424c848908524f63a22185d2591d110bfe161908b211a16043c587912122421493d81bf1d11096612c908905f64e2a12cc2c32116096412e42fb84b20b66274908884b30bec16c908701060b0c84582ff06164234744878b0ab249c412c909086170b6427a908685ff0b6484382c321160bfc84284f50f22423217fd09505f60b6484382fd212219441fb87d885fb1a9442a42fb85b2421c161908b21261e1427a908c85f30b0c25a8083093a141c360908b268e1b7c848856f116e21e445482f885b30b0c25a8083093a141c0d1908b05b221cc43c92b11152238c84986c10dbe4a0c848856f05f30ae43c785810b0a421468682f7875e413216cc2c3096a020c24e8507211622dc018909085ab156409f42c3a12a0b0c846865f046d0b262a8828685870b0c2cd8f3085870b0c276908909fe4d9484384b126624a447ce901903e214a49e9908f059615dc2e686f715f90b0e32f909484ef11bc5848325027e08445124245831e02da006c55700190766a1a91dc837b115c05b40bb8c6a02ea08ec205161102ee017948b01d9009e23781bd144e09dc1058b0b04f2009a05bc1bd144e02dc13b80bb156609e4061c2c3161502ee05b81bd144e08445e240b797e22fbc05b8b79088a06f4513832101762acc1f7808704ee1b5c54c8bdf018615640538f5f1f0a4f947aa40c384ee156437240b7837a289c13b8bef065e1b5c5f880b7171e11941998285252e030c58581e9289647dc5ef862d0dea5264107891d06ee0b5472040c3837a289c05d8205156502de5f78bf101762acc0de8a27016e081458540b7837a289c13b8221278e47dc5f980b713422f7a05dcbef01762de436b81bd144e0cbc13b8bf111ba1bdc5d1889f023a2c2a05dc6d7037a289c197827703b21f345f88bf301762e3c3dc8bb507ea091444f8b0b088e2a64061424597e62e3c38886d71746083c3ab83e522ea0ed48c040bb86661bf41078757017645020ecc277289e08ec5c78bb504861ee45f9864708ce54d49a0820f0eae443a0dec55704ed03eea1a87988187153c5ef402784222aca006c0ab001a030c0de83f301f611bc2a880270c961c243ec83eb22fd06f607d82770aa215dc09f81bd086e063a0dec027042903ee2a88277004e0c242bb864b037a10d431480fb138d06f605580270aa2) (q (ReplayFast.packedGroup 6 0x1f3a015c1a7002a25ac3e9802b07e61d5c0d38651001a06048a8402b92d61f4c0d3800d00560a9c1758551051100ae12a896b0fa6069c006819303ba052c2d68593005604cc02c81b508e2127424d82170afe032a015c2550b2625ac3e981a7001a064c0ee802b094a02ac2a8858f2536131409b80bf0a3a027c154425584aa064c0f183f307ea069c00680150503060402c42558326086c0f14249a86a083c168423fa32e46c410991c6845b1dcc14f91a2813302647be4035837e00d409940b18122017405886ee84370fd43ec41f5a2c213f48aa41b1801a086a0b9c1b1258905668fd81a6829f28b451286f5046607bc143814f143203bc38480bf1fb21f34545837114c200141fb8a6f07b23ee20a7ca2d144a1f5c47f87ef11fa1fb437a8233047e2a2c0a78a610dfa0f3c527414f8e960a1c0f7815902e628a42ec867f14de08b43ae814e831f04fc0fa8a2d144a1f5c47f87ef0dea08cc223823f031e2a2a11fc2870bda53642a141f5945a28943eb89010fe21bd411984470c5e07bc1438a1901de1c2405f8fd903ea1f343ce4233945a03d62238a250dea281447f87ef01ea1b5c39640f584661c445128447140a23fc3f788fd0fda289437a82870aa608fc50d8a1f108e11943b08309247e0f6407a813e847f287c50e94490ec21d341e8879484671c445128447140a23fc3f786f50c5e0a1c50d80050aa62874a248847061208bc09f83f50c7608cc50c422f87ce0c2a116c46307ea064c14a84ef03c6010c945422b8aae3dd405d822f045608b2117c11502363ff47e3804d045b46449cc86e5237508ae17991bb0a9e4a42114c19325d9081e3348a0883e72a0c50a80bf14850346068813e83d744741f9805883cf104c0a141b58eae194418f4137a2ce0afc8ae40198032028a06bc89f004100c61158321006102c620b8b3e813f11c412a406595b2035c4ea403d88ae17e201cc7cd1be1001600283a706920fc4224955b0491001614385530e5e47ec1a4844900121b94002870912aa08b400182c305da3a62002c2870e5e47ec3728009007a16040128005145a1f34184834908c60fc4224835705222184a24809f016208a42198d8b056e0abc6b181b50e8e00e472780290142165c1b64039850228b49428e79026e42a48ce918d1f823fdc3488039045e1adc0324137826e3f3c7d18fc51f2a1adc34a806580ca20a209bc519141a2a145418a4903ce483c0f98711026e23da058ce990585027e143802523f61cbc002834907e21124a0582bb057a0b5c001403d86920fc4224803d040e02c201ec03d06c60fc42248287004a47ec39780050692118c0f581b30bba04fca6488c9188612e4268823f013e35b438f895483d70fc4224940b0692011492f82bd03d60ba49de942b046902c68fd82870e5e00f442083f10892502c0128005145a0d24058822d05760af4a2481b505af36747408d510a322052116c2d7050d00f6397834907e2112401e820704590b5e3848955036908b605882870dca197c1b6952326da01c411a42299d3a3a0410c93651d5e16a46904207a4fa56aa0dac65f033d02c640382c2807b154c14340058f9a0d2423183f10892250c07793df19d6001400e82f110c24a541248385016217ac42082091b1612cc302860d00120b5c19f8e990052167c0c48228804b0a1c31a944b278e227c0a5813f004a289c517874b0096287c2a9800903d211248fd8463069217ac15680af1a610096143822115162a1444f813f0b96189c1438a2d2896052c012874b0dea1ea447e889b0afa154c22b4027850e081c116802b007a04ac01f80ab01f2188c0da8026845b0a1c96f8577035304bc0d44207850e507c96f91f7040d08ae260822d0bf5061e0c3822a85070cb45164181830215da11cc5e716e1067e11c8283033e23348c74239a32a471410991ae81e703cc11c8a2c866f14f4ace4239944a1bd451740f3847203cc02b86f517990cd643e80c28657358c2f5431f863e3e42193cf91053e46aa18fd1ab26ca470a035c06b09790c768e785e2862b197445f430b85320c063a68d0e85ff0bfc18088cd10623de2180cf730ee646ba07bc64326de1f0c07b42ff9efe471412e91b485fb3e2c8df936523510bee17c8f791ed625347bf42f985f246543b9919a85f34e6414f91c485ef0b647b98f7904323daa16cc2d9232a09748c742d9853e4d948d7419f8506466a0cec13d254d024e04989bc81b34c040ce408f811e2bf437c80d882ab05540db81a51e5505560cf901482a7054c0aa8b00858f4a4481a42c3846a4e2c01442bfa6ca3d8a154c21708ae1482144c5770c961c240a3914a81f71c24325914a81eb0a6407d40e981ea06940744283929a08648da4277821a086a05ec0b9017a163a025c5cb00950986145944922690956894913326ca3d6a113c5ad0bae51243cc4037831600dc09f81db012d00de01b81db8aa204fa01bc18b093200dc2fd85af089a04fc31b845d088a52341444037831600da08fc0b9023d04861428469244220ba08fc28306222722059cfc104323f22056c2bf04aa084c4a6912a81333e144a68f6c80d31504034407580ea3fd47fc82131ffd01d603a8ff3129a3fea03ac219119a3fda036cf7d1f0a23347ba4069a6de14fc1804067837e019a00bc0170132047c08c81210256153c2a9810d0dca) (ReplayFast.packedGroup 6 0xa1c449813f007e1c24325844d006600343ab8651228e476490f8194804f009c30f406b803a0b22013c01d050e00340139591004e00fc10a80270b1e00fc2bb806b04fe0544a9c406b804e0074143858f007e00cc2bb800d1f55009e0358027044901de00e82870fb200cc2bb800d028e1b5c8a2406b803a0a1c00a801d050e1f64006828107e61f640a180330aee0074143800d03021bac8a2944904f602747ad4069803a0a1c00687d90c56100488e406588c647f43774063803a0a1c3ec800d062601944e540558636018a019c6e5003a1554143403197aa4d12000c001003a00c414340018066007414381db003a1f542bb80330c7a079c0558287001a022c000911d065a050a000c01d050e00341fc8001020a1cc43a0827501ce0de49d7820300d238da000c01d050e036c0f780cd052218f4006831300ee3ecc2c08b6121ba015403180010ffe4ac40359133097e130c2a8808d053a045c0528f5a811700ccaf24077803a0a1c00686531095018e31688950aed00ce00e8287002a00c60068551013d009e128801d818e009c1ab8033025601dc00e803100c61254328875708ce3d640ab88e080ef00cc063858f007e04ac01383570aee0324080403380ee04fc28580c7006e19240af8139004e0d5c0bd93f924a618dc4eb80d4804f02b408680f902ee01dc08680af011617cc0198465004e093a045c0af00ee025c2fd8177015615dc08f808b0b1d025e03b80af027e043404b40af82ee02ac2bb803f039e163c057811f042902be1fb816c815b11bc063409187be05da03bc577021a08142c792dd00be02ac03b815902ee110419788dd0dae085454c825280ef08142c780ab021a01dc07681a30ca615e42df876307b6022c0bb82df08821d342f4835c8117043401340778aee4b7403b81a9118101de0d18577021a05dc03180ab088201dc2bc8c1d0e1e0cbc46e9211042a025c1594077815605dc16d80b680bf01dc02f801d0112062c08680ed051a00c408680a70dca50d42f18f76811301dc02f801d031600c40868089014e1b94a1a8f291f0a06bc0914089821a01dc02f944b014200740c5863500621b943219435041a19847bb8481038a3d7a041c17f177e2ef40308bb480ef154c02f401d80be512c9e38049021a11340f480d70176227c01781630a4e154c3ab8643090211e42ec8315005646f45d880af0a2e00740f180730ff2092202fc10d004e04340484031821a00c40178087006d00c6018808b0bb602b42d6810d004e044c2bb808708ba13042d786290dae0c02018c05f015a020c0868087016204fc8fb81b1027e47dc2fd93f90c6e118c086815911c2037c018405f815a017c8fb80770a9a022422e85fb0a16494c31b86490a5e14ac2bb80090dee2a741de82d880bf0434226805f027e022405a80cb017a34b43008919261a2a44ac140cb816a0434056805f027e022410f84bf0c92020c06980cb1522033a069c10d015a168c01380e0819f04fc22681e9036607fc4be84770c0a319c6f640bd819e04fa05ac10d015a017c09f803301a60b4c05a8c530179017e2c080ad021a11340d1812b007e15843258709097e06c4041810d226e44bc08a878300be0a8c7f388851a5a50cc45481f9224a0ae42b8902681a7120410f4077a4a6034c226880b27f247dc31b80ad0106507c0b18517138a078c06f86510eae06c414b807702e102b6041810d2896021c0c580bb0cbe02c40568477039600bc31a80bb0cae197ca258163113e035c9e3844d03d2153c2a98d310012038a056c08703160434041802f0c6a02ec32f80b1002e195c9e3944b0092035c293889f089a07a40f18517015a02bc2a98009062a14f45d884790251033e04180cb8386060a05ec1c3022a07047f540b5838611ca058c02f07ea4d22048c1b1007e025c04840ada4a64fe440580d3027a4bb400e8191005d02462bb83090dae0acc0bb8ec90155008604880ad016202d43e8802b0bb6064c231834515ae13bc0ea8095013637a41048b3f26be0d3c19e802102f102d61fa87d0816300ac2ed8198815b024401585db032602b43b787db04360f0a056c7cf012300ac048855f001a398c0c98ad707920c4c0f540918056154c10f407ba892015e02b8a2c80b3115c01ac2e7161100ae01585d90a9e00d40c9805907e61fdc44f86d11b720e240f180432a460ca401d86e5098601c449e8a39046a124413392f90536241c0564059805617642a78035032601640f184ef2b86548c31a832501ae1134aca4059805617642a7803503260fd40df81df2536259c372836d0a7e150402c834304ce0a142348307075a1f4417740598bb20c9402c80c3286a21f489a40598bb2153c94d87570fa205cc19391d4806b155c015c02b00b201ec0d3801512d6024401a80b5013d0246015807b016206fc0d3809112d6064c59f8421006a03fc06780bc806b2abc0ae8034817b01ec0d3805912d6005404f40b1834e109c1a78aaf026203fa04fc7d5030203ea03dc059005606fc0c9846301620a1c02c8159092a163c01f80ab042a05dc31880bd115624043f8807a80b300340d3803f036100ae02c828700561fdc031402b80b20a1c015803f04ee19443ab8059050e04ac01583f508c6064c7ac81dd0ca21d5c143812b007e120c0fb811b1f5d016601583f5001a398c3778417120a)))) (q (q (ReplayFast.packedGroup 6 0x8447a80570e121bcc00384a90122002422586ef17aa005c19b8a2501d6078c0a583c907ee005202bc069224644d414f8f54807750d401086e5012e04fc14c808d1eed008602e86e5012e008401d80a7030a12e413482b4804300ec0508097014e019c065806f15861b9404584b90102008429d811f0216016c02b40218dca2b0c04b803b0102028405381850972022c337807f014a1c245ea93e3252e0ad409780210ee902060538185011612d429b800b023e10a42119515025901fe053806701961b9402b403b814e061456186e5012e022c0f080432a4600ec039866f00fe329c076802f286a020401a812f814a0624381407f8c1204bc052807f252e1c22097c101006904b6037828f014503963af80e482571d5c962868c8187030c8b4821922b1030e25a82130255027e6098ca680af030c02b8335289208fc81d85752325025612f8a2e80e306f48cd40358186015c01a83352892115c8c94059806a030c19a82e080830164061400b8082002c0df80b100e60254038809f0dca0a948d6409f813e04b44a6826521dd04b613290f4813f45544a6915e8083002c0df80b100ba16040d1809f013601040228043005607840978133026204b484b8135213504ce815902f0dca2534818412d8b0204c4369812d26de167c09991570f0a456a099c6d3026a0d2a098c1330b3e4554098915e826704cc37291588267160437280cb025a45a48bb853f0ae2162c06180c703a504be05881bf013e010c0f08041013600ac022800b025e4dbc2cf86e50266095c87e4133819604dc099901b203e253480e4133a1fa07c409941379f423e8c4a68f9e82674b240998265215104ce4a6857121860e5459e41318ae202da097c7f900860104065809b0056011400580b1025e1e4413890ac825f46348d690391f8a15c40f883d9167904b68aa915f22c204d4816409f80ba013c051400b801613f402e812d008e06fc09790af2132027c051807104ca41da04fc0b100ba04b427e812f215e42b404f89610f1642ca097c0b100ba04b424e81bf025e457c0fa8131013e25843c591648263127402e812d037e07d402380a300e2096c870412f89fa01740968047025e13dc051807104ae43da097c79109fa02c402e812d008e46b427b920d0f1a46c2096c04700e61394051401994ce115c0318a248023004400c412ba2ae23348aa41298f1e1e348c941258b3e0ad2091c28f095904863668230800308ac000403980720002079c0f30001035e06b8000823f0c540004117848e000207bc0f7000102ee05d800082270bbc0004105844e0002081c18d00010406192800081ff1b7400040fb843a000207cd48b0001039e18c800081c7267c00040e18442000206fc9730001036e489800081b3150c00040d5a8960002069c59100010346a9a8000819f4e7400040cda78e0002065d31b000103269948000818f17b400040bd8c86000205ac655000102c62ec8000815f175c00040ad8c8a0002055c5dd000102963e68000813f1564000409d8cc2000204bc65f0001024632e8000811f1964000408b8cae000203bc635000101ae319800080d301a489093991ea501a63b9894d1e9d018e2a7800080ab06ec0db8f78803b000430986050c1a10c430b801d00a90126047820512a9007600e80490012000432f85dd0a02156409f81751a6e06dc6d840498002007432f87a30f4200242ee85d70a02157c2ac813f01a21cbc99480491a6606ac102843e80931e840248087035501260db81ad1b5a03646e9401d8002007444f860503fe002416a80010cbe002428084ff1a6e06b40e08dd71cee4eb4251935b1df50076000865f00ba02ec302820103fe01244eb92ed282200242ac8757003a04fa02ec5570001015633085530629007e4e9801e809f154c000403f83160002019d4bb0001009e5e186f51795007e4118000803b083ca394015945e287c1208a1c8003007c000803302d1000600f8033004e00540d18577015657948fb8001038e050c15982b101220152000c027002a068caf28453003a0a1c06d81fb10fe18140f4801f00021cc40278120803f00fc0198015034600741438555003d00fe01f846b0066009c00a81a3003a0a1c00680db00c6017447095d505620b9413e93ad084e01a43b78c1d25b60f1c1148547077101a600e80330ca200540d18577050e00342f08ad9062e44e2031c03f006600540d187d912d61d5c32885e115b2475201fc033002a068c01f83fd027500fe013801d050e119c0818033002a068c1ff4033802a068c01f806b062601a4019806b007e00540d1896b00c500ce00e828700d600fc18980330aee00343ea83a1228901ae013812f0aed00fe013801d050e535c00a81a3007e57941cb8000807f009c00e828729ae00fa013c01d050e009c2a8864a804f00cc00e8287004e1f3c0358709025a477201fc465001a0532013c027003a0a1c082800d08da1c842a89265271e0c1418184190aaa00743848027002a068c0198577050e1f64a8593ab289208e2013c0ab0aee0854013858f0886091400a402780ee007414388930c9600cc0068709042a009c11b913e804f0c8c2bb40158c3e00741438551003a0a1c00a801d0e12192c0138287001a20740c08027804e00741438893027e1134137800d007e48fc0b58467024a1aa201fc01d004e) (q (ReplayFast.packedGroup 6 0x2a4052802f00c6034a00cc06300a9005e03180190016004402e81bf015203b4052802f27be03bc22586ef0eee005c4d181872642444a00cc0190016004402e81bf015203b4017802b0136011402186e5002a0b2c0f080311a2e2f9419782608063002c008805d037e02a4076804d04f2118c37784172a2900ae005801100ba06fc05480ed005600541c880310516011e0608fca8063002c008805d037e02a407680a5005e02e407e82c501e201849db8a508057004400581bf01520294015803100ae1ddc00b804680af00440df91fb0eae3ed49b1933700c9013638480a500161ddc00b8fb101ca3eb2018c00b002201740df80a901da0294017804d08960e44377803109721ddc15a404d817203f407882c500c229440a5817d00cd00ae008800b00ba06fc05480ed014a00bc0c4802b002e011c026838d06190136225848f1691011e7d88fa90f123e9a015c00b002206fc05480a50312199c231829500ca17f408395be80330044023800b037e02a405284f7095e0624404804709ee12bc35282b480230064008802b07ea47ec24a81e5033a078a015c063003200ac0ef804f253500ae00c80630016013c09140198022047c00584a900560294045809100c6013c29b8071100e006445f81e3028a4e2c03e8065034100ae02780110152047c25495050033047c02e801107ea015c00b82f3001626140d591a11f060a7c8e44011809e02b4005811f0022201c00c809d090207940f1813d271601f4ace81a10ce6199c014875505690066005811f0a7e0244063801903c60484ace4019823e002c1fb89850eae056a008c00b00c6047c25480110122257c25580e703ca0fd4686815a8023018c08f84a9015a002c081809d090207945db904703120ad2006c0552399002e08f800d001612d403180b100ba004403b80d5089a02ec06b8d2d0392013c015809f14710046008804f00550046027800d009a06fc00584b500c602c402e83290166004408880751c1a4a5c0934011801a06fc058805d009a002ca1a80630652030c07d801101f204a41ec801880230344058800d00ba004402681bf001612d403180bd299212e42b3819f0a2e4db4ab6895481f312d407c40fb896a1d5c96280f9a33e086411f404d80c613dc95f400d816204941fb83f501f60a4c02680ff001a120407c86010eae4b1407b816081ff013402e8a2d024a0fdc07d82930dae02263ab92c5218245041358f80809b04941fb83f5002e013409981312959013609283f7041e04941fb87570112043407d81311f02046c08a8fd1009a402a07dc0fb0266043c08b8125016212a41fa83f7275a4dbc07f811301b204bc37386b302c1044e9ec817081ff04cc0878117024a02c425483f500c60fdc9d6805d26de0074240847b08ea03fc0898bdd086604d4384895523dd04d6155816081f704cc0878117024a02c425483f507ee4eb49b7801d026a120423a80ff02262f742a08137055a013ca1a80fb0222402a09bd3d902c104d6058812507ea005c0278056826704941fb820e821f04941fa80b109520fdc2c081cb0b3e1d5c0978017021e12040ad4131809e50d2087c757034604c408786d701b9043e814810f026a449a098d14122861e0489a412f8eae0174254936f145a4b140ad86d7090210bc8a04125824a04bc035813101f104be05881e503c60644092816503da00740278389025e00d2092c0b103c607940318757009e4a6c09284a88263018c05881e503c606440b281ed003a013c097c3890952024429e40e98e9a110407440b983e604bc68b80b916ad04be0f98d171869007620e801c825b15a42f1411f809e1b92085c62d0c4e2a2207dcf051f9a1dcc7e840b3896a096405940138a6e018c02e8013001e553426388bf0cce19c4aaa8c510e0d014627c805081d70174076407180e203ac757829f1d0103ae3b993991cf901c66908d1d129a345202ac5b30b7e04fc544814f141d000e001807101d60bfc04b91dd106246fa028c08f016a4a6c028852b0a464c3c45f866b00aa0504058856c81d703ac00182f7012e0bf2069ca31145e08cc5004071800601c437282fe80e3025c7c5405580a205048fa95848007000c372849d05f601547bf809700c614fc0eb8be508ae2fba02ad39900aa04542a0900680ab4e6402e849d00c601c4512400380c601540018ec71d0e1a6c0e6400380aa000c29b80fb12be21dc0699291238a020417a91d881f70154372919a81d71a6c037c0630955015602a8f6b00de3e1c065c06312bd0206031938b253603aa037c06f0f163de2037c0cb0b2a01bc94d815500fd01be065858d1a4e000c07d405580de015404080cb80c621da04cc0ad0a6e22fa040c0810b2a018c94d815480ab01bc040877300c64a6c02a903c81031dcc04091e904e642da040c06300ff04fc058887680df1b4c17c8097235101a627d92be80cf02ac0f0405b812e479a01dc0670076016a033c03b23b9016e8f58729229500ee01d87250e56453201dd1e10e4e451201ac099045a472c9cc91988003000401a821310623db201acf8526ca468a010c423247e00b200ac05d0e1200543728021012e23d4254803b01221bcc004803509022f540f18007066d00d604b88f50dca00ec06b8034802b005404b86e5004223d402b8709095215043e8891125e1005601d80970dca) (ReplayFast.packedGroup 6 0x474000401b80ba006a007c0ad001d00de02f8000806b0174024403385ba0002018c7b1000100ae02e8196804b1e0c00040218306000200ec05d0ef500669718000802f01740534015810e0002008c205000100361088000800f082c0004005865e0002001c3310003013c02e80011452018c010800b027e001c5128a2d0216000c54480f5002e0032001c05d145a000451494490022018c010800b027e0a340038a252192115c001801d000a00c40628175058d000e02e80630042002c09f8007004a00ca000c003012e017400180210016018c0008597002a03542268025027a006200ac05d145a5124372805d000e0084005806323ce00c43b080050039000e02e802100c6002c09f8a2d00060a6437294492395000e02e80070042018c005813f144a28b40018a890216512407a822f001b283c0128a588007017403180150042002c09f8a25145a098c22b800312aa5124446802100c6038c948892b0061000e02e8063144a115c010800b027e098c00192bf2329001e02e800700422a4c0058063001a00940c78a16801b017400380211526018c5128a2d0dea2a2c3a58fdd11fa1fb4005813f0b9626e4530400780ba28bc0568021014a0034111806301c212343d0803527360c3c351805d00c6289451686f50dae001c0158030806b01745168063144a1bd401080a5001a002c09f80db0ede28a42df91d1009e0042006c05d0042036c3ae80e1014a018c005813f145a00d450c89550e1203bc06f800d149a02e4188833d1f59003602e806301de2894a718fd911fa003405f87ed07b621345074035815a017401080df08960294246870f01b61b1c3ae80e100c6002c09f8a25145a00741ed8039009e0934a2483ff0dca0a6449580350dea2a245268457048643ca01ac05d007628b2010c035009e0174010887d14e100d602e802104da28b40318a25006a282c3eb88ff112223f444d804f14e200841608036806b01740318a25004209b43168a2d0dea040409f803514e20b043d488fd11fe226c448804f006f01740318a250c5a28b437a803c806b013c14c402188de00dc021803500420102021c05d050500de02e8a2d065a018c01b813f07da00d421d804108b2017405b87191ae5010602e8063006e04fc1f68a2d059a289201dc5f50e5900de02e846f0202017404a8a2c806b0174517403380ba28a451780e9143900c602e800b018a017400592c50eae05d4820402f80ba0fc43729169035e07040dc90651eee028481d402d812e12a2015c3f10655008e02e800b0201008602e8a2108b628c200cc033262a033a006c05d003100260048023034a020c07540098016066c3bb804f00460a6483380970041000602e8001001a029c000c02b011e000400480210dca00b433d803f035a34d418e402d8056000402881fd007d00ae3728035005a472c0158f7d106202048d9402d8dca00b4017806d0ee609748dd402f810200d2016c6e5006a00ae065815a8047002c01b402180c6013c08f906d005641a40109063042620c40114021811e00046ea8dd7013200848e7812d00e65532015c11f20da25343b98023a0be4afc79640219e5a013c3b9939920d2417c010806303fa01fa010c00109ce01449cc905e803b28240c78a6c803728c41028b148033345c10340178e9a22aca1d8108802300042f1400f89020272000c0ab0dca017400780ab0001003e0e8800e800302c4005810100f6025c0318041234621dc04b8063001604040008d4901e6000a007c097001b013c031805d0ff2003403480bb001601ec02091a2801b0d5405d80590017003c00580a501a200e43ab820f0896018c38480c123dd002e006800b002e003c02e8011001a025c19e80a8802f025c11d400b801a002c05594348017003405586e5001600343bb805b0027209c4cb400f87ee00340078481015650d43ab820f0dca4792007c00d015600441fb83f5030a003c005808f016a004c4c286790192343406386730a720084011401381b6003404b80ab0dca06141fa83f70022002c00992f30036006400b88f50075006e00986670cd6002c00680b5011e0074055801107ee0fd40c2800f098e14dc00d802d1c09004e02e800b001a02d404780ab00220fdc1fa8185001e1b9401580190a8200bc009823c805f1b94a1a837f1d120464044402b801a02ac037400f8dca3a64126824b0cce003c9b480188023018c00840198eae083ca1a8052802f1ddc3ab809301ba478c7c788312381004600680ab00221c240608003012e1fe40ec4011801a025ca27400d809e1b94031805d001600bc0068019024e005c008805d0666383200cc01100ba00342a0800b005e0ca495f8278801b00ac008805d001600bc00b8329001a00c400c83c500e61a1440382e317aa005c00881bf00ba002c051952303c20a3c23193c1077e0c1c20b82cf067900c695f80108057004402e85470a7e002c0178329001a1fe495f801980ea044413c400d801a002c008805d037e018c00c80c701b6034401c87150ff23434225870512aa04aa00cc00d0016004402e8a29145a00bc3bb81ab00321fe436b91c8801b002c008805d145228b401781bf001a018c00280190dae1fe48b483e5140e297c1198a60801b002c02e8a29005e029408180d1047601ac3ab92c50e12255400640178022017400b800b037e))) (q (ReplayFast.packedGroup 4 0x2bc05b808d2892004c00d8761020a23b444582a108ae018c0004013a89202340068013014a1b947c24009800a005c009800d034600240cd80a503f9003e002800d002e035400981a312fa018c01580b70b96003c0188709008d003e00a800f016e172c0098017130200144be81a30336180407b8607001a120423a83ff06de256a00ac00d002e004c4be817d002a0364002800d002e0354008801b16062c4c04280b6802b003400b80d5000a068c009897d00c600ac012400f802e004c006800f13010016006801d23f6007405b801f0022003400b80d500262c4400a80051e31007605b800d002e0354009801d003e00445888b010dae1d3c00a8f23269a3c7a00fc00d002e03540a9401d87de00342318017002611241b183f106920524a648c43078200a46b680151a220bb200bc017016e025c0278299003a009c0068017014a052c0d180110032006c58994490e9600bc0258b02803b02dc2e5800d002e00dc009801d012e008200ec063001a005c013816f02ce0334009801d003e01e40278f410dca00b2013c04f0532005400b80130eae083c04b8f7a804b1c2400980350049005e027808d00261b94a1a8f848027013c0d180168013004c004400d801a018c05b8bcd17862f2c013874b1fba00ce47f87ef0065002e005803e8003) (q (ReplayFast.packedGroup 1 0xcc3eb40038002000c011803e8007001c5888b13000610e4a5b800700c62c22002c00b0003003c2d68005001a005c06a81a30022006458183db0012) (ReplayFast.packedGroup 0 0x63000200140018bcb17862ab40118b05179a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38651 : (runProg 6 (evenMask 217) (s38651,get4 s38651 0) p38651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38651 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7155,(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R (R Z4751 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5306 u15 15) u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6398 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z139,Z3644,Z7499,Z139⟩,⟨Z1042,(R Z4872 u120 120),Z1042,Z1042⟩,⟨Z1650,(R Z5621 u120 120),Z1650,Z1650⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z3878,Z7618,Z332⟩,⟨Z1197,(R (R Z5060 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u104 Z1862 104),Z5966,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2779,Z6725,Z2779,Z2779⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4236 u15 15) u79 79),Z7727,(R Z533 u15 15)⟩,⟨Z1353,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1353,Z1353⟩,⟨Z2189,Z6164,Z2189,Z2189⟩,⟨(R u60 Z3055 60),Z6871,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z7210,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4773 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5447 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3716,Z7519,Z189⟩,⟨Z1116,Z4916,Z1116,Z1116⟩,⟨Z1733,(R Z5694 u120 120),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6582,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3990,Z7645,(R u16 Z370 16)⟩,⟨(R u20 Z1213 20),Z5097,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1950 u40 40),Z6006,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2833 103),Z6759,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4356 u120 120),Z7757,(R Z564 u79 79)⟩,⟨Z1384,(R (R Z5238 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6952,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7280,(R u65 Z62 65)⟩,⟨Z936,(R Z4809 u120 120),Z936,Z936⟩,⟨(R u29 Z1507 29),(R Z5501 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z6472,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z268,Z3769,Z7554,Z268⟩,⟨Z1138,(R Z4959 u106 106),Z1138,Z1138⟩,⟨Z1800,(R Z5745 u126 126),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z6650 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,Z7675,(R u65 Z441 65)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5133,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6050,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4486 u106 106),Z7794,(R u16 Z582 16)⟩,⟨Z1409,(R (R Z5258 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2253,Z6260,Z2253,Z2253⟩,⟨Z3245,Z6995,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7364,(R u1 Z99 1)⟩,⟨(R u20 Z996 20),Z4837,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1568 29),(R Z5579 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2484 u80 80),Z6500,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z290,Z3854,Z7579,Z290⟩,⟨Z1171,Z5016,Z1171,Z1171⟩,⟨(R u104 Z1845 104),(R (R Z5841 u106 106) u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6680,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z485,(R (R Z4198 u15 15) u79 79),Z7699,Z485⟩,⟨Z1323,(R Z5179 u120 120),Z1323,Z1323⟩,⟨(R (R u104 Z2082 104) u120 120),Z6106,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u60 Z3006 60),Z6834,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4666 u106 106) u126 126),(R Z7839 u64 64),(R Z614 u80 80)⟩,⟨(R u60 Z1426 60),(R (R Z5279 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6358,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3382,Z7159,(R u1 Z13 1)⟩,⟨(R u16 Z790 16),Z4756,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1470 29),Z5420,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6406,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z159,Z3651,Z7503,Z159⟩,⟨(R u93 Z1077 93),(R (R Z4887 u106 106) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),(R (R Z5634 u106 106) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z6554,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R Z7622 u64 64),(R u103 Z345 103)⟩,⟨Z1201,(R (R Z5064 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R (R Z2784 u120 120) u126 126),Z6735,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z537 u15 15),(R (R (R Z4248 u15 15) u79 79) u126 126),(R Z7732 u64 64),(R Z537 u15 15)⟩,⟨Z1357,(R (R Z5224 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R u60 Z3062 60),Z6876,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7235,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4778 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5462 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3729,Z7525,(R Z193 u84 84)⟩,⟨Z1121,(R (R Z4924 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1737,(R Z5704 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6596,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z385,Z3998,(R Z7651 u64 64),Z385⟩,⟨Z1217,Z5105,Z1217,Z1217⟩,⟨(R u104 Z1962 104),Z6014,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2847,Z6773,Z2847,Z2847⟩⟩,⟨⟨Z568,(R Z4396 u106 106),(R Z7762 u64 64),Z568⟩,⟨Z1392,(R (R (R Z5243 u15 15) u79 79) u120 120),Z1392,Z1392⟩,⟨Z2240,Z6224,Z2240,Z2240⟩,⟨(R Z3179 u64 64),Z6975,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7286 u64 64),(R u65 Z66 65)⟩,⟨Z980,Z4817,Z980,Z980⟩,⟨(R u93 Z1527 93),Z5510,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6478,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z273,Z3813,Z7559,Z273⟩,⟨Z1143,(R Z4964 u126 126),Z1143,Z1143⟩,⟨Z1818,(R Z5769 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6658,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,(R (R Z4124 u15 15) u79 79),Z7680,Z455⟩,⟨(R u93 Z1281 93),Z5151,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z6062,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2949 60),Z6815,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z593,Z4556,Z7821,Z593⟩,⟨Z1413,(R (R Z5263 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2257,Z6272,Z2257,Z2257⟩,⟨Z3261,Z7016,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7382 u64 64),(R u1 Z103 1)⟩,⟨(R u20 Z1000 20),Z4844,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z294,Z3860,Z7585,Z294⟩,⟨Z1177,(R Z5037 u106 106),Z1177,Z1177⟩,⟨(R u104 Z1850 104),(R (R Z5852 u106 106) u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2682 49),Z6684,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z496,(R (R Z4206 u15 15) u79 79),Z7712,Z496⟩,⟨Z1330,Z5186,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6124,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6842,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4704 u126 126),Z7844,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1430 20),(R (R Z5284 u15 15) u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,Z7115,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7165,(R u65 Z20 65)⟩,⟨(R u16 Z794 16),Z4763,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1477 29),Z5432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3675,Z7509,Z172⟩,⟨Z1095,(R (R Z4899 u120 120) u126 126),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5645 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3886,(R Z7632 u64 64),(R u16 Z355 16)⟩,⟨Z1205,(R (R (R Z5069 u15 15) u79 79) u120 120),Z1205,Z1205⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5986,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,Z6742,Z2796,Z2796⟩⟩,⟨⟨Z547,Z4316,(R Z7740 u64 64),Z547⟩,⟨Z1363,(R (R Z5229 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R Z6882 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7242,(R u1 Z37 1)⟩,⟨Z926,(R (R Z4783 u15 15) u79 79),Z926,Z926⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6452,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z7534,(R u65 Z227 65)⟩,⟨Z1127,(R (R Z4928 u15 15) u79 79),Z1127,Z1127⟩,⟨(R Z1762 u106 106),Z5720,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6632,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4025,Z7658,(R u104 Z392 104)⟩,⟨Z1221,(R Z5113 u126 126),Z1221,Z1221⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R (R Z2864 u40 40) u64 64),Z6794,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4444 u106 106),Z7779,(R u16 Z572 16)⟩,⟨Z1400,(R (R Z5248 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2244,(R Z6232 u64 64),Z2244,Z2244⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7334,(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z4826,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1532 93),Z5526,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u16 Z2442 16),Z6484,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z281,Z3820,Z7567,Z281⟩,⟨Z1147,Z4997,Z1147,Z1147⟩,⟨Z1826,(R Z5797 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6666,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z4136,(R Z7686 u64 64),Z471⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6078,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨Z600,(R Z4584 u126 126),(R Z7826 u64 64),Z600⟩,⟨(R u60 Z1417 60),(R (R Z5268 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6286,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7024,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7391 u64 64),(R u65 Z117 65)⟩,⟨(R u20 Z1004 20),(R Z4852 u106 106),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u16 Z1623 16),Z5603,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z6520,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3864,Z7590,Z298⟩,⟨Z1181,Z5046,Z1181,Z1181⟩,⟨Z1854,(R Z5868 u126 126),Z1854,Z1854⟩,⟨Z2731,Z6694,Z2731,Z2731⟩⟩,⟨⟨Z506,(R (R Z4216 u15 15) u79 79),Z7718,Z506⟩,⟨Z1336,(R (R Z5210 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨Z3045,Z6850,Z3045,Z3045⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4734 u15 15) u79 79),(R Z7850 u64 64),(R u16 Z682 16)⟩,⟨Z1440,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6378,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,Z7126,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7203,(R u65 Z24 65)⟩,⟨(R u16 (R Z798 u15 15) 16),(R (R Z4769 u15 15) u79 79),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3708,Z7513,Z180⟩,⟨Z1108,Z4907,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5675,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6574,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z3981 u15 15) u79 79),Z7640,(R u16 Z361 16)⟩,⟨Z1209,Z5090,Z1209,Z1209⟩,⟨Z1943,Z5994,Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z6752,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4333,(R Z7753 u64 64),(R Z560 u79 79)⟩,⟨Z1380,(R (R Z5234 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2229,Z6206,Z2229,Z2229⟩,⟨(R (R u60 Z3077 60) u64 64),Z6906,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,Z7259,(R u1 Z41 1)⟩,⟨(R Z931 u84 84),Z4803,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),(R Z5488 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6460,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z261,Z3763,Z7549,Z261⟩,⟨Z1133,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1133,Z1133⟩,⟨(R Z1788 u39 39),(R (R Z5734 u106 106) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6640,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,(R Z4044 u126 126),Z7670,Z406⟩,⟨Z1241,Z5128,Z1241,Z1241⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6030,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u49 Z2895 49),Z6801,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4464 u126 126),Z7785,(R u16 Z577 16)⟩,⟨Z1404,(R (R Z5253 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2249,Z6246,Z2249,Z2249⟩,⟨(R Z3235 u64 64),Z6987,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7342 u64 64),(R u1 Z89 1)⟩,⟨(R u20 Z992 20),(R Z4831 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1555 29),Z5546,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2472 104),(R Z6492 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z286,Z3828,Z7575,Z286⟩,⟨Z1158,(R Z5005 u106 106),Z1158,Z1158⟩,⟨Z1833,(R Z5809 u126 126),Z1833,Z1833⟩,⟨(R u20 Z2647 20),Z6674,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z478,(R Z4182 u126 126),Z7691,Z478⟩,⟨Z1309,Z5164,Z1309,Z1309⟩,⟨(R u104 Z2067 104),Z6090,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6826,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z607,(R Z4649 u106 106),Z7834,Z607⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5273 u15 15) u79 79) u120 120),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2275,Z6350,Z2275,Z2275⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7030 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7494,(R u65 Z127 65)⟩,⟨(R u20 Z1008 20),Z4858,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1641,Z5612,Z1641,Z1641⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3874,Z7612,(R Z323 u39 39)⟩,⟨Z1192,(R Z5053 u120 120),Z1192,Z1192⟩,⟨Z1858,Z5958,Z1858,Z1858⟩,⟨Z2750,(R Z6708 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4228 u15 15) u79 79) u106 106),(R Z7722 u64 64),(R Z510 u106 106)⟩,⟨Z1347,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1347,Z1347⟩,⟨Z2158,Z6150,Z2158,Z2158⟩,⟨(R Z3049 u124 124),Z6864,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z715,(R Z4744 u106 106),Z715,Z715⟩,⟨(R Z1460 u84 84),(R (R (R Z5301 u15 15) u79 79) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7156,(R u1 Z8 1)⟩,⟨Z722,Z4753,Z722,Z722⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R (R Z5308 u15 15) u79 79) u120 120) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z141,Z3645,(R Z7500 u64 64),Z141⟩,⟨(R u29 Z1044 29),(R Z4874 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),(R Z5623 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3879,Z7619,(R u103 Z333 103)⟩,⟨Z1198,(R (R Z5061 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u104 Z1863 104),Z5968,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6726,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z534 u15 15),(R (R (R Z4238 u15 15) u79 79) u120 120),(R Z7729 u64 64),(R Z534 u15 15)⟩,⟨Z1354,(R (R Z5221 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2197,Z6170,Z2197,Z2197⟩,⟨(R u60 Z3056 60),Z6872,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7224,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4774 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5457 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3719,(R Z7521 u64 64),(R Z190 u84 84)⟩,⟨Z1117,(R Z4917 u120 120),Z1117,Z1117⟩,⟨Z1734,(R Z5698 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6584,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z376 u40 40),Z3991,Z7646,(R Z376 u40 40)⟩,⟨(R u20 Z1214 20),(R Z5098 u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u104 Z1951 104),Z6008,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2835 u120 120),Z6761,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z565,(R Z4362 u126 126),(R Z7758 u64 64),Z565⟩,⟨Z1385,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1385,Z1385⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6953,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,(R Z7282 u64 64),(R u65 Z63 65)⟩,⟨(R u20 Z941 20),(R Z4811 u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1508 29),Z5502,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),Z6473,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z269,Z3773,Z7555,Z269⟩,⟨Z1139,Z4960,Z1139,Z1139⟩,⟨(R u103 Z1809 103),Z5746,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),(R Z6652 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4096 u106 106),Z7676,(R u65 Z446 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5136 u126 126),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6054,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2939 113),Z6811,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4538 u120 120),(R Z7795 u64 64),(R u16 Z583 16)⟩,⟨Z1410,(R (R Z5259 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6266,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3258,Z7002,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R Z7369 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z997 20),Z4838,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1580 93),Z5580,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6506,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3856,Z7581,Z291⟩,⟨Z1172,(R Z5022 u106 106),Z1172,Z1172⟩,⟨Z1847,(R (R Z5843 u106 106) u120 120),Z1847,Z1847⟩,⟨(R (R Z2678 u84 84) u124 124),Z6681,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z486,(R (R Z4200 u15 15) u79 79),Z7700,Z486⟩,⟨Z1327,Z5182,Z1327,Z1327⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R Z6838 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4668 u106 106) u126 126),Z7840,(R Z616 u80 80)⟩,⟨(R u20 Z1427 20),(R (R Z5280 u15 15) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6360,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3321,Z7095,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,Z7160,(R u1 Z15 1)⟩,⟨(R u16 Z791 16),Z4757,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1471 29),Z5426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3656,Z7505,(R u20 Z160 20)⟩,⟨(R u93 Z1082 93),(R Z4888 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),(R (R Z5636 u106 106) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),Z6556,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3883,Z7625,(R Z347 u79 79)⟩,⟨(R u20 Z1202 20),(R (R (R Z5066 u15 15) u79 79) u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5980,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),Z6736,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z541,(R (R Z4250 u15 15) u79 79),Z7734,Z541⟩,⟨Z1358,(R (R Z5225 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨(R u60 Z3066 60),(R Z6877 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7238,(R u65 Z34 65)⟩,⟨Z883,(R (R Z4779 u15 15) u79 79),Z883,Z883⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),(R Z6446 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z7526,(R u1 Z195 1)⟩,⟨Z1122,(R (R Z4925 u15 15) u79 79),Z1122,Z1122⟩,⟨(R Z1759 u106 106),Z5712,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2574,(R Z6598 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u104 Z386 104),Z4006,Z7653,(R u104 Z386 104)⟩,⟨(R u20 Z1218 20),Z5106,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 Z1963 104),Z6016,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2853,Z6774,Z2853,Z2853⟩⟩,⟨⟨Z569,Z4402,(R Z7767 u64 64),Z569⟩,⟨Z1394,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1394,Z1394⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R Z3180 u64 64),Z6976,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R Z7291 u64 64),(R u65 Z67 65)⟩,⟨(R Z983 u84 84),(R Z4819 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5514 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),Z6480,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z275,Z3816,(R Z7560 u64 64),Z275⟩,⟨Z1144,(R Z4972 u106 106),Z1144,Z1144⟩,⟨Z1820,(R (R Z5770 u106 106) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z4130,(R Z7681 u64 64),Z459⟩,⟨(R u93 Z1286 93),(R Z5155 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z6066,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2958 60),(R Z6817 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z594,Z4566,(R Z7822 u64 64),Z594⟩,⟨Z1414,(R (R (R Z5264 u15 15) u79 79) u120 120),Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z6274,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3263,Z7017,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7386,(R u1 Z104 1)⟩,⟨(R u20 Z1001 20),(R Z4845 u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1592 93),Z5598,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z295,Z3861,Z7586,Z295⟩,⟨Z1178,(R (R Z5038 u106 106) u120 120),Z1178,Z1178⟩,⟨(R u104 Z1851 104),Z5856,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2708 113),(R Z6688 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,(R (R Z4210 u15 15) u79 79),Z7713,Z497⟩,⟨Z1332,(R (R Z5188 u120 120) u126 126),Z1332,Z1332⟩,⟨(R u109 Z2128 109),Z6126,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,Z6843,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4714 u120 120) u126 126),(R Z7845 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R (R Z5292 u15 15) u79 79) u106 106),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,Z7121,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7181,(R u65 Z21 65)⟩,⟨(R u16 Z795 16),(R Z4764 u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z174,Z3677,Z7510,Z174⟩,⟨Z1098,(R Z4903 u126 126),Z1098,Z1098⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5646,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3902,Z7636,Z356⟩,⟨(R u20 Z1206 20),(R (R (R Z5071 u15 15) u79 79) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5988,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z6743,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,Z4318,Z7748,Z548⟩,⟨Z1368,(R (R Z5230 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2223,Z6194,Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6883 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7243,(R u1 Z38 1)⟩,⟨Z927,Z4800,Z927,Z927⟩,⟨(R u93 Z1499 93),(R Z5477 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6454,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7536,(R u65 Z232 65)⟩,⟨Z1128,(R (R (R Z4930 u15 15) u79 79) u106 106),Z1128,Z1128⟩,⟨(R Z1763 u106 106),(R Z5721 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),Z6634,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 Z395 104),(R Z4034 u120 120),(R Z7659 u64 64),(R u104 Z395 104)⟩,⟨Z1229,Z5121,Z1229,Z1229⟩,⟨Z1970,Z6024,Z1970,Z1970⟩,⟨(R (R Z2865 u40 40) u64 64),Z6795,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z573,Z4448,(R Z7781 u64 64),Z573⟩,⟨Z1401,(R (R Z5249 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u60 Z2245 60),Z6238,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3211,(R Z6981 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,Z7336,(R u65 Z71 65)⟩,⟨Z988,Z4827,Z988,Z988⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6486,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z282,Z3823,Z7571,Z282⟩,⟨Z1148,(R Z4998 u120 120),Z1148,Z1148⟩,⟨Z1827,(R (R Z5800 u106 106) u126 126),Z1827,Z1827⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z472,Z4138,(R Z7687 u64 64),Z472⟩,⟨(R u93 Z1299 93),Z5160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6080,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6822,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z601,(R Z4593 u106 106),Z7830,Z601⟩,⟨(R u20 Z1418 20),(R (R (R Z5270 u15 15) u79 79) u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2262 60),Z6288,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7026 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7489,(R u65 Z118 65)⟩,⟨(R u20 Z1005 20),Z4854,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1628 u64 64),(R Z5604 u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z6524,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z299,Z3866,Z7591,Z299⟩,⟨Z1182,(R Z5047 u120 120),Z1182,Z1182⟩,⟨(R u104 Z1855 104),(R (R Z5871 u120 120) u126 126),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2734,Z6696,Z2734,Z2734⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4218 u15 15) u79 79),Z7719,(R Z507 u106 106)⟩,⟨Z1341,(R (R Z5211 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2152,Z6142,Z2152,Z2152⟩,⟨(R Z3046 u124 124),Z6851,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z685 16),Z4736,(R Z7852 u64 64),(R u16 Z685 16)⟩,⟨Z1442,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6380,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,Z7128,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7205,(R u65 Z25 65)⟩,⟨(R u16 (R Z799 u15 15) 16),(R (R Z4770 u15 15) u79 79),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1487 93),(R Z5439 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3710,Z7515,Z182⟩,⟨Z1109,Z4911,Z1109,Z1109⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6576,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z3982 u15 15) u79 79),Z7641,(R u16 Z364 16)⟩,⟨Z1210,Z5092,Z1210,Z1210⟩,⟨(R Z1945 u40 40),Z5996,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u103 Z2830 103),Z6753,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z561 u79 79),Z4334,Z7754,(R Z561 u79 79)⟩,⟨Z1381,(R (R Z5235 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2230,Z6208,Z2230,Z2230⟩,⟨(R (R u60 Z3078 60) u64 64),Z6911,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,Z7272,(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z4804,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1504 29),(R Z5489 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6466,Z2382,Z2382⟩⟩,⟨⟨Z262,Z3764,(R Z7551 u64 64),Z262⟩,⟨Z1134,(R (R (R Z4935 u15 15) u79 79) u126 126),Z1134,Z1134⟩,⟨Z1789,(R (R Z5736 u106 106) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6642,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4054 u15 15) u79 79),Z7671,(R u1 Z408 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5129,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6034,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2921 113),Z6803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z578 16),Z4468,(R Z7786 u64 64),(R u16 Z578 16)⟩,⟨Z1406,(R (R (R Z5254 u15 15) u79 79) u120 120),Z1406,Z1406⟩,⟨(R u60 Z2250 60),Z6248,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3242,Z6989,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,Z7346,(R u1 Z90 1)⟩,⟨(R u20 Z993 20),Z4833,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1557 29),Z5554,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2473,Z6494,Z2473,Z2473⟩⟩,⟨⟨Z287,Z3829,Z7576,Z287⟩,⟨Z1161,Z5007,Z1161,Z1161⟩,⟨Z1834,(R Z5813 u120 120),Z1834,Z1834⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6676,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z480,(R Z4184 u126 126),Z7695,Z480⟩,⟨Z1311,(R Z5173 u106 106),Z1311,Z1311⟩,⟨(R u104 Z2069 104),Z6094,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6828 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z611,(R Z4652 u106 106),Z7835,Z611⟩,⟨(R u60 Z1423 60),(R (R (R Z5275 u15 15) u79 79) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2277,Z6352,Z2277,Z2277⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7495,(R u65 Z128 65)⟩,⟨(R u20 Z1009 20),Z4863,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1643,(R Z5615 u126 126),Z1643,Z1643⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3875,Z7615,(R (R Z325 u15 15) u39 39)⟩,⟨Z1193,(R Z5056 u126 126),Z1193,Z1193⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨Z2754,(R Z6712 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4229 u15 15) u79 79),Z7724,(R Z511 u106 106)⟩,⟨Z1348,(R (R Z5216 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2159,Z6154,Z2159,Z2159⟩,⟨(R Z3050 u124 124),Z6866,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4745,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5302 u15 15) u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2308 45),Z6388,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z7157 u64 64),(R u1 Z9 1)⟩,⟨(R u16 Z788 16),Z4754,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1468 29),(R (R (R Z5309 u15 15) u79 79) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z6402,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u20 Z151 20),Z3647,Z7501,(R u20 Z151 20)⟩,⟨(R u93 Z1070 93),Z4875,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,(R Z5632 u106 106),Z1654,Z1654⟩,⟨Z2522,Z6550,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z336 103),Z3880,Z7620,(R u103 Z336 103)⟩,⟨Z1199,(R (R Z5062 u15 15) u79 79),Z1199,Z1199⟩,⟨Z1864,Z5974,Z1864,Z1864⟩,⟨(R (R Z2782 u120 120) u126 126),Z6728,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z535 u15 15),(R (R (R Z4240 u15 15) u79 79) u120 120),Z7730,(R Z535 u15 15)⟩,⟨Z1355,(R (R Z5222 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R Z6873 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7232,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4775 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),Z5459,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6438,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3722,Z7522,(R Z191 u84 84)⟩,⟨Z1118,(R (R Z4922 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1735,(R Z5700 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6588,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3994,Z7647,Z380⟩,⟨Z1215,Z5101,Z1215,Z1215⟩,⟨(R u104 Z1953 104),Z6010,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2841,(R Z6763 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z566 16),Z4374,Z7760,(R u16 Z566 16)⟩,⟨Z1388,(R (R Z5241 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2238,Z6220,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6956,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7284,(R u65 Z64 65)⟩,⟨Z962,Z4812,Z962,Z962⟩,⟨(R u29 Z1509 29),(R Z5505 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6474,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z270,Z3774,(R Z7556 u64 64),Z270⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨(R u103 Z1810 103),(R (R Z5748 u120 120) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2605 113),Z6654,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4116 u126 126),(R Z7677 u64 64),(R u65 Z447 65)⟩,⟨Z1254,Z5137,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6056,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2942,Z6812,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z584 16),(R Z4548 u126 126),Z7818,(R u16 Z584 16)⟩,⟨Z1411,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1411,Z1411⟩,⟨Z2255,Z6268,Z2255,Z2255⟩,⟨Z3259,Z7003,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z7377,(R u1 Z101 1)⟩,⟨(R u20 Z998 20),Z4840,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1581 93),(R (R Z5582 u120 120) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6508,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3858,Z7582,Z292⟩,⟨Z1173,(R Z5027 u126 126),Z1173,Z1173⟩,⟨Z1848,(R (R Z5845 u106 106) u126 126),Z1848,Z1848⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6682,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z488,(R (R Z4202 u15 15) u79 79),Z7702,Z488⟩,⟨Z1328,(R Z5183 u120 120),Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z6839,Z3018,Z3018⟩⟩,⟨⟨(R Z617 u80 80),(R Z4672 u106 106),(R Z7841 u64 64),(R Z617 u80 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R (R Z5281 u15 15) u79 79) u120 120),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2293 u124 124),Z6362,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3323,Z7111,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7161,(R u1 Z18 1)⟩,⟨(R u16 Z792 16),Z4759,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1473 29),(R Z5427 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3671,Z7506,(R u20 Z161 20)⟩,⟨(R u93 Z1083 93),(R Z4894 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),(R Z5637 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2527 49),Z6558,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3884,(R Z7626 u64 64),Z353⟩,⟨Z1203,(R (R Z5067 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5982,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6737,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z542,(R (R Z4252 u15 15) u79 79),Z7735,Z542⟩,⟨Z1359,(R (R Z5226 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2217,Z6188,Z2217,Z2217⟩,⟨(R u60 Z3067 60),(R Z6880 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7239,Z35⟩,⟨(R u20 Z894 20),(R (R (R Z4780 u15 15) u79 79) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1496 93),(R Z5474 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7532,(R u65 Z221 65)⟩,⟨Z1124,(R (R Z4926 u15 15) u79 79),Z1124,Z1124⟩,⟨(R Z1760 u106 106),(R Z5715 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R Z6600 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u104 Z389 104),Z4008,Z7654,(R u104 Z389 104)⟩,⟨(R u20 Z1219 20),(R Z5108 u106 106),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 Z1964 104),Z6018,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6778 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4406 u120 120),Z7776,(R u16 Z570 16)⟩,⟨Z1395,(R (R Z5246 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2242,Z6228,Z2242,Z2242⟩,⟨(R Z3181 u64 64),Z6977,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,Z7308,(R u65 Z68 65)⟩,⟨(R Z984 u84 84),(R Z4824 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1529 93),Z5516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6481,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z276,Z3817,(R Z7565 u64 64),Z276⟩,⟨Z1145,Z4974,Z1145,Z1145⟩,⟨Z1821,(R Z5773 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6662,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z462,Z4132,(R Z7684 u64 64),Z462⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6068,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z2959 60),Z6818,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z595,(R Z4574 u120 120),Z7824,Z595⟩,⟨(R u20 Z1415 20),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2259 60),Z6278,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3300,Z7019,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7387 u64 64),(R u65 Z115 65)⟩,⟨(R u20 Z1002 20),(R Z4847 u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1594 93),Z5599,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6516,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3862,(R Z7587 u64 64),Z296⟩,⟨Z1179,(R Z5041 u106 106),Z1179,Z1179⟩,⟨Z1852,(R Z5859 u120 120),Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z6690,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4212 u15 15) u79 79),Z7715,Z499⟩,⟨Z1333,(R (R Z5208 u15 15) u79 79),Z1333,Z1333⟩,⟨(R Z2133 u106 106),Z6130,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3043,(R Z6847 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4732 u126 126),Z7846,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1432 60),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),Z6374,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z7122,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7183,(R u65 Z22 65)⟩,⟨(R u16 Z796 16),(R Z4766 u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1484 93),(R Z5436 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3679,(R Z7511 u64 64),Z176⟩,⟨Z1101,(R (R Z4904 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5648 u120 120) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6566 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3978,Z7637,(R u16 Z358 16)⟩,⟨(R u20 Z1207 20),(R (R Z5072 u15 15) u79 79),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1924,Z5990,Z1924,Z1924⟩,⟨(R u103 Z2827 103),Z6745,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,Z4330,Z7749,Z554⟩,⟨Z1369,(R (R (R Z5231 u15 15) u79 79) u120 120),Z1369,Z1369⟩,⟨Z2224,Z6198,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),Z6895,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,Z7250,(R u1 Z39 1)⟩,⟨Z929,Z4801,Z929,Z929⟩,⟨(R u29 Z1501 29),(R Z5479 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6456,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3761,Z7546,Z244⟩,⟨Z1131,(R (R Z4931 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1765,(R Z5723 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6636,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4036 u120 120),Z7667,(R u104 Z398 104)⟩,⟨Z1230,Z5122,Z1230,Z1230⟩,⟨Z1975,(R Z6026 u64 64),Z1975,Z1975⟩,⟨(R (R Z2866 u40 40) u64 64),Z6799,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z574,(R Z4454 u120 120),Z7782,Z574⟩,⟨Z1402,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1402,Z1402⟩,⟨Z2246,Z6242,Z2246,Z2246⟩,⟨(R Z3233 u64 64),Z6985,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3570,Z7337,Z87⟩,⟨(R u20 Z990 20),Z4828,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1553,(R Z5528 u120 120),Z1553,Z1553⟩,⟨(R u104 Z2466 104),Z6488,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z284,Z3826,Z7572,Z284⟩,⟨Z1154,Z5001,Z1154,Z1154⟩,⟨Z1828,(R Z5801 u106 106),Z1828,Z1828⟩,⟨(R u60 Z2645 60),(R Z6670 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z475,Z4148,Z7688,Z475⟩,⟨Z1304,(R Z5161 u120 120),Z1304,Z1304⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6082,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6823,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z605,(R Z4596 u106 106),(R Z7831 u64 64),Z605⟩,⟨(R u60 Z1420 60),(R (R Z5271 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2264,(R Z6290 u64 64),Z2264,Z2264⟩,⟨(R (R Z3314 u120 120) u126 126),Z7028,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7490,(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),(R Z4855 u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1637,(R Z5606 u126 126),Z1637,Z1637⟩,⟨(R u113 Z2513 113),Z6528,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3868,Z7598,Z300⟩,⟨Z1186,(R Z5049 u126 126),Z1186,Z1186⟩,⟨(R u104 Z1856 104),Z5954,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2748,Z6704,Z2748,Z2748⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4220 u15 15) u79 79),Z7720,(R Z508 u106 106)⟩,⟨Z1344,(R (R Z5212 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R Z3047 u124 124),(R Z6855 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z696,Z4738,Z696,Z696⟩,⟨Z1445,(R (R Z5298 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u45 Z2304 45),Z6382,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3341,Z7130,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7208,(R u65 Z26 65)⟩,⟨(R u16 (R Z802 u15 15) 16),(R (R Z4771 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1488 93),(R Z5441 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩⟩,⟨⟨Z185,Z3713,Z7516,Z185⟩,⟨Z1111,(R Z4914 u106 106),Z1111,Z1111⟩,⟨Z1712,(R Z5692 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6578,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z365,(R (R Z3983 u15 15) u79 79),(R Z7642 u64 64),Z365⟩,⟨Z1211,Z5093,Z1211,Z1211⟩,⟨(R Z1947 u40 40),Z6002,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2831,Z6757,Z2831,Z2831⟩⟩,⟨⟨Z562,Z4336,Z7755,Z562⟩,⟨Z1382,(R (R Z5236 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2231,Z6210,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6947,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,Z7273,(R u1 Z44 1)⟩,⟨(R Z933 u84 84),Z4807,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1505 29),(R (R Z5492 u106 106) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6468,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3765,Z7552,Z263⟩,⟨Z1135,(R (R Z4936 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z1791 u39 39),Z5738,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4056 u15 15) u79 79),(R Z7672 u64 64),(R u65 Z434 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5131 u106 106),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6038,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2928 113),(R Z6805 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z580,Z4470,Z7789,Z580⟩,⟨Z1407,(R (R (R Z5256 u15 15) u79 79) u126 126),Z1407,Z1407⟩,⟨Z2251,Z6254,Z2251,Z2251⟩,⟨Z3243,Z6992,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7348,(R u1 Z91 1)⟩,⟨(R u20 Z994 20),(R Z4834 u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1564 29),(R (R Z5570 u106 106) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2475 104),Z6496,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z288,Z3830,(R Z7577 u64 64),Z288⟩,⟨Z1167,(R Z5010 u126 126),Z1167,Z1167⟩,⟨Z1838,(R Z5816 u126 126),Z1838,Z1838⟩,⟨(R (R Z2675 u120 120) u124 124),Z6678,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z481,(R (R Z4194 u15 15) u79 79),(R Z7696 u64 64),Z481⟩,⟨Z1321,(R (R Z5176 u106 106) u126 126),Z1321,Z1321⟩,⟨(R u104 Z2071 104),(R Z6100 u64 64),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2999,Z6832,Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),(R Z4656 u106 106),(R Z7836 u64 64),(R Z612 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z5276 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2286,Z6354,Z2286,Z2286⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7496,(R u65 Z129 65)⟩,⟨(R u20 Z1014 20),(R Z4869 u106 106),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1645,(R Z5618 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6542,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3876,Z7616,Z329⟩,⟨Z1195,(R (R Z5058 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1860,Z5962,Z1860,Z1860⟩,⟨Z2757,Z6713,Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z4232 u15 15) u79 79),Z7725,Z512⟩,⟨Z1349,(R (R Z5217 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2160,Z6156,Z2160,Z2160⟩,⟨Z3051,(R Z6868 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z719 u80 80),Z4746,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1462 u124 124),(R (R (R Z5303 u15 15) u79 79) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z6390,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R Z7144 u64 64),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7158,(R u1 Z12 1)⟩,⟨(R u16 Z789 16),Z4755,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1469 29),(R (R (R Z5312 u15 15) u79 79) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6404,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3649,Z7502,(R u20 Z158 20)⟩,⟨(R u93 Z1076 93),(R Z4884 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),(R Z5633 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3881,Z7621,(R u103 Z342 103)⟩,⟨Z1200,(R (R Z5063 u15 15) u79 79),Z1200,Z1200⟩,⟨Z1868,Z5976,Z1868,Z1868⟩,⟨(R Z2783 u120 120),Z6734,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z536,(R (R (R Z4246 u15 15) u79 79) u126 126),(R Z7731 u64 64),Z536⟩,⟨Z1356,(R (R Z5223 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2199,Z6182,Z2199,Z2199⟩,⟨(R u60 Z3061 60),Z6875,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7233,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5460 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3726,Z7524,(R Z192 u84 84)⟩,⟨Z1119,(R (R Z4923 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1736,Z5701,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3996,Z7649,(R u104 Z383 104)⟩,⟨Z1216,Z5103,Z1216,Z1216⟩,⟨(R u104 Z1954 104),Z6012,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2844,Z6772,Z2844,Z2844⟩⟩,⟨⟨Z567,Z4378,Z7761,Z567⟩,⟨Z1391,(R (R Z5242 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2239,Z6222,Z2239,Z2239⟩,⟨Z3176,Z6971,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z7285,(R u65 Z65 65)⟩,⟨Z979,Z4815,Z979,Z979⟩,⟨(R u29 Z1510 29),(R Z5508 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2411 109),Z6476,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z271,Z3810,Z7558,Z271⟩,⟨Z1142,(R Z4962 u120 120),Z1142,Z1142⟩,⟨Z1815,(R Z5768 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4122 u15 15) u79 79),Z7679,(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),Z5143,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6058,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2946,Z6813,Z2946,Z2946⟩⟩,⟨⟨Z585,Z4550,Z7820,Z585⟩,⟨Z1412,(R (R Z5262 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u60 Z2256 60),Z6270,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3260,(R Z7008 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z7381,(R u1 Z102 1)⟩,⟨(R u20 Z999 20),(R Z4842 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1583 93),Z5592,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6510,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z293,Z3859,Z7583,Z293⟩,⟨Z1175,(R Z5036 u106 106),Z1175,Z1175⟩,⟨(R u104 Z1849 104),(R (R (R Z5848 u106 106) u120 120) u126 126),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6683,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4204 u15 15) u79 79),(R Z7704 u64 64),Z491⟩,⟨Z1329,(R Z5185 u126 126),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6122,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3025,Z6841,Z3025,Z3025⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4688 u126 126),(R Z7842 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1429 60),(R (R (R Z5283 u15 15) u79 79) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6364,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3327,Z7113,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R Z7162 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z793 16),(R Z4761 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1474 29),(R Z5429 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z163,Z3672,Z7507,Z163⟩,⟨Z1091,(R Z4896 u126 126),Z1091,Z1091⟩,⟨Z1659,(R Z5643 u120 120),Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6560,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z354,Z3885,(R Z7631 u64 64),Z354⟩,⟨Z1204,(R (R Z5068 u15 15) u79 79),Z1204,Z1204⟩,⟨(R u109 Z1906 109),Z5984,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6741,Z2787,Z2787⟩⟩,⟨⟨Z546,Z4314,Z7736,Z546⟩,⟨Z1360,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1360,Z1360⟩,⟨Z2218,Z6190,Z2218,Z2218⟩,⟨(R u60 Z3068 60),Z6881,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z7241,(R u1 Z36 1)⟩,⟨Z908,(R (R (R Z4782 u15 15) u79 79) u126 126),Z908,Z908⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6450,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7533,(R u65 Z226 65)⟩,⟨Z1125,(R (R Z4927 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1761,(R Z5718 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z391,Z4016,Z7655,Z391⟩,⟨(R u20 Z1220 20),Z5110,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u104 Z1966 104),Z6020,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2862 u64 64),Z6793,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4442 u106 106),Z7777,(R u16 Z571 16)⟩,⟨Z1396,(R (R Z5247 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2243,(R Z6230 u64 64),Z2243,Z2243⟩,⟨(R Z3182 u64 64),Z6979,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z7315,(R u65 Z69 65)⟩,⟨(R Z985 u84 84),Z4825,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5519 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6482,Z2435,Z2435⟩⟩,⟨⟨Z277,Z3818,(R Z7566 u64 64),Z277⟩,⟨Z1146,Z4986,Z1146,Z1146⟩,⟨Z1822,(R Z5779 u120 120),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z4134,Z7685,Z465⟩,⟨(R u93 Z1292 93),(R Z5158 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6074,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z2962 60),Z6819,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z599,(R Z4576 u120 120),Z7825,Z599⟩,⟨Z1416,(R (R Z5267 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2260,Z6284,Z2260,Z2260⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7023,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7390,(R u65 Z116 65)⟩,⟨(R u20 Z1003 20),Z4848,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6518,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z297,Z3863,Z7588,Z297⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨Z1853,(R (R Z5864 u120 120) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,(R (R Z4214 u15 15) u79 79),Z7716,Z502⟩,⟨Z1335,(R (R Z5209 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2150,Z6134,Z2150,Z2150⟩,⟨Z3044,Z6849,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4733,(R Z7847 u64 64),Z671⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R (R (R Z5294 u15 15) u79 79) u106 106) u120 120),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2301 45),Z6376,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,Z7125,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7187 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z797 16),Z4767,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6424,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z3707,Z7512,Z178⟩,⟨Z1107,Z4906,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6568 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3980,Z7638,Z359⟩,⟨(R u20 Z1208 20),Z5089,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1930,Z5992,Z1930,Z1930⟩,⟨Z2828,Z6748,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u79 79),Z4332,Z7751,(R Z559 u79 79)⟩,⟨Z1375,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1375,Z1375⟩,⟨Z2225,Z6200,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z6896,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7251,(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4802,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),Z5480,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z247,Z3762,Z7547,Z247⟩,⟨Z1132,(R (R Z4932 u15 15) u79 79),Z1132,Z1132⟩,⟨(R Z1787 u39 39),(R Z5733 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6638,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4042 u126 126),Z7668,(R Z400 u80 80)⟩,⟨Z1235,(R Z5125 u126 126),Z1235,Z1235⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6028 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2893,Z6800,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z576 16),(R Z4462 u126 126),Z7784,(R u16 Z576 16)⟩,⟨Z1403,(R (R Z5252 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u60 Z2248 60),Z6244,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3234 u64 64),Z6986,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7341,Z88⟩,⟨(R u20 Z991 20),Z4829,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2469 104),(R Z6490 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z285,Z3827,Z7573,Z285⟩,⟨Z1155,Z5003,Z1155,Z1155⟩,⟨Z1832,(R Z5807 u120 120),Z1832,Z1832⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6672 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z476,(R Z4176 u120 120),Z7690,Z476⟩,⟨Z1307,(R Z5163 u126 126),Z1307,Z1307⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6086,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6824,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z606,(R Z4608 u120 120),(R Z7832 u64 64),Z606⟩,⟨(R u20 Z1421 20),(R (R Z5272 u15 15) u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2273,(R Z6292 u64 64),Z2273,Z2273⟩,⟨(R (R Z3315 u120 120) u124 124),Z7029,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7492,(R u65 Z126 65)⟩,⟨(R u20 Z1007 20),(R Z4857 u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1639,(R Z5610 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R Z6532 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3873,Z7599,(R Z321 u15 15)⟩,⟨Z1187,(R (R Z5052 u120 120) u126 126),Z1187,Z1187⟩,⟨(R u104 Z1857 104),Z5956,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2749,(R Z6706 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4226 u15 15) u79 79) u106 106),Z7721,(R Z509 u106 106)⟩,⟨Z1345,(R (R Z5213 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2157,Z6148,Z2157,Z2157⟩,⟨(R Z3048 u124 124),Z6863,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z714,Z4740,Z714,Z714⟩,⟨Z1451,(R (R (R Z5299 u15 15) u79 79) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2305 45),Z6384,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7209,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4772 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),Z5445,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3715,Z7517,(R Z188 u84 84)⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z3984 u15 15) u79 79),Z7643,(R u16 Z367 16)⟩,⟨(R u20 Z1212 20),Z5096,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1948 u40 40),Z6004,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u103 Z2832 103),Z6758,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4354 u120 120),Z7756,(R Z563 u79 79)⟩,⟨Z1383,(R (R Z5237 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6949,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7275,(R u1 Z45 1)⟩,⟨Z934,Z4808,Z934,Z934⟩,⟨(R u29 Z1506 29),(R Z5499 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6470,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3767,Z7553,Z267⟩,⟨Z1137,Z4955,Z1137,Z1137⟩,⟨(R u103 Z1796 103),(R Z5743 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,Z7673,(R u65 Z440 65)⟩,⟨(R Z1251 u120 120),Z5132,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6046,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2933 113),Z6806,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z581,Z4474,(R Z7790 u64 64),Z581⟩,⟨Z1408,(R (R Z5257 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u60 Z2252 60),Z6258,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3244,Z6994,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7361 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z995 20),(R Z4836 u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1566 29),(R Z5577 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 Z2478 104),Z6498,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z289,Z3831,Z7578,Z289⟩,⟨Z1170,(R Z5014 u106 106),Z1170,Z1170⟩,⟨(R Z1844 u40 40),(R Z5838 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6679,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z483,(R (R Z4196 u15 15) u79 79),Z7698,Z483⟩,⟨Z1322,(R Z5177 u106 106),Z1322,Z1322⟩,⟨(R u104 Z2074 104),Z6102,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u60 Z3005 60),Z6833,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4658 u106 106) u120 120),Z7838,(R Z613 u80 80)⟩,⟨Z1425,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1425,Z1425⟩,⟨(R (R Z2289 u106 106) u124 124),Z6356,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7498,(R u65 Z130 65)⟩,⟨(R u20 Z1015 20),Z4871,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1647,Z5620,Z1647,Z1647⟩,⟨(R u113 Z2518 113),Z6544,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3877,(R Z7617 u64 64),(R u103 Z330 103)⟩,⟨Z1196,(R (R Z5059 u15 15) u79 79),Z1196,Z1196⟩,⟨(R u104 Z1861 104),Z5964,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2770,Z6714,Z2770,Z2770⟩⟩,⟨⟨Z522,(R (R Z4234 u15 15) u79 79),(R Z7726 u64 64),Z522⟩,⟨Z1350,(R (R (R Z5218 u15 15) u79 79) u120 120),Z1350,Z1350⟩,⟨Z2162,Z6158,Z2162,Z2162⟩,⟨(R u60 Z3054 60),Z6869,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4747 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5305 u15 15) u79 79) u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6394,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7152,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38651 ok38651)
