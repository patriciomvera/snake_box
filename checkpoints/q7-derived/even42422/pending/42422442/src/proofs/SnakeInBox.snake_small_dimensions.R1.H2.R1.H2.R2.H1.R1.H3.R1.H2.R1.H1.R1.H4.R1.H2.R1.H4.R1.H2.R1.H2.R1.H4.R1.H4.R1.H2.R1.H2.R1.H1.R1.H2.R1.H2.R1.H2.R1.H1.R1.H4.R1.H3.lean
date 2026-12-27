import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s24872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 57349) (lf 57349)) (node (lf 5972893705) (lf 711647911196475408) (lf 5972893705) (lf 5972893705)) (node (lf 335897) (lf 6715398563727063498796) (lf 335897) (lf 335897)) (node (lf 1007709) (lf 8707601870102859120652) (lf 1007709) (lf 1007709))) (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 8264843990133075312664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 127554489745446) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 85767142006812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 783712100156768284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 891797947900542990) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 8560081975002093977638) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 918839882200645667) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 8264925058224903012382) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1044942876092203076) (lf 119311307530389) (lf 119311307530389)) (lf 140753864720572))) (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 1286299) (lf 6715389541134645952528) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 7527136367765052981292) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 7231862345302922264590) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432581) (lf 711647910458277904) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782949) (lf 963853888912687128) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 8265060184905422045248) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 127556637229126) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 94568939094056) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 6715398554930970476572) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097464516) (lf 11006861348) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 909361)) (node (node (lf 99516339626117) (lf 109956397858851) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 918821190637289502) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 140750776918086) (lf 48934106587207) (lf 48934106587207)) (lf 2105537))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 7896017190651223769104) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548461) (lf 8264952088618760306734) (lf 1548461) (lf 1548461)) (node (lf 1810589) (lf 8560027921910960783380) (lf 1810589) (lf 1810589))) (node (node (lf 11476787339) (lf 79170072240144) (lf 11476787339) (lf 11476787339)) (node (lf 7046832169) (lf 7527082313574408159256) (lf 7046832169) (lf 7046832169)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 17181769832) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 783720904101576748) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 864776895597117468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 647245) (lf 16375570548) (lf 647245) (lf 647245)) (lf 16443547861)) (node (node (lf 84022336846697872777953286) (lf 117653516173347) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 864786790262095912) (lf 3691307031) (lf 3691307031)) (node (lf 8191327264458147414166) (lf 96766150443016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 918813494055895056) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 963865983540903982) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 8707655918795945803798) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 112710479093899) (lf 83568118751256) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 963853888912998424) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 738675560435449868) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638249700) (lf 7969786163542802956324) (lf 15638249700) (lf 15638249700))) (node (node (lf 96766755192968) (lf 963865983540813870) (lf 96766755192968) (lf 96766755192968)) (node (lf 4362477613) (lf 774706000279437342) (lf 4362477613) (lf 4362477613)) (node (lf 5704933395) (lf 882796796832153638) (lf 5704933395) (lf 5704933395)) (lf 974965)) (node (node (lf 6715326495144419672198) (lf 7822104113566684741648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421737) (lf 105558351282216) (lf 3691421737) (lf 3691421737)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (lf 3162391)))) (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 119307280507017) (lf 783705503087001616) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 680011) (lf 6051207674188580175886) (lf 680011) (lf 680011))) (node (node (lf 1122313) (lf 3162487) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 7084261376612771282968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 8265006136212335362102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 17181229094) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 1008892084880957468) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 85767141785628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 747682760227078164) (lf 1679437) (lf 1679437)) (lf 130307497500845)) (node (node (lf 83418980840614172431630340) (lf 105558351306816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 1107993268728021060) (lf 134704738771141) (lf 134704738771141)) (lf 17249001695))) (node (node (node (lf 1597579) (lf 3195187) (lf 1597579) (lf 1597579)) (node (lf 1286173) (lf 7822194185559232315408) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 8707601871202370748430) (lf 6510321693) (lf 6510321693))) (node (node (lf 684626317392527492) (lf 878296495001272336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 7084324427007554584600) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821732469624815622) (lf 7896161332227578953792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 135253218738246) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 98960543219752) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 783712102304301084) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 860209)) (node (node (lf 6641530511650192507012) (lf 963880277192015939) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460757) (lf 7896161313535881281566) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1071975466825269336) (lf 65426780905495) (lf 65426780905495)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 819734302253563920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 7822239238048180518958) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 118757322850326) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957888523) (lf 963849490866135056) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 819738700300075032) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 747682759421771784) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 17181818990) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 900814488306475052) (lf 1140957193) (lf 1140957193)) (node (lf 26941189365777) (lf 7527172387765978988572) (lf 26941189365777) (lf 26941189365777)) (node (lf 794703) (lf 2097307) (lf 794703) (lf 794703)) (lf 1103514964915290292)) (node (node (lf 118207768879251) (lf 963886874261880899) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 963865983540641832) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3358987))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 954842291477528592) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 819754093462863924) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 827427) (lf 107763145932836) (lf 827427) (lf 827427))) (node (node (lf 112709673787525) (lf 1008895936929988632) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 8265105198911463276568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 891797947766325260) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638233288) (lf 7305793448880598712356) (lf 15638233288) (lf 15638233288))) (node (node (lf 3422724115) (lf 98961281540148) (lf 3422724115) (lf 3422724115)) (node (lf 3288670225) (lf 864777994169024542) (lf 3288670225) (lf 3288670225)) (node (lf 16309215443) (lf 1044926383417786406) (lf 16309215443) (lf 16309215443)) (lf 7852597337)) (node (node (lf 7896026205551489900678) (lf 6346382602065745772560) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 532535) (lf 109956397858856) (lf 532535) (lf 532535)) (node (lf 119311441764553) (lf 7969669056758351577100) (lf 119311441764553) (lf 119311441764553)) (lf 3424537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 118757524684948) (lf 900799095143464976) (lf 118757524684948) (lf 118757524684948)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 108861181181966) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 774702701744554008) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 8265096208204882935862) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 130853695766576) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863536651) (lf 864777994370547742) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026184060967) (lf 6641602571436743295004) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315496973) (lf 10067337238) (lf 7315496973) (lf 7315496973)) (lf 7449731119)) (node (node (lf 117108525670547) (lf 963875879145463872) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8264961087021922041886) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 972886379418288198) (lf 134704470204565) (lf 134704470204565)) (lf 16577847487))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606868) (lf 783705505234534416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 918828887218683948) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 90169885884436) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803498022609030) (lf 819734300642795536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241161) (lf 6715398552731947221016) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 954873077803106376) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 130856380121176) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 109962102112296) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971431) (lf 810733700068573212) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302181903) (lf 14496784472) (lf 5302181903) (lf 5302181903)) (lf 16443662515)) (node (node (lf 1237015) (lf 112155421147203) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 810742494416699432) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415315) (lf 1071984265065775208) (lf 135804250415315) (lf 135804250415315)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 855771350710796430) (lf 7527136352371890192400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 6125057705276382412822) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740957888517) (lf 89620398538776) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745452171) (lf 7822284261949826400280) (lf 11745452171) (lf 11745452171)) (node (lf 7047028805) (lf 972862740790706184) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 107213927071788) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719401) (lf 7822338307344378200092) (lf 3288719401) (lf 3288719401)) (node (lf 630857) (lf 882795697320525860) (lf 630857) (lf 630857)) (lf 16577880279)) (node (node (lf 100615582834823) (lf 684626310882066448) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 1008905279020367912) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 6125057697579801018376) (lf 48934106603545) (lf 48934106603545)) (lf 3162383))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 8265096187314162008080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 129753378816036) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 878288799225069596) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 6715326497336932417564) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1098963530625744908) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 8560181053094384680996) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 864791188308672547) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783057) (lf 1008893184392364062) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135158341) (lf 972874286937866288) (lf 64327135158341) (lf 64327135158341)) (lf 1693418338862825560)) (node (node (lf 1677910037) (lf 702640711941718032) (lf 1677910037) (lf 1677910037)) (node (lf 4362510377) (lf 112155421147176) (lf 4362510377) (lf 4362510377)) (node (lf 119311307448473) (lf 127552744914956) (lf 119311307448473) (lf 119311307448473)) (lf 3440925)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 237595) (lf 963849490866176016) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 135249460641806) (lf 1826971) (lf 1826971))) (node (node (lf 79791760605869320014209028) (lf 3383707) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1035923583015338118) (lf 864774695634141208) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 7896107289032050409536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 954849988058832926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 774704903049543708) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 972862741730230294) (lf 112713566560397) (lf 112713566560397)) (lf 909421)) (node (node (lf 117108525703317) (lf 1008913531800387648) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 7822284265248361283614) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 1071965571220619334) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753998954686))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 7379508356586416799760) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 963864884029276204) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 135249863294996) (lf 1810645) (lf 1810645))) (node (node (lf 80396297311661228071944203) (lf 900809545336029200) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 2751766537) (lf 7895990173451506008088) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 1008918473160114252) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 129757942218856) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 13086867496) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 819740899323330588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 15838961772) (lf 61028197523471) (lf 61028197523471)) (lf 7852433461)) (node (node (lf 30238650327059) (lf 963882476215304259) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 918828887084204072) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 78074452492296) (lf 119311441649815) (lf 119311441649815)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 8265006115321614434320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 8265006131814288850990) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720907) (lf 819738699561877528) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055131661) (lf 7896107267041817853976) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 698136016963354636) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 8560036937906308562980) (lf 860233) (lf 860233))) (node (node (lf 792713258540826760) (lf 900827139535339566) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737416605737) (lf 1008892084881047580) (lf 35737416605737) (lf 35737416605737)) (node (lf 794697) (lf 1044925283906158628) (lf 794697) (lf 794697)) (lf 16577650871)) (node (node (lf 118208171532435) (lf 7084234350616960499728) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107986125593821334) (lf 100060793061416) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401625) (lf 7969741112153366380552) (lf 5973401625) (lf 5973401625)) (lf 3522835))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 6715317487938654404632) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 918833285265195060) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 17181212708) (lf 1876131) (lf 1876131))) (node (node (lf 6346382602072256233604) (lf 864776894858919964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 711654508266242076) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 738675560569667598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 8781623046772594769956) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 7527046288075924013086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632900) (lf 891820488761327684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248919741)) (node (node (lf 5972893719) (lf 6641539514444890226704) (lf 5972893719) (lf 5972893719)) (node (lf 434201) (lf 123151745400872) (lf 434201) (lf 434201)) (node (lf 1008925627905540248) (lf 7231862344203410636812) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359007))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 90117) (lf 90117)) (node (lf 10330573011789929414664) (lf 7895918111459421437968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516157) (lf 7084333445201925619756) (lf 516157) (lf 516157)) (node (lf 778323) (lf 9002749775282748817420) (lf 778323) (lf 778323))) (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 711652306692849688) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 864791189248278582) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 129753513033766) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582788) (lf 107212853329948) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488486564) (lf 819740897712603164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 972862741193359374) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8560262118987189125158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 918839882200670272) (lf 29139004465157) (lf 29139004465157)) (node (lf 92487031301390908245950482) (lf 7379508364282998194206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 1044942873944719428) (lf 117112149942421) (lf 117112149942421)) (lf 140753327849660))) (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 1302683) (lf 7084324422609508073488) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 864785691690139692) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 7305649321597894688782) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 107212047712272) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 1008889885857480728) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 954868679756595264) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241445) (lf 129755660517446) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 107213926793256) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524510351) (lf 7084333436405832597532) (lf 97318524510351) (lf 97318524510351)) (node (lf 990904631520952460) (lf 11141341222) (lf 990904631520952460) (lf 990904631520952460)) (lf 893033)) (node (node (lf 117108525670533) (lf 109962102161480) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 7896125284738862252062) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 1044953871208480856) (lf 65426915254343) (lf 65426915254343)) (lf 17248821441))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 8264952072126085890064) (lf 1302559) (lf 1302559)) (node (lf 1548445) (lf 7084369475098456277038) (lf 1548445) (lf 1548445)) (node (lf 6510338135) (lf 90170020102166) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 107212048023568) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128457) (lf 810731501045317656) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973286983) (lf 698139315229851656) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 135255768875116) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973577) (lf 810742494416699427) (lf 1140973577) (lf 1140973577)) (node (lf 1450033) (lf 7822284264148849655836) (lf 1450033) (lf 1450033)) (node (lf 5302231057) (lf 16509747227) (lf 5302231057) (lf 5302231057)) (lf 16443547829)) (node (node (lf 84023517546404981246148614) (lf 117653516173379) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7986405399) (lf 900815587817930792) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571222) (lf 107761266884616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 7822338300747308433424) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 1008901980485697582) (lf 1564847) (lf 1564847)) (node (lf 140752589668568) (lf 1153018271696814102) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112711552835723) (lf 107212584894488) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 747682759690207244) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 8781442902787499622436) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96766755176584) (lf 1008901984982138926) (lf 96766755176584) (lf 96766755176584)) (node (lf 3288702993) (lf 783713199668396062) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 891803996086911014) (lf 14430150867) (lf 14430150867)) (lf 7986815065)) (node (node (lf 7895918115861830975622) (lf 7895891089861657165840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 450613) (lf 954868679756480552) (lf 450613) (lf 450613)) (node (lf 6510288969) (lf 6051171644292049518604) (lf 6510288969) (lf 6510288969)) (lf 3211543)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 119307280490633) (lf 810727101253877776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1007679) (lf 8264925065921484406828) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 90169483231246) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 711652309242986520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 900819986267308086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 108863462883376) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 86865915215902) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 954848888546983964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 891797948303196180) (lf 59928551710789) (lf 59928551710789)) (lf 15906480301)) (node (node (lf 99516071190675) (lf 107215269249088) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 140750642249755) (lf 119311307415701) (lf 119311307415701)) (lf 17249001663))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 33537050976269) (lf 7895981161854204739600) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 8781388847497343172622) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 783715955024183312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 7527046284777389129752) (lf 57727649128487) (lf 57727649128487)) (node (lf 118210990497927) (lf 8265096213702441074752) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 17181491270) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 100060054863912) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 7822203199355556839452) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 13154345028) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1657385143260479536)) (node (node (lf 7822122132367603810436) (lf 1008916278633300040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 8265096195010743402526) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1098997064589541464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 7822239221555506102288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 7896026214343152943150) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 127553416003606) (lf 6376054815) (lf 6376054815))) (node (node (lf 42333143932939) (lf 963849490866397200) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 7822239225953552613400) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 792718755695558664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 900827139401121836) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 900805692616146972) (lf 3288719405) (lf 3288719405)) (node (lf 6510206993) (lf 2097275) (lf 6510206993) (lf 6510206993)) (lf 2023543)) (node (node (lf 87421443301511) (lf 1008922871206674499) (lf 87421443301511) (lf 87421443301511)) (node (lf 100617327796375) (lf 1008901980485435432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 134149546344456) (lf 1777753) (lf 1777753)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 29140078370853) (lf 963849490866487312) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304816) (lf 8264961099116549947444) (lf 106115624304816) (lf 106115624304816)) (node (lf 843843) (lf 108862657576996) (lf 843843) (lf 843843))) (node (node (lf 95118293082253) (lf 1008889885857701912) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 711654505716105244) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 972862741059141644) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 7969876235535350530084) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 954862082686738484) (lf 5570207763) (lf 5570207763)) (node (lf 4362477585) (lf 900806791724859422) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 1071947981182058534) (lf 14430134419) (lf 14430134419)) (lf 958569)) (node (node (lf 7896026205551422750854) (lf 6420169578360718196752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691323417) (lf 954873077803057192) (lf 3691323417) (lf 3691323417)) (node (lf 119311441764505) (lf 90169349013516) (lf 119311441764505) (lf 119311441764505)) (lf 3522841)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 972861642219094152) (lf 918813493921382416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 810742496161595436) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 118756785979406) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427527) (lf 783709901133512728) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 135251742343216) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750407) (lf 918821190502998046) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 6715389547731715719196) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 747682760361295894) (lf 59928551661581) (lf 59928551661581)) (lf 16040943791)) (node (node (lf 117110136283283) (lf 1008911876090232867) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 7379562407478526738462) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 1044943975603830854) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16040845503))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606860) (lf 7895990169053459496976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 7822338316140471222316) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 108861583835156) (lf 1843421) (lf 1843421))) (node (node (lf 900803498022609028) (lf 819744752043212816) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288670245) (lf 7084333434206809341976) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 963880277192065096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 134154915053656) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908618) (lf 112163272884264) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971407) (lf 7822230220953321111580) (lf 131403384971407) (lf 131403384971407)) (node (lf 6375989263) (lf 14496522328) (lf 6375989263) (lf 6375989263)) (lf 16577880243)) (node (node (lf 30238650343447) (lf 112163272900684) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098977826827436180) (lf 819749693805658152) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1099009161364930670) (lf 119311441748119) (lf 119311441748119)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 999886538786652302) (lf 864770298527350800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 6493992586751244533782) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 83567380332568) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 8265006119719660945432) (lf 15772016811) (lf 15772016811)) (node (lf 4899512329) (lf 972852294557827080) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 7231871364596804927524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 954857684640227372) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622097) (lf 7896125283639350624284) (lf 35737416622097) (lf 35737416622097)) (node (lf 794701) (lf 891802890870751259) (lf 794701) (lf 794701)) (lf 16577880247)) (node (node (lf 118207768879239) (lf 6420151563962208682000) (lf 118207768879239) (lf 118207768879239)) (node (lf 855784546461073558) (lf 864791188308672552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348809) (lf 7969732104954111623176) (lf 53332287348809) (lf 53332287348809)) (lf 3244303))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 8265105194513416765456) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7527172400960118521908) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 878296495806578716) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 7084261378811794538524) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 1107970729880502284) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 8781541981979301953572) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 864791188510081078) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 6641602572536254922782) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327403610181) (lf 1044931880975925296) (lf 64327403610181) (lf 64327403610181)) (lf 1007731)) (node (node (lf 48929945346069) (lf 7895909104260166680592) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362510361) (lf 954875276826345512) (lf 4362510361) (lf 4362510361)) (node (lf 123709622395033) (lf 135249326424076) (lf 123709622395033) (lf 123709622395033)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 253979) (lf 1008885487810969616) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 819749695416352812) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 17181032462) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 900803493189976088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 918839882334961728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 135253084520516) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370651179753903570950) (lf 1008895937332641822) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91276186993368266130636814) (lf 7822194192156302082076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 1071941933532561430) (lf 130306960629957) (lf 130306960629957)) (lf 7449976881)) (node (node (lf 99516071190661) (lf 918844280247222307) (lf 99516071190661) (lf 99516071190661)) (node (lf 7852171301) (lf 8265006123018195828766) (lf 7852171301) (lf 7852171301)) (node (lf 9003002017000365523092) (lf 1098987171132375110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753462083774))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 7527082309176361648144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 1008900880974069804) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 17181081620) (lf 14832803997) (lf 14832803997))) (node (node (lf 9597722763) (lf 900827137522073616) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 8264925054926368129048) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 963886874261880910) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 130857453863016) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 123156241842216) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 7822239228152575868956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 15838699628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16443662549)) (node (node (lf 47830836371475) (lf 1008918473160097859) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691405351) (lf 94563234840616) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415255) (lf 82472499068936) (lf 135804250415255) (lf 135804250415255)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 6510321753) (lf 9002749780780306956310) (lf 6510321753) (lf 6510321753))) (node (node (lf 95117487743115) (lf 864774695835664408) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 918817892102406168) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 698139315498287116) (lf 7047159881) (lf 7047159881)) (node (lf 860201) (lf 8707610890496253411364) (lf 860201) (lf 860201))) (node (node (lf 79724123619464) (lf 918829992434565166) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941055115281) (lf 7896161312436369653788) (lf 26941055115281) (lf 26941055115281)) (node (lf 598033) (lf 1044925281758674980) (lf 598033) (lf 598033)) (lf 135805189939383)) (node (node (lf 100615985488007) (lf 7379382255796850196496) (lf 100615985488007) (lf 100615985488007)) (node (lf 1107989974220062870) (lf 963870381587218472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 8560036922513145774088) (lf 53332287332425) (lf 53332287332425)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049378) (lf 7526974227183351070744) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 7822338320538517733428) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 96768163708966) (lf 1925351) (lf 1925351))) (node (node (lf 7526974222789667537028) (lf 900827138327379996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 7822131141761518780444) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874296258696) (lf 747682759824424974) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315693613) (lf 9076770951952484466724) (lf 7315693613) (lf 7315693613))) (node (node (lf 29139004465171) (lf 1008906378532118582) (lf 29139004465171) (lf 29139004465171)) (node (lf 105564995960976) (lf 8264916051025648255006) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762089264516544363790356) (lf 891820486613844036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443613373)) (node (node (lf 1677893641) (lf 6715326490739862650896) (lf 1677893641) (lf 1677893641)) (node (lf 4362412057) (lf 963886874261880872) (lf 4362412057) (lf 4362412057)) (node (lf 1008925627771322520) (lf 7305649320498383061004) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 84122774184073) (lf 8264852992934283558928) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 783720898397323308) (lf 499755) (lf 499755)) (node (lf 1007711) (lf 1153011673955860492) (lf 1007711) (lf 1007711))) (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 6420178589958019465240) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 7822284278442500816950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 130853024677926) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 864776894657396764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 9076770953051996094502) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190509573) (lf 918841539252813888) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 7527082316872943042590) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 1071964473856475204) (lf 134705007239381) (lf 134705007239381)) (lf 134156258083004))) (node (node (node (lf 1204363) (lf 3457327) (lf 1204363) (lf 1204363)) (node (lf 1269907) (lf 7527046280379342618640) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 7822284272944942678060) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 7969732108252646506510) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 774698303698001936) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241189) (lf 6641602569237720039448) (lf 57727112241189) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 963875879145553984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 130855172161606) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 95668450738216) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221931) (lf 7379481341585722294300) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062962225558880396) (lf 11141079078) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7315726385)) (node (node (lf 117110136348821) (lf 109956397858883) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 963857187447881758) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 1044953869060997208) (lf 48934106488855) (lf 48934106488855)) (lf 17248821441))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 34636696838159) (lf 7084369458605781860368) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 96767089967126) (lf 6510338127) (lf 6510338127))) (node (node (lf 7453250302387237781643) (lf 954852740864573456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766601) (lf 8264952076524132401176) (lf 7046766601) (lf 7046766601)) (node (lf 7047028807) (lf 10402988040) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 17181802604) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473615) (lf 878300894926897196) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365801) (lf 7896071240443822080028) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510207049) (lf 16510050422) (lf 6510207049) (lf 6510207049)) (lf 16443416757)) (node (node (lf 87421443301523) (lf 123156241842254) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 918829986595848232) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 108860778528776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 7896125277042280857616) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 7896161322331974303790) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 91270471270436) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 86321394720901) (lf 86321394720901)) (node (lf 90671650296583557193433100) (lf 7896161310237346398232) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 792710508485935116) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 9076590807967389319204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 819754092724666420) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 810734797835272222) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309199059) (lf 972868789379727398) (lf 16309199059) (lf 16309199059)) (lf 974953)) (node (node (lf 7896026205551489900690) (lf 5829873768000938803216) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362526761) (lf 1008911876090232872) (lf 4362526761) (lf 4362526761)) (node (lf 6510288921) (lf 6051198665889813790732) (lf 6510288921) (lf 6510288921)) (lf 3277079)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 84122707067016) (lf 819734300642836496) (lf 84122707067016) (lf 84122707067016)) (node (lf 94905178124558540946620442) (lf 7084360466799689891884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 91268994875406) (lf 1827037) (lf 1827037))) (node (node (lf 22541666230281) (lf 3309943) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 7822131139562495524888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 963870381587415094) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 118759067680816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 107212987236382) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 1008892084880736284) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 1044920335634071572) (lf 7315497029) (lf 7315497029)) (lf 1067481769849749676)) (node (node (lf 117108257235091) (lf 954868679756505152) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 7379517371482252951582) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 140750642700356) (lf 134704738771093) (lf 134704738771093)) (lf 17248936159))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 51129237020685) (lf 6715398548333900709904) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074909) (lf 900814488709169196) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9002749776382260445198) (lf 6241820701) (lf 6241820701))) (node (node (lf 900799099506311300) (lf 878297594512916496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2751782921) (lf 774702704026288152) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044231) (lf 8265105220901695832128) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 127557845188696) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 105564055535656) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 7895990175650529263644) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214671) (lf 13288824902) (lf 5302214671) (lf 5302214671)) (lf 16577896691)) (node (node (lf 7822230218758660702340) (lf 112155421147171) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846776247694688404) (lf 8265105202209998159902) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103366625961301253300994070) (lf 1108004263844298840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 105014031999119) (lf 7896026197850478526480) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 135249997512726) (lf 6375989279) (lf 6375989279))) (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 882790748243132424) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 17181868148) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473609) (lf 918828892922937388) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 7896107269240841109532) (lf 35737416622121) (lf 35737416622121)) (node (lf 647185) (lf 747687708499165220) (lf 647185) (lf 647185)) (lf 7986667575)) (node (node (lf 100615985504407) (lf 1008923970718318659) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 819754091852234792) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 135249057988616) (lf 53332287348821) (lf 53332287348821)) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 88255274378863047984037892) (lf 1008885487811280912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 7527136372163099492404) (lf 140750441922748) (lf 140750441922748)) (node (lf 942147) (lf 118758262374436) (lf 942147) (lf 942147))) (node (node (lf 112710479126669) (lf 734173611149213724) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 6346391615862070296604) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 1044920335097200652) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8560172045895129923620) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 963869282075697204) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 918821190502776862) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 882802294390292528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 958553)) (node (node (lf 1253401) (lf 6641530507245635469328) (lf 1253401) (lf 1253401)) (node (lf 450601) (lf 963880277192015912) (lf 450601) (lf 450601)) (node (lf 119311441666201) (lf 96766418878476) (lf 119311441666201) (lf 119311441666201)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 118757524684936) (lf 79170072018960) (lf 118757524684936) (lf 118757524684936)) (node (lf 1548443) (lf 7822230229749414133804) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 127552879132686) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819750800901554310) (lf 810731499300388888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 17181311024) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789794823) (lf 86866653634590) (lf 43432789794823) (lf 43432789794823)) (node (lf 25841409253391) (lf 7084324429206577840156) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 792718756635082774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 86321931657349) (lf 1008911880586788928) (lf 86321931657349) (lf 86321931657349)) (node (lf 29140480991253) (lf 7527136360068471586846) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 1044943973456347206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140753999085790))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 6715425569931664982032) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8265060173910305767468) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 118757188632596) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 783709903281045528) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 954875276826361932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 135254426697816) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206245908614) (lf 10939383848) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384938639) (lf 8264952078723155656732) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 15570526312) (lf 7449731087) (lf 7449731087)) (lf 1108019665060905138)) (node (node (lf 47830836387863) (lf 954875276826345539) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 864785690750451752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 76974940848136) (lf 122610110881943) (lf 122610110881943)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459926) (lf 7822284257551779889168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7822284274044454305838) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 7231862349700968775702) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000833945388945089052676) (lf 878296495538143256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 900803493592891416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 1044920334828765192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015049) (lf 1008900880973979692) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362477615) (lf 954848888547295260) (lf 4362477615) (lf 4362477615)) (node (lf 6510190609) (lf 891802896575283236) (lf 6510190609) (lf 6510190609)) (lf 16577781975)) (node (node (lf 118209782161559) (lf 6641512492847125954576) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 900819985864507432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288983) (lf 8560027915313891016712) (lf 6510288983) (lf 6510288983)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 5829873772398985314328) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 900818886755680308) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 783715955829489692) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 7379409283991684235292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874296258756) (lf 698140415144149006) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 9076689887159191650340) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 954863182198366262) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 6715389548831227346974) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 1071953478740197424) (lf 48933972254741) (lf 48933972254741)) (lf 17248985325)) (node (node (lf 1677910025) (lf 711647908646338576) (lf 1677910025) (lf 1677910025)) (node (lf 532533) (lf 1008918473160097832) (lf 532533) (lf 532533)) (node (lf 1008925627905638600) (lf 17181016076) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 221203) (lf 6420241635954756255760) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 7896026213243641315372) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 6125057700878335901710) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 734172510832263184) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 83568118530072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 17181474884) (lf 15906709733) (lf 15906709733))) (node (node (lf 81605370723237347941498886) (lf 1008893184392585246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 7895981168451274506268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 1107970730551590934) (lf 121509793800333) (lf 121509793800333)) (lf 909417)) (node (node (lf 117108257235077) (lf 918844280247222339) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171285) (lf 900806792127774750) (lf 7852171285) (lf 7852171285)) (node (lf 9003002018649834291348) (lf 1098987168984891462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 135255903944894))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 810727102998806544) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548469) (lf 7896161321232462676012) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 7231862348601457147924) (lf 1810637) (lf 1810637))) (node (node (lf 11476770955) (lf 918823943845543952) (lf 11476770955) (lf 11476770955)) (node (lf 57727112224777) (lf 6715425574329711493144) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 1008923970718318670) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 134155988795496) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 123158389325864) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 8264961085922410414108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302231113) (lf 15973179502) (lf 5302231113) (lf 5302231113)) (lf 16443662517)) (node (node (lf 47830836371463) (lf 116553870327843) (lf 47830836371463) (lf 47830836371463)) (node (lf 3691405335) (lf 1008900880973791272) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 90169080578056) (lf 135804116066455) (lf 135804116066455)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 900799095546380304) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7896125293534955274286) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 9076536757075279380502) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787531) (lf 900827138058944536) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 7822338305145354944536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286921) (lf 10403020812) (lf 5973286921) (lf 5973286921)) (node (lf 7047028777) (lf 8781397866791225835556) (lf 7047028777) (lf 7047028777))) (node (node (lf 792713258540826760) (lf 95668451000366) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703017) (lf 8265096193911231774748) (lf 3288703017) (lf 3288703017)) (node (lf 794641) (lf 1071946881670430756) (lf 794641) (lf 794641)) (lf 1112522164304265398)) (node (node (lf 118208171532423) (lf 7526956208386795044880) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 1008906378532012072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 8560081958509419560968) (lf 6510288981) (lf 6510288981)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 702645109988229144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 954862082686828596) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 108862791794726) (lf 1990887) (lf 1990887))) (node (node (lf 7527046280383705464964) (lf 918841536836894748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 8264852999531353325596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296242312) (lf 792718756098211854) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315497005) (lf 1153040262869221412) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509587) (lf 900825483422752832) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944592) (lf 7084333437505344225310) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632852) (lf 972885282054144068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140753864851676)) (node (node (lf 48929945329673) (lf 7084261372214724771856) (lf 48929945329673) (lf 48929945329673)) (node (lf 532521) (lf 1008922871206674472) (lf 532521) (lf 532521)) (node (lf 778333) (lf 7969732107153134878732) (lf 778333) (lf 778333)) (lf 3440927))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 119307280507029) (lf 774698303698042896) (lf 119307280507029) (lf 119307280507029)) (node (lf 1007677) (lf 7822203208151649861676) (lf 1007677) (lf 1007677)) (node (lf 778267) (lf 6051198666989325418510) (lf 778267) (lf 778267))) (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 6641539518842936737816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 7896071254737473241142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 135251071254566) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 963856087936163868) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 918820090991149084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1053954476615417994) (lf 1071941932995690510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676909) (lf 8560262124484747264048) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 105564055650368) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 810734799580200990) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1098986069473263684) (lf 121510599237781) (lf 121510599237781)) (lf 17249001711))) (node (node (node (lf 1335435) (lf 3506479) (lf 1335435) (lf 1335435)) (node (lf 1269899) (lf 774698305979777040) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 8560027918612425900046) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 774708755769425936) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670247) (lf 6715389545532692463640) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 1008911876090347584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 134153707094086) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 107214061027368) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 7527055294175667142684) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464460) (lf 11812429872) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 892977)) (node (node (lf 117110136283269) (lf 109964249645128) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 1008893184392675358) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 1071975468972752984) (lf 65426915254295) (lf 65426915254295)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 7527091316375616405520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 819750794927980590) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 108861718052886) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 954842291477438480) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 738675560167014408) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 135255903092846) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175837705) (lf 864785697394393132) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 8265006121918684200988) (lf 35737416622125) (lf 35737416622125)) (node (lf 647241) (lf 16509788278) (lf 647241) (lf 647241)) (lf 134705544077493)) (node (node (lf 100615582834835) (lf 123151745400899) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258023) (lf 95662746484776) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 118756383326216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 96768029491236) (lf 843877) (lf 843877))) (node (node (lf 95117487743109) (lf 963853888912908312) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 8265096191712208519192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 882790748511567884) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638249672) (lf 1153018272636338212) (lf 15638249672) (lf 15638249672))) (node (node (lf 1543675923) (lf 864790088998453300) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 819741997224230942) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 972868787232243750) (lf 14295916691) (lf 14295916691)) (lf 974937)) (node (node (lf 7896026202252887867526) (lf 702640709391581200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362526745) (lf 918844280247222312) (lf 4362526745) (lf 4362526745)) (node (lf 5973286937) (lf 6051207673089068548108) (lf 5973286937) (lf 5973286937)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 972861642219094152) (lf 864770297587630096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 96766553096206) (lf 1810643) (lf 1810643))) (node (node (lf 79790579942186610048679940) (lf 3424633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 8264852997332330070040) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1008906378532208694) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 127555160834096) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789794827) (lf 810734798842003486) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941189316623) (lf 6420241642551826022428) (lf 26941189316623) (lf 26941189316623)) (node (lf 5167947789) (lf 1071941933398343700) (lf 5167947789) (lf 5167947789)) (lf 1957999)) (node (node (lf 99516339626131) (lf 963875879145439267) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 819741998834958366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 972886381565771846) (lf 121510330671253) (lf 121510330671253)) (lf 17248936127))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10478020865789331144716) (lf 7084333429808762830864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 82473304375316) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803497552822404) (lf 810737552788455440) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046766631) (lf 8264916047727113371672) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575462789314) (lf 918844280381472840) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 129756868477016) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 105557613084712) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731143) (lf 13288562758) (lf 7449731143) (lf 7449731143)) (lf 16443662547)) (node (node (lf 7822230220957683957892) (lf 112161125417036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319574692) (lf 783720896249823272) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 140751984877656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 122606218043535) (lf 8264961079325340647440) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 7379562416274619760686) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 17181098006) (lf 1843423) (lf 1843423))) (node (node (lf 42333143965709) (lf 1008885487811190800) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 864774696573861912) (lf 15772000427) (lf 15772000427)) (node (lf 5973286981) (lf 891797947497889800) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 17181884534) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035244958226898321416) (lf 918841537910636588) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941189333009) (lf 918820091125661724) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510190665) (lf 792723704772952100) (lf 6510190665) (lf 6510190665)) (lf 13798700558169410289718)) (node (node (lf 118208171548823) (lf 5829855753602429288464) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 864790088797028392) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 17180983304) (lf 5973401685) (lf 5973401685)) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 7896161305839299887120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151792) (lf 864790089736650804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 127554355527716) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 711654507528044572) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1071941932861472780) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 7969885242734605287460) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 1008905279020490804) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524526737) (lf 954849988058611742) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 891809493645049904) (lf 1744981) (lf 1744981)) (lf 860249)) (node (node (lf 13745439023113) (lf 7084252365015470014480) (lf 13745439023113) (lf 13745439023113)) (node (lf 450585) (lf 1008916274136809512) (lf 450585) (lf 450585)) (node (lf 123709622493337) (lf 108861046964236) (lf 123709622493337) (lf 123709622493337)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 118757524668552) (lf 954842291477217296) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 130851414065166) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981531652258) (lf 819738698689347608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 900825483825446976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 108864805060676) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863667727) (lf 107212987547678) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 7527046286976412385308) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 891797948437413910) (lf 130305886871749) (lf 130305886871749)) (lf 131407344877742)) (node (node (lf 99516339658901) (lf 1008911876090257472) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987412517) (lf 864777995108745246) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 1071965573368102982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753999085758))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 103914386137229) (lf 7084360451406527102992) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581245) (lf 954857684640317484) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 127553281785876) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 864770297789153296) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128485) (lf 7822203197156533583896) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035945575395639430) (lf 963882476215320652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 17181638744) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 5235040296) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 7084369465202851627036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 15570264168) (lf 43435743043599) (lf 43435743043599)) (lf 2007157)) (node (node (lf 47832447000599) (lf 954875284275494988) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098981675319459988) (lf 900814488306286632) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804250415303) (lf 9076428662987640897544) (lf 135804250415303) (lf 135804250415303)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552459918) (lf 7896071233846752313360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7896071250339426730030) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 7305649325995941199894) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017446539126980612) (lf 810731500307120152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1071941932593037320) (lf 48933166948361) (lf 48933166948361)) (node (lf 860263) (lf 7969741127546529169444) (lf 860263) (lf 860263))) (node (node (lf 97316510998665) (lf 900815593925050414) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719377) (lf 963856087936253980) (lf 3288719377) (lf 3288719377)) (node (lf 630801) (lf 891802894427799588) (lf 630801) (lf 630801)) (lf 16577781943)) (node (node (lf 100615985488019) (lf 6715299469142098378768) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161174) (lf 918834384642424872) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348761) (lf 6494001586253917896712) (lf 53332287348761) (lf 53332287348761)) (lf 3490067))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 125905692565637) (lf 6420169582758764707864) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 135250937036836) (lf 1876163) (lf 1876163))) (node (node (lf 112711552966797) (lf 878297595318222876) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 7526983236581629083676) (lf 130304007577765) (lf 130304007577765)) (node (lf 972888033719779464) (lf 10403037198) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1071986469458493610) (lf 8560262117887677497380) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 963870381587324982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 7084324430306089467934) (lf 97318457409680) (lf 97318457409680)) (node (lf 64327135043605) (lf 1107982275759226928) (lf 64327135043605) (lf 64327135043605)) (lf 17248919773)) (node (node (lf 48929945346057) (lf 6346391609265000529936) (lf 48929945346057) (lf 48929945346057)) (node (lf 434217) (lf 117653516173352) (lf 434217) (lf 434217)) (node (lf 1008925627905638552) (lf 6125057699778824273932) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 221195) (lf 6641602564839673528336) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 6493992582353198022670) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 734173610343907344) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786663461) (lf 954846689523728408) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 7896125303430559924288) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 118760544075846) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 94560953106467) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 8264916049926136627228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (lf 7449944113)) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987297813) (lf 8265042151815214858270) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1107994368239648838) (lf 1761367) (lf 1761367)) (lf 2105569))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 7822230214356251344912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 810743595673223214) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 7305649324896429572116) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624254603) (lf 918813493921603600) (lf 13624254603) (lf 13624254603)) (node (lf 3288670217) (lf 7084360455804573614104) (lf 3288670217) (lf 3288670217)) (node (lf 57729259987013) (lf 698134917183275016) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 135255500439656) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973581) (lf 783720896249823267) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 7527136358968959959068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510207053) (lf 15972917358) (lf 6510207053) (lf 6510207053)) (lf 134706483601589)) (node (node (lf 47832447049751) (lf 116553870327875) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309031) (lf 819750793317302312) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 91268592222216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 7896107262643771342864) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 954858784151945262) (lf 1564855) (lf 1564855)) (node (lf 123709958095064) (lf 7969786155846221561878) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95118293049483) (lf 89620398850072) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 954846689524039704) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028745) (lf 9396248588) (lf 7047028745) (lf 7047028745)) (node (lf 128108541542600) (lf 7305703376888051138596) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96766755192972) (lf 107214061289518) (lf 96766755192972) (lf 96766755192972)) (node (lf 35737416605713) (lf 8265105201110486532124) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 792724804284579878) (lf 5839167571) (lf 5839167571)) (lf 7986913385)) (node (node (lf 118209782210711) (lf 684626313432203280) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362526773) (lf 918839882200645672) (lf 4362526773) (lf 4362526773)) (node (lf 53332287332377) (lf 8560262102494514708488) (lf 53332287332377) (lf 53332287332377)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682161262724) (lf 7895909108658213191704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 118758396592166) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980976582794) (lf 89620667285532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 774704900767809564) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 882790748645785614) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 7969786164642314584102) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 783713201815928862) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 972885279906660420) (lf 134704738771155) (lf 134704738771155)) (lf 140753864851644)) (node (node (lf 5972893717) (lf 7526983229984559317008) (lf 5972893717) (lf 5972893717)) (node (lf 532505) (lf 1008923970718318632) (lf 532505) (lf 532505)) (node (lf 761939) (lf 8560027917512914272268) (lf 761939) (lf 761939)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p24872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x411c3ae50678d823e4a832c6c520c713c48075061808615d40b38489038621043f0c8930fc1417e334866720bb0f04145505188f2014c828505b8e66108a80cc6c308f6139c80c505986523e5282bc67f0d0200ba82ac30d0261409e8138850a0a711ec34e805309c6414628f8498a09f194c3cd43cf879a0f3c211488991262222826c6c309c6403a825c4ed0dcd412605d81530261411e33a86e0a08b1a7437040998dda1c3204bc4630845000604b80010131410e2388039091141063768716a05f11e4817503f8d821b8281ec69d20693f8e169842290873f8c421503b807215ca81cc6c3206f11ec27384b2a05f015c81750358d8a1b82819c25d0d7a0a2a14dc263053540c623286570f3140be276849aa05b0c3c144502b86563e5217cc4650cae0952176c2f905da108a814cf5b1099409e4398816a04b0bec28f80fca04716d42d98620a0430be411b9006a03f0c44144457388e21a5c2b984888b8f1de421145c58b8a18542e34f6b810a3daa80ec5eb2037158c2e1472d8e5a1aac3464fd98d5616247ec4f2188f23c82445c0950f8b21cc3e243db841201d405743d987b2105c1ed4815902a1f4e44587d2a03316e425a50178026078a80ac25d055a0a247f48094a027220c3f243b780fe12ca1d9c3b708220eca7acc0851eb140460e786550b8512be2db84aea01f1a8436f41e983f6080471a41e583d2007c0f2500da01a0b1415c8e6ea01b372415d8dbca017112c3238fae9c5f38bc71a81f11c9138be0ff81f91c5d3cae01280e11e55207e443881ea0130b2418f45838b061882803c0bb01f1401622d83d2a00705c40f14cb98a9a15742ab8cb884db096c01e82e304d9400605d80fc9e77088c79d8620853b1b3c14e466582620b3405d83088cc719943068662847f088411f4fff844e088407d4ffd8aca1cd27fdc0bb025d3fe613282cd005d3f860328fe09fef11542354ff58d7a129e23984a69fe711cc03884a89fe30e142114fef8c5a15e27f6c05703553fae13186cb0d193fa640887be9fcf13c436f4db7829605346db4fe58126201e4038fe3912a1f027f0c473094e3f7e049884b9096224c3df4dcb9b961d7c6e64fdd8a92157450a4fdb85961c5a42ec89110b93f6623c84ef009a126a7ebc6bf0dc13f56584854916192a762a48a9c911f21dc32e47b78f6e223a243c471090d3f4e449884a9fa33f447e98e81053e39ba7e9c2b7055639927e8ce671d1e0a9473d4fcf8c26187c2914fcd84b609b2055c07501553f2e19b871693af278c4eb81bf139d3f2635f86de9f8f11c434784d1090d3f163e788089f871ca47494fc18e5e18827dfc14b028a37827dec7450f013eee0b881aa8207195c232879a81ff03fc00a81029e4f11747934faf9f5e19727dcc637091a148a7dbc6530eb21e627dac21b089e06cc1244fb38436114408b824a9f631d0439d868c9f5f11a443d887d1075095611182548f47116432787a30f321b1c21b86330f061bb40594fad8c9e1e8c7d5c4590f353ea62d78fa79ea61ff27d2c63d0f0502ce3c087830e5a1a943464005801a001428780d4816302cc00980b09f47015c24b4fa1804a007c32a812e8f571f043d4c0110f561ea2379c6f30a0d12de04184b68fd322443f444b788f616f436684b69f3f118c3ce4f9d8d461b8a7cdc69104d93e6622f87969f2f16342fb4f9584c61b1414c4f938d3e1b827c8c38d08453e3e31b85269e0b1dbc3b28f049f1b0e141ea4f8b88f2098402c802e9f13158c3104f8789c63dea7c2c6a70a3612723eec8950fb93e0e68386209f031abc02c8498908f21cc4234f7f912a201a7bec72d0eb93dee3618f70901f01541d581ac8f6b1ed44074f79805e031611380c49eef0c9c1908422896311ec2584f7188f612ca7b5c47b1ee11fe67b587f89eeb1aa43864f73853a1b2c367879c9ee31b442594f6f8d9e0a6a7b6c17103c13dae44c88749ed3068c0c8802e9ecf06340ce802e847b18ec11e4f658c6e16527b1c47b096d3d8623d86d1096d3d461108f509ebf098c368829c9ebb158c2cd47cf91161f3a42bc89910ad1f7e44187de9eb722544214f598da20a6a7abc87510c322644304f558fde21da40ec89710393d4e3db88649e9308847a44f518c7e10d411f4f4f908e21cc4064f4d8c7a14a2789c63f1e253d263208f489e97088c113812e9e93110c11f4ebd85960ce2374c76b0eda3ab2373c6e70ce21ba2759ceb30ede3af2442c1a7092616723dcc7b911093d1e20e83409e8b03cc11f4f4384ca099c2114f4185960c1a79fc4410e161e1279ec8370fdf225c3f74f3b82ea095279cc47d08fe188279bc55f0b5d3cd607a827306113cce1c28f31859610e42114f2f8876065c7874f2d88720dec1834f2b847e08ec21d81ac9e53067c10b4f278446073412a4f258d7e3c8e34f86de9e431aac24d483d900a20464498810826b045c3888e16826704cc00e81348f7b1ef441e4825910e2092411c89910453c7e0b8802e84af088c12b4f1d8ac6165a78dc21b06d6112c234824b1e3320d478bc8990ff1200643e88009e2b10c42354f13844203dc21f823e8feb11242148219068e11a4066883b04661eee3dd87f4847b08840cc823c9e231a0c33d822304aa073c0e6875c9e1f088411e4f0d843218a421482309e17086c323844b04913c2637b84210c41) (q (ReplayFast.packedGroup 6 0x382c6a98f7920d2082c7ec83b31cd614c484f8c749c7f094c30a8e3ea13f38c41ce8e74a0d33de46a99061800a39ac2988cb31cd639b42d28e42a05b3bdc1578ed69de714d42988ef29e4316447904f7980f212c277ac07911093bb650a8545143538fe1288253082e106430b81771ef1355e22e82509aa71b9c296c52d00f240b2299ce27216e3f643b58e2c8a5b12c481643178a0a0312116cd550c4108ae287848682d3121c33384a6800b0014115807520d2005c0f381e308ba05a4023804d1c1614c48634005800a01d44428e6a845705a403a8005110a41a402390c282d301d4002888520d2013400b88970412078c0f3845d2142095a002d069002e01d483090c503c602c4776800507a205a47138e231ee63acc0b5c7291c3d05a62988ef10eca3bd2002c13904860124023804d0062382c298852d0a663bc46a98d571bf63ba471f8ed5016e11c4838825d00d2210442287a70fa21f3c0b58169000a0464116822b062a0c5c84f4eeda18a01d4834801703ce078c22e804d008e3bb4863c2570c1a185c2918caf1cd2143c6f550c5a0c241a402680471dda430e05090bf14ba382c860c5311cd542fe705813f1bd53bb603a8eeca0c301d42584eed8962418477884d11dd1133e26d84cf1dd92b662ea85e515b142f635984a6a17701a418786b5051142e671384c51c4542de71284db1c4d41a61ed9068a15b3fd483cd027206541d634e86dea0d341d403a84b11cda382c8108e6b00d614c465985a31cee1b040568be907a204e47328ff5054e213c73387d302ae37ac05b811d061a0c6473990691f9141d603a84b107b6221c7368e0b1cd639bc2988cb317d2168c1578e7707a23992838c50f1f8d418626284bb1dd90ea61d48592a0bf1af41878edf9dbe3fd2816ce6f098a39aa810ce6d098639aa80ad0b50d7a0c3c76f4f9b82e2400c0f3845d0ca2095a7b9c5310a5e38aa7a2c53514b9205608e88150511221e4438eef098a3bda76fc85310320a22759c32b11331b2c14c4897912e3bbc25d8eea912f133c2618ee8912b0c6483a828c91273b7c3948ef0910f136c2618ef0896b1b4425a48858d8612d2440c1f320c105d679c817490fb018c80a487b80e241c2439c2631ee51ba63748eb290e3011c856486f80c640b2436c06d20bd21ae0a990208e5b11e4396486980e241e212dc25b1f351e8e3d18fac90a318dc4424231843208c2125c21b049520fe31f8f4484e3096c138426f84b609ba119c219046508d610c8234845f0864117448588e21212245c4710915092610d8248848f086c123428d84ba0a32143c25d050d12a623984a88513097414444a588e612920b7c83f02dd200e41f88028fef20fc3fb47eb907e1faa414c87d10511ebe43e87ae906721f443d47b390661eca3e3c8330f8d1ec643987b0906321cc42847e790e61f9a3eac8870fa91f6644b87d88f93225c3e4482d913220b205cc89901710e0e44a83828f9b22543e647a791261e9a337c8810cdd182e438860a905f21b4305482d90d2182a414c86f0c151f66435860a881b20c420647d7905e10323e4c82d08190e0e414838282df1f640b747af8fae05ba05cc7c9017100463d780108f5b1eb400847a78f4e00423d8c7b100211ece3d98010a16b1af40388531094d41ae110906aa0fb01ac83e503380e240ca1dbc47b076d09b634a826c9feb01c47fa46f388fa1bca7d9c64d1f653e8e23c8fa29f0b11e47c24177844a05da16ac26505a90a661318298852f098c14b450788fa141a11cc221047108ee110823a84830884120428184c20a0213fc26104fd09ee130827a84fb098413e429584c60a5224bc479092d127623c849c896b11ec25a438f84ce0e3a2b6c47f0ad9094e111825284b3088c12c42518446094224cc4790931125623c849487a302041e8508f8d9a423a82cc07d20b13ede22f8fb69ebf02147af4f8188f23e0279fc63d1e7d42ce03580711c3942c620e841907a942be0e2802ea15b055c054430b823e00ba182c30508260c2a855c179042142a62728f70a14f01e47b1509f8c16103484f886ea14b1b247b850a3a052129a828c6a720a1428632885f89e67116c799509f90fa20c284ec391035920664198818a0bb0abc82e4f6f809a13bc1ed43d184c60f447b74f2b8c7e3caa257c6cd095d426e2bc887710b7225c42d501f872206227b0c473203d05d67e0862102ea15b22c7c0851ec1160e2c78582891311c4244428b84ba0a2a82ec25d0d6a417284cc43d08450a76040826307a20a7284bc03503fa025280fc5a50951224612e901e90cb182c432889110d9425603f8f62a1271b0c25c8f70a033020c80c45818b021882848c6c30dbd423e23d80830b7a12d2846c6370b2d12ce361847b00f212ca845c24303c51f4644987d0a113009409b508784160124057502f8d4240ba842c4b90dbd420e25c86e6a05f162c81748838d8a1b7a415c899105610323f2c7e511061f0a816c25d055240b2823c6c1208d420629c906d20f941fe27986e6a0e3169483840998d3a026283ec6b70a72129a83dc6830e2d41c623982ad0d7a41c483cc3c1206541de23d86c309d612ca7acc2631eb141d640a811c8b3b081405745998b32183c2ce50738d3e3f5a24dc479093541c681384a8a0df129c836c11d0fa6213a835c63b047541a63398716a08f) (ReplayFast.packedGroup 6 0x2262769c03d05ba3f32768c04307330e64137406d80da0f041454e7590ba20ba739c6ad04fd39c61c2845b07ad39be30685c29cd719c413e4e5d81de149272dc19f1e3939660e481769caf071c7fc4e55809601dc7154e438d4609f2720c0450d3638f41cc8e3f90921ed41374e3d8aea1222715c6c50d4638a614d829904fe3ccc13e4e278d5e09fa70fc6c5201d382e02680ac912b14d435c88949c133dfc1f1826e9c0f01e427580ac9c0b01e483b480b8fbe202a701c04d09e202b25edc3d907822f6a700c197087618fc7874dff808a1224137856f213914ae35a82b10511149629286110a5502c64088899206600940584dfd8d7a01c4188852f1dbd37ee0218e3c91331af4038881120aa0a22185c1710616400a2c3c335113116062c385809bf301bc7b04df78fee08ca6f2c65d0fb221da6f1c06b20fa0c4c8364d538bca17545704897870a0eb23b2c6cf053100fe169868c800b00fc002876509e61b14736876d1f2639d23b2ce6f0eca38fa449c59109391c9e1898a3082d302f416a403f82d200fc70f87290e4e1c847138e290ec638aa0b4c03f02d23b443948ed90e4e1c8476d87631db905a601f81691cce1c9c3908e730ec639c23d9c6bf208105a600284b902d21ecc6f582ab1cdd1ece01f8e6682d300140b4803f000a1ecc44b84e91125225e77087291ded1ece01f85cb1aa639ba3b1c69d1fad00fe7058005007e13cc736803f0eda1d9c73a90671ced05a62758e6a807f00fc0b48e651cde001425c90b510a620640358e06841714347e34169800a05a42748e6a82d31d8c736403f8ec6001425c8075041621c485f81690a6201ac44b803f1db239546fb403f800a127c24084f500d614c4239807510e242fc25c825d0d7a42d4426884f10a63d6c3e988190f6637fc347803f0236000c7e384890a1a15bc70085f71f3637942bb8e050eea380a44bc8971dae13bc769489780d614c424f847300ea21c425c825d0d7a42d4426884f10a61f4c40c87b3112e13bc6fc8dff1c81225e816889682d305a476a84e91dad05a66f18481041601d425c8dfd09d23bc46fd82af02d137f6034825d1dee37f47778e09007d378e72184e91bc5390e77784e51dd5082e104820b1ded390605b811a8ec739bc3b18e3f9cee39e43c3871d1ce538f62ba84849c63117c2114dff9eb601a412e824303c60794801816507720a3408687a91bfe37e40218de49bff387401d8e3c8f6701d44388dff016e046c12181e320060594720803b0f6538b63f78f0c9c4701b482e4e098a6a3d8c3648ef8807f11c405b8e1d007e38244204e218d923d8a704c7d10f4e046c0b2908a9c0f41747214deb80d240526f1c4ef1dd1354e6a987291dc1354e3b1871d0e523b8c77287871dcd2e7623285338cae095a105c7651df63bf43c3871d1df105a612e853302d211c47744169816e01a410585331dd200fc0b448979dde3b5c6fe853380d202dc09f8531216a42b442783b90fa60794121811a82d3387442088110f4e0a2c0b280b18772079a002c1690a6601dc05880af008e057c44b81691aa614cc03b80051c1212d471180af009a38840238de30092381c6f58e2720563dcc5ce4deb80de1acc70e88411fa6129c7b981f11d662a6c1608e1e912f14cc03b8d5302d2001444b80b1015e011c25a815f1c8640ac7798b9c912f14cc03b84b51aa605a400288971bd639aa712c19302ed387601f9070912f01dc25a80af009a011c44b4deb8a622e765ce8ad499171a5c24445338dce14ca5ceccb3036e06d46458d57173914ce2998e27000a38246a981691c4914ce0028d531ef237ac70e81691fa214ca6f5c1691ef2354c0028deb0a62395c7788e258db614ce2998d570f5937ae73281691aa63de405881391c4a055c7358ad500ce42d442787d31bd6354c0da8cb29bd7046c05b8dea9c4b354c0028e590db62fa270ece570a6238923d6ca9b17da06d45b5453395362fb40db8bd48a5b0c3c14444cf8f5a04721cec04d0d421262105c6b50d7a3bc20b5c077015d05a60b485330416055c0b58e3e8417133c2998f79000a0e740b48047110e382470e8e230416381c71f806f055e41743b5852d102638b47ad8fd91c42010c2a08fc68a673de41ce8169000a1b9c0238e6b0a6214cc443815717d238c47374e53886a3c3a728c45704a138c61608e669c4b39440348e571cb2394c155905e8a67390c73283c11cde399415786b500d20a2c40b8831216a39aa296c3c121590e7685b80050a5a382429990b91c46130c712820b1fb241947038e2d076638741ce83c11c623dcc72e4e318d423f22299c079110a14ca443c077015914b67bc852d04164082296cf79000a221c7ec83b30a5a1a848328e5b1cd638c47328e750a620f041ce8e5d98d20f6436090629cb7396c3b086e50d823972734ca3d07ea294a443cf790dce221a0b4c1691c1538fe3738e2682d337ac0029069099e082c85b90bf1ef239a472180b7007e143c860847100ce32cc4d089a314ba269c050809b1c7e2e740dd8e6b0f4e1ecc420885302d142de7bc8e6b097639a23d6c7d30f59133e2678e0aa14718dc850c595213f186c29150618cae094a72ac03f20e21acc8514de780ee3aca44bcde71cb2395c72a86b30a6201ac01f90a320e1133e7bc906920c2225c03c8885099e3bac2688ef6a0d3))) (q (q (ReplayFast.packedGroup 6 0x24c3e087bf1eb620444488d851a1e143c6fd90391b4d34268bd8227044a11ec130802f00aa00cc3618d611a12143c8be87c11eb637ec81b8d64a2fb000404781fd1a2640646b2517b806645ec6b08d4d1da63d3c115517b8066018c04987c10f7e3dfc40888911aba3b4c6c251799ac2353428782dd185545ae7c3915f893e45b46938421044a10541138ced19aa35a401981470552018c3908db122d636047c583011ab20b74503815d22be432c3338ef2a2d7018c15481470066143c26980930f821efc7ad8811090e199c437828922d634128bbc6c10f39454e19c9152a2eb00cc01c8ce6a2e745cc1aa834b144545ce50e8361145d45c635b8fe09f8b3f1406b516f806e00cc67051258d3a3f227efc055224912a67ef84a8a2db1ca4693516b861a454a6f1c5391bc5419e15b9066a2d3123c01744a980ca12a28b3c3ab035d45963768feaa2c709cc180515da08a1c6a7dfc06505723efa82bc2ad1f7f080404a4f258a461c325f9c225044e415a58bc3191abd2aae210841b044e088c35f86c5067204da2bac5950aea2fca3f2c7e50385220e35084ed110528968ae826c8e371c6c69347b58296143c512471b8e3634e2047c06103de023a36ec0b7027a035a245cd2d097e34d2138c2710146052c51242719e4a30ac0258221162e00c45dc91490b0e3efc555817f0302122c42487b50dba09c46ac4fbf81423efc5124f25809a012c0248f2504422c5c20a8613083e18741da859b1822061c619516180ca089c1118137066a338c15486bd1de51c6e38d87251a69457e25c84df2186364a8aec80d0f8a43128adc4c709ba363a8acc48720e7210c049471b8e3641cc20a86130f09455e323912e8e371c6c69e5155a2aa0c4c1878d6aa2ab187c30c86130c3a33ec1888f82a2a7089c1118136a2a335841878cfe929f0894113894e9f97108420d8fca9de7089c11181371e960c3409c8ef2929f09f41308677005d25361128227129a253c017514f844a089c4908923005d45368a484f12297452c14f82b51991452e6a682a9198d45268a482b7055635328a4cd59053e35a27dec639087a3ef2714c6d1010a38a28a3c0d3046545161328263066d43b631490eca2873d24027911c83bb07640ee802ea24b0eac89251418e7a1d0c346513f88ba19540ef82548cfb19f43388748a27b13f427b86c31ec544ee314912aa27311740e68250a26f19540e78252a26b19540e78254a26711740ed8250a26318a48958f550cb944be12587f98ff21972896c5eb224144ae21780cd046544a62218780a24f157c2e8857ca20b1904882511d8c824472891c427068e448a892c6ad05010cfe3208f2e86770cfc20c833aa0d70664835510d88764432891c2c905d144563ac9114a24306642ca46358c6a3cba88fc0ed1e911986319864f0f3e198288ec4431e1d446e21b84590f4211ba52ec54914b9446621b8782a22f10c4236511583aa0f5a889c5491695444622c87a108d9443e3d08780a21b065c11c4f158d5209f2413c4551e29200618f8801104d3d460768f50a21710dc884c7a121cd3c561b88f14a20f0b241a582e8a20b110c3c15103888608f2880c1790af543fe35287490d061c3287ec1b10b5d4016147900481b7039c06d50fb85960dbc231833c81b7036c01750f98d4e126a331c79f0cc543de2b3817690bf1fdc42f50e59e92190417d878286db10cc1b690e481d703ac7a450f5833e0ec2879c07d005d43c60778306a1df10dc87350ed82fe08c2875c1a51e1d43a622c846ca1cf0dc4872c45508dd15fe2bf86208a0f141c31050e381d608fa870c4531e29437e0d8874b07ad437604184b0a1b7114c23650d980c6132c35e8095109612a2769c69b1da5435e102900293a7277c4e98117139d4356025827ca1a73bd427581d5015d3bd62758ef4a1a3017c0a0808ea19f07ec7688807000115ce0228f611e9e15ca78fc07b1e3d433635e8288a1331d241c29098a1973b4c0a38fe4a1931f14000480f82e60e3a2c6c58d101d422603d908903d50e0634880370f821efc7bf881104b609bc295842b05920e02863c037028e3f9483350c5829200021c0c6b500c614ac1458381089a42b618f88250fad155e2a685572159430e03f90a4a183058c5094c8b8aee322a2c3c07d0b0d41ee33e907a8a3b014c28e8498a17f014413e50b9906a11a285bc6af00b209f2856c48720523fd282ac6af20a9427615a8699073e023c845c80704dd37fe34d8dfea0e31cc41c74e298d5e0164714506990c616aa833c6911da51bce3578059093902fe05f86f2a0c71bd416a505f8072025282ec6830ce61d22739c055075639ca82ac0590935202e405826e8f871f7c3e1502d84020002810c69b090e3f3428482d72001405602c8e2a9e43015c7904eeb8d423baa448c6b911213f1e16e80d69f3702147c34f6187363d827c9c5091ef31a6c2434f618d3209ba115c69b04553c7635186e09dfb1adc01981490a5e3f8237bc5030ded3bee1c283d69017202c0c44bd587b20f045ea4ef98d72018c0a183191de7024c7f482889de31b0c27386e49ddf02047154eeb89c61262774c6d105313b9e35b8065006614bc0a48edf094d3b8e02f8ee29dcb1a8c81a4ee3a0fa3b7e42580909dbb1e9c3e580d6815708240554edb897637aa5f3c50f17cd3b5603981510176) (ReplayFast.packedGroup 6 0x1c846ae46698d8a41d229ec22d0d8a4572116c53d133614f43588415084219a4180817f1a4e211c8a4895712ba08b44ad495d89ca430a4abcd2702fe19a420a84210602211c30f86130a4633746948d3509a22c1a116c61f0c32184c30e8ce905ba08b2423caab0a7b10542108669060205fc693871b08360cdc4ab853d22aa1ecc8a4855105ba2504833880d108e256c70e915092b701348a749419a0a0c3c6b445519a9a0c3c67c453d9a4e255c20d8421066e1ac420a8669060205fc110853d0d02250447a82dd01a635544ad90a91f9d14f669389570296106c21083370d621054334830102fe08941138b4912ba154425c802f0a7a45245d782dd1aa213446ac453d8c3e1864309861d0a7a3dec4d74b49844a089c23c804d005d257669389570296106c21083370d621054334830102fe187c11282210c32184c30e82270a461544017895d22922d2427589af935e358a5a4d1490c3e1864309861d1ef645e44d7c29f045925765db8bc292af106c21083370d6219a40bf8d2719d2338c66c8ce1053e0514187847b044a089c29e8925005d14f630f8613009a148c50480a3178e2f0c29e8bc48d6319a4693842108362d2419b86b119c63364670829f129b14c41878bc68d63106c2108b49066e187c35884150cd20c040bf8d270c2625744ab85231772143c4a689af05ba30ac05187b4935f052c6a690b319f21af429880b7061e41ba4a6c225044e00bc4a68be7135d255e20d8421066e25741128227009a2fcc017868712ae1c5c8aa4be785ba14c467c495792ae4534492495d844a089c25d8bb9009a2fcc01786870e2e45544a0895d05ba3dca5dccd5119fe358416e8531061e30125a4c415084219a4180817f1a4e187c3098cdd13362aac5a48523160e131425d8d80960f45240a58221160e2edc5f38d28976f028c4f38a1301a6281a583d149160d2d268a4804d160f347c16e914e95571c6c20a84210cd20c040bf869d155602647f38fce9337108420d915292431ca467646b1882a108433483010e36187c30984790cee1a147924669844e08947c5861f0c26148c0bf8d2719ba089c1128261009600bc7c58d290a1e24cc1538d228aa311ec696435d85521af47f0417f86ba19a42a8854102fd15d64908ce88aa30894113916f1f1645d20bfc6690aea05fc67484c71a4e053438d84150c26154435886b70d7a1aec6778ce319e61bb48b082630f0e057446180b28aa30afc7f0417f9a4e45b42ba817f06ba143c2a8871b1a4e1c843b18d848aa319a40198d27029a0d74284916d0aea05fc38d8421044a10541138f8b0602026439085511aba365c15a80651fc2199c865466986ba1424693916d0aea05fc38d8421044a10541138cbf0a1e33347c58301013240e21aec71b1a4e45b42ba817f06ba1d8c81c435d8e36349c8b6857502fe1a741ae84b9098e1c847e48d9686bb349c0a6871b22da15d40bf869d06ba33a433482a9206a338a490c52f19dd19a60328d27044a089c3348ce11f1645d467380930f823d6c24387210cce33bc7f0853122c23362334c0650e361a746938421082a09a401b830101261f043df8f5b1fa63de4673872119de02645838ce3216a1af47798cd886bb0d746938669056a105421082690602089411389211772248c5db91691f9d19a6693916d0aea05fc38d861f0842105430c86130c3a266c180822d057e0194019814d0d3a3bf40498d5d0f7e02647e98fcf160e19a24cdc227044a3e2c693814d057e187c30985230e36349c8b6857502fe1a74509815d15561b82334c065229631ca1aec35d0f7e3f4c3e08d2705ba0b5c019871b22da15d40bf869d057e266c5a48efd0cd2357404c8fcf160e31ce6a690b50d7a3bcc67c4b0788f21afc112822704c600bc24786de8cd33bf42398f5b05ae00cc30f82250442184c1138f8b0a4602646c284870cd21a5c6d98fdf160e343a5a4cf5b05ba0b5c30f82250442184c1138d551f16148c6bc8471090e19a434b8d9b1fbe342c583cb07019212124cdcd27057e05342ba861f044a184c11380651aaa3e2c29190c086bb349c16e82d7029a15d41ae80651aaa253c02a8d0b057e07ec000435d9a4e00cc0a6809306ba349a0bfc61f044a0884309822719da33546c98033029a131c2398065198605fc16e8d5904c23e2c29184f91b022d244cd899f019200bc02a8d0d090a1f0415f8092890b3d6c3d4817d090905fe6768cd51b2605346618065098e00cc30f82250442184c1138cd11ab209847c5852309f236045a48c2b133e00bc02a82731a1a31cc0bf818701223426421848499a3330c03284c70066089c11182b51dfa024c8658db10f82199c3e686dd1a0a3bcc09b83351ad1330e03284c700660894113850f1b023e2c6ac82b52196199c2a08fe08aeb45b469a871b0d3a15d436886e08aeb40dc6848cbf22be1b0c23d861f044a184c30e8227212609847c5802f0a46333402a8da70a1e330c273857519a1424e38d915f21261bb434e861f084210543098301209a3c92849cd091a4e40e63908cd6a06f342466482a71a4d342669382bf1a4e05348af871b1a12338c031903722d645d404987bf102222443b18ceea06f3424269916b19cd34268af90931a11369e83a871a9a13349c0a6915f0e3645ac3b1803308f60894113917b04c200bc02a8d0900c6)) (q (ReplayFast.packedGroup 6 0x88401c80930f823d6c7798667090e142408082d71772347a38dc71b1ac11a1e23d803117761a1c031805f19f51a1e20d847b00622eec21083371a4e089c1128763005e09843438485198e34e482986c302b21c5c393471b8442089c6a6871b130a2ee23b1c485198e34e4829847b00622eec69381590842106c02e807f066e1d8c58387268ec71b0c8204727829a1c8411082271aba361401b8bb901260b5c3e081011eb63e4a38dcd4d1ac200dc8398f78890b12140ac8d27035e05fc09e805d0042008c69c8cc70d3a0224674803301261efc408872700fa358c4488d970dda1afc38d4727827a108420d8d0102ba1d8c6cb887b067a1c9a0d7c031198e08941108d1b006600d468e917522de336c8178ceb1a7a06bc1d58cf09a7b331c68e8d1b006600d466d9175205e33ac2c88cf18eda33c268ecd1b006e347468f471b8e361a3268ecb071a71346e69e8d27198e05643da80650842106c11183391a3a04cc09c80930f7e204468d4d1d9a3a127c0a6887b1fc134f669c8763198d1c6e376871a9a3b1adc35e8d6a9a3734f44488d229a33056469c8221044e03ec07c850905ae0bfc6a7869b1a1f121c7a78fcc9a0f14c449c49858a122612445c69d210900c60188d26901b338c0fd888b101900c666387b50061266e29791708f6b1b1467640319a0e33cc00c801b1a72331c34e81591a32004c0bf80531ac2358c26080311ad6266c35b8cfb02821ed2683ccf30032006c69c8cc70d3a05646878d071a331bb435f868d0dda006400d871b882a184c38d4d07850600c4009899b1a3234046fe8d069a33018c0a080930f7e20447e98891216a365a687c01302fe014c686c4d3098e35e2679ccc70d8633b68228d3899cf1a6c8674ce38d363b4266ac26100a200ba663d16d1a692c5e2988fe0935f018c691498585ae040238dc71b0c32106c20f861d0e6a1dd43cc49338d1e121a437c6bd10dd1ed629c8fe0890b05fc03f813d011205640ae87b5083605fc03f8421010a0cdc3588d3882b334e424281591a3a0b1415f8d7282b326146718933160e33140bf8081010601ec3b189af162e05646b782a91ac52c5e67e82a919f505660bf807b083602042108337027a14e40ac9155162d05660ac8a30930b24cc583817f19c6108420d8223208a1b0c36286bf010e0ce44c24b0780a2339a499cce3207a452c6af8d4f0546332a242cd39090a1a7481f8619083635da242cd3919c624cc58384849267346466a82af199112166638c7300b20144018801300aa338c7598cf31aaa12141628db0890b24cc29a848492670b1468244859266187c30985230442017c1628ced1b02343405b850f08e2134c0fd89ad169e024424287c099e71aa481a4cc799c6331c6798d0f207a3352679cce3198e40f46794cc79a36331c1508cc89aef1d8c3ce4d59a07e1e726aaccd50e3a335a6a8c04f02b534766718cc49a370ae41568d4c99e70b146794d19858a0ab46b44d0f85760b146634cf399aa0ae46ac4cef840a02a2673c6a905fe09f2671cce719c640f46914ce3854e0a846714ce79a6a0aec1608ce39a3e33646934ce19e9633760a8815502fd15d630c842108360d0430e85c11a3233d46898d171a3634742d183190ae933660258c7299a31a748484687844a089c3428687005d256e30c81b10c3a172420d8421066e33f46b78d5f1aea35dc4ad83190b523182661c6c70e2d330627886e6997f21ec5184c7385ee3c52615c59122cd202e34c839f1015301621084150442089c07d80ff00a20c0a5f3c4c1094d2f1602780f8977708941138263010a00ba5dcc69b008a2ede7f28fcc96d70cb40994001858a07d40004b0786522c1a40ac2a3012506e618c86b90a6a205208cc25d0fa220441448287023219ac0dc87a696932fcc7b84b07844e088c03e8136955710a4314900a935f35d41548d6a930b058c099495d97d22f0c08b8b6a90f721ec4adc5350a62365a4abc0851dd1253e40f8838926724cc09f8143197d24ce660814919b1248620d86190f3521ee30f86190c2618747c1852f1a01211e0c08c5e8f6b088c4fa861f0842186420d86130c3a0cf450a8a09022e33f47c191550a5e0214680471b8f0e02ca358c6c9208115d629c8c608a7b132c43d414783ee169486c413d82fe349c66e813d028e33dc0398cc489ab011434d853d1da513262648575097e13546c744c99af236042648d7c8aeb15d46c9448b891634a22bac4bd1b4514f67a7848684e313142688d78845b1acc03580b70a6241ba0bfcd270e521c6c116861f0c2605fc1318b490a4614f43b185871a4e15d40a58421044a10541138d810a1e1ac423d802f009601241808d591a1a0b7434d82708d6334145a48d81044a089c6c984bb0a6226cc6578a61014600ba2bac53d0e3645b43b18cec8a7b349c0bf822d04c62d2438d8225044e14f4354804b04fe2fcc017829b21c215d4694850f19b915d630f86130a4624cc1b389848a7b349c0bf822d0a7a1ac430f861304c62d24291871b0842105418088470aea1b44490894f0f6a028c7b8494f8e4236122bac61f0c26148c2ba8c311776253c2878ce1056e33b24a7cd81056e35422bac575129e143c3da80a3091630aa4a7cd790a5e3612423c225044e00bc33b86850e191ac616b86b10096253a358c6b119da1c7467746b185ba) (ReplayFast.packedGroup 6 0x2e9a69ec25504ae01ec0984d3980a61272696c02503cd34a61b28353179520f641e826e9a4705246e74d1f80e6418268ec36917c9345e6e08d171cf5346e2a68ca69a3313f485384f49a2f01dc14a4d1581820b52689c48d0be21662687c70f1a1b195c232879c9a1706941204d078e2a1a32682c7530d19250631d894097a30ff45e84d03859e1bda680c5f1224133fe325824a99fb1c4c37b4cfb88ba108a5ddc43b177533e60df864b049133de387831c99eb10741844cf3860a0c24165837a8ab710ec78745578ab6155a678c041213926164ae8984835f1af40d74ced80c6415a675c4cb1f7d33a615b90c699c301ac8404cdd802a3caa66dc4570ec502b634c80ac97cf01945f34cd788be445266ac5632259023e01a808e999f11048724ad9898e3b9a115c03d04551ebe0218e3c8a5b014c81243838bc62b6210ec0690a5905be10e816e843f08743d740b9843e02e212fc25f07053336217895a999701147bc4cc980e24332663c437222132fe26b903a9917010c6454bf380ea435a5e3c43f21c52eee31d90ea96930aac85d44af88f612ba435c04f10d520fe110883e85031aa41404173874a05ca259c6ab0965297e23d8bba935f1904894439d89e20e7225ac0850969261632b810320623c9c363875c92bb115c89a495b8c5e451a4a6c629085a179432e8f5521d92506787823f01763da249cc1a30481249621e819f0e8a0ec2456c62d2255033e31780ce914703b4835489383663c2a445c6430c52197243dcfa904911ed621d823c8f5b192c0da82488ec70dcc23747278a0218ac3054709839a11741e946a586720cf405d90f28d0f18fc11f45758e163e92067c0cf04650a0602882ff0501146e28b851b0c411546352916482e705cc838452b80c614aa264cf5b1efe37fa259c0571125106e27884b2873f011434d8488837301d40b8820503cd06be6fc902700d90406112822719a902b61cf826e813714bc7fa40318b523232002c031198a001404d807319b9026e20d84211a72040404d81af00ee0cdc03c8159015a363c6b88d03129a3592056cd390202001404d81af00ee01e409c8101097234e4056905100ba12e40ac8d390986136c6808ce91ac6364c05b91250372365a0d7c4b9199205fc5f990511ee202b66948d31097a34b204dc0050202056404d8cc9044a089c056802f08f61ed449c40ad8836098c8a289251a4633dc1878d268137108430c841b0c3a088c03c809d00ee01d404d83370b822f0c3d681ae800b33240ac8d39044a088411380ad097200140bf8fff01f2331c284851f05ae26bc2a88263005e338426488a28aa300140bf82231ff600140bf8cc91a72331c05684b91ffe147c4d78227044203e416b850902b21084112841b066e13242ba8551115622b4017457582b202b425c8d39199200140bf8cc71ffe142428f8227044203e416b89af0e12257427587291b0113263b1895d0e4d001605684b9199204040ac8d390c32187403c8077013e01cc03a85c1099204f47ff8cc70a3e1c2400244c98836108419b8223141227444fa8a19036a06be2ba8d14815b040430c861d015a05fc09e807900ea17040d786871ae635bc68a8d710992169452f468782b20404056817f027a106c03b842100e60cdc50481af00f225042648a108aeb344c1878cf48993131426d8d8e835f02b40bf81591a7244940d7841b00ee1084039833700f21a1c6af41af82fe01cc20d807708420cdc8aa887a815b33240808d390442186430e822701f2331c82882d7015a2fcc02e807900ee01cc03a85c1000a1c2426486bf0d8206bc4ad85748e13089c11080f905ae3ffc2848d39198e05644d7895d197d02b669c8cc920a21c2444580ac92bb1a6c5e3488b99923ffc69c8227044203e438182d7198e040402e807900ee01cc2648fcb035e26ba384cd3919923ffc113822101f21c2436f42718d3601144454101930a040403c84e919922d22080c031198a04046658d39199225740bf905104e234b4666853119c233da666c225044e268c4d3802e92bb040466581590e52106c03b842100e60cdc1118d6f19fa13144ae4101820234d2665c10102b2089411384b9130a33248b68d731b26332c6668d6904c600bc6708d071a0933366658deb19c23412665c07700e635a46f58d049993004c023817e998f088411382ff01f132fe6bc8d611bd633fa5e3c0451a1d26be6a78d6d008a34624c2c0311989222e645839f1c7d1ed6696853119ed040601886e709e613b466581590f6a040435f8cec90f704f450441af82b221ec69c8221044e03e417f81ae90f7187c30c86130c3a35ac6c28d971db63e0a0d7d1550842106c19c81af0e4e1d8c38d8805102222440a28cfa8ec7051467f4727828a33e238dc0450d363f32343cd6f1aea01cc67e853906322f1a080cccf19ae333466484bb1bf900c669c8031198e0404242c6c51115040669c8cc7006212e4892803119e6456c3438d2702020c4469c803119e60404210841b067212e46938cc7011205646869051205e05fc09e805d035e057403d871b102e1f142428033006a336a38dc8910d0f131c6b14485898e342c0478d16835f088c0998cbe8203131c6cb4031806206bc6964031890a00c466381591a7211ec5dd90530ec61a1c7a58139135e34a423d8bbb044e089401782610e36)))) (q (q (ReplayFast.packedGroup 6 0x76c0eb802e98c7318c040833698c70cf419b86cb05352c3631b8f88955f004c09849938182418a456cb0d107d042e31e8fa50dfe34a2045c1390116042c32b84651c7e3d222f0c56b0c41042e09e8139021617841bc8c62907f109c2344821850633da2adcbbb0876088431f8e01107e33746b4855a8faf1eec85f83ac8f770eb435683b08df711741ea4609870a33ea2f0cd61132631621abc2c91d210ba61d786a91ae502e66b18422811702e421e808b027a04e410c810b115a264c1bc85e1085e033416486090df60dfc55787850df20ba4410881f0f7644ac300835708921f5a557c2c9019a10bc4c982190272188c31e87f501fe33941ab45e1821617824c9c353069230a2456c10b18b224946c2481b9da60ba205cc10b01711f5603d81e08c1310bc3f6881b045e182417246fb885e0ebc1d8826902f239ec117460982f23da2235c65504b10d5e1bf838510561134644410b827204f422c843106ee11aa045ccc7011602e65a3892507fe2a02045ccc70e6e1d142f08d17011636147bc80b8811710bc1c88993132e31645698cab06ae0b2466287ed0216022a2f0c13d185224940a7c3ff155d02e61ff8ae6811b1434665408b819a10bc3168181115a17843f987f10faa207c42e814f05d20b942be8037011a022c37d826f0c12158440280b90f4d3bce32a81df04b13a46388880099af0e1466b47ab8f56025273dced305c937466e882bb1bb5333e6678e949b27195c79c4d358d7e45da68ec74d0abe21ee325887a998b18b46624d1b86d6347268bc9251a3504f6663813d052d1b063208f4905f61e1209ec13d198e24945f286c1180b0fb464446c197ca10e41c2845b1e66184c0ac86f90f0a1d0c36d8d351a2e1b04370413d827a331c6024d598c5a10a4662c18104610a161498340827b331c09c82851cf604f46ac8e911e663d2c66282bf1b262f92748c13d159b331c1f5cacd17ca2b4c1f58c889ab30b2c6ac807300ee0cda09ece7b050a331c4928999132a04f44928cc71d1f32241f68be49cf7118c142413d870a04f414cc1d120090a161428299124a364a694d0310206195c3638fa8850b331c14282979b262f942008ad2850b331c694828508ba04e44928c591736041c77e4285850a249456642859a522f9462c8c89052e0a12694cd2917ca0d3c62c436d8f420db2733c181224d399621c87430e0e1dfa360c6c107a9345e3628d168217042c6534d59887235648b180a89caf0e141e94d1f80ea347a707c25500f6095a6e0ce7b1c1e0c64748431186223b1a6acc0470151345e37084391cc92ffe7eb8d5885333bcc21c846b18b2266409c8be5069e349c14b838508462ffc1eb86cf053201f48998e0f020e2e6a5ffc297070a020414c86c51d1e0aec1628e671b8209cc72b8bfe852f0a0c14b8d170d8a0b147474ef3887211ac62c843908d6266409c8be5069e0a146938e7b19120ab41c283d31b8201d45ff81c71de5399613a869f075d36fe2b686209b7b36f415c82ad1cc936f66df82a11b793c6678c82af055a372278cce81058a36fa602c13906f52ffe21c8075015209cc5ff413d82723ccc76d8227000a04f401786f901ea3012779c43908463c640cd8ff89dd301dc14d4d8f80920eca5aec46316b935be1bf83b49a17118479845d18ba23cda67ac63b1a152ffe02483ac97fb1d643ce4b1f8852109c58f4bbd887233d41d64b5d8e2a1c4c6b74925867e2492586c94f224524965868bdd070a2d7466b8bff070a10f4384892508520dac1fe8bbd17fa2dc47aa88ac8e13116c11181cd0e12108c197906097ff3ccc5ff8429161b0ff45864bff84460ff45b88bff0c963c6c0848bf896bb2f741c28cd708be24941b588731b1e3bcc57e8f2b165e2d747748b5f0c963c6c2e7855f0ffe1ff420288251ea60c6c14183d507a61d2c87e4ef39b1e0dac2148469106a3c5c1fe8ef3179521ce22f8385039a1c241eb86cf10e53ea679c80b29f271b3c6864f838e8a344a299c4650cae14ca7bdc1071e353de631687f4819f10a40674f7385a2108a7b8c1d3095617127b4c26907653d562258da29e9f099c6b84f4b9a4e3cca79dc2cf0845072e0e590ae9dd33ba45974d6d81ee35b2795cafd020e2cba792c83708d13c6621c8423075a09cc7fc4f15838a43da77ec1331c1d3bce5b88cff17fd3ba657e8cff16bd3b9e228824a9db708941c38f309afb04ac6be4cff820e114467f48738e12073443982989da7207c3f94ed187d22cf271fc257017634f271ec0c70a4d37fe04082989b67195c7934da784ae030469e41a1831e06840174acd87fe0fa45664bdd87fa0fa45ee4da39e7a11a26cdcf1908d1365e78c824a9b270ff41ff8aa29b1f11242258b809b0b0ffc55d487380fa4182299c87300fa14ca6c0c423059e1c5a5c8c3e917212ba657481bf151d35f6094802e9af3062c0174d7784aa3cec0f34c93959a324c0da8b909aeb0e2439a4d73875e0ec402a827c9ae30e1c0174d6f88723cc47a183890d1920067d98451100135b631f82409ad72c1c1da4d058eae34126b4c18f005d35961b2835f1779358e281850505a900fe7a1803f084535861a9835f1815357e0288e429abb01f414d4285850a0d3c73d4d558712108a6a7c6750ce21d726a6c4231e860b3c3464c638266383c6a68c6302122e026a6c1070216) (q (ReplayFast.packedGroup 6 0xd542348405063d0d5e08b83569baf116c6eb448980721a4c244468385be0ad434141af854206ba6c0c4391e6236022cec07500921672403c8071ec1205601b88149abf0bd46af4da38d7a3fca308cda31e19164e30d86110b25414e31b859294b715642ae8a5a836706cc2278dd8a08b0d8441f503f870a43d281dc4610cae2e7412a81c51af940e631490378a9227c237bc6ff0ded408638287410f093e0e32185d50cb93a4608b8e909e2b01f47ca46c188821b02680c19f1f0533f631d8d0099d700dc6754cdb831a3c52219c2d319f902b602080ac884310cc66d44158842001437c8415060d0e061588380816301ec0584cf7808a4082352ccf70d490466033811897b706c45ed430b80f60c2a440c4711101409e21782329cb3062c72c502589c217d268dc1071a35401622587ac9fff02048014ee7820e3b9a69cc4e10bf12fee32387ed1e2e05141254beb8c8244741d58ff68a3f147c69c45d38ba62fac2e68bec8ba7176c2e98bfa9ff710bc1184ff7887a1e127f3c417081e0eba7f2c3891ff90d9613083649f9f19043c24fcb88623fda76cc0c108450e1e00b83870326339267ac43b19e938962b38e248c13088c304435f84022a6a0d0c1a11e1d0b06160835e96d310a4119436584ca0c0a1a6cb69069a0d9476c434d869a27d272cc56b1cb13efe313862514c53e8e7c084951f461aac1d94f898c52189c3128b50975317542ee8ba8936f189c31289b69bb710f48a0878485830b0415f82a71bb5148631e85209ef327dc4f28ccd13fd32662f18c989ee72ddc6668af29ed303a40174e25870e389279ec6a921a939661c38e588ff3191c3fc82469e03112c2344ed993ee0d645b44585a16e16541d585928aff16142bf4e319a1a119484782549a9b10e46a64de190b615e26bcc04f1af1377e35384949a731a9c69c4ddd96ea2d9e1fe83e916cd36e60cd805a9b6b36d46dc4ae58bca2b926dac13f028636d26dccde1029236e26ecc6470ff209226ebcd050f392b962ea85dd15c937561c28e309ba730645229131166d37466e982c5055e37426e9cdd305420ae46e84dd39db20ab46ea4d859b0a374c15282bd1bb1374e6e982b11dad361677b8ddf05463c0a6b8c5e50bc62a6a696cead0e3a3ac25d7c41d08260ed21afc35f1e020b146eb435f855a0abc6ee435b8baa1774654434d86be2d821a2c34d06890d3e7a18d7108450d161ad834f068a2ed21adcc0317820d6c517434d975e0d32546c5e50bba2a32343c0ed0d0d2a7e2ee8a9e96d32da45bb835b13f92b462f28ad09a3711448ab4b7596d20fb45c5434987d22dd21a2c3450692283a568c5dd15a12876323844b225d0d361a68a1d06b228225d7c35f06a60d945d74cf98c8616aa66ac01d1a590d361a3834d140d32e6344867f0eb90d3e1a783451445324e6668f3d107d1d2634486770e91042e232810a92b7034c37e895a8ec71164219876295d318e47d88780955f08f43a442398472324a406c63b19a91f5601c880c8d0702544038fcc83a307443ea42398d062ba20cac0f1032a08e2066c0cd1ed2346c74a43e5802a2aba1e6c015002604ba15dc04b01510746012801f0259033665c8cf905760bcc17a82eb21d204e41bd846304c2006c6a48423019a0f941c583cd0f321e5c30b871506560cb46c283d9018a012c0e8802f0cee09fa1e6c757079a3614744804b055e09fc3518ec0857732e409c8f6906f639e415d82a11d823a2481e832b1d8a1c647644f6999f210cc8744cf9998e33e2085c223021533e609c837d19f13d2e31f81951e9535b621f8d6c927318ec21f80f112713d9632a901a9eab031c7a44f4b81e608ea79bc2fb06f132ae1bf90ac8f9317a4655442b859210ac3e44f2ba23a450c0d64397903a1f241cb82e68aeb11042ba4ef38882108a769c027004204b2713c025003e04c26f6c759203931ae6f68c6b18e137b61fa83e3191134a606083069a2f1fbc1f0487d89961af443e4cf99a523a5265cc54d17f1042e7a1810a97fb117c5fe4c6b87d231aa61dc45d1de5256e8838ed312b50e561ca82e4959b3ecc61d49938666264a081c10320623c4466147d78716108a3adc6a304fd10b66b0861b1f710f961fb840115890f86216862d030e08c2191c44f19f104f602c8e26819b033463583f1191103361f083e518e1022e013801901f5006e00d833f198e0a5a00dc0cd052e033409c813d011610f4566838508b61f5c870846d197218f417487450eea006c112861f0a5242dc7f683ac80370e1431e82e90e8a10f422d87d71e863f8c2118f7706460f5472b8bc5002e004c00d875b03c6095c30b8526819b04e409e808b087a2b341c2845b0fae331c09e80cc8faf014407c82270fad0146028804f075924968118e8c819b34a409c8925019a0df46f640cd985203345a34acd959a331c68b47d79ee61f5a78dc42705cd341e3898d069cc706cc73142e9887a0ba43c24bc59f76339200dc43d003645041d88055075d1f5e5e287d69dfb00a400d80f89cf710f43a286390f09380624981a71ec936166de8f1d1e3135ce672804b07593596351869f076534a66b28d2918511a0e0db81b3175919ee341867b0eb935a62f485631ac312347b24d2986b62f9267dc6cf0eb933de1328263067133961d687bb04f933762b185e90c6e32ae246859283b7) (ReplayFast.packedGroup 6 0x3a9243ec023015e00bc7128e5921ba1b9c750486590ca3e0428285170a3242dc82a813d1ede162c7128f8b00ba01e4039887d11773a843918ea290fb097428482d708e61b6c7258e151c6e37c40b3803b016e04fc76e48659f02141428b9055027a21947b78e251f1601dc74187231d0121967c0850320aa04f435788651e421ba2432c02304c2423439f868d1fd61b1c7828e80908701e4854481f82862c5a3b2c0551c550a563b283d7052920560b88205009213223aec20110f91d2603b90868dc708ac42190628dbf018c40a4685898e2eda33bcbcd07d22f3a31fc44b085218a411987ef17f63c922a7c41d08260eb223fc0b719c111ee01180dd1ed106a60118d51005e03640d4447988f22a641fa8a9488f30fe41ff8bce82ff008c35491648203008c080817e86e700e46848092825f005c80b402d8ab232ba011c47b004600b41fe890c8047198449e88c30cc224f4016844b06e611e40118629143a04141fe812f08fe4114491447fa11e43ec493412f805a198449e8373005318a4225864708520d547d74023804611e41b98661127a00b487188f3005228747a688fc8053008c23d908f020a43ec40f88f68047008c34286770052447c79c860d025d11e6330893d0c8e0dcc011847908fe20ec419865d0c5218fc8598cfd1146153a33fc44b1bb10dce2e583728ca305e4786463f8cc224f44db911f120911ee3ae8022825f2f1c79784430e1a1d22016c02d131611ec0978549127904be09780228be7049c89c447b805a25fc3308559127904be2f986628053440c011c63f127a11ec01680230052194409786e28c7f196423d90ea8aff38b443b448b85960dbc19e447b88f6198449e447b8cfe18fc33b86df0cb2219485390e50bf2429c23d84790916194c2bf4865805a18fc4bf83ff11b91b8e37188e28c7f198449e867f0cee1b8423d847909ea172c848863f1e9a18f485989b31b26031c4a847d585721f52016c7a1005a1d8c43248a98cae1fca432c99f21d521767438ec70632386240fc8f1022e240a3f9c7a11f551e5e85e8e788ebb423c68686570eb91d263a487848d131754898447d88b21e5a016c47d005a11e423d8689014e424c27c468988fa00b44d38689086a423c22c87a1213a32e43cb447d933e24f423e87f30aba22a23f9c47d134e3d4447988d5005a267c49e908f0c7a10dc22c8d930f42245c3cd8781129a194c42e89450bee3e5c86346e3a11e219429785311c2d11f64d3899f127a11f431f88c288fb269c4d98689018e11e423e85210df210dc4cf893d0a9242cc314842f04661fcc40f91072212257a016c9a7133e24f44d986e3129622ec063899f127a11f423c8f5111f618a421782330fe6148440f86f9220e25641b8800500591b8e33f86770dc642ba4d9c47d08f2148c85d8524934f439c4cfd08f1f592196847847b1c2214d475245d190ca17422a7c99f1366153c4d3499f8a7e15144cf508f8cc224f484883730cc243a4875893d0b9611f423c908f0c7a148c06380ef12a3245c314865d10ee1fbc119842f0a922542847c661211e43ae461893ca1d3198449e88c30cc224f487490b30c7f11f423c863ea1d3198487348e391c60ffc4c550e7a12224f2871c44b208942ee34286770c7a1c3265cc5ed21b632e2847c6850cfe43a277ec44908d126663d085748aff11f423c847f0b0215fc4cc42e1885e0b84119495b885e256a344c47d08f23bf431e85228c7f18fc87143738cfe19dc23d84792176198c49e90a7211d00b6016868908b21e8421b90e7222e436c1c78372a1d31c5c237c12717390dce342802908de108c1b982d4918715242ae88c2920b18a43128904917715742ac88ba94b7154c52d50e5897243921acc359107d43962fd90a68ebb3c9c3ae4d938446364a48bc6450c8e245a47ec6290c4e23f242fc3e10afb217c2be4801822e2002871c0ed0a4543860768cf4a1af1be429450d58f423ef2867c63f01da09023aec67f0d121d74866c4652269432e21e83b0a18f11e423f8745133318e42cd493d998e26641fe893ca18313046e450bf8f4203327a6c47d08f21c2c0778f4c9e7308843208f3887a70e1422983d2a17b373c1518e889e0706c478546518c6611f423f82230ca10ade15b829f1e05203e34a880e8ca3194431050bb8dc213d2859c5491205429e23d90a709b542be23d8479215e3a5c2628e98a15f12ec2688ea0a15b060471a50a7897219fc33b86de90bb19fc33b84790dc234623f8c7f110ba15ea84fc43108dd427623d847909ea424e33f86770dc142462a485531365423e2a489a68d071a54341508580be050c26f8092a07f018481f4bb780ca00dc5db503f806e07d415c80948b4f1d1481f45a5886a250226ac50f09a9136e26d8ead098a3a7a2d1c5a31c8e169c75445a38b4a168c7264caf8aa61524657465f9f0203bc85b44db89b6130c75046318c62197a36cc6db0db22fba677c07519dd42060358531217906e61dc859f037141e6032803503f6025283ac531028a28c282fc06103ea417a839c039041541c642584a485030eac140506f8d1e13648215067a0f2368a800c153200130ae02c8c2a8963020c2dc84e10961418e01981490125417e26c905ea0af16e486e480f85be3f3217bc3a1101d09ee35182f704f53fce84f859a9aa301246a84f618892))) (q (q (ReplayFast.packedGroup 6 0xc642ac854917d10e5e5038bb1034a433a1b2c6531f3e0b4c48243158c520c5218cc5630f910c5632c8fd485b7194c133c43708b209963d089170fe507862218f3f0e1603dc6b68e7319e5022e54c90e3152100f63cf86328057110438590f0804f00f47e28fcc804323b4010812d004e22d4015808b135610f41fa88ae811723b444e8429043209941338261113e112c234883703c2022c73c8df51a9635242118441087a229c45782db05c63b141cb877b1d990786476889d0852227c2258469107620cc41b87ef0f3e233432390391f5e18444e885530466172c2f18179118a22f4063842d117100ae4768021113a04b445a8429004e0864131844508c6119422f88ab1da622cc234883503c21e7c01541e1888a3a246a58e1b062a0c644158ec9078e1e44767412d886e11643d08d491e8500864c5845911da22d401089a71316118c76988ab06aa23fc015c78f025a267a010c8ed134e227c45a8f490886262c010802b0f3e26dc231845f0c9e0d944558f371166078444d83551cc523fe74a8ccf06f123d6214844b0c8e11a409f8d9691db1574330854d13891a2e21486108c9f44140454635884e3dea1b2c6790d1618d455740fb8c9e1e6a013c019004e0d0c476894706ca03ea476c26504c20d0c88d894708820c0209ac70b061104b6222840f08c6117c0968135132a0fa44bc41358aba04d2096c26504c23c4c385812d061104d62a988bc825b031c0108027025a04d4476842908d220d441b8f170fde08cc2fe86291236258c77388cc91db261c2a48994826b23d4476813511fd24d649a8549127527fe214862f046127d63238fb49357088c4d54945837e25124edc6450cb927462ee88fc936f1e7c4d749b38bbe23f24d5c4651e85269e232898a8477190411d49a3934e26ac2a489a2934f15642a389c4928f251c1b58361114d251e45a8363128d0aae76b82ab1ded0d96385844106c91bee2ef90ac81f3098c010802b04ce078c37d81e68117006401380f90aea022a4cfc37904c645cc6e088aa931708842218f4292ff21947cc495f8e8a396a4acc6c3212925462ac8a5c929715242a98ada867b0cf43d183368f4b280429f89fe88db115c21b87a508d925162e78d1c92830e141d8493d88920d1c64942d385a61bda49bc1b50bae3762493c461024e0942491c5d70cb9245e0598798921b095c70787c29217190c47e41d98ad607642e149058eaa1d44256448b8bae222a0bfc2cb09160dbc19b8f4102fe0c02481cf171e151e5632987948afb15f411846338c9e18cc3cc80b30f35217e316818710bd0bf626986e285e30bc417e8422895300dc0a684c70951224615488908fc700e4269806322b11b1e05d804f0045135e26b902c8cc742dc79e852481671b1c3c186ed016517be2f78662877b2d247f490d084bf38640a18dcc82db05b41de825f0fc6070a47ec6250cb923ee029851f093a1aac3c2402380463c7a2d2c0230b4923de0118dd691e7008c81d41a180460682478c0231a99238e0118dda91bb008c7a7434f80460d3a46ac02315d1230e0118d7883b7008c0ed41cb8046072a45dc0231a0d156e011855a912b008c6be487d80462d7201fc023007d21960118d048f87008c4a046a580461a923d1c02322c91546011855083bb008c0ee473f80463d9a35ac0232281036e01180da8617008c185468d80463fe2318c0231fd5179e0118fb0895f008c3d140b3804602ca256c0230d1900be011802e8703134c046435f8d6a018c15c803706be0a2c1c083ef01290e063488e090f810d7e0318691057200dc40988171efe1f1413783f9012907a617d90008233018c1c086de80bb3e0428285190c2e142485b82d720aa04f40f4858b10ca0d7c7b78e251f16017403b807900e639f46f78e331c8e094c708825d0076059c05b813f01ae1f2c08c87a7061e0c5449b8e9112150d7e0f488651f02145c373835f1176008c82a85891f02140c28285190c2e186c09e86af04c212bc82b8d751c4a1a347c584ad00fe094c0ad8db513a228444fa8a19036a36ec26f8e4a86bf07a437390550b120d7c82b8ea10ed63a9a1afc13d20aa07a42f781ed10ca162c7c085050a3215bc1c88e251f160d7c03f85e686bf37bc6e28e331c8e00cc0a4816703121f0c04741e9a0aa04f44618f2903d2413474f88c31b8a08047c085191bde052426e8a9b13b621f40b1815b20b239f20f4c8c31f02141482a813d03d2067c0c98f8b0c623a7c6e284db112a0d7a318c61720aa3e0431885190c3e38a403f8f190bcf056c6da8eed142107a601188c30c2e41547c086310a06187c30d813d0d5e0984846873f1e521a340f48e290d923c646968d7117de179c55141e99b8a136c44a81e91535230e0118f810a0a415409e805904c21b9c46a80af005e389472c90dd1185235603c88c39d3e1dbc75048659f02141428b861b20aa04f44618f6f1c4a3e2c03c8ea30e323a9437388649187008c82a85891f02140c28285170a32187c30d813d0d5e09843738895095e38a482b8d751c4a1a347c586c900fe056c6da88c31b963722461c8c305623aec38c8eb891873a047428e0d09be3d1244acdc5058a3a8243ec2831f02141428c805920aa04f435782af10fa3c6482682ad1b8921f6130887d00ba01d403c80731bde391c7508e11027e0f0405b8fc9112a) (ReplayFast.packedGroup 6 0x1a8471c81450a62000c35f86e5093e351425c84f109da373475a803506ba07f474380910f821efc7bf8fd3094e129433385a30102405473b82b30731000e0568e9300e638640a28e391d8e0a7c25c84f109da378c6e68eb5000607f4771429f80e602b47498e19028a14c470f8e191d263b1c1898e87067600345188e7702c2057c278865e815b412c056428b898e207a056c0731d6a02b46e6813b9c32106c75486a109e23f2476384c3027637cc09f847f1c3e217209dcec720a21c6476140ad9d6a01cc71c803503fa04ec70c808904be1374056826d80be02443df8fd3216a3b8c743902b1d8d04ee71c8eb503fa00d40398e1900be022409d8e4d010602047548e870996097c76f90b4827738e475a81fd006a01cc04481b1041e022475a805d1cee04ec74380870546138c26e8a9a8277386402f8089010a3aa42d1825f099604de29890710121017600980891d6a38646af8df3027601742e285a302b6278a02ecd5f18e6127c2718eeb20aa01747c740739c7204dc039807f00fa37347548e87006a412c75a88ad099633b44258da2826f04dc8258eb4826f35141368e771f0e3aa480a8e8700b238e46608dcd006a07f4265828b1d2631cc6af8e430eb63b0c6f982d705e60bac67687c10f7e1f347e98da30b46052456c85111d8e035c19680b5026e09341a7428b84da39dc6608dcd1a8a405474382a91c7207f401a8063028e43642658e4d0b3e02543df88110f923b1c1548063012a1efc4089033077233241869089049e09343d9834300b22044664830d1c861d6c21c828b113238fc694428b8872058c08f82ef069d09b671c826d1d0e0a2c4418eb4851738e41368e8705164164749829f056a382c6e642b5856a053426e8a10853f38e482c8e93008212e427884e31b9a3aa415a814d1336161c763428ba0b23a4c3628263008204e41458eb51c3e12e427884e31b9a058c75482b503fa01944cd868319e23b1c7618ecb0dda179c28f428b82723a4c27690651b9a058c15a90511f363b0c754869505be1a12136c26d1d52138c8618ec70e323344761426d8082014e0068e93043a37341518053098e04e40a986df133637cc3e08ec71efe0cb43d9826d1d8502b67c38ea880a7003474980ab1d7e08746e682a300c60a2c02984e31d5202b42cf8da310a620643e38cc920c60c348248df2815b003474980ab1d7e08746e682a3006e014c2718ea909da3ad40a38e4d051602b471c817100c6351414f87bf20c602546f981ed115621ac80181e708ba3d0a14fc00d1d2602ac75f821d1b9a0a8c01b805309c63aa42768eb5028e393414588111fa622640588cc91fea02ec0f6830d0a5e37cc7638a250f663b0a056c00d1d2602ac75f821d1b9a0a8c75a80630d42425c3df8fd31fea14bc7eb8ec680a702ac75f800d1d2608746e682a3051600dc03186a11a8a284449881491be6014c05d851d0936126401785190ace18847d088851d5222643df8805012a22ac75a902f0b1238e40568eca85171a8426384dd1d523bc475a421d80e6055470140ab801a3a4c0558df30176054c29681198e463b0a055c105001a350c6a380ab1b9a137c0a4871d023102ae0068e9300e6055470584ef0ede3ad2026c76b1d9500360268dcd001a3aa403c872920ee3afa026c0ab1d36134c0268ebf01563a6c34d8063053e053445a87e317723b1c284850d05ae0264761404d81563a6c0068ea90e4a013438f8ec3061a1ac476340ab902a0034038d04d1d510136031829f09b214ac4088362801b01c400684c71b990036038800d09763a6a006c0710972205435e829f009a0e74350849b0a1215bc055813909863ad47ec902f1d9638e402080ad100a202440887cf043a38640a880731be60b7406b800d101607b405740ab902a1a8403884b9009a126c2b7829f09863ad40558fd9205e39347658e390082059c0f8880a80e301c41458dcc80e300dc40a86bd00e20a7c6fe814d1d8e1b7c35f87c10f7e3dfc408880f05123b0c186904086c700dc34887bf100a024c1b18fcc91731dd4765428b851620563948ebe85170a7c6f58e1900e60a2c6f980471daa0544402884119ee380c74d428b853e37f476384d51d3613c43948ebf0d7e0a7c26a900f1d3506e635e8071102a204c426828b0372368a45ac14d0dbe3fa43e448b38dc61f546f988af8d8e38e2456c07b00fe168a455c1fd03ee38e43638e4c82cb110c7e740098072059400484c90f820252451c58b0a3d1f5e00b801303cd0e3611280db08290cde322864317ed05fe22d841107160e3406d817e851f116c1658337051e110445180db044a1f5a451c44108b60b2c20a8f9102fd22462148fae88f3118c3cc43158ca62242045c08b0c4e15245f8408b8aba1894314808b1616447c50b408b862a3c4c233808b0e8a11e418a88a31fb918461a38610914f17ac4af489f889e251244ec2231a15226e162905e86af0d2c1ab489183aa37b23e4c06311211e460248cee83b319540ec477b88a63e323a4c4f30e91169e21e85a6898b131484047038c7a4082327c7031a0518ce7078d768c23112445643c785062f6a0d0c43b03410e5e15c8ce68633195c718408b862a110c2ae831921c6281c1cb88a307e6022a18cc55d06322a7445181991a2615645084319906a3c5c22587ad063215245fb43198c46)) (q (ReplayFast.packedGroup 6 0x38e48698ea9097601c41048eb50f5e00d47204071808e000474d80af10e213cc7498eb50566390202cc0011d3612ec6458271006b21041598fd31d2641f46f38ec680131b1413180011a8a00242cf80351b9a1d2403b8ee900923bd475a8f9508b6168c0b882050f222fcc1e5802f0616095c16886150c1a185c21180c5046e06a41d48fba806b000474d8d45011200e426980351c9a018402c8e770eca39cc03e8ecb03ea097c34b80910f823d6c243806b8a1a143c7618b071be5016601a8e4d00023a6c269803900e240fc0358eca806b00242cf86c5010200d47b18ea8806b351404087651cee1b146ff805902e2000474d84d300720224131849f00ca0bf44598df31c32097c0278035012613dc3e08207099101c681f82b9100d014e82c85871d261c847634035828604140008e9b09a6022450881610cd20cac76187191d8d002637380351b9a098c0008e9b1a8a12e40298ea909ce02147ac89571d6a1d941dc8059040239dc03890591d2613540a68df309ae1b1c02787bf1c9a08543f080610012070a038c0011d3615cc7658dcd04be135c035c7c11eb60e0412640538972000474d80351b9a00e4362806500a63c546ff8e191c9a07d412f813680a700d46e680651a8a0164029807d20b2161c3b28e931d8e39dc35b84a880a700d46e680590972014a02ccd4505720afc73b8e9300aa390c3ad832707423cc2029ce191b9a01940008e9b0072097c2989071012500d6131807700923e5418680350b3a05c43c884b909d600bc09c81211d5202d470c806b0a6241b4252403580ee3e543628ee908b6351472a8e770092098c0008e9b1c9a39c41eb838b005e00d425c84eb1d5201bc0298e1920b202ec7498df305661352029c0011d3614c4252884d1eb6023481e8ec2806b012413180770d8a3ba41c5802f1f2a351472a8e770e923ad40008e9b110e04840bf8073093e12f42e28bed18ee09ac6174001800237340298ebf006a419474340358006014c75f902f1d6a00046e680351d26087409d4035806a000c0298ebf205e3ad40008dcd09e216742d185c51c9a0a9c1e34053806a3aa40008dcd00060a7c25c80531cee016442787d30e523a4c0388e1900d614c406a8075040a1e4443881391be602dc08d824317e63db42cf83b901563a1c152906681ab03540558e8681ab393402c88531032388a055c0011b9a1ca402e8e9280e3014c73b80011b9a1ca474980ab1d0e01766f381ee80b300046e6829f09de3ad425c80351d521acc0018df9098a393470c879102aa3f0a029c00300a639cc7654053853e00046e684ef055100d60008dcd0836139414f8ebe8003000475f80531c9a00d475480831f0d00d600180011d7e00d473b8d4500ae014c7268eef1d0e0ab4031825d02e240bc75a820104c205e46a18d4708e6132c02c8e1900f61b1c0118df3016a030c01990c50f561d7486c87c10f7e167c2d087cd102240cc1dc83bf077607ac10f824f0b061bcc284814901aa035c21782c90819016601a8e7700023afc6a2800300ae014c7268eef1d0e1af48178eb509960ab410080591d26357c6f980330515016643781412192205a029c00300023afc8178eb5006a39dc10080891a8a06c410a80531d5217142d1853d1d0e1d9403e805d15420afc74940538006000475f902f1d6a138c79080378eda3b2a01ac0011d7e01c415c800300023afc8178eb50996019424f803700a63a1c01a8e4d0b4607dc04a87c10f7e3dfc7e98df9094a1adc76380590a62386202cd059066a3a4c3d9880f1d8500d60298e8704c6000c0008ebf205e3ad42658065006a142401b808900ae05c4040802f040233ac05a87c10f7e1f347bf87d100b2386412f8531051609b408e86671d260d2c7e6405984c641643638e931be636dc7e34053806e000c0008ebf205e3ad40a386bd1c9a0a2c70c807b00a500d600180011d7e40bc75a80571dd63aa42598ecb0d3200dc675839b0572422a000c0351d0e0514754829f0972022402c8e77058601f40408e1904be3934262884b0001016601a8e87028a3aa435982bd006e0a2c70c807d03fa3f0a01ac2b1053e12e4001803506be3a4c73b82b500b237cc17a8fdf00990ad600187bf1022388c3b58e4d1d9605c42598fdf1e2630aa02cc0630972418a01ac29f0972000c02c8df3056a00cc14f84b9028a3aa40328ce91cee0b0c03e80811c3239340fa803480b30a7c25c8003056a01640a2c08502890ad6743835f1cee39cc0264059856a016475a42c383fa3a4c0018d450d5e1c7476387251d861e8c3b58ecb09663f7c398872f0a361e4c17840598006228c02c42b581120a7c36a85cb09f505160f7829f09c23ad400182b50b22051215ac29f09c23ad40a286d10006015c6a286ab09661c8c76187a31f0a145c7e086531ec50a7e0018f211d960a7c154c7691d690a7e00180570b1643e408c400380063afc3b58ecb1d9e1dd408c424d815a3b0a0feceb303df1c7476341318262093476c41458ed23b2a056c7751d9d023e45c8ece80e73dac75440598e4a3b0a01ac2c31a8a0ef474380351c523aa201ac2c321a21efc7e984c4800738e40398e19015a3a4c0018ea909c6106c6e6803502823e6c743800d055239dc02c8f8720aa020c2b78e4d03de059c04787c10fba407c3ad400380e6386403580ad1d26) (ReplayFast.packedGroup 6 0x1f0a039c02103b901c6010873e80df008435a406d8042036a035c0210e59019601085e680c30084257405d804212b2017c021005d0166178827c80a72b1c5538347156101363068254809305545ce404588761a1a010c12d0042261c3408679125a15244ca879f0dc20112010c0210092013449a83fb0a92237a026c8e907f624ea024c6810cf21e7c370804507fe2342010c661126a0084340867904c609843708dd1014e268a023cfb31d223c5c20290b8808b098c1308e7900733b041528e88806f10e46ea403588c603ea013c1f903ea371a011c63d0f09006613988dc801b059c03387a68013019c05b84ce8003000474d80091d7e13440008e9b00123afc00c8dcd001a1f047ad90731d863b3c3ba804c801b00240008019001a13f427c8e9b1b9a00e40118ebf210a386403f803500c63a1c3688026806b00240068001003213e427e8dcd1d363afc44d8e4d0b7200e401190851c32025483181ed03f637cc07c88ae804f01847b185b91c99006601380091d7e046466c8e77006a3b1c6f38e870032002475f80011d36008c00680ad1d961da41388eb51c7213a475484c5037238640aa82f916d500d6004871d1d7d008e00486db1d7d00360048ebf00023a6c0068dcd0072008c7ad89330a1241bc7bf868f0db61ca4287871d04163a4c6f98ec71d863b3c17d86ed0eea1c3476586a90e7209bc73b4023801a37340048ebf058a1f040048ebf0dae008c75481ef00023a6c0068dcd0072002475f90c3210a3862011c84d0f82000474d800d1b9a00e40328be70a9a024a006c0091d7e3f0c0068e870012017475f400d801a39dc0118ec319b2009e74980091029008e00487231d7d00360048ebf0232002475f82a5001a3aa403c808f00023a6c0048ebf0ed209c475a90871c7100660008e9b008a002475f82a50d1e21347ad8f7f12660e7c12d826f0a1215bc16b86fd07221ce476190ff1d9500360068e9300023a6c02280091d7e0a9434785571422055c0aa8df31c32387481484c48013008c71c80271cee420c00c8dcd00123a1c0008e9b054200dc75a803509d63aa40d781b91c9900d60138e7700123a1c15080231c72420c00c8dcd0b3a00d201bc0271cee002474382a1003237340118e390092420c27983db006b2f54726402380123a1c0138e77210600646e680011d360a846718e4104e2201475a8ecb1fa613cc34f80231f923aa404d8ec6804f00646e6802720fe3ad2013c035004e38e201acf1d0d7e3b1c00c8dcd1c0a3aa484180091d0e000474d852f1fea21347ad806b1bf5009e73980368047000474d804500123a1c15080191b9a01e43619019210e3c8c7268e391d9607c40b38577101500660048e8700c6000474d80391a86351c15680191cee009c0118813102e3d6c3e2883119da025475a81ed03f607d471c8e4d02e240642c68ea91d96368c7fa86970c92121c82185010c5615c42e84027803239dc0008e9b0972130475486c31f39008e0048e87055a018c0008e9b0072008c42088491fa61f1c676809501263ad40f681f50272011c72690191d52368c2cf80b08047006473b80091d0e0ab403180011d3600e40118ea9004e393480c8eb5197e3b2c02986670d260a24761830d0f6600d476383ab0f9238e47498dfb1abe143c6f9405380023a6c24387af0a1a143c71c8ec3050237ca013c0091d0e0ab403180011d3600e41e0806d10da0a1c35c8487061a3b1c3d9850d1d85008e00c8e7700123a1c156806300023a6c01c8d4510d233248198e4d061a0ee401188530f8e33b4013809501263ad471c81ed027201540b8858d1d961a5c821856f035a0e841d38043008f022412f404380f604c40e8402380123a1c156903307760ee4664830d10d2393400c8e771b463fd42cf80231d861ecc42e8d0d2111008e324806300023a6c01c825d1a86351c3498489090e157c3158501004620bc3e08f5319da16ba01ac30d00123a1c13d87b306223a4a011c5010c92393413080011d3611c46a18d470abe120c315882f1ea616bc3d78e39008e01543d480b50222008c70c401980123a1c156806300023a6c01a87d51c7200643e08f5b1efe1c6c16b8042808f15840b787268087000474d8ccb0a120024743800d1d26018c01c86e3070237cc761804f013207a47638ef91c3100660048e8700c6000474d80350faa38e41568039011233b481f809501263ad472681ed02e24064754825f1166006407c84c90b3e21346d140358002134c74d4027898241e2004c027006a37340048e3900023a6c26983971dca39da01acdcd029a097c82c8e92804f000474d80091c72010c6a28e5500ee39dc7ca830d006a37cc0298e19016e143c09f80271d26379c763804701ae0b8c7618669097213ac23f8ea8808f1f3c42287190456121476140279c3237cc09f80011d36143c05b869b05ba0acc013403580023a6c6a28e551cee1a6c03b8f950d8a3ba422d83b9001238e4023803520b2161c19781510d4a381c44380a91d5212e427981c71d6a39340378070806b38640238077006a016483b8ea880b3393403380011d36351472a8e770d361b1477483b900ee002471c849f097601c475a84f300b202ba038c5a3110101666a28e551cee002471c86c5042201642798f231d9500d602380011d36351472a8e770d361b1477480770012))))) (q (q (q (ReplayFast.packedGroup 6 0x1df420887050dfe01ec06d8ffd011d099621b910e849f19841278997086e1e847de896f07c6436c4bd425b8be2029c24684fc84b3192423b847308ea215c43085ad036241842d581050e96343c29d424f8cc20fd41f483ff12de25ec2d388ea8233117c3a9879c81e7198408c80f2849b15a46ba40f38cc203cc329879908b2093203cc79b1242103c03c86210dde1e0a08cc7a1049903ce330875912f61d5400f847108ea03cc4e5862d02321e1c12780d707c625bc21e8e6500de098c4aa877f0c7a10bc37c89bb01a614546fb8854849f1e1c330897b049e0f8c4b7424f8cc2271c376843d1f4a15044dd41198cc2194c3f9824c81e7198432981190499007e33080f3003e09644e585cf139a093c48442598cc203cc484801f04b627342ec825884b703cc330824d0cc203cc484863b0221096688188ea83731954039825881e703cc0dc418d8ac612346b084f7033a0634255802f017614147dc40f3803e096c2a485dd137d038604f8f4901c203cc01742638f0e02ca130c69f0d3a059212fc48d0b26148a12dc01f220617945dd863b0baa239c088823711b5015e2f28056847b17744c641d18baa07420fbc64303ed035611e906b0822103c07280d901a907462ee89c880af1774472401f80ae007c33081d1139a1984127c641022209364cb866107d20fd41ff897b12de335c475423f88be1d6477d423787ea0ffc46b42098ca6158c23280731a1a09647b285c90bd2430a0e8c1d100ae1904088820904b908ae3228988841308241fe83ff11a60cfc02b420987fa0fd449441d1803e270c2a588cb0aa60742102c9b1137e33744d2420188ee11d410d86471bc907de32289c2835f26d44e4898d019b194c08d4057920219842a48908803f198400f81b91211007e33080cd003e06bc46786611376198402b41af819a007c10081af03ed0806066801f0aaa07de45f853f118106be2a589b080af150c4e3401f803e440c02b40d599b6068c049825080af033402b81af01f207dc4894057819a0804104864b040a03ac10d847112a6447402b81791a560352104c6250c4e26d2102c0cd0402192c10288750cb90816325821b08ee11d4416820508e211cc6958d2f1a66337c37984e11a42377c1718d3a840b11c423980e51a5634bc69984e1092d0806325821b0cc211c423b8475139626ec88e80570c5605e42bd88591a5620b2066d11f0199068e091811f005d050e23b84730411033666380cc81ab11c423b84750c4a0812066c661019a265c33088cf0cc2006c1fa896e819b007c881825f00ef190c23884770c4a274412688770ec2378200fc01f11c219842a488ea803f050c0da801f045623ba00fc143036e06d40d880d5019a007c0d1820107e601da100c2f9123101de5dd81b1121e259403b8d56834706c417c891080ef110c88e807700fe096a05ac47108ee11d46c68d8b1bc9013e3858f3f0b223972026c7371e7d007e21a81b50362007c787863b049e246200fc1b1036a013400f8f51045608dc489404d886a068c0278919047e115c026401f836206d423381b7003e394445085550401007e00f80b504bf231c2a589be803f06c400f807f00fa096c0d683d312e9096e23884731d2e162c74f414381aa06e40a183ff08e611dc32185ad1ea621e432e862704b509762a4898884b703e4100c91312223d442ae88a0823318e408c41dd8cae046a0a1c47308ee190c2d688670fd6200c10d82010492102c0ee86230c4e050c0dcc5491201050e1238143198e06e20a1c1091312394c0bc81430405035606686611212272c06a891d0402331c4cb40d58cae119422180d480af110c32088fb0476015c259849d0d4e0592127c457009a394a11bc661123a07de29f8914819b0334330847708e607dc484823711dd093623b847319f23d5c48542378c8623f443a88610b5a08ae0d882f883ef11c423b8641088606bc321862503ee216c44741af8cc2247407cc2f91e92447407c8b9c819b198423b84750436080432581b5035e219c7a988030492102c41786250c5624244cb89bb0f423d4406688ce828b11dc2398144843f140c02e41dd88ee11cc0ee41fd88e211cc0fe421d973a430c18c420f80e200bc249859484171d1479f4209837e0c8c7d385ac840f170436683b6828b051483442059cea15ea100c64b035e3e9c80241fd9a5634bc8268d3683f7118c01e41f7a2023c3a0f7c73910bd07a623884770c5a06043f88d5883bb051443185ac80430dbc01041db8f7a438a0e8c9b9223e241a0e5c21b08ee11d430588030491071e053820e8373260c45b911f11f106be23b8473036a16b20d4c4311fe10686366884282ff0adc155416f811209620a6c5e5159d03f617780fc829339ec3a28d6a828f0e14865414588ea11dc3ec414187d20fbc1f18abe827f0f0c724411b88b210dc31e811a827710fc11f4137882e3d1a098c46306de3af2010c021051d04b6010838c8237008413241198042099a088c02105b503ee010836481f3008436340db804225fa06bc021120902ce01080b2807b008401e40d58042243205dc02108f502d601085a48163008447b40af804223ca056c021034102ae01088e28137008446a40998042230a04ac02103b5024e01081ca811f008445d408d8042156a044c021112901ee010886480f300847d440778042) (q (ReplayFast.packedGroup 6 0x18453989990aa62992066c275075d00d678b8fb314d5007e00f8443019a295c515809114e61e7c0fd910514661be47aa8610803f007c0668a57089627cc51588c906c241146498835106e299478b87ef049609240798a33022229cc3cf81fb006a10f4389871514820f84537806504ce29341f385ef13c50446001844b208a20dc3f7836120721524345902702ce034400440f394560d5c53540cd80c202d653980918a9229aa03fc1911ac101de1da82691e35015e21f81fb0f3e28cc1aa8cce803f1934535400f80c2295c32b8f2707d22932005c6370176124c850400381e601dc00185cb0baa178c00581d104ca26a44e1800f04d6232c29f8123014e44f424689b8801f2e7403b400b81e6152407980030bca01dc232913511c1001e366807e800703cc001800700ae003c32280cd001623840a285530409003e00580070006007c07986290cba21dc1ff83e9046e1fbc46c8651028d002e03b8465003e03cc314821908e211dc2398475226a0be40668de51a6634ac2588d2e800f331c079822b003e03cc314821908ee11d46f28007003e03cc314847708ea08646f2865d10ea2184663847300ae25f400580b51b5e13846d0400b998e015c4be847108e6002c6c88d7b09da36543af871d1b3e1e1c6cc400b998e015c4be8471001635fc8268da50e3a1d7c6d487871b59002e66380f308e211dc23984e109ce360c3af8cf91b1216dc4c840078006331c23884731b5636746c384e100ae25f2001c07708ca331c00f80f30c5211c423b87370122197443a887710b615e40018989131a09643a2899112ce253489a88da80071cdc00f80f30c5211dc23880910cba21dc42d857908ea08646f284070fde08c443c87b710ea2184001866d001e002c003866b08e604441f483f507fe06243ed87e1111207042d6874f0e521dc2048ccc701e619144c480f30c8a190c03b8465012204f40798645137e23843a283f312d104f60798645028a238406690cd00ed044600f842901e618a410c847708ea37942058fae819b07dc0794091a26a270a03bc00301e6152448a40578ab203ca001c01f01e618a404882011a6601dc02b8091003e03cc3148201080e191c32e88770fde08c40bc847108e607f46958d2f0b1216dc6a0875f0005024604885cb01e6191c00f8629043211dc23a85e5019a1fec3ec876f03f9033607980770ca6015c78581b120361d641fa83e90c72259445388d8812301dc02b863901e6044412e4057803e03cc3148091027a015c2038429019904f6048801f01e618a4205844b019b04f41004057819a01dc0798647003e18a423980570396344469785bd0285015e06685cb01e6191c00f8629043211c423b847308ea06c40b68057042208540bc82310fda20b469581a11a5d05b606681438ece000209ec0f30f4208f2066c07701e6007c314866108e211cc1008dd91a6634ac69785b709c217ec2cf8d4708e634bc007800b03da03340e183c91ed63492066c4731a5e19b433587e7111a1d3c1dc83c91eb23492048c0f3003e18a40488d4b040102462398eab08e23a740798647003e18a46a585cb019a13940488403039606c410a805780ae03ca048c01f01e618a4323847508ee08646a5860b0fee08cc0638231019a139425c880300ee167c0488d23049d024609c815b01e6191c007800b000e041412582471b9e113c0f987e50121033600f80f30c52191c23a84770432352c30587f70f7a200c41480770b3e19b40058143027a10bc6668231019a409c2258f0b1e0207fc16c840d072605b2066c59f01e603342ed81ae819b25f4066899c828711042ba84951bbe1aac3bf413d81e6254c2ed894880ef03cc323801f0c5211c423b813d03a2080432e840710ee1fbc42d823102f209b403b81e9132227241f4857904de25da03bc01f01e618a410086470cba102c6ec81b110ea218423b8473028633e43a58077131a25d41fa845f1df625aa03bc07701e509be39b814684db03cc323813d003e18a40e882010f4203cc0e8801f0c52198423980b51b4240946d7413d803e03cc314813d04ca0804330847108e634cc6958d391a5d099607985e50baa239a09ec265027a26441f483f512ee169c4b6413d84ca03cc32385d5028604f44b983fd125504f613280f30baa007c31482010816455c2d3826d07ea04f445b8109131104f62d380f3125e09bc09e855912f904f623884730be2029c6b38d911afe334c15182b109c604f46ad426f88e609bc2f8858f1b2109be23984b51a5d09b64b383fd12510996079801f0c5209b42ea8265040109b60798647003e18a410c847708ea1e844e1826b1196352c877860b12c2200c7d9426b8a9603ca132c63908e21e841328d8d0b1236ba127c0f30bba231a03fcf63096e01fc83041e9939209ac4b6414581e6007c2ef81e881e7198412789cb01e627342e78661028a265c3d08459049e272c135911712dd051600f8661049e272c31680f3139a11c423b8429028a247422585cf113e25ec22f826b12de10f41c2826d0fda2164118857902f21cdc4a0426d8c9611dc2398f1710c2092486f85aa84d7007c23b81ee828b198412789cb003e03cc4e685cf085218b410c847108ee11cc4e3864904b21fb442c83e1046215e44b781790e6e10f44a0897b0e9a0be40008145096e34ba133c6390f02) (ReplayFast.packedGroup 6 0x102406942db88b63fc20ffc121024a00ba0fcc1ff0fda07e448141ff83fe3c3216cc3fd15d50b5e1fe8b608587438c58842bd884e2bb215cc3772235034e66680d310350ade2a48ba084ef1b2c6ff416d80da05b41838305059e1a3413b805c83d307a42df42b580de35d2159c5e50bc6177456b42b18f421d8a152ccc705490abe2ee8ab683e307c42bf425f8c6e097a0a4c43d02910166354805881ef16e407b42ab8b9a242a0d4c45303510aa60218190854f2b6c2a589dc854b154c14e854907fe2b6a14fc54916810a762a4855319350a3e3148627164d00463ef8010851711241a3883e85030d445f040ad8ca62ff43ac82808087010c2ae857501590a2636d877085030cd41ec427f9cfe0a9c746427b8bca2a7a138c41d02ee1a3204fd041013d08de3298bfc80871e84021409f813e1c5a0f4c29d0b81021e255808682ff05fc7708eff054a3c1a0b7cf07055e3bfa099cdc7055a39fa07ac3070d520c0206fc655039e05ba021c04300f315740f940758c72229a035c4391e69010e02181e9046e099a021c2670aea010c2e5806b0aba07a4133870b04e204cc79f8743040e1cf4329863d087201e41c28bfd08be3e3431885031e76037c293861d01ea01d452f80810b9101e681c83e900f109c6111865308ca2e7417c8e3f1c1e34f471383e50b661a3406186210eee3cb2137c3ff139d010e02182670aba07a42ba90cd1cb23cfc3a18207026625447b8807504e603d424780a51b71010e133855d03d21c2c79f8e7b04b2010c0998e1307fe274a021c653227e010c5ce42678aba02b2132c1931ac1081e3c3820684c31d1c11e42418ac616fc041901a826b180c4e8404388ca088c21c82f91c1e010c1d1866480331184165822308722e7404b8edb025604a4044801901ea04d211bcf3f0e861cf40d642258c7a02aa10ac5dd16a9081e32780d683e7152452941e98aba152473441c98a9631ba0e0c3531df906b604780fa834304f43e541999472151451e418f8c5218945a141738b8616fc0e990a482cb04ec5ce41418c36148209dc1cf0caa081c80840f78b6e09ba078c9ef07c228da071c0e301e212fc86040f19d4213646e240e39d2e3a642668dc281bf08942f04075846e038c017406b887e194c03a806b0ac618ec49c85eb101a066412080df03e640742e081a1042502b62a4855314c101ae03a833f00d5027e167830680d701d432980bf04ce03c43a8875501ae05b4130816500d61ab432085ed087e088405684fd042a027c0e08cf281e307242f686531ee2170c2b58264817f15744a840978596025a056c0f70e16149203ac0750442194c2b1863b0c423c4c5dd813b017e2ff40a040799492291451689fb022e287203ac0750aba194c21f82210cb209ec0d685fb01e2190488e80ad04c61d643a887550b6201e40b680ab0f1605cc0b240ad8c823d2406f80ad0956063c09986530b9215a40f489af220a333c3ca8e1b1d56154483a830f1d1107a63298f4904e21e740f4877505fe3f9a0f4c6530f3a106420b8f49087e08845f581e9060509c60c7911d1e2608843c78271208236041d2816484e33d2469a86cb06f609c47e88b0717d509c650a8541142503c6789865304423cac32080f0835b157403a82590ca610fc11081ad1d6e1d643a887550f1605040b68641223a0594055817382e63cea0d6c1ad04e109ee03a82f881e3099c10a407583621574329843f044209640788f131f7e19047a488fb223a05c40e08075010609ec2dd9023017e1e742228dd90f4909ee27b827081e303c47a442719e26296a0f4c2ed08c60dea0d6c5c303d206b2137cd0d218641820e4c1d303920992136c79d1de61b2c7ed42678e0241740b2418fa23a063c8a18f4904420b2c2318f31074a0594360870710fa1a920a0c26d0282099a136c14107fe0fd455e426b8b0e093a133cac707f2319a132c1c11e9107a62e28265095607a409d42658c1e39ba12ec5fb1d6d09662ee85e513c1093e1c283dc846f08dc017424787463bca078c0df01e105be230816e847b124482942378d1a0c5a078c0f100e508ae2b48734842b00942b5850683e7074c0f941c181be0702102c5dd194508062f285dd15bd07f61c58ef283f7177465a41ad887e183c2b5813b1e1e03c40d641f78a9228020f9c1c9005d07a606f80ac832319840c841d1852200fa00fcae5003d072e2ee8c3c83872074212844905920e5421541c181e200ba0d7c1c3202600420c8c191001e153465e407f8ace01fa0cac711201106462ae800e82db1c1c380805c82970f3c3998cfa8287050c0574145891e14920a1c43f032904467a580ae81e703cc08840559b7a3c643518bfe801b118c1658d6d01ee10fc110800d061219d46aa805504fd0036110843f01ee35b421182f70611000e001800c8013000c00440118006004209ec0030f4d0446001866e81e7000c3d840b589ea1b3468c40919db63ccc0f340778c8a2b82030c63f029623d202bcae50bee3a3201ec465044610dc45487a1130a264c82d9030806b10f437c877500ed007e2fb8eb6801f007c501809114e611b452b8465001e00f44f1843d07e6290200fc0b5006a007c030805714ad00d601a879f016900d64f980f314ae10a4225801f088204440fd8a3306aa11a401a88348223007c2ba8a6514e614fc53540f3803e))) (q (q (ReplayFast.packedGroup 6 0x9340bf8f3f015600840fe822f151d07f611b8cd7062a07f2126c04702fe02ac0108f3f0e6e1c2c214824d175a2e045d38355089211a441b885b0a8e2e7c72e8481091a2eac2e7855f1fdd09360558021049a0ff45e5424d87163ecc08b87ff1e2e209441a87111ec108be225842915c62aec7d9821986aa366a0fec67d20ba1c5a027c04f0859011e05581fd15fa2d64010844b165e0d5402341fd81d602aa0bfc467025905b605d81d4829f0dd40af40ab82da331c05581fd029e05fc19f8b47085e0864096843d0446433432b846508de36cc5ce810b194e32b462c8c89020a1c443a6834b059211340008f110f0e345469f8cab084505fe05581fd029e03e45a3846f18b2256c650817f07d508ae3c38fe5011d05fe055863d08ca195c569843d044618241c28d6305f2046431081df03ae15b465687451cf61c0c2ec86ff074a017416a8d0d1a6a00543658be506ea09f41da858102fd00f601e8b9c83fb331c126414f829e05b605581fc829f05b4055814e82db05b4117882701562f940968173180906b63168385112e0ebc0bc87370af905b60b68b8907ee2dc20b6c22f2216093207dc5eb0ac608ac32980fb035a1d4439d816c849b02ac121cc7107ee2f92117ccc7015631641ab8ca683fb331c614414f998e2e6a055c0ab06f602ac0a78393186a0fd40b98c16829f02ac1bd80ab18160d541cf814f1816112458f8db316f607f423442258e8a33720cac63d0e8a069c2498ff2831718f47fb82250e861c5405840ab87fe02aa059c43d01661e0c3d18f8c82e718f41c282e9087a118c3a18294815702ac0b9846f07fa2dc20b9c0ab03160654866817319ae2e420cac36108ce2aec5478449107e20d44118ae3032a041461d83ea831702ac233812d073e05cc0c58bdd0c7a10f41b08b1f0b4e36cc57e8b81175a2eac164862d0abe173c14588370fde207442d8231046605e40638941112e1cdc13485791e36120437c85290c3e358c6ea418b81560d8455d8a8f08920a2c0c5883483871bfc16a418b904608bc55d4119a0f604620b9c243075202ac6d98b81073e2c7c0e18467025a0a2c41b88390f721fbc10c836117022e245d3817307c21c445d580c703161be4292848d0a8e2e7a0c5c18b0e5508be571871106b9075629285270926141401741c395022bf459a8db307be2cf20b9c7ef204e08bc30081c282db33740b940ab82da119c09681d5015608f611e86ff0e0a06b406b873d049908f631e8ff7086608943a1871501f502ae055824284571d0411e40ab8c7a08dc3ac87130e2a0e9c1c2806f015608ac38281ac835f05f40d741d583aa0fa41d041d582da075466b839a83ab112c1b0883f106a208c11b870f0eb20e6c0ea838105920c7414183d8852b1cf411c808f1f1a0b4c148806e82db05b45ee426384963c5c41a90448487119c635409b8e0618f4389871504c6023c04d80650aca3ff43c680230b36107c28d416d82da119c096839f163e0e9c2258361052a06c441f88351e2e090a14ac43d112e09a41c287bb08be112c31e83611df6098c1d2807b0a061bdc163883f106e207471e82e48487090c124425b870a10f422f8ce51cae004c14a42438c96193465e42398c7a098c169807a83171b5412d86d882db112c1cf8b1f02da0eac82282431da205e42258835106e3c5c3f783a3046209243168239033e062a1d5c46702da31aa0c5c3e9192105b60b6843d074d05b62259045073e119c096817908960d8458f8835106e20e478b87ef0f720e8c125824903620e9c0c58a8115c608c43168ae71cf61be40b68aa28317117c31e819f0316395c77d86cf0ea6098c1d2856d0f0602ac3c485031e110ea61fa8ac4874f0fd45e843a58dfe1c1403d43a38bfa192c1188b5e874331341ab8c8e873f110c233868702590e76382822487372b8c1ab8aba87330b24145894f1e350e561318798867b105c181c41d07120cf213ac20d0b76085a0fec8351e2e2b32096c12d19420ff45fa416d8db614d4395412786de0b2c093412d872604b2098c44105960c0c7a084631db609d435287150e2621f430980aa819b0e14220875700f601bc066412d8a82329a093c5f308c2049a081c65708ca040a010c46306de0b2c2208021024a04b40fe8f9102da0a4438a8130872715041c5427788be3e3477d82770f390e360c5819b005d0e2e1fe8bf887030fd4620437b87d2307a1bbc3b30eea2ef2193cd35064e1b821b2c01103110d8e53a81bf14f10d7e139802e86bb2e74082900886a70d541a58aa886171d64185432f86de3d02196c62f16d10c9e22087070d3e1e120fec2cb08b607f218cc4fd0d8613da18bcac907d22b3a189c31315260d9c559431386aa0d4454c431187fa2a0a187c2ff0bfe06ca185c45f0f3a20841ee40f38942128c07943098aba28ea178ce7b0e8a1bc41d782f11ee90c0631c874505d10bfe227874d10f50bf60db81b517150bee321892285ef330c38b86cb0ef50bd632b84651b4d0bce69e81a5859a00dc66a4149870a06940a48cf4803f196400f42eb85d6153a04ac4390c120b3422f838504463cec13a827300f60254686826b20c10bbe3d0842085db0b4416d42e3883a104c1d84127824e318c49342df88a224da0fcc549186107c63148647089607e432e81f11bb10b761f48aa681a71bf41b084271926) (ReplayFast.packedGroup 6 0x27e4398549034d02562a58ca28093002c061811905de06a408c809f05f2195c23282230cb2179415280f91e7e18f438580ef0e861d140ba8bff0bee140c055811b070a025403d830504da01240b8411b8232027c1528f3f0e8a03bc055816e8233046432b82a5023606a62a48ace823306a41528b9d023e0be432b84650446046421e821d1cf6070c6ea411983520a945ce811f05f2195c2328223087a18f410e83850232075c05c8dbe843b18f421e8e0f04461f5c3198d63069d06a60d481dd054906a6072854907de320a0b8cd85160a1bec5f1409f813e0a920b7c6590bee2b442328657054a3cfc3a18bff0e16088c299817102de0fbc5e9416f86a205ba061c0c30cae119411182b9008608d20d2c2f70dea06a2061c00b0cae11941118b9d05f2383c17a8d3d1c4e06940618379068a10f46ea81e7054a2c3431e8ad11249069602181a4834f2f841f68c828303175464c40998a92328a01ac549187d002e00580991b6600d20a2c549166100d62a48034825b0d5432180e38baa084204cc00b00db15241ff8ac2806b0fa4634400b806a01b400582a510e601de1f483fd177d016662e853f18c1002e00588730cb218f42328657219a2e7417c8533023e071404980a100b201dc3858273064e05146e8821d0bea136c5e14077834e002a02cc65708ca3404249821d0dce01540718bc28017011400580158a922ca2005c6290852002c03b818110ee1fbc1198f0d07d2031c0bc801500b21c2c04c8095177902660968ab080b318f421e86570446026408c8dd505f2358c0eb8dbe802b10f423282230e8a39ec79f86ff01320e146ea83b505aa005402c409987fe2ac203bc5e50baa2ae2005c0e5013e002c10f85dd00ee1fbc7868d5901322ac4322844700a5087e2a48c5e825b087c24588770fde04b4786421f87ce312a0c0c6290cba222c3228c60825b06041f38c488133211c55a40778c5221dc4ed8ab507ce311a036c03500ee0264096806d020508262a48b5683bf152458c41038a92154c5a7406d80ee195c2328e0f173a047c1c682f90126071408181df00da09cc1bb41df885218a4096807705f22e7408f80930142195c2328e0f071a433422481df06aa3ebc32186451872256c65b41df8b96085a096c07705f22e7408f80930142195c23281c50cb236cc2998099219a18f409681b903be1c2c1398e7b028a0c9c2fa8d851fa906e62ea85e3021634045a6412d80ee0be40e2865708ca383c05d863d173a047c04980a1087a36cc29990cd089218a421481df0e1609cc73d812d028a0c9c1a18dd1066e06e20efc077034f0be40e2865708ca383c05d8b9d023e024c050846706ea058a03bc0770549068e2a98a7a80ef01dc02283ff0a9229f2039c54916a9002e21e865708ca088c3a28e7b0e062c340d18cdd00161bfc28281a701ee035c03941c18bca175453f4077854a07040ef820707fe01da103c4490529077e2a48d5283831124072809f03be014c32281c0834718f40d141df81ca10a431485e50bc6094441b87ef0466031c2a481d98b96080456a874504bd070623383ff062d014e314842907fe119c7d783e900a5042e2ea85dd16b5027e79f874501561d0c21e810b0cae1194103809f1a1902ae38580f905f202ac72e409f81de1c2c79f843d04462ef40b882730056027c16686c900e5068e3a28e7b0ac6146c7ae41458246068c05d814483733ebc6e885d280ef190c03b40e588ca30ec11b875903be09aa005c65704462c3428285030ac6098406b8209048207640d3800a81b308bc41d4073837201cc2e4856b03450266797910d01ca036404c4035806a06662ae8549146100d601a8449038228f432280f913da066450f82a90baa0a520ccca3d0c8a11241a3893d0d16084451d81790baa17740cc81911ad228fa0e0c035038203e412341c18852087c0e082a910761754419888a848f152c59840358aba091c14b824708ce0de41a2833f087a112416382710c0a181c3218645032227c451381cf19ae2e74214868b0592324c1458a49020a05e45308835106e042c411882b103a0c7c18d837f006a1c641e28e60858f177412a807504a715245344247848e119c1a28379087a088c1298e8d08ca195c17a82f9173a34f430480c319aa408c31e82a484a7096412982a4852f010c19f844904aa0ff41aa80430322190c10889e6852b0d54108428387d22832138d03904223ebc21389e884ab17540c842478086088c1234253887a088c232865705f20bd45ce8d3d0c12030c5868cd484a30a2c1ff82dc849b19641c185f91d6d091e2328657046b0bcc17c422f90660aaa10fc6290fea152c60942118c522242107c637041d028e2928f8f0922087a009c017002607aa04ec0a3013a00ba0b8cbbd05d6091a055c1711fd9011e02382b1015507f63098619072a2482023c04703da0a5a0bfc23502ef05e4108820d014e17d2096c305060e09cc20c82cd01260954128861502460e341384047825a011c05585750f422b4c74780ab0aea1e84220870b01de0cbc62c863d194e1c4479f8db308be2e6c0bb85a70e7a1d0c5f283510db605fc84c82c7100105fe22f8619064e09dc3c38db082ef02ac2ba87a1048504b605582b102590266049860f0c1a095412984170246068c04c8176808f2f7402384671b660a5a023c0470156)) (q (ReplayFast.packedGroup 6 0x3b41a98e45037e0d8c0298ac681db0b7c0da86291c8a0d540848b3681b3002c019816f006a03640768375003b117c1c2843d0b3e196402b8d271cf6375437882d5003a00940f1810f074a0bc2087ce450002093c2d489571d1503b601a800b01b205bc2cf81e5021e03b41ba8e44821f190c5448a750892014e2ea805281db190c2eb81b705fa2bc4224805280670dd401940db8aa62b72019c00b02de167c0c2803501b600cc152843d0b3e0524572845f219e03b41a9810f0c4a152456f410f8b3e2b9422886430cba455c43f81170f7a043c56740ed88a2167c16f81b50bfe21ec3a58efb1ffe3e32019c00b02de167c0c2843d006a0a942cf81e50cb22eec86780ed15ca17dc0bc803306a6397c0df8ac7159605a455340338272114432182df036a1eb42ff8de91cbe1ff443d87e91ea6080c2d68033057e131c35d85491fc106161a2818481b7167c06c80db030b19641bc8bbb00ad05d63d0817482ff2c741ab8b5682eb3ef400f41718a9208020b7ccc70165046e7af81e8822b3ebc10882bc822718a43128afa81fb10a4345846902f200b441a80a701e73c5c7818212816700d405980f301fa045408c83550a921144323811b02de18a40f884290d1611a441a88371e2e1fbc1258f0b16d204340898167007605c42b781890fb6270409e41718bba32ea0b7c1c10372154c5a9411b82320d542a484510c8e08445ab41198a92329208ac0fd016603cc08a80350a92046c08c82a500ea154c0fd411b806a04641aa854908a2191c08d862903e210a434584690ab220d441b8f170fde092c7858b69021a044c0b380c70076076403a85dd029b26f41b2411b842a01d42f28a7c82330d542a484510c8e08441ff8a7d19ae0fa459c4115806a03f405980f3022a0a942a48118822b0a7c08a8549029a01d410241158a920a0408a8ca3044a156464b41158a920454567811999ae069a08ac6530c52191c32e88770fde21d441184511bb206c466281b3080a320c1c2830a81fb002c07e800b0232045466b854907d22e3a08cc00b01950456065854907fe2a2a087c83f07fe2ab207ec549174903ce19f80db808a0a9206cc35506962dda065c549172d02ce00580350166064402183450196064402180750aba07cc06c8a2906ae29a206cc4510c4a177450e81170c8e010c7d78427144d032e0058058816706440218345054a02cc06c80cb08a2191c021855d0a9209641388a5281b3089405f40cb8aba09bc4fe40b3977602cc2ae825281670164228864703222eec312855d0a9209646ec88fd036221d411f8f1713be294c4498a4880b315740fb4037885218a422586470bba274402c8a1d1bb221dc08a810f07d21fbc01b8232806b005401a40598c52112c323887510ee3c5c3f7805880f7068436e40599e16092c7868b69030a05f40044015998e005201bc231007606ba00ac01502e200dc2ea85e30bba316c6328d0100b101de2ea8c56806f002c0b88199002a03f419f86470166112c03b828f0cfe06c403d8119037e0cfc147865d10ee1fbc1fe8b0104222da41a180c7082a2efc01b845f059e02e60668efa80f7191c19f8077051e197443f87bd21c621dc42d87ef10ea218433f81b1143a112c09c843d043602e406c8175127e06ec4ff832d01b605e401d80cb070a169c22f89410f7600246038efb0e6e14042af874b00f61f642bc85ab0dd61dcc24180f280ef142406c80ef1e7e1cf43a1844b067e191c03b838508be046c31482110cfe0d0c0d884151df61d5c478411b87fa2c0208cc3fd17910366225833f0c8e02e406d8647067e112c05c86590b4e036431484291116084450e867f10ee0d840d881bd03761fbc49f817f1e1a00ec36e80b7034103660ba80d91655036e0b7883510763c5c419832311162c8205ccb2d18120d8410840b3802a03f419f8c57164618a4445887510ee21e478b87ef103a216c3db83231886169c62a855f016602e408c40c38fde144c2858233080e1f6205cc63d1e7e1c2c0778737178215e436d84810ee214a43a5861704ed02ce00a8c430b4e315422f8385164618a421e8c03023210bc813863d046206b4063817904d225043dd87370e7a15e424080c306860b8400280b90a521dd437f80b301b5030e31e86470436046c204840b05ce030c6f2411b82f237640d8825a81fb005408d833f07fa03f40308a0881fb15744f540bd837e0bfa028c385087a08840cb823b1baa0eb402880bd01f906665be83fd16c505c600a8cd70a92314c1f48c4682df0fa40b74015802a00d20b7c171188500566638014821306d42f2830e802b002c0cc82a5002a082c084804502de0ffc5428a7706262aaa0b7cab308022f020afc42706c2057a00ac375002905a6213815f8c4a402a00ac16f1cf61be437f800521c2057c0eb81c303e200520afc43d16fa2acc59185e50c5206cc6218dd502d234540af4175a1c62c3a0b7c16f0386087c0ba81d78a922ad20bac6250896191c4d9893710fe075c3de817483af21d443f8f170f7a27d47858171036208fa0e1c54916fd05d68718c0882e3438c60041098bca0aba024ca8d04b20424100400b8092002c0b88cc7023105c60ee816f8a92314a08dc55d145d04662a98c508093331c02440c389fe435a024c0490016027e2a48c6e8093002c0248cc7013d02ae0038e211a19) (ReplayFast.packedGroup 6 0xe340a3873d198e0e14000829900820e343dd889708b60df408082db007e0a443ab90b08083089c1764017a01a3c6404081eb0536005c735402788de00040208d1f004e2e74094838d087a017421e81291a3e11840848d7306fa2374087804b0e860eca020cb9d008208f4133404180020104024802702120df421e84610446017c68683330846043c034c07d04cd017e0008041025602ac024904709f602fa024c385039a0a64830821702520e32020c001067e00045ce812b02520e34013843d008201241d683b307121d0c0478d0d06fa05a2024c001087a012402ec3850e11012601380010082064421e8b9d025604a41c6865708c2172c084837d00ba1d143a1809117fe21dc16087ef009200ba02ec46104460b8c1d8834f04f2043a024c04522760a0c507404596060fa45824041887a2e740958129071a1184072823d00ea17b402080ff01ee3e8c02d827902120df4373810f00de1d5438a86d28083396406f40398c4a0aac2af909a805f2ed41f48bb2804f00f4000c00107220074013836f059600ac006894a804f003406c800100860e4400e80271e66000432c802f04162b9469840278002009c32c808d001a010c0f2802f04162b9472489d70a960c5a013c00107220db400e400d80020e4400e82a5004e0aa42eb80430cb200347998d31005f082c2fb402788c63b6c21c836f01de009c20a8096804f10e4165836f01de015c076830701ea009c017400d80020e4400e84631db60a94165808d0cb2082c385823d00d600340f285f7035638ba00fcb3702923062000c2a50002007c12686e71d8201042e582b31ae218dc06d8563058a16146e78e7902d600e2020c001003e19647de825c803f0e4400e804900ae007c2e5804101160272020c001003e0e4400e80411b9e01141948e891f7a0ab413d40458002373c00f85cb00920e4400e80410972015c09c85091c36056c02f80e902e215bc24680691d3a13f427b802f06e6357c0428796803f01040008049097204e41c8801d061a3adc00f815702aa13cc2748df51c363b041168eaa803f00047de800100920e4400e8041003e0dc47db801f1b9e01740fa8549062d01060248391003a015c02080450b96022e0b880698ace0992022c0011d2a3adc02284f30e523b0202eceb71c9e16ec2da8478808b0e4400e804902c204140008dcf1d6e015c020801700d23a5425c80450272023432c805d1f6e17dc31b848d0ace064c74e8e3b0b361d1c13e83971cf101766ee82bf011628748ab844f17a50006000805d070a0c02045c62901162c12031c54915f101760008391003a012402b808d0cb2118c21e8e7b0e8a1c0c11e86ff045607947128063060210741c4805d015217e4428802f024a0a12054c057015204940a98195005d02a602b809d0682056c14980ba80c702340f28e250722007402b8659008217e437386e880af0b44090850501ba0312020c09d02c2058c09280ba804f04941814001800205d457240018cb201240468391003a05d42fb8d31000210f403e8239004e00c61c2845b087a3f8c16d8291066200fc05886150569009e21e807d047234c41c2845b1fc618f41dc8045061a0e441278e7f025e09f47dd8e6d1c6a0ed402087750e7a062c757808f0c2e1a540138dc70a4e055c0a8833a804f018c151883d050d000602481750722007432c85f7011a07947248d31087a01f402b80a91d62009c19483211eb23ddc7098e9f029614e4000813f0061009e32c85f71cfe0f04013815702aa198c7098e6d0a6a0a845ec40279cfe0f040998027152d015e32c85f703ca392402b8185206a1ca4756418584fe39fc1e0854917b102a6231808f064a355203ec6710ce60e72024c18506fa012421e87030e8a39ec1c8801d08c602341808303021e01f481a80a9079a09f48068fdc830b43540244175872208f400e406988aa427a024c08d072200741868463030a05d400f80bf209e194c25c8b6b06561e6470d8e8900d2065c0248eb6832f167c2db85bb1d56393c6d186bd10a620641e0828c830b05d43d0837c82eb0e4400e8175047a2b920bac08d0722007432c8fcb047a05cc2fb819103ca015c724834d037e06d454b836913ad02a605482bb1b1d05a62308223083a052c0874149885e18a411840d98aa60a9a046c08d05490246155888b00e5023606c859f072200745ce82f9025604a421e84610446024404681730fae079c1c388dd1789043e20e8389011e0ce2037c46104463f8c03783b082130cd47c98d5c81db0dbc165843922c5020e04180aa81b303641c8846f0039036606c819081b7158c70040d98722007411e82a481730c8c0df8f1710ea3e0c2ff865b05fd00760b7859f02ea0072029c43121b500ce22c84310c7a1e840fe9119034a0e9423e401d801600d40b7801d0066014c0d480b9041617541aa84490c8608440d140b98a920d5422486430b3e2b941088a7c80a72eec0298f130442036c2cf8ae50a92114421c86251bb206c40df8ac9070a117c79d80b880a70c445444033803a05bc01a800b00660a941058f3f0e6e014c16f86290c4a063c1fd8b0a80a7044c17d88770fde216c02983fb15d635645b7405395e6399c5cc40339e260a9200ec00b006605bc01a80d906ea014c228801d06a61eb478b887509160d5414f405386ea167c0f284510c86)))) (q (q (ReplayFast.packedGroup 6 0xe6441a882b04d235ba017c0b91625007e1c88001002e1ed401885a700260054228856f02de190c2cf81ed22ae19746ec810d10ea21dc43f81bf1e2e1fbc3de802f05162cdc00f902701a20212017c001002e1ed42d3802f162500c686a8017802e0e44009816f0c86167c0058015000200c45d48cc7067e044c5798aed08920d1c08a4031802e0e4400980150002331c19f80310c4a063c58d828b106a3c5c7d98b5480630e44009816f0b3e005c000833f0216331c00a84510c86455c32e811710fe1ef4018828b168100c61c8801302de167c00b8001067e042c00a845122ae045c58c40178722004c0b7859f0016005c5d4888b10fe1ef400a80310516331c06540318722004c0b7864300160054663820716ed005e1c8801302de175401883910026005422880170c5205bc2cf80010cb2222c6ec887703621fbc0bb8ffa80630e44009816f0b3e00c400a84510c52455c08b8cc70b3e00c43218295184500be1c8801302de005422886291bb206fc8ab81171835009e2ea8d1a802f08a41c8801302de190c2cf800b002a005c0178ba9111621dc43f87ef0f7a009c898828b13fa00cc7bc402f8722004c0b786430b3e0054228802f00aa0d1402b82550421015e164862906b6346c7488a5280ab004c15c402f8722004c00a84510c5208a40b786430b3e00c468d82b9068a09c451140178722004c0b786430b3e002c00a80171752009c89881f6804f0e44009800b0aba27da00bc6290c86114400b80b90baa44c48ab81171491005e228859f0062346c6ec81bf1441004e013802f00aa000400b85a700ea39ec3a2843d0c72004c0cf80570be20fa42ac8b8c80ab00bc02a4049a1aa2dda017c001002e169c024844b0102000400b80130f6a209c323819f0c7210f43a28e7b00ae172c2f8802f208a20ec419865d0c521564889405788c616642cb90b70d4e185430e8565175e0ed4047879d0cf6052c386813700ae214409288dc805f0ff401740498002005c2d380810002005c00987b5104e022c314804881172cdc05c8b44809300040098827002e020402487b50c8e022c32e81811a020a72045c8751e2e022c59b83231689022e43b87ef10ea3c5c323856f072200040f6842f199a08cc11880d1019202142278c811a02156463f408584960924033816703121f6c09e8971037e263a040c00100ea005a024cc190172309a00bc001067e005c0138049010a0b5c5bb40398aa62de200bc017009200c411e85dd0aa630ca018c5d50395005e0248017010a2c541fe8afe802f191c314865d10ee1fbc21e80010062112c2148a1d1e1a3ebc0828179068600e41c282991282225c3dd873d002d00e6233804906ce00ba018c6470c52197443c87b710ee086c024843d0002118c0428c250102309c44f855f18320e140b9803f128230843dd8737176a00e436d80c30ee205643a5803107a90206024823d0aa63082024c027009202040428af3004e0b62040c081004e0124089800116ce335c0b9808b1f06154c5d1408b90ee1fbc66683fd16d902060248055804e0214065404b80c218a4225864706c241142a4868b106a20dc78b87ef1e16092c813806702ce03440648189023a1f443ed404980020154040804b0aa62d4411e817303722d6c0248b3a809718942ee804a8103021402a808116850216413801281030154009882701022d1444f8b3702e601a2040c827047a01a62a98b3e80ab0e4400081ed00aa01a422586290c8e0d8482285490d1620d441b8f170fde3c2c125902702ce019c06880c9029901a602a85dd00bf10bc314805d86c2402a02ac0550026209c02e835b0aa608f464e405d8c52191c32e88770fde333464e823d02e632a40248c8480ab157432389d10bba004c02f862910ee1fbc7fd8179199a21e43db887510c2209c2318647043610f402e840b089e02142af8de5010201a40d887f900aa326a040c827089e0202042cc9f02e6321a02ec8751e2e191c12481b10c5221dc3f78ffb02f2333443c87b7104e118c21e805d113e01a4040c17300df152464140699902250477d87370e960a245ef405d90ea3c5c3238249049618a443b87ef1ff605f481380d1061a263c02e405f8c5221dc3f78ffb02fa409c0688ccd10ea3c5c0008013104e191c1868cd7047a32044c0844f0492092c02ec5490011015612285370b59012e323865d006f076c43f40138002004c01b819f1cf61d1479e83b2806f00042ae833f006e17542ee800f0aa608f45314037998e157481c8001002610f4025830d03da0174323865d10fe1ef402a859f00d200dc4f7805f13cd00de2cf86470cba21dc3f7830d000207b4666803707d208f45284037948a292c458803680d3288c4f48a29114a00da02ad0390c8e197443f87bd10ea3c5c007805506462914506805f88960d6202ec001002610f402580271bb901560c8805511160aac58d40558c8e21d478b8323005e0ff46e9404b870a00fc6b94049889e06fc05e85ff1bb100fe1c2829900820e3200bc08f08c604040e8833a80270004013803f087a331c1be8fdd002602fc000819b002e390c6de80692069005e8068f19216e3d6427c401388c6083402480130ca6074c7cf80550e2a0a6a009c4630026005c6728d65206a043a024c463041a09d41e880131a9e043c672403f80020e1414c843d0082) (q (ReplayFast.packedGroup 6 0x1562f18c4f06ae325a025c003053a012c001802301f6175408c404b802200f6001829c8023000c04080110012000c01186290c8e197443b87ef029205e481380c7006200ee2ac80258a92325a008c003053d002600180070195000e0018023001200ec2e585d50bc6004402a801f814e0632008c54918590026011800300b60024008862921c620dc3f78b69018e007c01680a706ea057200fc62921c620dc3f78b69018e20d478b8f0b0362112c1b0868b02f215642a485cb085a428c24885d51966158c32985c30ea21d5406b86ff014500460ef855300222c9c1ab8b4e8023438c41a8f171e1606c42e585d5003e158c32985e3007a029c0088025044e015c18a811b010d00f659283571695007e0bf8b2c8013016c011856f003e040c004803b8aa607e201cc55318210026314830d0896191c09c81ed0a92012c1b080d321c61a2c41a8837030605ec78b87ef1e16092c5b489ad0011007e02d80030046007c0f685cb061a00e407d85d500a900e6314844b0c8e15bc09c854900960d84871868b106a20dc2ac8179030605ec78b87ef1e16092c5b480c7001210b44d0401f8046000c2ea80fb04110046053848d1ad213dc25580708007004401180030c52040a001c01f0ade154c001401f800e00e403180d3000e0ada008c02300b6004431483f500c90046284856f0007191c32e887f0f7a21dc3f7844b1bb228740f690e30022109400f83f120163c345b48183016e1b743e5891f0005004603380130586250c7868b690076059c0c480b7002100c62f8842c8047008c04c85dd00460264011818f0026001c06586470cba21dc3f7803107c2027a018c29f0047016c01e802300d201bc042803080df00f402d802300d2021421486290896191c2a490e306c220d441b868b1e2e1fbc0c1817b1e16092c11980c7029e04e418689bd001101a603480130bba152463e4069885218a422586471bb219740d888770fde42ac118402380e61774011406580260512011c00707ea008a031c0070aa62bda02dc00707ea016a02fc00700c5016e00980498a922e1a01ec049007a3e242e580070026016c323865d10ee1fbc02f8065184a0f846064065999a052464e818718d9017e024803d00d1016e2a98b94809300f4024864708960fd42e58f890cba21fc3de80070026008c822821106ce2ec2024c03d0b96001c1fa801300462dcc0698b84807b172c01e818f000e032c323865d10ee1fbc024805b07c2026202dc013013d012614f803d87ea172c01e844b0c8e14240038013004618a41088a1d0cba376443b80670fde3c345b48167007602dc02f894300f500f6003801307fa2d9200fc6470cba21fc1f887bd003d008e0098b331622057c577401f8896411457f4007807a099c00f803d0cae11940248023000d012683581111c7d001e2328657007a007c00980bf091a17c40248007016a13dc5ce80a5200e2ffc382852480af18dc3108505041d01268188d0d08ca195c17c8db3038a015c69e907b071e012202bd0311a1a18dc05787150e26067424980650136166c3bc8140804717ac2b18655039e170480e86cd04462c34281806519ba414c09d851b08d6103c01140498a0a088c12b8e3f0182171c7c7403d807a36cc00f804900ae152464640558a9230e201ec01f01aa016c6d9806f010600f43218055162630642ea820680ab190c08185d500aa154c640405588920152041c06f08de016c6d98c470a7e3112037c46f00b6002c01e83df0539016e00f8db308ca195c70782f9038a11bc5ce811f00e2024c05084930176016c13480570106022c01e806e8117022c2a48c1a811718dc1a383990df205b2041c549188d02062a48c2280af11bc1f1800a809344dc091811f00e2073c2f581c7009101561a382108093158c0b2401f81f2012402b801f007a309200fc01f0092015c04080550322257404a4055803e012402b80810c861a2402a4081807a295202bc049003e004c129854b07ea31f2024c01f00ae020404180850091020e0408083001602161f087ef10ee1774042408380ae007c5ce855d0105021609a81ee8107073c1fa801307d202b451a4081803e01d62ae903680af157400f8013001e0aac43b87ef00ae00f40784057803e003c15588770fde004c02b83e107fa282a02bc9ed07e2279a024c01312ba00be0e48a36803f00f402490cd003e152465d401f803e0124237800b1b6600bc237800b1b66015c03a8081186e24f465a4081810214fc61940818892190c1a380e280eb0f7c62440578c8611bc5ce811f05f2024c05090cd0106087c22483550a9215641088cb10b96123c27b4055807a2d0a024c01f007a11bc00583e10fde20dc6d990cd10ee0aac0248118803f00f4237801e80930fa4625828b183900ce2a48a3c8063152461b402f87c601ba00fc29f07ea002a00bc55d002b152451340138002005c3da80150c4e18a400b801f0722004c005800115ee34042ac8af4802b005c00087b50722004c0b785d5005e005c1c88001003e004c0b786430016005432e887710fe1fbc3de803105163dcc5ca8d010ab22e4a017c3910002005c2d3801f0026002c1a48048803f0e44009816f005e175400f402f8722000400b87b5006239ec37c85a70e8a10f4009801508a2086c0cf816f0b3e1804314808b005e0b241458347084e) (ReplayFast.packedGroup 5 0x141b7911a800b000c00382cb06de00ac14e8003000e008400283f507fa19da003c0030562009401a800708a2191c0118009014e18a40018029068600b400f85d501723e0c8ab8dd9042221e408b81b119062f843db845f0db63bec3a585530ee2013464d402d806a00b42e5809f08a210a4234868b106a05e4079402d88a2191c3149157022e00b2014c007004a00d4014801f013e009401a80070052007c2288647004600240538003085200c401b80ef02ba041410c824a8063114432380230a7e00c42e5802c806f152463c403188a2008c284835501f900a6011864708a217543149157022e00b46ec81b10172000c0148c8308be3bec0668553059e00ac64d402d852a31ba003c003056200940018007019600d40018007005a007c024402d889204b4011402580060ac40048023010a0fd404c80030be20094077804e804b0fd414e40098012000c165836f005600b2004c003056200242ac8037004a00d4018801f0a9231d2018c023085218a42ea8030806f15641fa80248013000c15885590046000c0048007006a2e0c5c98449025a02ca004c3910ab20fd45c98009192e14fc64a40298052008a018c3552015008e00182b1000603ac14f854907fa2c22002c36f08c6008c76d813103fe1be4383833d000a3cc2011c0e701d900360f6800c803b0e4400e401f872205ba00bc41d02950026001870b01de18f4220832f1e7e00245ce82f9024607140ea4009a0ba119433e90cd1b66195c38b8f7d0f39001e093800a8007331c2a980030012004c63683f717bd000e0048003000e004c29f801e800f004c1fa8c108007154c00380130006002488183f5084e31ec31285dd00b9001e004800700260fd45c240158aba27e2004c55d002a00240f94015802a002400b401f87ea304a00ac55d002a002400184430e0602fc2f8807f091a038427e83190dc1005600a8009006e191c4e88252802b001c02c8009a23e000e004829d001201e400a80090006004c01d8549014e008c651848d0be213dc27e801f12b1008e0428c6e802b0a7c004c0090006016c00a8647020a112c1258f17106a004c87183f50071005632381050896092c3fd87ef1e1a05e43148f1716d2031c43a801507ea004c6098545181e00c44e88c14802b112c323810504c5002602f864700060414225824b1e2e20d400983f50585000e004800304cd00260018079000601d402d8061002a01842258647085218a4009836100123ebc34589510baa05e46b4819080232e5c2a589fc8013018422590450a9220dc5348d171479000e01e80030102004402580090006008c2e585d500aa007c652835700ed))) (q (q (ReplayFast.packedGroup 4 0xd7a005c0070026331c789829c800f002c0028007004601b2005c55d004600ca003ccc70046027a001c00d07fe000c002801d00461524561400380060ffc00640038046004400380030552190c0218035001a11240058015002e082c7898ba900420dac108854b15f10086224829513c9005e2ae80230022002c3d240158046004400580148023008c01a800d0042005c00840218c8e004c0018aa50c6a275200bc023002e0084018802a804315242ae8a3c802f008c01a800d0086191c22480230a920d542ae8a3d006209548ab8211002d0046011801100420aa4012801d0aba189c7df85a70172291a012c627061100460118021055200347c18023006a112432388751e2e092c01082a91f6633fc43f87bd06aa11a42148011003a005c43a8f1705520c8c67f8051003f0ff45064011804628f2006c023198e0034002801d013d00360118cc70022003401740118046002c6638011003e00943148023006a009c66381f2803f008c663801f0552000c55f4025805a331c012829e80633c4c009402d998e0a72015c55d2071008e1fc802280531574522402387ea008c0028cc703510096663855d13b20784001402387ea157466383f7141d00860098003158215544ea4017822e041c4f84009802e04da003c01d00162a1a002c003000e) (ReplayFast.packedGroup 3 0xe1fb8a1a8003002400180070026118c76d8001001a331c00282a90022050c00c800b002a0fa443b87ef07fa01140678bd6802b0fa400f4011800e004c00080090006001415480150016004c663800108c63b6c0068010802b004c00080051e26099a008c0130002001415488751e2e00441918ddc8023000400283fd141a152c5ec400b80563e0a004c0070006004c165843908c6002c1118d55113a000476d8cc7000a010c14e870b00fa01ac047808900123432005c00b0006001c00984631db600040068cc7000a0aa4021802d04162dd4321818f06b6197443a8f17064600a2006c439008200fc1c288970532)) (q (ReplayFast.packedGroup 2 0x14c005c7a10001001e00081dd001500060068001001a001c1fe8012801b00340038018800300041d3401b8002293a00cc00114b1005e0008a70802b000452140138002286a008c001008d003600083a70485002e0008a6d0a82299a004c001217d000e0008002800f000400d40058002006c502889f149d) (ReplayFast.packedGroup 1 0x33080030272002400040038022000c00d83ed0025000e001800b1f6d000e007800b000e000c00a800d000a3ef400b400d8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24872 : (runProg 6 (evenMask 217) (s24872,get4 s24872 0) p24872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h16 h28 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z585 28),(R Z4776 u103 103),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5419,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u45 Z2300 45),Z6954,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z4916,Z934,Z934⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,(R Z4159 u103 103),Z298,Z298⟩,⟨Z1142,(R Z5074 u84 84),Z1142,Z1142⟩,⟨(R u45 Z1873 45),Z6134,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 Z2769 126),Z7572,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z472,Z4517,Z472,Z472⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,Z6546,Z2166,Z2166⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4801,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5455,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7085,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z178,Z3983,Z178,Z178⟩,⟨(R u28 Z991 28),(R Z4946 u84 84),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,(R Z4254 u84 84),Z329,Z329⟩,⟨Z1175,Z5103,Z1175,Z1175⟩,⟨(R Z1971 u104 104),(R (R Z6295 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u56 (R u40 Z2850 40) 56)⟩,⟨⟨Z502,(R Z4557 u103 103),Z502,Z502⟩,⟨Z1341,(R Z5277 u103 103),Z1341,Z1341⟩,⟨Z2191,(R Z6599 u64 64),Z2191,Z2191⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,Z4832,Z722,Z722⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5516,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7209,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4019 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1007 28),Z4982,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z4314,Z359,Z359⟩,⟨Z1200,(R Z5140 u103 103),Z1200,Z1200⟩,⟨(R u56 (R u40 Z2033 40) 56),(R (R Z6339 u16 16) u80 80),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,(R u126 Z2989 126)⟩,⟨⟨Z533,(R Z4625 u103 103),Z533,Z533⟩,⟨(R u28 Z1368 28),(R Z5329 u84 84),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2237,(R (R Z6781 u16 16) u80 80),Z2237,Z2237⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4868 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5560 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7338,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z282,(R Z4091 u103 103),Z282,Z282⟩,⟨Z1111,(R Z5030 u103 103),Z1111,Z1111⟩,⟨Z1846,Z6046,Z1846,Z1846⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7505,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4399,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u56 Z1216 56),(R Z5193 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2090 45),Z6410,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z559,Z4744,Z559,Z559⟩,⟨(R u28 Z1415 28),(R (R Z5365 u84 84) u103 103),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u60 Z2258 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z600,(R Z4785 u84 84),Z600,Z600⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z7054,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z141,Z3850,Z141,Z141⟩,⟨Z959,Z4926,Z959,Z959⟩,⟨Z1736,Z5658,Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z4171,Z309,Z309⟩,⟨Z1146,(R (R Z5080 u84 84) u103 103),Z1146,Z1146⟩,⟨Z1924,Z6182,Z1924,Z1924⟩,Z2779⟩,⟨⟨Z483,(R Z4523 u103 103),Z483,Z483⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z6563,Z2176,Z2176⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z671,Z4806,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z7090,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3992,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z995,Z4955,Z995,Z995⟩,⟨Z1789,Z5732,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,(R Z4263 u84 84),Z340,Z340⟩,⟨Z1180,(R Z5107 u103 103),Z1180,Z1180⟩,⟨Z1975,(R (R Z6310 u16 16) u80 80),Z1975,Z1975⟩,(R u56 (R u40 Z2859 40) 56)⟩,⟨⟨Z506,Z4567,Z506,Z506⟩,⟨Z1352,Z5292,Z1352,Z1352⟩,⟨Z2209,Z6639,Z2209,Z2209⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z747 u16 16),(R Z4841 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z5525,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z255,Z4025,Z255,Z255⟩,⟨(R u29 Z1044 29),(R Z4994 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4331,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1204,Z5148,Z1204,Z1204⟩,⟨(R u56 (R u40 Z2038 40) 56),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z542,Z4651,Z542,Z542⟩,⟨Z1380,(R Z5334 u84 84),Z1380,Z1380⟩,⟨Z2241,(R (R Z6787 u16 16) u80 80),Z2241,Z2241⟩,Z3361⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R Z4876 u103 103),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5590 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z286,Z4102,Z286,Z286⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z1853,Z6066,Z1853,Z1853⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7522,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4439 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1220 56),(R Z5197 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2121 109),Z6426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3066 60)⟩,⟨⟨Z563,Z4753,Z563,Z563⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z5374 u84 84) u103 103),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2270,Z6925,Z2270,Z2270⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z614 u80 80) u92 92),(R Z4789 u84 84),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z980,(R Z4937 u84 84),Z980,Z980⟩,⟨Z1755,Z5688,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z316,Z4211,Z316,Z316⟩,⟨Z1155,Z5089,Z1155,Z1155⟩,⟨(R u40 Z1940 40),(R (R Z6235 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u56 Z2797 56)⟩,⟨⟨Z492,Z4531,Z492,Z492⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨Z2182,Z6575,Z2182,Z2182⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨(R Z694 u16 16),(R Z4818 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5473 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z192 u84 84),Z4001,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z999,Z4967,Z999,Z999⟩,⟨(R Z1813 u103 103),(R Z5761 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,(R (R Z7470 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),(R Z4274 u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1187,(R Z5119 u103 103),Z1187,Z1187⟩,⟨(R u40 Z1984 40),(R (R Z6322 u16 16) u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z512,(R Z4591 u103 103),Z512,Z512⟩,⟨(R Z1356 u92 92),(R Z5314 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2218,Z6658,Z2218,Z2218⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),Z4850,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z7307,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z264,(R Z4058 u84 84),Z264,Z264⟩,⟨(R u93 Z1082 93),Z5005,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1830 40),Z6002,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2617 113),Z7489,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,(R Z4340 u103 103),Z380,Z380⟩,⟨(R u56 Z1208 56),Z5158,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6362,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z546,(R Z4735 u84 84),Z546,Z546⟩,⟨Z1406,(R Z5347 u84 84),Z1406,Z1406⟩,⟨Z2246,Z6793,Z2246,Z2246⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z908,Z4884,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z4124,Z290,Z290⟩,⟨Z1128,Z5061,Z1128,Z1128⟩,⟨Z1860,Z6090,Z1860,Z1860⟩,⟨(R u113 Z2714 113),Z7533,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4469,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,(R Z5203 u84 84),Z1235,Z1235⟩,⟨Z2144,Z6466,Z2144,Z2144⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u28 Z568 28),(R Z4760 u103 103),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u28 Z1424 28),(R (R Z5382 u84 84) u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2283,(R (R Z6940 u16 16) u80 80),Z2283,Z2283⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4793 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z167,Z3881,Z167,Z167⟩,⟨(R Z985 u84 84),(R Z4941 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,Z5711,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z4227,Z321,Z321⟩,⟨Z1167,(R Z5094 u103 103),Z1167,Z1167⟩,⟨Z1957,Z6266,Z1957,Z1957⟩,(R u56 (R u40 Z2843 40) 56)⟩,⟨⟨Z498,Z4536,Z498,Z498⟩,⟨(R u28 Z1321 28),Z5261,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2186,Z6587,Z2186,Z2186⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4828,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5482 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z218,Z4010,Z218,Z218⟩,⟨(R u28 Z1003 28),Z4973,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1818,(R Z5791 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,(R (R Z4284 u84 84) u103 103),Z353,Z353⟩,⟨Z1196,(R Z5130 u103 103),Z1196,Z1196⟩,⟨Z1996,(R (R Z6330 u16 16) u80 80),Z1996,Z1996⟩,(R u60 Z2962 60)⟩,⟨⟨Z524,Z4599,Z524,Z524⟩,⟨Z1360,(R Z5318 u84 84),Z1360,Z1360⟩,⟨Z2224,(R (R Z6733 u16 16) u80 80),Z2224,Z2224⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z776,Z4854,Z776,Z776⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5537,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,Z7314,Z2435,Z2435⟩⟩,⟨⟨Z275,Z4075,Z275,Z275⟩,⟨Z1098,Z5015,Z1098,Z1098⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7495,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z400 u80 80),Z4384,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1212,(R Z5167 u103 103),Z1212,Z1212⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6378,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,(R u127 Z3044 127)⟩,⟨⟨Z551,Z4740,Z551,Z551⟩,⟨(R Z1410 u92 92),(R (R Z5355 u84 84) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2252 60),Z6811,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,Z4909,Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5617 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z294,Z4147,Z294,Z294⟩,⟨Z1135,(R Z5065 u103 103),Z1135,Z1135⟩,⟨(R Z1867 u104 104),Z6114,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2734,Z7548,Z2734,Z2734⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R Z1251 u120 120),Z5213,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2157,Z6534,Z2157,Z2157⟩,(R u126 Z3199 126)⟩,⟨⟨(R u28 Z575 28),Z4771,(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R (R Z5392 u84 84) u103 103),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R Z2293 u124 124),Z6949,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z587 u16 16),Z4778,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1468 29),Z5420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6956,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z4921 u84 84),Z936,Z936⟩,⟨Z1729,(R Z5655 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z299,(R Z4160 u103 103),Z299,Z299⟩,⟨Z1143,(R Z5076 u84 84),Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z6142,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z7612,Z2770,Z2770⟩⟩,⟨⟨Z476,Z4519,Z476,Z476⟩,⟨Z1278,Z5237,Z1278,Z1278⟩,⟨Z2171,Z6547,Z2171,Z2171⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4802,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5456 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z7086,Z2329,Z2329⟩⟩,⟨⟨Z180,(R Z3988 u84 84),Z180,Z180⟩,⟨Z992,(R Z4947 u84 84),Z992,Z992⟩,⟨Z1783,(R Z5725 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2552 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,(R Z4256 u84 84),Z331,Z331⟩,⟨Z1177,Z5104,Z1177,Z1177⟩,⟨(R Z1972 u104 104),(R (R Z6298 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u56 (R u40 Z2852 40) 56)⟩,⟨⟨Z503,(R Z4558 u103 103),Z503,Z503⟩,⟨Z1342,Z5279,Z1342,Z1342⟩,⟨Z2197,Z6630,Z2197,Z2197⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,Z4833,Z724,Z724⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5521,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2383 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4020 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1008,(R Z4983 u103 103),Z1008,Z1008⟩,⟨(R u40 Z1823 40),Z5962,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2604 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4317,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨(R u40 Z2034 40),(R (R Z6341 u16 16) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u126 Z2990 126)⟩,⟨⟨Z536,(R Z4627 u103 103),Z536,Z536⟩,⟨(R u28 Z1370 28),(R Z5330 u84 84),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2238,(R (R Z6783 u16 16) u80 80),Z2238,Z2238⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4869,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5561 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7342 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z283,(R Z4092 u103 103),Z283,Z283⟩,⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1847,Z6050,Z1847,Z1847⟩,⟨(R (R Z2677 u84 84) u120 120),Z7508,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4402,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u56 Z1217 56),(R Z5194 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2110 109),Z6414,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z560,Z4745,Z560,Z560⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5366 u84 84),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u60 Z2259 60),Z6887,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z606,(R Z4786 u84 84),Z606,Z606⟩,⟨(R u29 Z1476 29),Z5426,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z146,Z3854,Z146,Z146⟩,⟨Z960,(R Z4929 u103 103),Z960,Z960⟩,⟨Z1737,(R Z5664 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,(R Z4191 u84 84),Z310,Z310⟩,⟨Z1147,(R Z5081 u84 84),Z1147,Z1147⟩,⟨Z1930,Z6198,Z1930,Z1930⟩,(R u126 Z2780 126)⟩,⟨⟨Z488,(R Z4524 u103 103),Z488,Z488⟩,⟨(R u93 Z1292 93),Z5247,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R Z6565 u64 64),Z2177,Z2177⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z688,Z4807,Z688,Z688⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z7091,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3994,Z189,Z189⟩,⟨Z996,Z4957,Z996,Z996⟩,⟨Z1800,Z5733,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,(R Z4267 u84 84),Z343,Z343⟩,⟨Z1181,Z5108,Z1181,Z1181⟩,⟨(R Z1976 u104 104),(R (R Z6311 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z507,Z4570,Z507,Z507⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2210,Z6643,Z2210,Z2210⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4842,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5526,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z256,Z4027,Z256,Z256⟩,⟨(R u93 Z1070 93),Z4995,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z5982,Z1827,Z1827⟩,⟨(R u113 Z2614 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u40 Z369 40),Z4332,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u56 Z1205 56),(R Z5149 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u40 Z2039 40),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2999⟩,⟨⟨Z543,Z4655,Z543,Z543⟩,⟨Z1400,(R Z5335 u84 84),Z1400,Z1400⟩,⟨Z2242,(R (R Z6790 u16 16) u80 80),Z2242,Z2242⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z894,(R Z4877 u103 103),Z894,Z894⟩,⟨(R (R Z1653 u80 80) u92 92),Z5593,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2497 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨Z1122,(R Z5057 u84 84),Z1122,Z1122⟩,⟨Z1854,Z6074,Z1854,Z1854⟩,⟨Z2681,Z7524,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z415 1),Z4443,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u56 Z1221 56),(R Z5198 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2122 109),Z6434,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z564,Z4754,Z564,Z564⟩,⟨(R u28 Z1421 28),(R Z5375 u84 84),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2272,(R (R Z6932 u16 16) u80 80),Z2272,Z2272⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z615 u92 92),(R Z4790 u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1486 93),(R Z5435 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z164,Z3866,Z164,Z164⟩,⟨Z981,(R Z4938 u84 84),Z981,Z981⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z317,Z4219,Z317,Z317⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨Z1943,Z6242,Z1943,Z1943⟩,(R u127 Z2828 127)⟩,⟨⟨Z495,Z4533,Z495,Z495⟩,⟨(R u28 Z1310 28),Z5258,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2183,Z6578,Z2183,Z2183⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4820,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5474,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7193 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z193 u84 84),Z4002,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u28 Z1000 28),Z4968,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1814 u103 103),(R Z5762 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4280 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1190,Z5120,Z1190,Z1190⟩,⟨(R u40 Z1986 40),(R (R Z6323 u16 16) u80 80),(R u40 Z1986 40),(R u40 Z1986 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z518,(R Z4592 u103 103),Z518,Z518⟩,⟨(R Z1357 u92 92),(R Z5315 u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2219,Z6690,Z2219,Z2219⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),(R Z4851 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7308,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z267,(R Z4059 u84 84),Z267,Z267⟩,⟨(R u93 Z1083 93),Z5007,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1831 40),Z6003,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2626,Z7491,Z2626,Z2626⟩⟩,⟨⟨Z382,Z4343,Z382,Z382⟩,⟨Z1209,Z5159,Z1209,Z1209⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6365,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z547,Z4737,Z547,Z547⟩,⟨(R Z1407 u92 92),(R Z5352 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2247,Z6799,Z2247,Z2247⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4889,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5608,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z4132,Z291,Z291⟩,⟨Z1132,Z5062,Z1132,Z1132⟩,⟨Z1864,Z6094,Z1864,Z1864⟩,⟨(R u113 Z2719 113),Z7535,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4471,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,Z5209,Z1241,Z1241⟩,⟨Z2150,Z6470,Z2150,Z2150⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z569,Z4762,Z569,Z569⟩,⟨(R u28 Z1425 28),(R Z5383 u84 84),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2286,(R (R Z6944 u16 16) u80 80),Z2286,Z2286⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4794 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5446 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3974,Z172,Z172⟩,⟨(R Z986 u84 84),(R Z4942 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,(R Z5717 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2532 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z322,Z4234,Z322,Z322⟩,⟨Z1169,Z5095,Z1169,Z1169⟩,⟨Z1967,Z6278,Z1967,Z1967⟩,(R u56 Z2844 56)⟩,⟨⟨Z499,Z4553,Z499,Z499⟩,⟨(R u28 Z1322 28),Z5263,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2187,Z6590,Z2187,Z2187⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4829,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5483 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1004 28),Z4974,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u40 Z1819 40),(R Z5817 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2589 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,(R Z4294 u84 84),Z354,Z354⟩,⟨Z1197,Z5131,Z1197,Z1197⟩,⟨Z2003,(R (R Z6331 u16 16) u80 80),Z2003,Z2003⟩,(R u126 Z2978 126)⟩,⟨⟨Z525,Z4603,Z525,Z525⟩,⟨(R u28 Z1362 28),(R (R Z5319 u84 84) u103 103),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2225,(R (R Z6764 u16 16) u80 80),Z2225,Z2225⟩,Z3337⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4859,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u40 Z2446 40),Z7317,(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z276,Z4079,Z276,Z276⟩,⟨Z1101,(R Z5021 u103 103),Z1101,Z1101⟩,⟨(R u40 Z1835 40),Z6034,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7496,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4386,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1213,Z5172,Z1213,Z1213⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6379,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,Z3045⟩,⟨⟨Z555,Z4741,Z555,Z555⟩,⟨(R Z1411 u92 92),(R Z5357 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2253,Z6812,Z2253,Z2253⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z931 u84 84),Z4912,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5618,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z295,Z4152,Z295,Z295⟩,⟨Z1137,Z5066,Z1137,Z1137⟩,⟨(R Z1869 u104 104),Z6118,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2747 56),Z7550,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z465,Z4495,Z465,Z465⟩,⟨(R (R Z1252 u84 84) u120 120),Z5217,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2158,Z6535,Z2158,Z2158⟩,(R u126 Z3202 126)⟩,⟨⟨(R u28 Z579 28),Z4772,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1430 28),(R Z5397 u84 84),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R Z2294 u124 124),Z6950,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z593,Z4779,Z593,Z593⟩,⟨(R u29 Z1470 29),(R Z5423 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2304 45),(R Z6958 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,Z4923,Z941,Z941⟩,⟨Z1734,Z5656,Z1734,Z1734⟩,⟨(R u113 Z2516 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,⟨Z1144,(R Z5077 u84 84),Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2777 126),Z7616,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z477,Z4520,Z477,Z477⟩,⟨(R u93 Z1281 93),Z5238,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,Z6554,Z2174,Z2174⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4804,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),Z5457,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z7088,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3989,Z182,Z182⟩,⟨Z993,Z4953,Z993,Z993⟩,⟨Z1787,(R Z5726 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2553 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,(R Z4258 u84 84),Z332,Z332⟩,⟨Z1178,Z5105,Z1178,Z1178⟩,⟨(R Z1973 u104 104),(R (R Z6299 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u56 Z2853 56)⟩,⟨⟨Z504,(R Z4559 u103 103),Z504,Z504⟩,⟨Z1343,(R Z5286 u103 103),Z1343,Z1343⟩,⟨Z2198,Z6631,Z2198,Z2198⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z741,Z4838,Z741,Z741⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R (R Z7295 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z244,Z4022,Z244,Z244⟩,⟨(R u28 Z1009 28),Z4986,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u40 Z1824 40),(R (R Z5970 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2605 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u40 Z363 40),Z4320,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1202,Z5142,Z1202,Z1202⟩,⟨(R u40 Z2035 40),(R (R Z6342 u16 16) u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u126 Z2991 126)⟩,⟨⟨Z539,(R Z4630 u103 103),Z539,Z539⟩,⟨Z1374,(R Z5331 u84 84),Z1374,Z1374⟩,⟨Z2239,(R (R Z6784 u16 16) u80 80),Z2239,Z2239⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4870,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5566,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7398 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z284,Z4095,Z284,Z284⟩,⟨Z1116,Z5036,Z1116,Z1116⟩,⟨Z1848,Z6055,Z1848,Z1848⟩,⟨(R (R Z2678 u84 84) u124 124),Z7510,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z406,Z4423,Z406,Z406⟩,⟨Z1218,(R Z5195 u84 84),Z1218,Z1218⟩,⟨(R u109 Z2115 109),Z6422,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z561,Z4751,Z561,Z561⟩,⟨(R u28 Z1418 28),(R Z5368 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u60 Z2261 60),Z6903,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z4787 u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1483 29),Z5432,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z158,Z3856,Z158,Z158⟩,⟨Z962,Z4930,Z962,Z962⟩,⟨Z1749,(R Z5681 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,(R Z4192 u84 84),Z314,Z314⟩,⟨Z1148,(R Z5083 u84 84),Z1148,Z1148⟩,⟨(R u40 Z1936 40),Z6210,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2783 u120 120)⟩,⟨⟨Z489,Z4527,Z489,Z489⟩,⟨(R u93 Z1293 93),Z5248,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,(R Z6567 u64 64),Z2178,Z2178⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z689,Z4814,Z689,Z689⟩,⟨(R u29 Z1506 29),(R Z5465 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z7092,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u28 Z997 28),(R Z4958 u103 103),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1811,Z5738,Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,(R Z4270 u84 84),Z347,Z347⟩,⟨Z1184,Z5109,Z1184,Z1184⟩,⟨(R u40 Z1981 40),(R (R Z6314 u16 16) u80 80),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z509,(R Z4589 u103 103),Z509,Z509⟩,⟨(R Z1354 u92 92),Z5298,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2211,Z6647,Z2211,Z2211⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z767,Z4843,Z767,Z767⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z261,Z4030,Z261,Z261⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u40 Z372 40),Z4334,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1206,Z5151,Z1206,Z1206⟩,⟨(R u56 (R u40 Z2040 40) 56),Z6350,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z544,Z4675,Z544,Z544⟩,⟨Z1401,(R Z5340 u84 84),Z1401,Z1401⟩,⟨Z2243,(R (R Z6791 u16 16) u80 80),Z2243,Z2243⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z906,(R Z4878 u103 103),Z906,Z906⟩,⟨(R (R Z1655 u80 80) u92 92),Z5599,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2502 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z288,Z4122,Z288,Z288⟩,⟨Z1124,Z5058,Z1124,Z1124⟩,⟨Z1858,Z6078,Z1858,Z1858⟩,⟨(R u113 Z2708 113),Z7525,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4447,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1229,(R Z5199 u84 84),Z1229,Z1229⟩,⟨Z2133,Z6454,Z2133,Z2133⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z565,Z4755,Z565,Z565⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5376 u84 84),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z2277,(R (R Z6934 u16 16) u80 80),Z2277,Z2277⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z4791 u84 84) u103 103),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1487 93),Z5436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z165,Z3868,Z165,Z165⟩,⟨(R Z983 u84 84),(R Z4939 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,Z5708,Z1759,Z1759⟩,⟨(R u49 Z2529 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z318,(R Z4223 u103 103),Z318,Z318⟩,⟨Z1160,Z5091,Z1160,Z1160⟩,⟨Z1949,Z6246,Z1949,Z1949⟩,(R u127 Z2831 127)⟩,⟨⟨Z496,Z4534,Z496,Z496⟩,⟨Z1315,Z5259,Z1315,Z1315⟩,⟨Z2184,Z6579,Z2184,Z2184⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z696,Z4826,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5476,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z4006,Z194,Z194⟩,⟨Z1001,(R Z4971 u103 103),Z1001,Z1001⟩,⟨Z1815,(R Z5789 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4282 u84 84) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨(R u40 Z1987 40),(R (R Z6326 u16 16) u80 80),(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z519,Z4595,Z519,Z519⟩,⟨Z1358,(R Z5316 u84 84),Z1358,Z1358⟩,⟨Z2222,(R (R Z6716 u16 16) u80 80),Z2222,Z2222⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),Z4852,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5535,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z7310,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z269,Z4064,Z269,Z269⟩,⟨Z1091,(R Z5013 u103 103),Z1091,Z1091⟩,⟨Z1832,Z6006,Z1832,Z1832⟩,⟨Z2628,Z7492,Z2628,Z2628⟩⟩,⟨⟨Z385,Z4351,Z385,Z385⟩,⟨(R u56 Z1210 56),(R Z5165 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u40 Z2045 40),Z6366,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u127 Z3042 127)⟩,⟨⟨Z548,Z4738,Z548,Z548⟩,⟨(R Z1408 u92 92),(R Z5353 u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u60 Z2248 60),Z6800,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,Z4904,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z4134,Z292,Z292⟩,⟨Z1133,Z5063,Z1133,Z1133⟩,⟨(R Z1865 u104 104),Z6106,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2720 113),Z7537,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4487,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5210,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2151,Z6478,Z2151,Z2151⟩,(R u126 Z3195 126)⟩,⟨⟨(R u28 Z573 28),(R Z4768 u84 84),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5385 u84 84),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R Z2289 u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4799,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5448,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z7082,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3978,Z174,Z174⟩,⟨Z988,(R (R Z4944 u84 84) u103 103),Z988,Z988⟩,⟨Z1763,Z5718,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z323,Z4235,Z323,Z323⟩,⟨Z1170,Z5096,Z1170,Z1170⟩,⟨Z1968,Z6286,Z1968,Z1968⟩,(R u56 (R u40 Z2846 40) 56)⟩,⟨⟨Z500,Z4555,Z500,Z500⟩,⟨(R u28 Z1323 28),(R Z5269 u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2188,Z6591,Z2188,Z2188⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R Z4830 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5488,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7205,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4014,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1005,Z4979,Z1005,Z1005⟩,⟨Z1820,(R Z5823 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,(R Z4296 u84 84),Z356,Z356⟩,⟨Z1198,Z5133,Z1198,Z1198⟩,⟨(R u40 Z2031 40),(R (R Z6334 u16 16) u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u126 Z2979 126)⟩,⟨⟨Z530,(R Z4621 u103 103),Z530,Z530⟩,⟨(R u28 Z1363 28),(R Z5322 u84 84),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2235,(R (R Z6779 u16 16) u80 80),Z2235,Z2235⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4860 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5553,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7318,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z277,Z4084,Z277,Z277⟩,⟨Z1107,Z5022,Z1107,Z1107⟩,⟨(R u40 Z1836 40),(R (R Z6042 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u60 Z2648 60),Z7497,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4390 u103 103),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u56 Z1214 56),Z5173,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6386,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z556,Z4742,Z556,Z556⟩,⟨Z1412,(R Z5358 u84 84),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6823,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z932 u84 84),(R Z4913 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z296,Z4156,Z296,Z296⟩,⟨Z1139,Z5068,Z1139,Z1139⟩,⟨(R Z1870 u104 104),Z6122,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2750 56),(R Z7551 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z466,Z4515,Z466,Z466⟩,⟨(R (R Z1253 u84 84) u120 120),Z5224,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2159,Z6542,Z2159,Z2159⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z580,Z4773,Z580,Z580⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5398 u84 84),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u45 Z2297 45),Z6952,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z595,(R Z4784 u84 84),Z595,Z595⟩,⟨(R u29 Z1472 29),Z5424,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2305 45),Z7039,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z957,Z4924,Z957,Z957⟩,⟨Z1735,Z5657,Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z4167,Z308,Z308⟩,⟨Z1145,(R Z5079 u84 84),Z1145,Z1145⟩,⟨(R Z1920 u103 103),Z6154,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2778 126),Z7667,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z478,(R Z4522 u103 103),Z478,Z478⟩,⟨(R u93 Z1286 93),(R Z5239 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,Z6559,Z2175,Z2175⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4805 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z7089,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3990,Z185,Z185⟩,⟨(R u28 Z994 28),Z4954,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1788,(R Z5727 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2554 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,(R Z4260 u84 84),Z334,Z334⟩,⟨Z1179,Z5106,Z1179,Z1179⟩,⟨(R Z1974 u104 104),(R (R Z6302 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u56 (R u40 Z2856 40) 56)⟩,⟨⟨Z505,(R Z4560 u103 103),Z505,Z505⟩,⟨Z1350,(R Z5287 u103 103),Z1350,Z1350⟩,⟨Z2199,Z6638,Z2199,Z2199⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),Z4840,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5524 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z4023,Z247,Z247⟩,⟨Z1042,Z4991,Z1042,Z1042⟩,⟨(R u40 Z1825 40),Z5974,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2612 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨Z1203,Z5143,Z1203,Z1203⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z6343 u16 16) u80 80),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z2992⟩,⟨⟨Z541,(R Z4631 u103 103),Z541,Z541⟩,⟨Z1375,(R (R Z5332 u84 84) u103 103),Z1375,Z1375⟩,⟨Z2240,(R (R Z6786 u16 16) u80 80),Z2240,Z2240⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4871,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z285,Z4099,Z285,Z285⟩,⟨Z1117,Z5037,Z1117,Z1117⟩,⟨Z1852,Z6062,Z1852,Z1852⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7511 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4427,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1219 56),(R Z5196 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2116 109),Z6423,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z562,(R Z4752 u84 84),Z562,Z562⟩,⟨(R u28 Z1419 28),(R Z5373 u84 84),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u60 Z2262 60),Z6918,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z613 u80 80),(R Z4788 u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z162,Z3860,Z162,Z162⟩,⟨Z979,Z4932,Z979,Z979⟩,⟨Z1751,(R Z5682 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2525 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z315,Z4203,Z315,Z315⟩,⟨Z1154,Z5088,Z1154,Z1154⟩,⟨(R u40 Z1937 40),Z6218,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2787⟩,⟨⟨Z491,Z4529,Z491,Z491⟩,⟨Z1304,(R Z5250 u103 103),Z1304,Z1304⟩,⟨Z2180,Z6574,Z2180,Z2180⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z692 u16 16),Z4815,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3998,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u28 Z998 28),Z4961,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R Z1812 u103 103),(R Z5753 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4271 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1186,Z5110,Z1186,Z1186⟩,⟨(R u40 Z1983 40),(R (R Z6315 u16 16) u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z510,(R Z4590 u103 103),Z510,Z510⟩,⟨(R Z1355 u92 92),(R Z5313 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2212,(R Z6651 u64 64),Z2212,Z2212⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z768,Z4844,Z768,Z768⟩,⟨(R u29 Z1565 29),Z5532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z262,Z4031,Z262,Z262⟩,⟨(R u93 Z1077 93),(R Z5004 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1829 40),Z5994,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4336,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1207,(R Z5157 u103 103),Z1207,Z1207⟩,⟨(R u40 Z2041 40),Z6354,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z3025 u63 63)⟩,⟨⟨Z545,Z4734,Z545,Z545⟩,⟨Z1404,(R Z5341 u84 84),Z1404,Z1404⟩,⟨(R u60 Z2245 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z907,Z4883,Z907,Z907⟩,⟨(R Z1656 u80 80),(R Z5600 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z4123,Z289,Z289⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨Z1859,Z6086,Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7532,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,Z4451,Z429,Z429⟩,⟨Z1230,(R Z5201 u84 84),Z1230,Z1230⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5377 u84 84),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨Z2281,(R (R Z6937 u16 16) u80 80),Z2281,Z2281⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z617 u80 80) u92 92),(R Z4792 u84 84),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z166,Z3875,Z166,Z166⟩,⟨(R Z984 u84 84),(R Z4940 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,(R Z5709 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z320,(R Z4224 u103 103),Z320,Z320⟩,⟨Z1165,Z5093,Z1165,Z1165⟩,⟨Z1956,Z6258,Z1956,Z1956⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z497,Z4535,Z497,Z497⟩,⟨Z1316,(R Z5260 u103 103),Z1316,Z1316⟩,⟨Z2185,Z6586,Z2185,Z2185⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z714,Z4827,Z714,Z714⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5481 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2360 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1002,Z4972,Z1002,Z1002⟩,⟨(R Z1817 u103 103),(R Z5790 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4283 u84 84) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1195,Z5127,Z1195,Z1195⟩,⟨Z1990,(R (R Z6327 u16 16) u80 80),Z1990,Z1990⟩,Z2946⟩,⟨⟨Z522,Z4596,Z522,Z522⟩,⟨(R Z1359 u92 92),(R Z5317 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2223,Z6729,Z2223,Z2223⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),Z4853,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5536,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7311,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z270,Z4071,Z270,Z270⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1833,Z6014,Z1833,Z1833⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7494,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z391,Z4382,Z391,Z391⟩,⟨(R u56 Z1211 56),(R Z5166 u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z6367,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,(R u127 Z3043 127)⟩,⟨⟨Z550,Z4739,Z550,Z550⟩,⟨(R Z1409 u92 92),(R Z5354 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2249,Z6806,Z2249,Z2249⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z928,Z4907,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z293,Z4136,Z293,Z293⟩,⟨Z1134,Z5064,Z1134,Z1134⟩,⟨(R Z1866 u104 104),(R (R Z6110 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2731 u125 125),Z7546,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z455,Z4491,Z455,Z455⟩,⟨(R (R Z1250 u84 84) u120 120),Z5211,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2156,Z6486,Z2156,Z2156⟩,(R u126 Z3198 126)⟩,⟨⟨Z574,Z4769,Z574,Z574⟩,⟨(R u60 (R u28 Z1428 28) 60),(R (R Z5391 u84 84) u103 103),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R Z2291 u124 124),Z6946,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4800,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z7083,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3982,Z176,Z176⟩,⟨Z990,(R Z4945 u84 84),Z990,Z990⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,(R Z4253 u84 84),Z328,Z328⟩,⟨Z1172,Z5097,Z1172,Z1172⟩,⟨Z1969,(R (R Z6294 u16 16) u80 80),Z1969,Z1969⟩,(R u56 Z2847 56)⟩,⟨⟨Z501,Z4556,Z501,Z501⟩,⟨Z1327,Z5272,Z1327,Z1327⟩,⟨Z2189,Z6595,Z2189,Z2189⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),Z4831,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5513 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z7206,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1006 28),Z4980,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4313,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨(R u40 Z2032 40),(R (R Z6335 u16 16) u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2982⟩,⟨⟨Z531,(R Z4623 u103 103),Z531,Z531⟩,⟨(R u28 Z1365 28),(R Z5328 u84 84),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2236,(R (R Z6780 u16 16) u80 80),Z2236,Z2236⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4862,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5559 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7336,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z281,(R Z4090 u103 103),Z281,Z281⟩,⟨Z1108,(R Z5029 u103 103),Z1108,Z1108⟩,⟨(R u40 Z1837 40),(R (R Z6043 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7503,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z4392 u103 103),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1215,Z5178,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z6402,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3054 60)⟩,⟨⟨Z557,(R Z4743 u103 103),Z557,Z557⟩,⟨(R u28 Z1414 28),(R Z5364 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2255,Z6863,Z2255,Z2255⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),Z4915,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z297,(R Z4158 u103 103),Z297,Z297⟩,⟨Z1140,(R Z5073 u84 84),Z1140,Z1140⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u126 Z2768 126),Z7571,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z471,Z4516,Z471,Z471⟩,⟨Z1254,(R Z5227 u103 103),Z1254,Z1254⟩,⟨Z2165,Z6543,Z2165,Z2165⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u28 Z581 28),Z4775,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5403 u84 84),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u45 Z2298 45),Z6953,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24872 ok24872)
