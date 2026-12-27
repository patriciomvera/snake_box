import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s15454 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1212436) (lf 155655) (lf 155655)) (lf 1466419) (lf 8389238829) (lf 7084369463003828371480)) (node (lf 42333143965709) (lf 35737953542185) (lf 3195173) (lf 1134992876326617116)) (node (lf 118208171532423) (lf 4228309039) (lf 3506559) (lf 98967589650476)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 117660831105096) (lf 9298023804341949300790))) (node (node (node (lf 1409359877) (lf 1507384) (lf 1409359877) (lf 1409359877)) (lf 103916265447573) (lf 974935) (lf 86871887822876)) (node (lf 10671480967) (lf 101717107875993) (lf 3391797) (lf 810734800788160542)) (node (lf 119309428007049) (lf 1441187619047702584) (lf 783715955829489692) (lf 963864884029259820)) (node (lf 31338833158153) (lf 1827027) (lf 774706000279355408) (lf 963875879816708160))) (node (node (node (lf 2617319431) (lf 134154915053656) (lf 2617319431) (lf 2617319431)) (lf 30239992635415) (lf 2072701) (lf 774704904257503260)) (node (lf 29139004497941) (lf 1564861) (lf 3547567) (lf 10603986974)) (node (lf 1288081174635470870) (lf 1468213065706651654) (lf 819747502097350696) (lf 7896071250339426730030)) (node (lf 11745452171) (lf 778327) (lf 12214255632) (lf 90169080578056))) (node (node (lf 40133852274697) (lf 9076653869361651925158) (lf 3162391) (lf 100066027552796)) (node (lf 47832447049751) (lf 8389107757) (lf 3244399) (lf 92365419773992)) (node (lf 29140078370853) (lf 1630351) (lf 1135014320024813612) (lf 105565196386356)) (node (lf 11745452199) (lf 1990887) (lf 6420169582758764707864) (lf 7969660049559096819724)))) (node (node (node (node (lf 1335429) (lf 101166076067876) (lf 1335429) (lf 1335429)) (lf 12282405043) (lf 2998318) (lf 105563317338136)) (node (lf 95118293049477) (lf 3825639465) (lf 3162407) (lf 756691605259616286)) (node (lf 1253401) (lf 516143) (lf 107213926793232) (lf 7084369473998944649260)) (node (lf 6715398561535624495238) (lf 6510288983) (lf 6443073603) (lf 12214599734))) (node (node (node (lf 4630683653) (lf 118760544075846) (lf 4630683653) (lf 4630683653)) (lf 103915996881045) (lf 135805189939383) (lf 6346436651858344083484)) (node (lf 9346855575561) (lf 106115288604825) (lf 3424567) (lf 819742000042917918)) (node (lf 972878684850651272) (lf 12953575609) (lf 89620667269148) (lf 138550008840236)) (node (lf 10920724715757726105608) (lf 6510321741) (lf 86867861291024) (lf 14362001484))) (node (node (lf 9597689991) (lf 93696104730989123407855654) (lf 16980345020) (lf 783712102170083356)) (node (lf 99516339626131) (lf 1564843) (lf 3375457) (lf 6641602578033813061672)) (node (lf 122058542669974) (lf 1035945575395639430) (lf 963877533915988008) (lf 95663954657326)) (node (lf 3020201997) (lf 14967038111) (lf 12885426192) (lf 108860778528776))) (node (node (lf 756688309476966532) (lf 9076653868811560468630) (lf 3375389) (lf 105563585773596)) (node (lf 84023517546408279848181766) (lf 16980123837) (lf 3449251) (lf 138549740404776)) (node (lf 99517413531813) (lf 16309215443) (lf 98966986031156) (lf 98962489540660)) (node (lf 855780147877691534) (lf 1990851) (lf 9297870665461944008728) (lf 1146892)))) (node (node (node (node (lf 1335431) (lf 101166210285606) (lf 1335431) (lf 1335431)) (lf 64324987297813) (lf 8389566517) (lf 963853888912982040)) (node (lf 94568470126730) (lf 4362543129) (lf 3326251) (lf 774706003769131038)) (node (lf 48932092846101) (lf 12953575583) (lf 138551552344080) (lf 819749696624312364)) (node (lf 8486322024707295297670) (lf 5973286937) (lf 16913031292) (lf 12885491776))) (node (node (node (lf 10000375941) (lf 1998964) (lf 10000375941) (lf 10000375941)) (lf 9002857885867424759956) (lf 135805122822326) (lf 92369446043676)) (node (lf 149534722326536) (lf 833265998702641304) (lf 3506491) (lf 864777996316704798)) (node (lf 1279072875734867980) (lf 1614019) (lf 107212853477404) (lf 810743595539005486)) (node (lf 12416524453) (lf 6241755165) (lf 810742494416699408) (lf 14362083414))) (node (node (lf 10134610055) (lf 93696104730988573316399126) (lf 3514795) (lf 9297942725255005323292)) (node (lf 99516339626117) (lf 4362575925) (lf 3514795) (lf 7895990182247599030312)) (node (lf 319523) (lf 4899528713) (lf 810742501865848876) (lf 1135002771931103278)) (node (lf 12684992677) (lf 193520556818524) (lf 6443040784) (lf 90169080578056))) (node (node (lf 92369178402948) (lf 31339772813337) (lf 3490077) (lf 10469572636)) (node (lf 100615985504407) (lf 12684992669) (lf 3391869) (lf 783720898263105580)) (node (lf 6641602578041397330052) (lf 65426780905495) (lf 1135007172595253302) (lf 1135006070465986612)) (node (lf 12953444521) (lf 16443547813) (lf 774702705234247704) (lf 134149814779916)))) (node (node (node (node (lf 1597579) (lf 108863999754296) (lf 1597579) (lf 1597579)) (lf 93091568025198314593222676) (lf 138554908754100) (lf 1134990677303361560)) (node (lf 25839664226311) (lf 101717107974313) (lf 3359023) (lf 783713203023888414)) (node (lf 101715094462601) (lf 864796144030826654) (lf 756694358065217564) (lf 864785692898099244)) (node (lf 2751782949) (lf 778333) (lf 774704900767711248) (lf 1135012667535753280))) (node (node (node (lf 13221666949) (lf 135251071254566) (lf 13221666949) (lf 13221666949)) (lf 1499191) (lf 7986913337) (lf 6715389547731715719196)) (node (lf 12013723795) (lf 499755) (lf 3440961) (lf 963857187447865374)) (node (lf 120958896808076) (lf 15302435010) (lf 774711505823563816) (lf 100067235512366)) (node (lf 10994466657705893576714) (lf 1826911) (lf 11677319184) (lf 76974940848136))) (node (node (lf 13355901063) (lf 135802102669479) (lf 3408145) (lf 98966515908636)) (node (lf 810733705035423876) (lf 4094074925) (lf 3211625) (lf 9297969753449839362088)) (node (lf 1368227) (lf 1925323) (lf 107213927055404) (lf 9298122879135705120814)) (node (lf 1433647) (lf 1892581) (lf 14362001424) (lf 108860778528776))) (node (node (lf 11476787339) (lf 4362543159) (lf 3473695) (lf 117658213859356)) (node (lf 118209782161559) (lf 4362592311) (lf 3359103) (lf 9297942734051098345516)) (node (lf 1368103) (lf 119311441649815) (lf 105564055797824) (lf 1135006070466150452)) (node (lf 1417385) (lf 15503777959) (lf 6715425574329711493144) (lf 1163278))))) (node (node (node (node (node (lf 1106053) (lf 1228822) (lf 1106053) (lf 1106053)) (lf 3691421747) (lf 24428642348) (lf 819738701508034584)) (node (lf 42334217707533) (lf 35737953542169) (lf 3227941) (lf 6715371534432717832222)) (node (lf 118209782210711) (lf 4228309023) (lf 3539327) (lf 7896017206044386557996)) (node (lf 100616656707719) (lf 9076798002144061472918) (lf 1335372) (lf 100062001168438))) (node (node (node (lf 2483101701) (lf 108864805060676) (lf 2483101701) (lf 2483101701)) (lf 134702859493557) (lf 974903) (lf 7895918118056491204636)) (node (lf 11745222791) (lf 106115288703145) (lf 3424565) (lf 7084369466302363254814)) (node (lf 828746454143238280) (lf 175926223028284) (lf 878297595318222876) (lf 94564443062316)) (node (lf 3825541157) (lf 1728715) (lf 864777994168942608) (lf 1135012667535917120))) (node (node (lf 4764803079) (lf 65424633258023) (lf 1711436585662906428) (lf 9297933718055750565916)) (node (lf 83417800140907063963435012) (lf 1548467) (lf 3162439) (lf 138549069316126)) (node (lf 1288081174635470862) (lf 1468220762288046086) (lf 878301994170105896) (lf 864786792409727022)) (node (lf 1417261) (lf 6376054815) (lf 100062001020944) (lf 91268592222216))) (node (node (lf 40134926016521) (lf 9076653869361651925142) (lf 3211543) (lf 7896026204447548293148)) (node (lf 84023517438318590189256710) (lf 8389107741) (lf 3285391) (lf 11274911784)) (node (lf 10773096719422698307588) (lf 13624729743) (lf 864786796906020910) (lf 7896071253637961613364)) (node (lf 11745452175) (lf 1892547) (lf 702645111196188696) (lf 90169349013516)))) (node (node (node (node (lf 1597573) (lf 134151425392676) (lf 1597573) (lf 1597573)) (lf 12148170899) (lf 16577896691) (lf 864774697781821464)) (node (lf 774704907278172292) (lf 3825639449) (lf 3227943) (lf 7084324430306089467934)) (node (lf 13745439023113) (lf 516127) (lf 107214061027344) (lf 819749695013699628)) (node (lf 8486322024707362447522) (lf 5973401625) (lf 138549404860492) (lf 138550679928886))) (node (node (node (lf 9463472261) (lf 134153707094086) (lf 9463472261) (lf 9463472261)) (lf 134702859460773) (lf 135805928259798) (lf 6641584557038233780252)) (node (lf 1224988445433233416) (lf 7084382990303170461848) (lf 3277113) (lf 864777994974527518)) (node (lf 1286173) (lf 12953559225) (lf 107212853313564) (lf 963864884700430380)) (node (lf 92919941079177) (lf 8389402717) (lf 1134993975837704208) (lf 786508))) (node (node (lf 10134560903) (lf 93696104730989123407855638) (lf 139104597278908) (lf 95667980976156)) (node (lf 86321931657349) (lf 1466539) (lf 3408225) (lf 6715389554328785485864)) (node (lf 122058542669966) (lf 4899528773) (lf 92369916264488) (lf 11677564974)) (node (lf 11068316684945203691532) (lf 1826975) (lf 105559559241744) (lf 118756383326216))) (node (node (lf 83572078723204) (lf 1515577) (lf 3391773) (lf 7896071240443822080028)) (node (lf 87421443301523) (lf 12685058221) (lf 3187075) (lf 963862685677174824)) (node (lf 99517145063557) (lf 14430134419) (lf 13087719478) (lf 12080218164)) (node (lf 11745468585) (lf 1990819) (lf 7895963151853741735960) (lf 6125057699778824273932)))) (node (node (node (node (lf 1597575) (lf 135251071254566) (lf 1597575) (lf 1597575)) (lf 93089501971846011145191444) (lf 139104664576181) (lf 83569326784536)) (node (lf 94568470126724) (lf 3825541145) (lf 3375405) (lf 9297933719155262193694)) (node (lf 48932092846089) (lf 12819292335) (lf 774708756306296856) (lf 9297978762848117375020)) (node (lf 1384489) (lf 1777878) (lf 10200743952) (lf 12885524544))) (node (node (node (lf 11074117765) (lf 2015350) (lf 11074117765) (lf 11074117765)) (lf 9002839869819446395028) (lf 1112522164304265398) (lf 7895963154052764991516)) (node (lf 1543675923) (lf 864792845495894168) (lf 3350935) (lf 9298023791147809767454)) (node (lf 103364630315148) (lf 1630403) (lf 756694358199435294) (lf 98967723868206)) (node (lf 12416524425) (lf 8389369885) (lf 864785690750451728) (lf 138552827412566))) (node (node (lf 11208351879) (lf 101717107957911) (lf 3547567) (lf 6715425576528734748700)) (node (lf 6641530511650192507012) (lf 4362575917) (lf 3539297) (lf 783718700582027304)) (node (lf 352291) (lf 5973286981) (lf 819749701120606252) (lf 11677728814)) (node (lf 11611185293) (lf 193520556818520) (lf 622608) (lf 91268592222216))) (node (node (lf 2885787659) (lf 3825655861) (lf 3359007) (lf 10469605404)) (node (lf 118208171548823) (lf 16980091053) (lf 3416479) (lf 95669054717996)) (node (lf 8412526040113757855906) (lf 119311441748167) (lf 105564055633984) (lf 12080382004)) (node (lf 1433769) (lf 15369543845) (lf 783709903146827800) (lf 90169483231246)))) (node (node (node (node (lf 1597587) (lf 118759604551736) (lf 1597587) (lf 1597587)) (lf 101716973740197) (lf 134706416615604) (lf 6346391615862070296604)) (node (lf 25840603766799) (lf 101717107974297) (lf 3408175) (lf 7084360459103108497438)) (node (lf 119307280507017) (lf 1581121) (lf 878294296783290396) (lf 9298023798844391161900)) (node (lf 31338833174537) (lf 1827037) (lf 810733698323546128) (lf 117660629778496))) (node (node (node (lf 13221798021) (lf 9076770962947600744504) (lf 13221798021) (lf 13221798021)) (lf 31339772796967) (lf 7986683961) (lf 774704902915325980)) (node (lf 14161207443) (lf 516147) (lf 3473729) (lf 86867861667870)) (node (lf 990895282651824268) (lf 13222035588) (lf 878296496611885096) (lf 7896026214343152943150)) (node (lf 11745468587) (lf 6510338135) (lf 95663954444304) (lf 78074452492296))) (node (node (lf 13356032135) (lf 135801968418983) (lf 3457297) (lf 7896017197248293535772)) (node (lf 1237015) (lf 4094074909) (lf 3178861) (lf 819747497601056808)) (node (lf 1400995) (lf 1663115) (lf 963864889196724268) (lf 1135002771931267118)) (node (lf 3154468903) (lf 1990885) (lf 786448) (lf 78074720927756))) (node (node (lf 909820592747806859) (lf 31339772715033) (lf 3490079) (lf 10469769244)) (node (lf 100615985488019) (lf 4362592303) (lf 3383707) (lf 6715425585324827770924)) (node (lf 30239724216359) (lf 135804116066455) (lf 105559559266368) (lf 864791188845625398)) (node (lf 1581229) (lf 598057) (lf 7084360455804573614104) (lf 9076626824669780443150))))) (node (node (node (node (node (lf 1138821) (lf 7969822184643240591382) (lf 1138821) (lf 1138821)) (lf 3691405331) (lf 24428249132) (lf 9297978751853001097240)) (node (lf 42334217805837) (lf 4362543157) (lf 3260709) (lf 7084306415907579953182)) (node (lf 7895918115861830975622) (lf 516151) (lf 107212852920336) (lf 810742497369554988)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 117658683621452) (lf 963870381587398710))) (node (node (node (lf 2483134469) (lf 118760409858116) (lf 2483134469) (lf 2483134469)) (lf 134702591025317) (lf 7986667575) (lf 711654509474201628)) (node (lf 11745353871) (lf 106115288703129) (lf 3359031) (lf 819741998432305182)) (node (lf 972861642219094152) (lf 175926223028280) (lf 819744752848519196) (lf 1135001672419475500)) (node (lf 2751766537) (lf 122060556353738) (lf 86866519113744) (lf 622664))) (node (node (lf 4764917767) (lf 65424633159703) (lf 16980541628) (lf 6641611578635998052380)) (node (lf 86321931657363) (lf 1548459) (lf 3260743) (lf 963857188119035934)) (node (lf 104464276177038) (lf 15503909063) (lf 864783498371137576) (lf 9298023799943902789678)) (node (lf 24741897609229) (lf 778271) (lf 1135007169977434128) (lf 101164197019656))) (node (node (lf 79791760605869319544422404) (lf 9076626847213796245654) (lf 3277079) (lf 819740900531290140)) (node (lf 84023517546408279848181778) (lf 12953559221) (lf 3482023) (lf 92365419806760)) (node (lf 10773132748219717271556) (lf 14966907023) (lf 95668450983982) (lf 864790090944610356)) (node (lf 12819226791) (lf 1892515) (lf 86871619387416) (lf 91268860657676)))) (node (node (node (node (lf 1138823) (lf 135250937036836) (lf 1138823) (lf 1138823)) (lf 12282388627) (lf 16443662547) (lf 10201137176)) (node (lf 85771370446980) (lf 35737953443865) (lf 3260711) (lf 94568603549726)) (node (lf 31337759285257) (lf 12953575607) (lf 107214597963792) (lf 100067101294636)) (node (lf 8486285992611741450374) (lf 6510288969) (lf 1335392) (lf 963870382258569270))) (node (node (node (lf 10000343173) (lf 1622086) (lf 10000343173) (lf 10000343173)) (lf 6936804533563976614036) (lf 135805928259766) (lf 6715371533333206204444)) (node (lf 149534722342924) (lf 864792845495992488) (lf 3359035) (lf 105563719991326)) (node (lf 1279055281468375052) (lf 106115624304824) (lf 89620667432988) (lf 1135001672419639340)) (node (lf 12416524455) (lf 6510321693) (lf 819747494782369808) (lf 16912449612))) (node (node (lf 11208302727) (lf 93696104703966975552176150) (lf 210014640521278) (lf 7895990175650529263644)) (node (lf 99516339658901) (lf 104466222563498) (lf 3473761) (lf 7084324435803647606824)) (node (lf 999903581552427150) (lf 40136939708425) (lf 1134999476013858856) (lf 963865983540887598)) (node (lf 11611234469) (lf 1585320401457348696) (lf 1135012667535654928) (lf 135249057988616))) (node (node (lf 92368171745412) (lf 35737953558581) (lf 3440925) (lf 864776896805077020)) (node (lf 118207768879251) (lf 12685058205) (lf 3219847) (lf 9298122875837170237480)) (node (lf 99517413499013) (lf 1089988771729391762) (lf 963877534855512118) (lf 963869282075770932)) (node (lf 12953444525) (lf 8929278100447367282850) (lf 756688306724732952) (lf 6789140486433576091660)))) (node (node (node (node (lf 1204363) (lf 1359910) (lf 1204363) (lf 1204363)) (lf 93091568025198314593337380) (lf 139104664461493) (lf 117657945423896)) (node (lf 1171471) (lf 94298575369917379513745432) (lf 3391789) (lf 95668115193886)) (node (lf 10330428896601853558792) (lf 12819292319) (lf 89620398833688) (lf 105564659515436)) (node (lf 31338833174565) (lf 14564376728) (lf 83569326358544) (lf 963875879145537600))) (node (node (node (lf 13221601413) (lf 9002839860469435924516) (lf 13221601413) (lf 13221601413)) (lf 9002857884217955877012) (lf 974965) (lf 756690505747988508)) (node (lf 3422740499) (lf 516157) (lf 3375425) (lf 86867861635102)) (node (lf 120956816359564) (lf 1663171) (lf 774708756708950046) (lf 7896017207143898185774)) (node (lf 1400875) (lf 16980353181) (lf 11543085072) (lf 16912449632))) (node (node (lf 13355835527) (lf 105015777091751) (lf 3293449) (lf 810733699665920028)) (node (lf 810733705035423890) (lf 4362575901) (lf 3162467) (lf 810740297004122152)) (node (lf 417827) (lf 4899512329) (lf 864785697394393132) (lf 138550143057966)) (node (lf 12684992653) (lf 193520556802136) (lf 6443073552) (lf 7969822176946659196936))) (node (node (lf 9597722763) (lf 35737953558569) (lf 3408159) (lf 963856087936237596)) (node (lf 100615582834823) (lf 16980091037) (lf 3506557) (lf 7895990184446622285868)) (node (lf 8412490009117514285188) (lf 122610110881991) (lf 12886237248) (lf 138550545711156)) (node (lf 1581231) (lf 16577781959) (lf 95667712540696) (lf 91268994875406)))) (node (node (node (node (lf 7158066364012550996100) (lf 134152767569976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702322573477) (lf 138554908639412) (lf 6641539521041959993372)) (node (lf 10671480971) (lf 106115288719529) (lf 3457327) (lf 98966650126366)) (node (lf 101715094446217) (lf 1441187619047702584) (lf 774708756574732316) (lf 94564443029548)) (node (lf 3825541159) (lf 1810643) (lf 10469212176) (lf 12885688384))) (node (node (node (lf 7231862348606289805445) (lf 134152767569976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 65424767508519) (lf 958521) (lf 94568469331996)) (node (lf 945853788350218387) (lf 417835) (lf 3506497) (lf 1134993975838081054)) (node (lf 1302559) (lf 125357547602052) (lf 783718705078321192) (lf 819750796135940142)) (node (lf 11611234443) (lf 794719) (lf 12080021520) (lf 81372987424776))) (node (node (lf 1122313) (lf 105015642742935) (lf 3522833) (lf 810733701276532764)) (node (lf 30238650343447) (lf 8389107765) (lf 3244397) (lf 105564391079976)) (node (lf 1466531) (lf 5167947789) (lf 94568939520044) (lf 7084369478396991160372)) (node (lf 3154436111) (lf 1876163) (lf 16912449552) (lf 6789041407241773760524))) (node (node (lf 1155085) (lf 3825655849) (lf 3522847) (lf 138548935098396)) (node (lf 118208171532435) (lf 4362592287) (lf 3408255) (lf 7084360466799689891884)) (node (lf 10846928731713944436742) (lf 8191327264458147414166) (lf 107215269396544) (lf 105565330604086)) (node (lf 1581225) (lf 24159780904) (lf 98966247473176) (lf 101165002326036))))) (node (node (node (node (node (lf 1204357) (lf 91270471270436) (lf 1204357) (lf 1204357)) (lf 7717969971) (lf 200119438377004) (lf 864774696439644184)) (node (lf 95118293049483) (lf 31339638497305) (lf 3309861) (lf 92369580261406)) (node (lf 7896026202252887867526) (lf 4228243487) (lf 107213658325008) (lf 9297969755648862617644)) (node (lf 100617059360903) (lf 1777753) (lf 10939531340) (lf 100062001201206))) (node (node (node (lf 2483200005) (lf 1605700) (lf 2483200005) (lf 2483200005)) (lf 134702591025301) (lf 7986667575) (lf 9297870667660967264284)) (node (lf 783713206178758790) (lf 101716973658265) (lf 3408183) (lf 7896026205547059920926)) (node (lf 972878684850667656) (lf 175926223011896) (lf 864780749122306076) (lf 11543511084)) (node (lf 3825541129) (lf 1810525) (lf 10603446288) (lf 786504))) (node (node (lf 4765048839) (lf 93694038668630720082395158) (lf 139104597278908) (lf 7084333436405832597532)) (node (lf 99516071190675) (lf 1564851) (lf 3318163) (lf 1134993975838244894)) (node (lf 122056462221454) (lf 14430036103) (lf 92369916100648) (lf 11677532206)) (node (lf 4094009381) (lf 1827031) (lf 105558217064464) (lf 107761266884616))) (node (node (lf 92919001325701) (lf 9076653869361651826838) (lf 3424537) (lf 864776895462899740)) (node (lf 84023517546404981246148614) (lf 12953559197) (lf 3252619) (lf 11275075624)) (node (lf 10773132750418740527108) (lf 122059348295822) (lf 13087703092) (lf 9298023803242437673012)) (node (lf 96218744414351) (lf 1925283) (lf 711652310450946072) (lf 101164465455116)))) (node (node (node (node (lf 1204359) (lf 1343524) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 2007157) (lf 10201169944)) (node (lf 94567463469188) (lf 4362543145) (lf 3457321) (lf 7895981169550786134046)) (node (lf 48929945329673) (lf 12953575599) (lf 1335312) (lf 7896026213243641315372)) (node (lf 8486322021408760414342) (lf 6510288921) (lf 1597536) (lf 1135007169977778230))) (node (node (node (lf 11074084997) (lf 1769560) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759972) (lf 135805928128694) (lf 7084306414808068325404)) (node (lf 149534722342920) (lf 864792845495992472) (lf 3391803) (lf 7896071241543333707806)) (node (lf 1279072875734867988) (lf 581699) (lf 85768349966364) (lf 7084360467899201519662)) (node (lf 11342766217) (lf 8389369933) (lf 92365419511824) (lf 117654187327564))) (node (node (lf 13355786375) (lf 93696104730989123407757334) (lf 3187075) (lf 783712103512260636)) (node (lf 99516071190661) (lf 1548349) (lf 3490145) (lf 774711501327269928)) (node (lf 303139) (lf 5973286983) (lf 783720904101576748) (lf 95663954690094)) (node (lf 11611234445) (lf 1585320401457348696) (lf 589840) (lf 1114120))) (node (node (lf 92369178402950) (lf 31339772813353) (lf 3473693) (lf 9298023790048298139676)) (node (lf 87421443301511) (lf 16980091061) (lf 3375485) (lf 1134999473396383784)) (node (lf 125906229502117) (lf 1761367) (lf 100066497658934) (lf 98962489573428)) (node (lf 1433773) (lf 16443547845) (lf 7895981166252251250712) (lf 101164465455116)))) (node (node (node (node (lf 1335435) (lf 107764488110136) (lf 1335435) (lf 1335435)) (lf 93091568025198314593337364) (lf 138554908754148) (lf 10201333784)) (node (lf 17043571204103) (lf 106115288719541) (lf 3457325) (lf 7895990176750040891422)) (node (lf 101715094462613) (lf 12819226783) (lf 878288799225069596) (lf 7896071249239915102252)) (node (lf 22542605918217) (lf 1777816) (lf 711654505045000208) (lf 105559559340096))) (node (node (node (lf 11074183301) (lf 7969822193439333613606) (lf 11074183301) (lf 11074183301)) (lf 9002857885867424645268) (lf 7986913369) (lf 6420241642551826022428)) (node (lf 10134659219) (lf 499763) (lf 3408193) (lf 10603823134)) (node (lf 120958896808084) (lf 1728707) (lf 10940039198) (lf 810743596881182766)) (node (lf 3154485291) (lf 16913244316) (lf 94564442800144) (lf 1135024762163822678))) (node (node (lf 11208417415) (lf 101717107859607) (lf 3375377) (lf 810733699934355484)) (node (lf 810731505810817156) (lf 8389140541) (lf 3195235) (lf 810740298346299432)) (node (lf 1351843) (lf 5973286921) (lf 94568939356204) (lf 963865984212058158)) (node (lf 846771849111306380) (lf 194621209067554) (lf 138546787221520) (lf 107761266884616))) (node (node (lf 13624254603) (lf 35737953558553) (lf 3440927) (lf 85768350040092)) (node (lf 118207768879239) (lf 1564735) (lf 3539325) (lf 783720899605282860)) (node (lf 8412526037914533249156) (lf 135804250415303) (lf 13087801408) (lf 963869282746941492)) (node (lf 12953428137) (lf 16577781927) (lf 783709904489005080) (lf 101164599672846)))) (node (node (node (node (lf 872488965) (lf 135252279214136) (lf 872488965) (lf 872488965)) (lf 103916265447589) (lf 2023543) (lf 7084261378811794538524)) (node (lf 11745222795) (lf 106115288719513) (lf 3375413) (lf 7896017198347805163550)) (node (lf 119309428007061) (lf 1441187619047702584) (lf 878296495806578716) (lf 11543347244)) (node (lf 2751782921) (lf 1810635) (lf 85768349646864) (lf 138551351017536))) (node (node (node (lf 1105927) (lf 108864805060676) (lf 1105927) (lf 1105927)) (lf 65424767508503) (lf 7852466233) (lf 7895981168451274506268)) (node (lf 1220629) (lf 1414164371881738282) (lf 3522881) (lf 117658348077086)) (node (lf 1288063580368977934) (lf 125357547602052) (lf 810740302842593320) (lf 105564793733166)) (node (lf 15772000427) (lf 6510338079) (lf 864791188308672528) (lf 82472499068936))) (node (node (lf 22541666230281) (lf 7010591510958326464662) (lf 3195157) (lf 7084369465202851627036)) (node (lf 47832447000599) (lf 4094009373) (lf 3342701) (lf 864783493874843688)) (node (lf 1351717) (lf 1663175) (lf 1135001675037114412) (lf 819754094670823476)) (node (lf 11142112669538808283150) (lf 1876131) (lf 138546787385360) (lf 81373255860236))) (node (node (lf 24740957921293) (lf 3825655833) (lf 3178789) (lf 963856088607408156)) (node (lf 100615985488007) (lf 532543) (lf 3441023) (lf 810742496027377708)) (node (lf 10846928735012479320070) (lf 9076798002144061571222) (lf 1597512) (lf 864791190456238134)) (node (lf 105564794618024) (lf 15772237994) (lf 810731502253277208) (lf 118757188632596))))))
set_option maxRecDepth 524288 in
private def p15454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfe6425832080b7016c1fc4847878a22ac423887c920b107c42cc3c510b1240e1df88dc92030bf419048ff810a04c225cc4a9097123f61d6884e91f721b401888d091f303f4080801c91ef104c20a83ec91eb0ef44588481079d23ce18a83c90206052220dc3e107b2106a478c31501e20512477c3c901e6051a476c3c901e60522475c3ad11b123a61d688d911cf21c41e748e5875a2364471c87107a123861e980ad08bb117426948df80c602c246ec14308e711cc1e748db90920c2c0a1809506cd09661e3825906cd236616f807f0261060e0c18264888f0bd422348b9876a22e2468c3b511a1235e066823291a70ed446948bf85da22fa46ac41f04c1234e06688d185ea04da467c31f119b211422648cb8932077a464c3f70315231e1b580bc918b0ba422448c385ca0a9419648c180a6062210cc2d902c20a2410c48bf819a04ca43ac0bf10e922f6172832c842b0af410a48bb870e04a245cc2f50891061e0c3889690830f6c42048a9878222a245bc421116b0bfc226488185022202459c4f911630ef43ff48af82d208b2456c41f01b60992455c3c50ffd13fe27f844c9153108422648a789de21aa452c3b50891228e0668230914305a41174875881e08c2439c17b04910f3627a84ad079921961c483d290b30c2c22688470285213e060812e909b2194221481b884e11323ffc305084611323e0c20308bd05ce1f8817282e300dc0b8470781b6107c13144fb82e605c41ec8003031913ce186829f065913b6041809b028613ae05684e988b611e210ec02f02e905de028884c80f3001403c821d02ed139e019817486db06341b6818e874b000c0ba4375896e0c821afc35f06ea0dcc1d24363806a0cea19fc039067d0d261b1834889cb082413144e3816e05221fcc3f9031913860e682cc89af0824189826289a303b405e44cf805e05c20d7c04d035e01a2263c4a704950086020819f00411316104822c89830c440bf425384a6041a259c2e7026d12c61888144895f0c540a2437b841602f21a1c3cb028d04160828107064f0c540bfc3cb0295019619a806481cf0b7c1934047808e039a0b3c04906f5053e0a7816682cb053c0b2415182a205fa197c32f06851176260845c895b134426741b9896606e2247c4e5091d116e272845a894713a4251449189e61242252c4fb09490afe25882be892312bc15f41b9892206e2255c04702f906460ac8190891b0cc425541e780a6079a0c6c1590319062e0ac818a82ef055c0bb417382ae05ca0bac15702e906260ac818886770cc419d417182ae05c21fac2e3109d01661fa805888e3016c43a433d86620cf2232c01d07c60632206c0eb00390dee0d9806886db0c4c42c436588e20afc26884b084b30e8c1c2410f82b209641fb818a8177217c18e4065881a0e9405d836c804300840878064813f027c00e434986ca0e9202cc33300b20dec1a4446189ce1382073c24506e2039c0be445f89f612b415f445582b21c1a1ebc4eb08c10e0e27684d707ad063e0ac818e822f045c22f41d588d611d20bec15102f9073e0ea81cf05990e061c083a1070508de11b84c484cf131c22a426584ca0b1c13342c3805610c2073c0e7091a08de2718464846708dc16182328ecf113442381408e0f016c43946fd82261d9c17086fc82270b5c16882d30e0d043608687fd021e206a086c10d02261ffa0d1c1a3034a069c40441a38f8a068c3e0489f9062203c1088800883b055c019817088330bf41df80d887b710741ed8418892f139424b489d88221e7a44dc0750115226604e801c83230c5418b8190912f0c4c12f4895810619da0b1c14f004a07240b14893816e035a448c075014d10c603a808e885f10bc1f08430911f0f2c0a4488d849613fe27f84a989d212a219fc331067d21de18b88769117056c0de801c911300441f64341865e0d0219cc3310671221e10482cc910b012443f48838b7a10442ee488185f60c7a261c4eb0985103620683a490ff06ec03c80a6812703cc1e4814c8123024400280928a070c5428140d981b20f3a43ec30301ba050223ec2fb08f921e61e880d98646035626784d1097901c606a800701b101be038800300dd12ae01c833a890313e4264446789d2119a0f3c07903ce029a23ec2d70645117e05b81068457138c255421d843a08ac16643f389da117a19ec3f300760cf20f2c4ed090107860f281e10599114e23e83d108a6134a239c87908e521ee0ac819090f313ec2644877879602940a5487582b20fe40c844dd89ce1372439c3f9031d21c623584ca892b13cc24a486f894613a4236486d876a0bd409c486b88220b74221486987b210b2433c45109e9219627c84ee90c30b6c430486382b60574166486187661044221485f896e11ae279846a90bb085c42dc4b7094313cc2504335866a0cdc1d24859841206ec17582cc90af0ecc097485589e212da429c2ed10a3033409b484f8766110a281c0f102910cfe1f7833e891313ac24444d58a060c7c25fc453097d113e22784d507ad1276272849c893313ec24c484d816e0072278c4f309e1212e25a884989f611ca423c50108f7134423d44f989f613e2422c4f909f612d2421c2fb08b30b54191807f097a04c4228c45108e10c9e03f8131064b02b423584f308b10ad619382b506490f561df82fd02810f4e1ea839907a5) (q (ReplayFast.packedGroup 6 0xa3c17f86350da61a2437282d503aa10320d4c1ef03f206a20e9c4a508be108c0ed41a9835201cc3c48955056a12dc23584b509f2074c1ffc2ff0c9e108c16a83fe83a7255415a84b708d612d425284f905de0bfc15b88a303a608b4100848e856f0bfc15b41d392aa074c3f748a38c6a108c1ffc3ff026106a64aa82b5096e11ac03e88a3035212ee33282d512c906a615a84b708d606a432782d512c506a615a84b5094a0bfc0d482b7856e0b5431a848f884621ca0d4c2b502be12ec24784b708d6243c054892f02f606a2487c4b708d612d417f890f125d228e17588a3045901ce03987b481d703ac26f4983856a0c8c13c82d30e2106d611682cd02be06d40e54981813604fa4a9c953062d07560ea831692ff11ac4a0497d82f202540ef497b81e2244418a82cd04c60fdc0df8889031925de067822c92eb0c7448582d50c81250616a893292570b5418b48cb8dde05ec3ad407380e607bc4a0407380e609ac14d82a70f120b5c17f8321096a1b9c2118753094a05ec202824d012a232c06d8342921f108c20248cb90fe0fec3a4809b0d6921fe369809b0d112146175889110fe24ac16647ff8092014409243ff87321132039c3ff00e61ffc17680cd05fe21441048313114208b420783f1119605ac45f808f03820b32465c2d702ea0c8c01984b7027613c41d3844290a30b5c1ff87ff05fe0c8c25b84f110a212d427c889908021aec45587869133243c38847ff87fe01cc16b82ff0ffe08241918313096a12dc42484f908d625444b483c50e0f247c38381408fff0ffc03982ff05ae0c8c25a84b709f211ac44c881b11961ffc1e2824912d11ffe17f82d7064612dc23584b509f21ffc44c494782be08ca49ac28f0569232e4bb867e87ff07bc039424981e60292039c3ff00e609221dcc315122203c40bc81df012a0512124c74f05ae0bfc19184b709e2125425a88490412103412482ed019a2284428822d081e1a440af8443036e072c1d3894684930bfc16b8323096a212420684b708d625a416b82ff064612d427c8209062a2444078817904c6107c22683b9029a0254465407387fe082403988a1081e0b5c17f8323096e13c422181b9874e214a039c2d70372193c17f8073064506e61ff82fb05d6082416b8323096a12dc42484f909e221d40dc8939049106e61048315122203c4131841f07ee11341dc8399029a110c050840f0372063209fc849093204fc22f43ff92f60ffc3a7c6f708021d3a1ffc93712f60b5c19184b709e20ffc4288975013624d24bac93705ae0c8c25a8849120e24d634884010d75243e455869090a30bb445f885107360e9c221840f1142235c1638974881b0f1449a43ff92f624dc16b8323096e11ac1ff88988493241c312415381de1032039c2eb038612dc124846b121e0c5c039815292f707e44bcc955104124e6312809b0c9d232e16b88cb08fa12dc49c872292ef229439549698d22229431249678dee2294327489992d21c4226fc0a111311016252849902f609d44b3415382a6137c2024249896e12d443a820108bd076e15e81db0491050e183814292eb052c0198430814721d4336409f8146027a4b9c7430efe1b7c460897184f625b24b7c7f7118220424b6c17b1021219e43383f492d7125c2374969914a19924aac28f12a9259e43982bd03bd259633283170f0d258e32783170e9d258613c866492bf2244001843092bb21d423a48cb85f611f40db88cb0969256e20b823092b30324068801c92af0a4413c860292ab09e436d495390be0c8a4a8c0f10149253e4258322929b0a3c14885ec92970bec17e869887ff09e44104037845e08c401b817486b30ebc1d9867684830d641ff413f83be090409f4949896e11ac452494780fa04ea49fc137127e04e24a2c2fd05f21aa24a1c6cf0db61b9431a82f9124524de17d893692831c9c20087aa927f00c4047493d827204dc01884309277217c15a493988d6100418b86408feb05ec3fa492d8fe606940cc87bb125a1fd249bc2f90e7924d604d8142926719ec18b87aa9263228c11a492f8dca0c5c31a421b85d6086c2704015802a041a496c04d031124ae10d81d692530a4441049278136037409f43c3897e0c8a070c0e107860502452c3b311b1228e16581d689db0bb409b4341860e13b2021c0430681228617688a2909f0bcc452425385b6213a0dcc2eb114100861ab8020817302e4129415382a606e247fc2df11fd247e1e2891e90370c1440d490f85c6243a052c3cb0149111e1da844686ff0c2c42484f906fd249618888ec86ff0f1448f8141083e036c1bf4215842a072a47fc3b111fd248e1d8832110be23fa47ec3ad05b60e3c1e7887111f9248609c88fb011d247e185844c90eb0b8c1d9846b09e204bc43a83f4923b060444b481b8782206a466c3c105fe1084466891692170b4c18e423f878a212427c8141047e113218bc3b11215029618b80a50299246e1de83ce92330eec1d683ce922f0a4415a44af820612ba48ac2750569244e0a184e9015d12061e7848108992446078831504bd243e1d98130921b114c0a1490b810204c215fc3a907a10aee17c81b7063a0afc127c23b03bd093612782bb049906460c8814886ef0ddc217421184220592444c01311111486290807f0a9d0d361f7833886830d341a04909805601b2483c3c50285) (ReplayFast.packedGroup 6 0x61e27c88aa81eb03d40c34293929a1b7c149860a83530c5c04082b903511626188832c889b0bac22644e184fa0a4c30140538412014c488442985d61054222431982f609f44b74255878a0c2c104826109c2012620f80db0ecd00162148049000a0c3c3ce419d810e01ea051c2e3062d001602481fb000a028c12a8319035a0672051c1f9000a10a40fd874300920bdc36f81bd0d62026c1e280a30c16097602f8912837b0c540cec8c10312015c1a140a3800a10a40fd874300920bdc2c486b10632026c206825d08ea11e4235845b0f76028c091400583f2067421481fb0e86012436f8005062a06343bf40058e861ac418c809b0536182c02f87cf000a1fe20cec1f903f610a4024819d062a06f43bf436d89be0d0a0cec42903f61d0c02482f7058e1ac418c809b081a11d423c81f908b61b7c3e1860b00be2414132836d033a1f123e1c46b0b1210a405187bb024603e43d087bf884221623ddc0bf019a19b417188568147012416385890852028a120c73d0d32211c2fb423d84820fb2024c42900921e720f6c815047a2082024c1ed009115f6210878c89c3082412f437187960af60a480510295095e17580d1011204ca10dc02b00d1051626f814483cf0e6c1cf836680f301e405341a38db621fc344810388462162024c103009206b402d810f08520bac0fd87430dbe068c104829b04ae182c02f821b0f9a1f243df8371059a1e8447986b103ce026c3dd421b8e86223c358800501361fe20d1c1ad0dbe1d0c0c488c100ae0514358809b043624b20b3c2bd0fa50126214810300920a6414b86df0536182c02f81670f86086c15e41678206012414c829b00dd01260fc81a3020610a40fd87430efe05ec10d8807009206943e1404985661d0c3bf817b02ce1ac404d892d009221420b3c77f11da1e84212842f1025001602480a7000a059a0d1c42903f61b7a029c20900a6082417580f106da068a1fbc05f04f61f12131c09b00be0a4c3fb87c5009201a400280a6833b06740d387c2835f0c24454410383f607e42c4842905d61d0c08186b1060e06bc13183f704121384336895d0819138617580cd089b138411643f78e86026c36f877f1192230413e84230ff5098e21481030e861ac404d82630efe0824482826081470bac02e80ab00fa22fc0514263885207e40dec6df0e8605ec27b41af8e861ac404d86df05d6182c02f81bd02f2098c10481af0fa21eea131c6df0efe09ec4b741bd8c160bac131820904be0db43dd82cd00a206f4053436d85d6012c1b6806884c71b7c3a1877f12e61fd2081c1f90206098c1e0c20901e2014c488426383f214c421481f90e8610a43bf86df031b05ec40a40eb87960524075814a820710a40fc86df02060f04298405384c60fdc0c6805302890f0610481af05d6068e27081a2835f0bac0d7836d82da0db2081c4290e8615f42c482eb061223dc104826104be107c07f80fb02061e841e0890f0cda113443a84fc921f0bac487888b0599243e175816d01a208b247bc42903f21d0c36f88d58c1625c43bf48cb84fe182a451c30d06591f460f382cc8bdb001c0834589885207ec3d1418f809a063a298c1891182015c0a244f784fa2042214c31b08510f0e1e184f6885307bc214452f88f2026c24e81de89770374125448f81b60522214c7b503f210a43a9807305ae0bfc19184b510921034360861711e623343d8442980e60acc4bc43ff878a21f21dcc05704b10af60cc87d0848f077c15e824687070204203436d805a08b2146c36d051a09dc36d436d8c0609d42f642058bc618d4102805f0f890ade30c875b0d8e249c3c742058bc609dc33241d591961e3a049c2d7088501ce04980cd11a201ca0e9c691081a1bda0dac2d3036906a6055819b03bd026625a82b48127024c0d482ff0212075413582a7053625d425a84b709f211ac4a184bb0846113448f8399056e14bc33b86410c4a020c04c887707fd026625a84f905fe108c48f88a9094a074c0bd890f02aa0814103824d0132038c1c18462856f0c5c46c872283ab024c03981d503520bbc17f8323096a12dc27c897f056e082418989510c4a247c0f088d4856f024c0d482ff064612dc4bf86770c82020c04882b683ab024c0d482ff064612dc235809112c607544bf86410cee020c15bc9610fdd075617f81a9064612d4424840d096e11ac24c82091282190431281b7077106a616a82d30c8105be163820b016b137c0a54093812607bc14d82a704d60bfc08482b5096a12dc42484f9094a11ac15b8965125e258c40d842302f6243c2068873049a02640aa80b5040e038c23183830b120c5c297414d82620e6422684230f11024e0f781f900e606a42478209017e0bbc04981d501e2244418a826302b20b341fb81bf06da004c02988f7029a0e6c225409384120bfc15a84b5096e212427c846b01260b5432788a9081a19fc31283c901e6244418a814d04c6014c214818c812708241778963081a22a40498413082a25ec35d83170c49024e10482ef045e112c0b783a7025e189433f8911062a25ec049805307c20632247c1f912aa033c06380bf05fe0ad425a84b709f2129423582b711521e24211891f089a0e6409785310a5a19fc31284df11dd0ade4aa82d50c9e0adc33241a983de01cc17781a9041208b40b48231082a104c4bd882103ab))) (q (q (ReplayFast.packedGroup 6 0xdc10780d10436064c0d681b3036220543e7880f0082008c0b2847f03ca122426c817d07fa0d5c171c351084620bc41683771065086e01b81d585260aca0bcc1790c31068e10d802b001a022a068c07d029a0c440d184ed01a2032443180b483470014048417f8be2017c367404b911e012c10d414d800a02ac08781a3129605340bf41a38e861c643d1877f0d620c240db82e103a9043e01b800504b902ae01b82a5054609040d1810301561aa4211817b1066043c40a42bb80fe22520d4c1a90ded0ade2058869082d0a4e01b8005054a097615381fe816b0f2c19a80b4848f0b4c1914243896a245a11dc07909ce08b20eac09b081a216423a84790922127412181de829b252c1698323096a212415b840103aa053435d41d58d3217dc1ff873c83a70f14185884909f21c1a0d4c309067d01e611683f1046100de03c80368317107c1c24079917201e20b7c3cb02dd057e17680d1046600cc0994037806e057c3ce8319104105fe38c872d05ae06d442581d282bf001403987a3022b1c642008796806f01e445c81a900f2057c0bf823b022a07f403c82ed0b12001419686890d320b1c18680370d520f640bd827b0316204208ac1fd00f20bb41968115013601e41768589061206a40db815f02fe08ec186840d03aa11e423b849d09521004123411580f2057c0bf81a9047607f41e2807905da1b4c02f832d058e0c34118873d017e037443e827b08ee119c08a423b8c32100430941a9800a01e4176858902be05fc2f881fd000a1bdc3488307078a026c12e86ce82ff228416388c282f3017c377415f8352057c03c817905da1624002817f03fa228c0db830904760752123c6e50f0e03740bd827b048d05e6002817f05da16240bc40ab81360c240a681a308ae017c0554179861200142f885e7020606dc206809b061a11e412a849d02f1075636382b703aa14ba11dc40104031e1c42386ba8207180c08185e68397026c42c417f85da033445f88c3058e07f411683f109cd057e3ad80050e9d055627480aa80f3055417780790889055633d8079000a0aec149817f04760c6c17d82d5000a1cb40db81cb1092083c206845f0d8e08041e5815f0582052c04a81550d690aee1d9817f0476210c0d4423b800a0b543ad8967040f11ac25b81b585fe0c8a0bfc079000a083c0da87a30e861c64171807f036e22940e5820702be0b040aa8095013605fc35841b58ea60b9403c8005064e1cb414982df036e057c10081cb074a1cb40db81b483970b7c2348493025a08ec0e5415f85be08bc118815f017e0aea193c75305ca01e417181a900fe06dc452846908de125c0e5815f045e0804184845e83b70c0425281db08bd0aee1ae812c847702fc4a342078402082422f83010efd06d6180845e80f319ec10382ef00f200143a981a900fe1d9c15d879d05f60094104832712ea1f9c3fb823b096e226c18a8495006206d2193c79d06330a4430b42bb8ea6025404d879d05f61b04193802580fe255c012423b8fce1fdc44880031135081e03c823b081e001423d8319089a01fc16f820f0f76055618481b708d211bc23584510932117c22d8497096e077c0aa80ab039601040cb802302ca11fc244817d040e0aec2bd844e889b103c03c800508f60c6404d8531012a08ec1e5814b062a0bdc22687bb914a186449487a2889b103c002846b096e11344c187a28d6b22943da4531889a1b1a23dc7190e5a1bdc16a82fb064621541fa423b881e001403987a3089a1c6203cc23b08f601e2270c31102950e96104878e847708ec1d2868088f70c4445e43a5800a19042008676847706a4207844d0f6906a6002872683370f2c281407983521d4c20a8005061206dc048823b03fa11ec31289390cee18d4206808308f2116c24e80ab03be066c0cb87dd0fda0e9403c447b861201fc270846908de212422d840d0d12237c35a423b81220c3411d86650cee020c3f3827d03fa18d211dc30d01220c240db82df00fe1f9c23d84e108d212640ef814d0d5208ec22f44e185be24ca23dc09b0d5209f40fe887e835300143208091000a1c8c37b8691060e10340fe847508d611e424e845b0102001437b8691060e026c36781a90fcd1156228850082f305e40ef444d90ce2292203c98108d10d764b581ca849f11d423c8491093a093a19fc1d308f6140444c43198eb6193c433896685271cb403f8680851b11a4113c309029b21242064053844e2342012c2d5064212d425b84f908d60532002c1f9000a009414682eb11a2089c029428d83de07ec01287bb0f3a0acc13582b5096a12dc424846b1282193c2f182fb081a233431288f30cfd06f622a836681df03bc1a14053876a112a012c1ef03f6001422082eb0386083c0de8053051a082416681cf089a07341178293004a1f9a146c1fb00a6098e410814f851a138436f4025901200940a7848309ba101c1ae833f102d014e0de81fb00e61b7c3a1826300a61dfc13e817b0a622042131c1fb00e60014469866d0e861b7c0de82eb0d62026c18c820904c61e5c04081cf0fcd098e3cb8081059a073c0e687e30fb6068444287b8837b07ec3dd82630f860c5436f8743037a2352131c1fb0f76098c3e1c94d1041098e36f860b0e86098c35847bb83f61d9e039879c86331d0c36f83190efd040e04d810287ef1b7c30583f70efd) (ReplayFast.packedGroup 6 0x12fc04984390641180e1e980d5037917c627f88648bdb0c2c454410f85a2043a2f3c3bb07120f3a2f2c3090925178e173858886b30eac1ac421585b208522ebc3c511b502ee16a80ba8b670b84221413185be04c2232c15908c902ee05d813081330264055420b818e082a1f6c8b309910e4604d8390874310042d941438136050a19dc3c706f90cd61d08334847b0ea43714035806a0cea0dfc3ed037e08f22e7c3bd10f116961de82ff0b2f0b5443c457d87fe14022bdc3bd116914c61de82ff05a621e2297c3bd05fe21e227fc0d5056913d61d4879289d30ea43a544e791d2187a26cc2d70369082e1b5820a891b0ea42e9436786ce1682119c33d067212341f7823289ab0ed44368075124113461de83d084a30c1427f8250848b201441d8245106d00ee1d683a90ce500d601d80348977108c331449d87121afa24bc2df1245124e1de8480891f0eb42ce448b88a22402243c5a10b2e23fc2d2447b8102186a105c20b09a111e61d583a90bad11ce1d583ad0cf9119e1c6867088c311ac47f437786ee0a3c13c868288a30b5416982d70c850c6617d8318889b0e3c226444f877e11cc0a0444d87121852218c7090b7e23a432f4039819e031c26f403585d600d401c8930883b0e243cd409990920262206c3ab07521af2205c3ab012510261d583a90f310ffe25683d087fb0e342e743e187c20f6420b43f7871e17921e1c2d70786024a1f8c3bf05fa24321d2c38f0c110e46183890286ef1a1413e86a286cf10042d54365871a1e421b1c30110e50d5e1d583a90f590cfe1df82fd11b90cd61d18366864f08c4205807980f2256a00ac00d00290c6647f885f048d087e182821e8607080c1104171883a05c4099425b82c220d20f0c25b03c10b8e1ed883105bb1ed42088772814f081c05383ec8083010436d86d704da1b7a15dc089019604ca159c2af10410a8e08c8148814f222400c80a6852709cc41e428182c21b7a11dc23b114d09be26a881a84d30f2c2474267854622f2131c311111d0956184840c8497030433d424384de25b20b9c173088909061688216847f0b44169870484770b7407240ef89be03bc00e422388220f6c418421f87fe11dc254821e844306dc16c8490843f108c10182710975086e13882168423234447d80d680930c4c0c0830b078a24740248260840f005c00880a6840b09c4125420186021f020f2c26d0095078e42288aa82fb078c0be876483c70a14139877e83ab09c410940e985a206f2072c20303a90006074800101c9076e16a895283ab108c0ed4025876600920dec2ff021d06b625a81a989f222a20d1c849015602540f4417f90de04b20bec2790ebd053e205841b085905361b2812c821f0a1419040e185f2242a069c305084e223440d4025804a2182037c02d01a501a618180e0808301043af82810efd010613782750ec9009627a845104a5003e003800f00d1007e00b800901190016002801f00de0bbc0128209062601041da82cd03822482020c005008202443f44025803e21dc0124053884615f2012c17d00a6025c037802510da007c00281ad02990096087806f117205f4029814f000a068c15983f70f8a2514102802502fd05f63b3801f061e230a0bcc16b0bda023a0b5c00d0006023a0a8c0190016022a08ac16b12ed042e1e2830b0281040e185823e81570c2c483406f803e21dc037409782fa0452039c2ed037901be04b80530f4601cc08180ab053205e40374103803e02ac1898209012e014c3d180730c321b1c0e982428157025c02987a300e6186436382fd000a1cb4169878f04ee040a010c021005e08b204bc05301560754360801f0626082411c81d902160bb416681e103c620543fc809702a2122c23084088217001414c829b003e0c4c10483c5061608040f281a9109213e40a0891f01b6107c13481e104422004085806e840305fc03741d580a6007c0558313041200140ea86c105da007c189820903c209520eac1d50d221ac44b482e1040d07560ea81d303cb0b8423484b5114a06d433641d58e320b5c17e832303a612d20dec0cd047622fa0d8c61707221e9a055c0ab00a61d9c00f81ad83e60aca0d4c2e10c16178c4a481b482fb255c465414d812201043f3411592ae1dfa055c0ab021f07cc00f41038642212c1ff40ab8156014c13140d1837a07a2055c00500a601cc08a405383ea007a025c2f9063900de03e80bf02750086116807902e9007e0028037003e0a5c14c81fe803f007c010886d000a01043f44021800a007c01b80210121010615d864101021c8a010c053088d007e01b801f043e0884111804b0326203c4008831004e08440d681b308fe121c0f288150f9e122413384d9008205f401082e307f9012e01b801f05ca075200fc005006e083c02580ab021e03440c987e9036606c43e7880f003e05940f284d907fa072403085f081a300dc0ea80ab8096001401b82a5054602ac18887e901a20e6c15e8189020605fc0418815033e1b92081c037054a0a8c03740d18fd204e4037817f00fe178c02f863480df01bc3e740ab806e0a9400280ab0352090404182010205012e01b820f00fa0534068804b032606cc0d887cf101e008c0b281e509b20ff41aa8363104d012e10d839b0526001401b82a30622012c15e814b03121f3c40a84310066203c0cb86e681a3)) (q (ReplayFast.packedGroup 6 0x38613682030481007e00f82f5076a005c427893e811b0eb42d2401f811a00240ad815d002e007c0f7808b01ce064c0f980e105de0b3417b81570fc605643f28199038904c61d8892b077a238a070c1570012005c04587e300320384156805881c3151428c85390a8214fc30982d5075a0be4101813101c1039e00480170116055c29680050ad2157403f87e303e605842a5401f803e02340d180e70032064c14e81c70af214b4002855d0ade0bfc2b4826d092d071e0ac87e502ae1f8c1d4826103ba071c297856281cf068c046820501ce0a7614e858681cf039c2968527064b0ea429840e78762039a102c1930a3a155c2aa83251255068e0ad815705e6075a046c00902b6057400b82e9034607d41c181fb011a064c0fe82cd065201642a5853d040a14ca1c1c3b511890dd6169845c86db149403f8552853b155c2b985290aca099e1d6884284c314742aa82ff03b5097e16d8316838b152c2a285390a8e0b4c1d485ce832707140c9420785aa0db2102c3ed013613aa0e2c07f0102155a098c4b5096e117c23581c5026107c61d583ce83c30eac1e141cb875a23d209dc3b5027506ce211857083470c441748862832b109c10241938a3a020c294415589220dd2054c15504a9023e20b82b480b305640ab87e30fca06543f3401980321fa40048017011d006600880590106151c0d18193027a081c02c8083003202a43fb809b0ac902a60d1819300b204f410381570366140405487ce832714dc47983cb0a0607f402c80830325068e02c807f01060064008807d10ee07840f88537062605640ad81a310da149c18581ca8347162c2b984d9096a0c4c0d141e18106151a0e5c4e51215064e28a8585119a15ca02cc019002214e402c8299053a15442aa82d10326072c43b853503c2068e0ac815b0345072e00c80110a72016414e855505321544168854f05f60c7425a8849039623cc0d6855a8397153c12a853483270c5418985350a9e058e04d809880b300640c9854f00b20c5429a820701361fda02cc159003220440ab88090022057411c826104be058c23f84890956016440c4193802207cc29c4019832609ac008807d02b205740ab8267122214d40e58261061a0c4c2aa854f040e006404d87f30abe058c43684830a3a13741c141cb832609ac13383e507d610ac20f815902ba244429a80f9112e072c2a742678326004429c85130a0a0c3414582670aa1141628982910aa914060e487f28327020c2c1406d85ce218a008c15902ae059c0c98009002201b227fc32b10c513960d184b4840b080c10244df8846170a23ec0050ba1119600285ae87f30fe40a040bb8762020405d445d85fa253c0a1443d872e20ba219c45d015d105e06a83ce87db0efc0a143e9899213e42f6403180ea00c400543e382960b0409c43dd927623621b6c0c1050624ec09641778c662344376400b801605da0dfc00b037d00e60058038869f002c4ac40ef801603ba0a9c00b02a50cde005836c828b002c0a240eb801603aa0b7c00b02dd027e005809e8667002c26f4331801623e2151c00b11150076005801c803311f4425825480270334457400b80160e1c198857e8017002c20f8013084615aa009c2a300260ccc19b80f900310d061688602865f0a6c26b42a3865e0a8c00583890b1d002e2c7800b077a22d428084ad07a50cbe21082a38c82160211ac3bd116d08be16a861483a708240e941e1896a24020d5c29109fe1822005c00b0aed05d61688174831b212427c83d5069e22d20bac2830641006e186801a801707ec005415183c2225a00dc29709c900661e383848017002c009c2350afd002e0a8800b07ba07f40ba89250622163c1f183e90796140c21980130036002c00c887708ca06ac0c6880d102606540cb881f05461f320c6c5490a860fb4432415180160f740fe817502a2144420b818d045e20c20c6c2a511ad05460a885050a3e145c2c783bf03ea148c1a0852a82a3163c0a883bd065d0546283815103fa006c009800b00320ba40fa846509e60634338843d0fd10636285818d0a19141e0a881fd0a76141c28d867180fe1fa2288c00b0032023c4364509871223a21e6c86b07120f32197c3ad065e238c288443d887a14221a5c7d706961f622c8c2fd048d08be11785908cc70bec19141ab884606aa32fc3ad05aa1862321c3ab05ae18622b0c0d50641144628888eb0ac119061c983308acf0e54417432d852e0cb2078c31501e21392222c2f3088915661798448846b0e5c19841ad85fe06b209dc2f5027506f61728234835b0b440d681bc84b70a2412d423584120a5c118422f8822159a08fc235023e08ba1a9c2ff09250d3e06d841f07010cc62ac834f06620d4c199882286a70d4c2acc33310520cc41a58824887b147c0408558882f0f741f48416865f15fc1998331065e208c1a8834f0f8e20942c783d3099613c41fa8641024210f440b46418026002c035432f8afe0d2c2bf83330026002c1aa83530f9220a41978819024201aa197c44107ba0fa420b8333087a20aa11bc0e3046e0cba2b6c4210e7506ae210856c809b013401781ab00d90696173813282cf059c0d2819f100d024e17f83ab0125186617e83bf10f1185613c804a8c2715042a2826d0a7d15f62be88b48c170ba42224609871e0f4a049c2d71236124c26584d309e2) (ReplayFast.packedGroup 6 0xabc064814101fb0ed4108836b01fa051c1a48385029e111a0a0c35701c723d43c040c9841e1104061c3db02d101d61e480c9030a05040d582c9057a0a8a01fc1bf0f2500a61d486b6804f05dc0e6810902560dbc03a869d019a082c45f8801010e007401f80f7100602cc071846307e6030c0138029101e0cf441340758d5a03a425e84ad037e1ada02ac8d306ae23b417b88ef01e60f240e680c910a6033445f839d010e01d400e838700aa062c249422d803a021c01841a3878e0ef40e68853041622fc1ce8087003a03dc1a3838503460cea0edc0c904ae050409a8101020e0a8c0ce41ab833a041a0c2c0c9065505de0e680ef91da0b1c47780f3013a03bc17088c682d31df43b0889d0525004e178801281ab07ec01b40b59172005a056c44d0f6102361e584e3016900de01b87b080db035448d40378f3606ac0b4803706a214c40464037802e0ed417a82ff0bb205dc0c2806d07521c8435c8247096a12dc42484f9092a12841ea857b01b6107c127832f03e61db411e8285006d01b61de83d10a621324269806d0d1e212427c84bf07aa15ec15a80db083e0d640564185877a076c1d4818483b70dd435c418587e214c43474177802e01de1da88d10796032c170886d036601961a1807700ca111a0b4c79b035605a42ec81ef06a2076c1de83d10a5e132426982d507ca13e425f857b056a107c25d826b01e105a600b85d903de0f0c10a844705e60bfc1de84410a5e0f4416884c909a6212427c84bf0af60ad4135816904aa1cd420e828f082a104c00886d1030a05620b4c26b02561a7c1b680cd051e0824116816902ed06ae0d5879b082e06fc3d4441785fe134c25f8247056a0a442f7406d8e4201b438141ab8f3606ac0df83d3071e18420d5c4d3097e06ac15a828f03f217aa1fac08900390f9616a82d10cb50f0e1d487a8842b2344065821510d9076e1f283510786197c0ed86b8878719341e1862287e30fc430c809b05a61bd21bac72106ea1d321e1c09b07e10ece17f83ad08b10236046863e86b309ac26b4351875a0ea433a42bf87da212426483bf057d005e00b87b2859b10bc20e88328577105c2ec41d187b61fc200bc7b103ba005a0e6c2f10575051617381448347107c1c38480828b140c1f588f08287021c1ce80ef028a02f200bc01703ea1e6a056c4230e1d028e0e681d10599005e1e185d9015a005c0a1835901461d5c3d7867f07661b12051c5d901461d3433a86b907da026c183885908ea240c27883508287005c2ec82e7028600143bb82dd07b607f40fd86eb02e2068c39541438bb207ec1fa87a9077e0eac26884c91092050c20086f4883b108c2b64017802e17640fd84178122105c3f4424f88461e1200bc3c305ce093c00b88f10a0607ec1f5c39b1279093e1f587a90756134426484f9080222c40cd870e8147093c26484cb109211ac051864d07da188a20bc4170106020431f44178e4201fc33a40ad8bb21e843a08795075602b420586ae815b17643d080ad080a19aa056c4010e2e0eac20e83d309961334278845b10d61d8c45f825700fa021c0568145012a0d0a205c3bf08a60fb2202c0a308d6132c12743f58d72100434743eb862203ac065808903490f9e13b80ba8327064c25a43e585fa0bec34b43b3851a028a1adc0610161094e1d98252833b0d6c0ce43df84060d8a00bc0170f190f0e3d8837b889a159a1b6c4230d4d0a660bd883880af23040c4805709610026468800910d9086612b8853117e03341ce8087028a022c16380bd01dd085604382e083e312d426484ef064207c421f840a8093082414c8048806f058421a8219006e085200bc42f002d0d5623a84fd123e042c20f80db00350d4621b83f4869f0bec0ed4337886e110a199c85b01c101d603a81250ffe00ac00e4331868e0962195c257026903261b580fd01920dea194c311011612ca126c17b0499006611c8018809f013c03542e1818a03ba00cc42f00310a7600285de82ab0bfc0db82d302a909fe1aa8351107d09860df887104bd093e1d784d0848309e413f82730bf5081617f82d701260eac190843b087e21342bd41bf875213420d9c2f509a905e623e876880630bc409c4009801200c2005c0090015056600481be8073002401c415380120d3a077c00901dd051600481528283002419b413f80120512075c00901d502d600480b4813f002404f413580120cca083c00906610076004801c814f04cc09a82c101170e6c0a4406d87520166168852e803f026c3ed4019884a20ca008c4f910920f1408381408013143c0d9801f00120fac1ef83e703ea0f94053801103f607f40fa854d0a7a14cc29c81b705c2026c00c8541027e11a4452851905ce218c194825502f21fda004c1b303f607f428783e507d600640048541085a005e21188328013143c0d981fb00320c440fa81590012005c036808b00b20db4290817b10c60cac27b406d862201b20d9c575036616340eec2d7075614ba0d9c50f003e00442a681f900320f941f5842d036620ca0e3c4211065071606d818a80b313fc02c41a382c2202a083c8ad123d001e14f842e8007001c001810683330b5406c4193860210120bcc301049d04fe180813e82df00540bc415d8106237a08ac2a70229056e0ae816e82af0eac37440e78ac20f3a069c2730406034a00fc01f0a1d)))) (q (q (ReplayFast.packedGroup 6 0x3641698598838f0e2401b416b82d603dc0e388d301aa0bec01d815a838f07240b5c0f70236234c01d816b035300ec298863c82d7210c1a7871e82b7179c0d484c881ef046c07b82fb0636057c0f0840f043209740ad415f90a60e6c2818357117e0c6c10c816b03fe0a9c0ad82b707c220cc43d81ed0a621c4a07bc11b01ee03540e382fb07560eec16b815e838f071c13585f083af13e411a40f785f6114407b83228393004c1bd415f871203620adc8a102be056a0e3c67d05aa198c25a84f90af6206c20f80f10f15071640d85c0838706fc3b84199875a06620e0c2030602088426341ab8d2206ac35041bb85ba20f2056c1090159068e10181a2836b047c27e40ad871602b2096c2f905a60c7425b80c1040604b20d5c1610d1104b6250846b025a072410941a3850621740ba419d885e014c41940cf82c21b6a063c2ff04dd01ce1048072803b031c067801c832b09cc11d4059879201620c6c2750639062e042835d11fd0556136820302a903a60f180e883130b941964141838205020c2c2cb058a08c206bc42101ad023618a83b511f60234468404791f6011a0bbc42f038d05b621085e482d30b5c17f83bd012608140f884b709f213c419b857a82b30b4c16a863a829701c43ef41418626221a035c06b090d04ee13d824c823f0c24181406b8fd2020c23d402b805601aa08dc10f0879044627c8849078e175c085891f07460712087c38f071a1832086c2d305ae1c92083c0cb05c100d616d803480330dbc00c40c9860a032206ac01301a9037e17e83f88193037c0ca40c385e6112a047c3bf011d02ce1d682d501cd02ae1d683a90c9101ee20585c880eb171c1d085cc80b3041c0a4404f82960b2403d83e2805b013c015c02b0059004e0fd8012808b01141c0404791262342022c3690859010e08687bd0f8a04443e5403f88e223040c488c9077100f61d583a90ea100d610180c10435004e00985c903de00f40098365006900f60098059027a0dbc1b2882f072e042447780f300720d844018801105a02cc0228236806b0f4c264884901921ab2009c1ef0186004c01e848f00b2070c1e3810f006a209c0238441085211142ac8413073a05641a2882d0806136c26180430f9e046c01f404780b2030c08783c7070e004c01e848f076e011c05580950b4e0bf422780db00e9011e105810905d623cc47688ef01e6028401c8135058e0b24401880102da0454059811f1182075c1b08909056e20544168167008e20ca087c397018720bc01e83fc806b0ce41f78034807b00f406182d50369030e01e83ad097a12b4268403d802600f408784c9109207bc31083ed0c9500f60098059021e134c25f8467087a082c4778095007204d40b682b511c2030c135807d00ba08cc01e410f8026119c1e940fd875a19a206bc3bd0af90166087801301ae01641b283d30992132c424846b03de04ec07e861f04aa191a09dc69b04aa1cba02cc01301ae01640f783d3099611ac264884900760d0409d82550a5e0b5430e413b8e6224ac32240598026016206bc0d7021f004c2e483fd0076246c26984bf01d216942cd40d7802607bc06b836507a6132c235876101fa19a206bc03b00b20f4c1a984c909a60d0424c84bf105e0e5c07980d681fb097c3c940d781ae169420f82ff0c8a108c2978653057212bc4be826480b300ec1c6852f00b20b5432a407586be01d207bc3bd08e603b61ff84bc81af09ac15a405b85fa043a013c0f701da009a02ac05b00a9034647982ae81930fb439f405b84820a4414285f880ab0904300828b0eb9009e018886c802722e402a802708f20ff406888ef077a0f3c26484d3109213e425f85a7123e042c20f80db01ae032414d832f04120994009805b04b1035e47a85bf040a171202ac0d7012a009c02a80c881af009c068c0d108790156013847907fa0154055c3bd079e132442480ab0b4d03461c7859281930f6c4418830818710cc1e940bd84fe0d2a03dc39f00f501d619a803e805b00b409d403f86760e141c3841f06a500c604383f4804f009c01880c3007e01d445c835680eb095c1df8075079e13241cb80d680eb0e1c07e403f807e0ea41df876b05a211740f7874a807f0f1c1df8075017a0f3c01f84c8817b0f1c1c3837f0179030e0188397018500fe1cb837e8063009c01888d306ae0c2c0d14031839a0bc4013803f01920e9c1d48031026e1dac04380c501d2007425a80f7109213e4055891f012a107c19840c9804e00fc0e6830b0282234443680c5010e007407b834701920e1c19f80d109250506013803f06160efc1ed883102820e1c1e7849309a612fc21c82b48283073407ec0bd01af0f1c1df837f031a0e741b583470459034620f809504b103261e3833b0746175c05ec4c909a100fe17884f5039a0c2c01f83ed0156042c39f809501b606ec0ce83c701860e1c249841f04b20d1c1b9801d018a04dc05e839f058e08340f580d081870d94417407585e20e741b58031026e022406b403f9092132401f402780ea009c35683f70052246c26984bf0126245c42785e880eb01d401380c303b623cc15789290bf9030e03a88f30792009c10780c301fa083c1578821050609b430240c3841e1104111407591e6009c1d280c90186050447d80750ec1030e479844103b60abc06140c9804e0e9447983c9041e) (q (ReplayFast.packedGroup 6 0x1d405180b108e60efc1e78187099102c6187811b054a0b941df8473079e132c27884c9016223a42d9840f0cc200740de40b183a61c32051c71511d219a2049c07510ee01f60fa86ac80eb01d41ab86430e520b4c30c407590ee01f2036c65f08cd018e18d8687051e01b2000c11b00020a94049836502360004152806311a6024c07e807505360efc039409380ea197c08d806311a606a2047c3bf05fa00ec05983cf01ce134c16984bf0146245431c40758236018c4698001054a09ac43b80d700d9018e08d8001054a09ac43b8063070e01d4066812501b601f41b283bf01be0b5c169872880fb1adc36184010d1901d603a806302360004152826b06ca11cc1df80ed091501d608d8001054a09ac43b80f100db1884356868d07ba169a031c11b00020a6c152826b10ee01b41df807d10a60e9c1e7808f0dba1f3c081806300e901f603683bf0236000414d82a504d611cc1e784d3097e122c039c8f5086101b608d8001054a09ac43b806d0d661a2c20086aa80db103403682b480470ef4011406980d21df2011c0d7079e134c25f82b50d16139c2d1400180021f3c0d388208003046c0008129019a049c4178023062603e40c481c6804708f41de84d1099213e4049802311ca18c200ec20901ea050400e402391621b2a000c38710ee046c0fa80010046234c03e80db104200ec039837680fb046c43b838703ea000401188d3024602fc3e7882100760ddc1df83cf0996134c23584bf034e028c03e80aa8047046c3e7882106ee008c09180db034e055c039c30b089d008e1df811b019a11cc1e784d3097e069c36e85910145000608d820901ea00041778141003a008c0914001823601cc2398001004703e41c9400190421f3c11c8387041e046c0848123100602c41678229101e008c0d0816508fe12141c983d704560dbc00084190529040e26484d309f212fc45886a50e1616443bd40b18412054419740ab8c5a09e431740a38d9a1b2c1178628812722c42d640298052056a03ec2df075a04ba022c04506f901ee303805d8752056a00bc07b03f6017408d801711a60aea02ec07b0126004c02a800700ba0ea420585b500aa0ea4003805d0816042c009805d02360a9446980910752102c2ce85b5010a23fc3f7846908d6040c1aa85c080d7239c47f405d80d6004c02e80a3077a01f42d084050d2501f620088e50b550176009806b02360a9442980cd117e01f44af81bf099a116c1b380b100ba04a4091837903cd01ae08d88d3002602440df84cb08d601aa051c61b0802189a049c11b00aa024c055811908e6028a08cc853074e028a055c8d30076028e20585d28127001c35b407b806e028c03d80550156024c06a83a908160ff418383bf0391024e06a80930752102c2da810b88021772055c0a300f6015408580aa821b0e343d240ab877e004c0ac80aa821703541df8093021a02ae22e85d280f7015405184f500f5028e00380550156042c051840d02d1042e36180a38126028a078c3ab075a189a051c0130146169a06bc3ad0c4102ae00386ac81471a34133862080ab006c399403d87d2179a00dc0070236006c01e869500aa03541d585e70992212403484cb054a0b9405580a30c9502ae43a82090e71028e39c80cd054a0b9418682090146131202ac01b0de610043a5403d80360eac0b4873e8037046c003803d0d2a1d541df88d300360e2406a864b0b722394379401b91a602ac1df83cf0992212418588f50926042c20f80db00361ce201ec03d071a1d1a01ec11b000e00f434a80d70e8a1d6417e815b074e0eb44298650807b001c34a80550e8a004c37c82d3007a106202ac11b0e7e234c055801305fa0efc1e784d3097e015206bc11b01ae0efc46982fd0332192a06bc11b11a61d0432383e9123101560cc85910c6d001e00380550236035c397892501b3066c16640d78e7e0c4449282a503fa0f041664007800e035408d8013033605da003c00701ae16f2003c11b01b2249406b8119023a0ba404880f10b1213cc0fe865b0ca6001c02b862b08420a6208ec11902360364492801708e6023208cc8b901b2046c06b814505ce178c15481710262015c0b38119023a0ca2098c6c90db2100436a40f18fd2020403f86fe81b3035c02a876081af046c02a80d90b92035c18480f101ee0352078c30901ae03c401b80f7875a056a078c0d706120eb410580f303fe0a9c07b831511e203c409f8039083e019c45d849281ef1df438a88b108aa23aa06bc0d701b30c4446140d78cd2086406684ed0736140c06b8177006d035e17688ed01de0b1c08a81fe811b0e240b64065871219e202ac0550e6601542dc805500ca023406a811b11a602ac06b408d811a024e469811a811b192c1d981310de1019602a806501aa0e24049875480cb0194046811b02be00f40b4408d83ba1942032c3ad076605a437c405580aa03dc2de405581ee036418d816b00ca035410a85f1011a0152032c0d901ee05ac17a83b50796046c43688fb127e24f4077806482d70bec0b580d507760e240cc86570752035a0b5c659075a210c38040d981ee0bec0b580d507760e241ab80d905ae1dd20b5c0f706361bf433184bd095a07740e140f782d603dc08d81db0636004c01b83bb11a6123c0f083cf03ae13220f0c31b038d076e17d88d307fa0ef40e4c48f0332) (ReplayFast.packedGroup 6 0x426f4041800201020b6c00105b905ae000817c812f000404b4169800225120b2c001126d058e00085c282bf00042dd415d80021a620adc0010bed0566000875a82af000434041518002172a0a2c0010ba9050e000873c82830004332413f80021d7a09bc0010f0d04c60008782825f00043bf412980021e3a093c0010f55047600086c08237000430b411980021e22089c0010ea50446000872a821f00043db410d80021892085c0010d75041e00086a88207000435040fd80021ac207bc0010b5103d600087a281e3000438240ef80021dba076c0010bfd03ae000876481d300043bc40e7800216da072c0010e21038e000872c81bf000434840db80021c8a06cc0010e31035e00086d681ab000436940d380021b3a067c0010d11032e00086da818f000436f40c580021bba059c0010cd902c600086768157000432e40a7800219ea051c0010b3d027e0008634813300043724093800216ba047c0010dc10236000859480fb0004327407b80021d0a03bc0010d8d01d6000874880e7000438e401d91720072036c00107b606ea02dc0010e320a043b2404f800206aa013c001047d00360fd81ef001a007600082e2801b0004003801111a203144368031005202d4013800d0ea6000436083470136013c0888099096a09ac00e401b85a2006a027c00102fa058c000801901d21cf200ec001126a016c00c86d70136007442c40298002013c00080290ee501ae000819c80d30004373405d80021c9a02ac2ff119d014e000829c800b0004002404f800a004201ec0010ee500ee13980e4805306b40038001005207ec1b7803b0339004e000801280770004107844107b60b74173829f03fa05c4393825b0dcd00be0008052805322e400bc0010f69004e0678710802300042ed40078f3a000608d800703de0002003c029000e00441de88fd005e00ea008c0110052004c06a80170be900ee008864a80270044014836f01b217d4008c011023600a40098001033603544928176802700a40038013005e000406a8029000e06b400080d5061203dc02e86668027004c01b8309035a01ea017c029009e046a014c02f0d2a046c0178001061200a406a402f802200bc01d859300d2004402a85f304c2178201dc02f0076000401e80d480d3004415f860e805f004c05a830b00d200bc274815a80d30c2c246815a809f003400040138236004c000400d80d20314083804f001a00c2034c1cd01d60b1c1788133028604da027c3cb019603140838135009d01960db820080c70b44440404b85a2012a011c1b7004500ce1cd813880470b7c0c54021821e06c200cc0550e6d0046084811a8003000400b868d0b6a004438f83a9081607d437940018002004400c802300660f6c0fe82e7000205c40108411106100ce3ba84010ed5008e008838300310086011880e8033004400b8001004200641df88e50076102c0fa864a8033000400b80210b3a174c1fe8018804300842d340238eea058437440218d3a188413086b6803b107c0c14019877e0ea4035401180221c5400883650032004427a8017077a0f3c266845b0b921ab43c8840b02ba1cfc0f986dc80331e4c008c01d00320efc1d480230752006417e83bf004200042d8840b07a2015426484d309f212fc49a86c911621bec1508181002100660108018804703b402d4021864a0076000876b021a0d0200dc33303c900663468017802e21dc003801906ae0ef400d8311124a02d41e5819b0292036c1e680d30f15006e43b8019002e00041ed8007003602d4079801c803721dc00c80070002066c01087150e1a044c00d402186ae14c43c984010f3d007607780cb014e00cc44f4019802e06cc4778076802f007400b892510ee001c00c83bd04c20084472871480430ecc38f4019803a21dc00b8925075a16e42e48309077a165a00bc01d10ee001c00b82610f52066c01080190e1900861de8508802f21dc00385b90bb2005c2da401d803a24940d48668803b0ef400086590cf20074334831110ee192c1e5819b0292198406d8203084e09440bd81fd0c61007633c8001035a196200dc26d018d005e0cd85c1036a0712000c20f0002001c00b83bb00360074206836f093a008c1e7401d8036046c00e81b908e5006e1078001000e006c010811b11a61882017c09b0f7d006e08d88d30076083c000801b002e008408d88d306de01941c8859c8047132427c81af003500861d6820f0002005c046801a803b083c000801700360c1c0ad400183e6046c010802311a60ff401180010042123c08d82ef003a23d42e040238236008446981f500460d94011806d10ee035c031807c8047046c01088d303ea008c1df806911d2046c000802105de0074017808f01fa01ca034c0230236000401082ef003a18f41df865f039610c2011c11b00020084177801d10ee07d41bb8022805f02ac147827d08610076104829b00390086010807503ea0d92010c075004207d42e4402180ea000408d80a3016207d420480e301260efc1d583cf099613c426484f91092046c00080a3016201d405985b3081e01a41058021024220ba010c0b1019a0bb401088d7030a0b1c017821d013e0f640c781e880d301a405a40b391561c22058c0cd05da082414d8020814701d404983bf014607d4058401d803a0082058c66f11d21c6a051c093077e))) (q (q (ReplayFast.packedGroup 6 0x3e008800f054e00740fc8091004e1fa2007c01103fa0124002801d03f2002e04880270fcd00060088017005a00640078001076a006c003800b0506001408482af03661fda005c00500a1000600b802d000a00040058015015603c409f827705f2125c0774015801600540a080e500fe081a00ac00b002a18f41418109000a024401287e7055607cc026401580160a0c096805c8017001409780d9016603ac10182d900fe030400a805b03e601ec180803a800304240028001025e02cc0758271018207e4155800b018d0006002803d03de05940ba84b708d61284222840f00de0004070401b8186103c01a80fd020e05a44688005017e040c070885b02e9003e00b802d003200fc007801b008e023200dc00f088e0254107840f11a2011405f80fd0036041a007c109000a0abc00281f903de003c028806b0042041c01c80ce807f005c0168019021200fc0028097055e01c43fe8053800200f2028c035020501360aa812d00f900fe223840f007e011e04a8005008b012408482af008a00dc017842f072a0e2c41d40458792011c0a3403f81be03f4083816905a6234400280bf0346040a01ac02100d5009e018802701b500b600c802d006a01da01dc07f036e053201ac12900a603a40fd80e303ea056408f84a701920084087402d805207ec00c8035007600b40838003028100ee06f80030c7900b600c8035005a040c00180aa805b00d400c802d007606dc019403b80060b6413882030c16103c0008217093e0c1422f40358032004401a80df0206041c08582df04be07d4234806502b900d608c8011006a03c406d825f08d2129401080c9022100d601e812b004e024408480c1029500b645c810c803300b40fa803503fa04641e2887d08ee12a406e821f0846014400c403583ea0f14002816302be037443e8477095205c409d81fd02ed00b6423812f0212058c002813f05060aca005c05f001500ae00e8049000e029c1d883dc804f00940a2808501450096041807f016100860128027088e00240108397004a009c08d8003009a0044014841b006a23cc0a7883b005a040401d806100561f5201dc423026100b6004811b004a000c026801107920294022802d08e21f541228061026100d60148009004a000c0684027801200a41cb802101d9009647980a70012046c01d8025004e094c23684a3082200d2012c0090236009c01d8025028100ee014803c804f009c09340318102020c31e40278012046c0088029004e02ac01881ef11e6006409f830903f60f9c0754031805202ac004811b002203c447f846f08b602041ad8178804f00c401388f30022002408d82db062e11bc22d846901020d6c43b807500e60194098402791e60044004811b00620b6c18b846d0946009c0fd80f5025e00d420784448063009c059815703f623cc008863d01060244014813d028200cc0fe81d905d200c401f817302f605843f540278012046c0088029063621dc4798165004e050403e803b03f2055431e403b80fa0504155809f007300fc1214027850602ea004c925049223cc4768009002200a401c82f703f200740248007056a009c25b846b010e015403e403980920ab4036844503fd002647682c111de23cc07983c906c2002401c814f070a0e742244039801223b417b82c1058e23bc04a88f30492249410588d3026a0454002808b02a1002601d834d11de0d8447682c1058e028447980f307920adc1ed83e1070a082c01c819106d204d403c811502420894004403b924a001c1248113011e2494033801d0092092405582ff00fa0b4419084b5007623cc0a0408f924a012400882fb05aa022619084b708d6021a033c06701e623bc01c812480cf23bc105813500ce0222045c04902be028c049816302e20b540c9831e8113083c0bc83fb02ed015615a84b5096e11ac02a806f80de050202ac4230076015405580f107321162043c92b024d012e42f804a80df24ac09b405987be12e403140518276035a021c2f9031900ce0fa81128063027c00180ce805300140084015818205fc066400f80fa057c06a815b00be001400c80c1050e002e3fe87c5001e01ba001c011000a000c49288f30bc607f4158400982ce02f40474003816a00a40048263002a000c02182e7079605bc00581328007002405a802906220b9c0188003011200cc0a44031816a00a408d8877001200c40fb805704c60054028816302be25c4049405185ce014405b800b01ce00ca028c059034900c6188888f05ce0c440048031016a00a426080510172073a021c009016a00a418882e7000612c41f58148806304e4043839b05790026188888f016a00a407d80ff020a02d401480fb01fe046c004808b034a00c4161839500860a5c07b408b81fe002405a8029023602740a980f6810f04cc09c81170115002e18884e10016052202cc0870622022402c88d1016a00a408d800501ef0e5405680ed82da2102073c31106e200c2066c20301820752046c005020501360be811a8093001c024816b04f200140b14049800e05f4024808d050a00140764049800e0124142803c809309ac0268007000a028c1478093033603dc024815f03f2039c18c8144809b082401480cd05da234c05a84c5064e03e4132804d024505f6148828b01d600140a840018002092a0bcc00102f105de000846482e3) (ReplayFast.packedGroup 4 0xcc04f80d3019e0ec414688d8800b07ec093800303fa00cc002804f060e026c0068197001e18f4078828d04bd003e0db816103be02ac230849a801b07ec0fe8005009e000c019809b024e00c40544003805207f4001811b001e0a7c1c1816d07b6003440e400f801e00ca001c033024e07ec0fe800301360054057805f01a610041c180c4802b00cc1138456801f07ec002812700020ebc20080e5032a03c2001c00302390036002803d051201a2005c44105d213cc000400980a6046a000c0010236005c008800f001607ec0088017001e0014005800d0012004e00980eb05aa02aa009c2d105b602ca004c1270022003c00b8005001600340098009027e03ac055892b10be010a004c011002e003c0058005001a004c0f78041003200540f7807d016600640218059096a212412a84270012043200cc12f00de050c23584b700c50056101831708d211ac42484a5096e010c03d836304aa109c07e8009801200da009c04101ae032c04c809f018e012c18b400b800a002c06b80d3013200ac01988b901a606dc174809905b2032c0098589124a0c44135802f04d20702009c09f0602033c20383168017001400e801300820ab40054013800a0074013809105d207d401981730fc6005400987e4802b015c460801f009d004e0bd8013027d)) (q (ReplayFast.packedGroup 2 0x4c05380110092001c17f80888003004400281fb024e000c0188091001a1104014800b0002046c004807111e602b41ca87e0801b07ec0938003012200a4018816d03a1001600281fb024e000c018809103ea07f4019800d00521f8c27d84cf0fca067c3dc400d813e008c0694005800a000c09381fb03fa) (ReplayFast.packedGroup 0 0x8029003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15454 : (runProg 6 (evenMask 217) (s15454,get4 s15454 0) p15454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h63 h64 h80 h88 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u120 (R u104 (R u88 Z2876 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2882 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2885 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2886 88) 104) 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u52 := (R (R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116) u128 128)
  have u54 := (R (R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118) u128 128)
  have u55 := (R (R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119) u128 128)
  have u50 := (R u54 (R u52 (R u49 Z2523 49) 52) 54)
  have u51 := (R u55 (R u52 (R u49 Z2576 49) 52) 55)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have good : Claims4 f s15454 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1254,(R u54 Z2754 54),Z4991⟩,⟨Z262,Z1424,Z3489,(R Z5185 u112 112)⟩,⟨Z556,(R u29 Z1564 29),Z3885,(R (R Z5436 u42 42) u106 106)⟩,⟨Z967,Z2239,(R Z4568 u100 100),Z5661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1345,(R u63 (R u60 Z3005 60) 63),(R (R Z5066 u42 42) u106 106)⟩,⟨(R u103 Z344 103),Z1447,Z3564,(R Z5242 u112 112)⟩,⟨Z611,(R (R Z1629 u16 16) u64 64),Z4134,(R Z5475 u102 102)⟩,⟨Z1003,(R u109 Z2318 109),(R Z4769 u72 72),(R Z5738 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7831 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1374,Z3158,(R Z5097 u112 112)⟩,⟨Z471,(R u93 Z1484 93),Z3620,(R (R (R Z5293 u42 42) u106 106) u112 112)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z1788 u39 39) u51 51),Z4266,Z5536⟩,⟨(R u93 Z1082 93),(R u63 (R u45 Z2394 45) 63),(R (R (R Z4842 u42 42) u72 72) u106 106),(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨Z159,Z1408,Z3422,(R (R Z5131 u42 42) u106 106)⟩,⟨Z531,(R u29 Z1509 29),Z3821,(R (R Z5377 u100 100) u112 112)⟩,⟨Z894,(R u104 (R u103 Z2010 103) 104),Z4364,(R (R Z5601 u42 42) u106 106)⟩,⟨(R u88 Z1175 88),(R u113 Z2512 113),Z4907,Z6910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7400 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1281 93),(R (R u55 (R (R (R Z2810 u39 39) u51 51) u53 53) 55) u56 56),(R (R Z5005 u42 42) u106 106)⟩,⟨Z290,(R u60 Z1428 60),Z3498,(R Z5203 u112 112)⟩,⟨Z565,(R u63 (R u29 Z1568 29) 63),(R Z3992 u72 72),Z5443⟩,⟨Z983,(R u60 Z2248 60),(R (R Z4603 u102 102) u112 112),(R (R (R Z5688 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7454 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1350,Z3045,Z5073⟩,⟨Z354,Z1456,Z3575,(R Z5253 u112 112)⟩,⟨(R Z617 u80 80),(R u88 Z1637 88),(R Z4154 u102 102),(R (R Z5492 u42 42) u106 106)⟩,⟨(R Z1010 u24 24),(R u45 Z2331 45),(R (R Z4779 u72 72) u112 112),(R (R (R Z5796 u42 42) u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z115 65),Z1382,(R (R (R Z3208 u118 118) u125 125) u128 128),(R Z5106 u102 102)⟩,⟨Z491,(R u93 Z1490 93),Z3758,Z5314⟩,⟨(R (R Z773 u77 77) u80 80),(R Z1815 u100 100),Z4292,(R (R Z5546 u100 100) u112 112)⟩,⟨(R u54 Z1114 54),(R u109 Z2421 109),(R (R (R Z4852 u42 42) u72 72) u106 106),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨(R Z188 u72 72),Z1412,Z3451,(R (R Z5141 u42 42) u106 106)⟩,⟨Z537,(R u93 Z1530 93),Z3861,(R (R Z5401 u42 42) u106 106)⟩,⟨Z920,(R u109 Z2121 109),(R Z4450 u112 112),(R (R Z5612 u100 100) u112 112)⟩,⟨(R Z1200 u119 119),(R u113 Z2518 113),Z4935,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7412 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1327,(R u60 Z2959 60),(R Z5023 u102 102)⟩,⟨(R (R Z297 u72 72) u102 102),(R u60 Z1432 60),Z3525,(R Z5217 u112 112)⟩,⟨Z581,(R u93 Z1582 93),(R Z4044 u72 72),(R Z5449 u112 112)⟩,⟨Z988,(R u60 Z2262 60),(R (R Z4668 u42 42) u106 106),(R (R (R Z5710 u42 42) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1356,(R (R Z3050 u124 124) u127 127),(R (R Z5081 u42 42) u106 106)⟩,⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z1463 u124 124),Z3595,(R Z5263 u112 112)⟩,⟨(R (R Z695 u13 13) u16 16),(R u113 (R u65 Z1695 65) 113),(R Z4172 u112 112),(R Z5512 u102 102)⟩,⟨(R u88 Z1026 88),(R u45 Z2338 45),(R Z4800 u72 72),(R (R (R Z5838 u42 42) u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1386,Z3337,Z5113⟩,⟨Z502,(R u29 Z1501 29),Z3763,Z5334⟩,⟨(R u49 (R u1 Z846 1) 49),(R u52 Z1828 52),Z4318,(R Z5557 u102 102)⟩,⟨(R u88 Z1132 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z4863 u72 72) u100 100) u112 112),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z1416,Z3456,(R (R (R Z5150 u42 42) u100 100) u106 106)⟩,⟨Z544,(R u93 Z1534 93),Z3874,(R Z5422 u102 102)⟩,⟨Z930,Z2209,Z4506,(R Z5623 u102 102)⟩,⟨(R u88 Z1232 88),(R u113 Z2557 113),(R Z4961 u112 112),(R (R Z7035 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7435 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1333,(R (R Z2995 u106 106) u124 124),(R Z5049 u112 112)⟩,⟨Z306,Z1441,Z3536,(R Z5230 u112 112)⟩,⟨Z599,(R Z1604 u127 127),Z4126,(R Z5459 u112 112)⟩,⟨(R u52 Z993 52),(R u45 Z2297 45),(R Z4753 u72 72),(R Z5723 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7632 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1360,(R u60 Z3056 60),Z5090⟩,⟨(R u65 Z446 65),(R u29 Z1470 29),Z3616,(R Z5279 u102 102)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R (R Z1759 u100 100) u102 102) u106 106),Z4254,(R (R Z5525 u42 42) u106 106)⟩,⟨(R Z1065 u53 53),Z2382,(R (R (R Z4819 u42 42) u72 72) u106 106),(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z129 65),Z1395,Z3393,(R (R Z5120 u42 42) u106 106)⟩,⟨(R Z511 u106 106),(R u29 Z1505 29),Z3794,Z5350⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 (R u103 Z1911 103) 109),(R Z4336 u102 102),Z5575⟩,⟨Z1148,(R u113 Z2506 113),(R (R (R Z4883 u42 42) u72 72) u106 106),(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R u60 Z1420 60),Z3464,(R (R Z5172 u42 42) u106 106)⟩,⟨Z548,(R u29 Z1554 29),Z3880,Z5429⟩,⟨Z936,Z2224,(R Z4534 u112 112),(R Z5645 u112 112)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R u113 Z2617 113),Z4979,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1255 29),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u56 56),(R Z4997 u112 112)⟩,⟨Z263,Z1425,Z3491,Z5196⟩,⟨Z557,(R u29 Z1565 29),Z3886,Z5437⟩,⟨Z970,Z2240,(R (R (R Z4594 u42 42) u102 102) u106 106),(R (R Z5667 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7444 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1346,(R u63 (R u60 Z3006 60) 63),Z5067⟩,⟨(R u103 Z345 103),Z1450,Z3566,Z5247⟩,⟨(R Z612 u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),Z4136,(R (R Z5476 u102 102) u112 112)⟩,⟨(R u52 Z1004 52),(R u109 Z2322 109),(R Z4773 u72 72),(R Z5745 u112 112)⟩⟩,⟨⟨(R u1 Z92 1),Z1375,(R (R Z3181 u61 61) u64 64),Z5100⟩,⟨Z480,(R u93 Z1485 93),Z3642,(R (R Z5296 u42 42) u106 106)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z1791 u39 39) u51 51),Z4268,(R Z5537 u112 112)⟩,⟨Z1095,(R u45 Z2395 45),(R (R Z4844 u72 72) u112 112),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨Z160,Z1409,Z3424,Z5132⟩,⟨Z534,(R u29 Z1510 29),Z3823,(R (R (R Z5383 u42 42) u102 102) u106 106)⟩,⟨(R Z906 u50 50),(R u103 Z2016 103),Z4378,Z5602⟩,⟨(R u88 Z1177 88),(R u113 Z2513 113),(R Z4916 u112 112),(R (R Z6932 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7408 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1286 93),(R u113 Z2921 113),(R Z5007 u112 112)⟩,⟨(R Z294 u72 72),(R u60 Z1429 60),Z3501,Z5211⟩,⟨Z567,(R u63 (R u29 Z1569 29) 63),(R Z3996 u72 72),(R Z5444 u100 100)⟩,⟨Z984,(R u60 Z2252 60),(R Z4614 u102 102),(R (R Z5691 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7458 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1351,(R (R Z3046 u124 124) u127 127),Z5075⟩,⟨(R (R Z374 u16 16) u24 24),Z1460,Z3585,(R Z5259 u102 102)⟩,⟨Z671,(R u88 Z1643 88),(R Z4156 u102 102),(R Z5494 u112 112)⟩,⟨Z1018,(R u45 Z2332 45),(R Z4782 u72 72),(R (R (R (R Z5797 u42 42) u102 102) u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1383,(R (R Z3209 u118 118) u125 125),(R (R Z5108 u42 42) u106 106)⟩,⟨Z496,(R u93 Z1493 93),Z3759,Z5315⟩,⟨(R (R Z774 u77 77) u80 80),(R u52 Z1821 52),(R Z4294 u112 112),(R (R (R Z5552 u42 42) u102 102) u106 106)⟩,⟨(R Z1116 u24 24),(R u109 (R u103 Z2423 103) 109),(R (R Z4854 u72 72) u112 112),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z1413,Z3452,Z5142⟩,⟨Z539,(R u93 Z1531 93),Z3866,(R Z5403 u112 112)⟩,⟨Z923,(R u109 Z2122 109),(R (R Z4488 u42 42) u106 106),(R (R (R Z5618 u42 42) u102 102) u106 106)⟩,⟨(R u88 Z1228 88),(R u113 Z2519 113),Z4946,Z6946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7421 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1328,Z2979,(R (R Z5024 u102 102) u112 112)⟩,⟨(R (R Z299 u72 72) u102 102),(R u60 Z1433 60),Z3527,Z5220⟩,⟨Z585,(R u93 Z1590 93),Z4062,Z5452⟩,⟨Z989,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R Z4744 u42 42) u72 72) u106 106),(R (R (R Z5718 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1357,(R Z3051 u127 127),Z5082⟩,⟨(R u1 Z408 1),(R Z1464 u124 124),Z3613,Z5266⟩,⟨(R (R Z718 u77 77) u80 80),(R u113 (R u65 Z1701 65) 113),Z4190,(R (R Z5514 u42 42) u106 106)⟩,⟨(R u88 Z1032 88),(R u45 Z2339 45),(R Z4802 u72 72),(R (R Z5841 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z126 65),Z1389,Z3339,Z5115⟩,⟨Z506,(R u29 Z1502 29),Z3764,(R Z5335 u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u52 Z1832 52),Z4322,(R (R (R Z5567 u42 42) u106 106) u112 112)⟩,⟨(R u88 Z1133 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R u60 Z1417 60),Z3460,(R (R (R Z5158 u42 42) u102 102) u106 106)⟩,⟨Z545,(R u93 Z1535 93),Z3875,(R (R Z5424 u42 42) u106 106)⟩,⟨Z931,Z2217,(R Z4518 u102 102),(R (R (R Z5633 u42 42) u106 106) u112 112)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R u113 Z2558 113),(R Z4970 u102 102),(R (R Z7068 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7437 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1335,(R (R Z2996 u106 106) u124 124),Z5058⟩,⟨Z308,Z1442,Z3538,Z5236⟩,⟨Z600,Z1606,Z4128,Z5462⟩,⟨Z997,(R u109 Z2313 109),(R Z4755 u72 72),(R (R Z5732 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7716,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1362,(R u60 Z3062 60),(R Z5093 u102 102)⟩,⟨(R u65 Z447 65),(R u29 Z1473 29),Z3617,(R (R Z5280 u102 102) u112 112)⟩,⟨(R Z722 u77 77),(R (R (R Z1760 u100 100) u102 102) u106 106),Z4256,Z5526⟩,⟨(R u93 Z1070 93),(R u45 Z2383 45),(R (R Z4821 u72 72) u112 112),(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z1401,Z3395,Z5121⟩,⟨Z512,(R u29 Z1506 29),Z3810,(R Z5358 u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u103 Z1912 103) 109),Z4346,(R Z5579 u112 112)⟩,⟨(R u55 Z1161 55),(R u113 Z2508 113),(R (R (R (R Z4884 u42 42) u72 72) u106 106) u112 112),(R (R Z6886 u16 16) u80 80)⟩⟩,⟨⟨(R Z244 u77 77),Z1421,Z3465,(R (R (R Z5173 u42 42) u106 106) u112 112)⟩,⟨Z550,(R u29 Z1555 29),Z3881,Z5431⟩,⟨Z941,Z2235,(R Z4535 u112 112),(R Z5653 u100 100)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R u60 (R u52 Z2648 52) 60),Z4980,Z7126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7346,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1266 29),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),Z5000⟩,⟨Z267,(R u60 Z1426 60),Z3493,Z5197⟩,⟨Z560,(R u63 (R u29 Z1566 29) 63),(R Z3980 u72 72),(R Z5438 u112 112)⟩,⟨Z971,Z2241,(R Z4598 u102 102),(R Z5674 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7446 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1348,(R u60 Z3009 60),(R Z5068 u112 112)⟩,⟨(R u103 Z346 103),Z1451,Z3572,(R Z5248 u100 100)⟩,⟨(R Z613 u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),Z4142,(R Z5479 u102 102)⟩,⟨(R u52 Z1005 52),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4775 u72 72) u102 102),(R (R (R (R Z5754 u42 42) u100 100) u102 102) u106 106)⟩⟩,⟨⟨(R u1 Z103 1),Z1380,(R (R (R Z3206 u118 118) u125 125) u128 128),Z5102⟩,⟨Z486,(R u93 Z1486 93),Z3647,(R Z5298 u112 112)⟩,⟨(R (R Z771 u77 77) u80 80),(R u103 Z1808 103),Z4270,Z5540⟩,⟨Z1101,(R u63 (R u45 Z2398 45) 63),(R Z4847 u72 72),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨Z165,Z1410,Z3427,(R Z5133 u112 112)⟩,⟨Z535,(R u93 Z1527 93),Z3830,(R (R Z5385 u102 102) u112 112)⟩,⟨(R Z907 u50 50),(R u103 Z2021 103),(R Z4386 u102 102),(R Z5603 u112 112)⟩,⟨(R u88 Z1179 88),(R u113 Z2514 113),(R (R Z4930 u42 42) u106 106),(R (R Z6933 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7409 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1292 93),(R u113 Z2927 113),(R (R (R Z5014 u42 42) u100 100) u106 106)⟩,⟨(R (R Z295 u72 72) u102 102),Z1430,Z3503,(R (R Z5215 u42 42) u106 106)⟩,⟨Z579,(R u93 Z1580 93),(R Z4004 u72 72),(R (R Z5447 u42 42) u106 106)⟩,⟨Z985,(R u60 Z2259 60),(R (R (R Z4654 u42 42) u106 106) u112 112),(R Z5693 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1354,(R (R Z3047 u124 124) u127 127),Z5076⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z1461 u124 124),Z3589,(R (R Z5261 u42 42) u106 106)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z1655 u80 80) u128 128),(R Z4170 u112 112),(R Z5501 u112 112)⟩,⟨(R u88 Z1020 88),(R u45 Z2333 45),(R Z4787 u72 72),(R (R (R Z5800 u42 42) u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z117 65),Z1384,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5109⟩,⟨Z497,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3761,Z5316⟩,⟨(R Z776 u77 77),Z1822,Z4306,(R Z5553 u102 102)⟩,⟨(R u88 Z1122 88),(R (R Z2456 u40 40) u64 64),(R Z4857 u72 72),(R (R Z6791 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1414,Z3454,(R Z5143 u112 112)⟩,⟨Z542,(R u93 Z1532 93),Z3868,Z5406⟩,⟨Z926,(R Z2133 u106 106),Z4492,(R Z5619 u102 102)⟩,⟨(R u88 Z1229 88),(R u113 Z2521 113),(R Z4947 u112 112),Z6948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1329,Z2990,(R (R Z5036 u42 42) u106 106)⟩,⟨Z300,Z1434,Z3528,(R (R Z5228 u42 42) u106 106)⟩,⟨(R Z586 u16 16),(R u93 Z1591 93),(R Z4086 u102 102),(R (R Z5457 u42 42) u106 106)⟩,⟨Z991,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z4746 u72 72) u112 112),(R Z5719 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7519,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1358,(R u60 (R u52 Z3054 52) 60),(R Z5083 u112 112)⟩,⟨(R u1 Z420 1),(R u29 Z1468 29),Z3614,(R (R Z5272 u100 100) u112 112)⟩,⟨(R (R Z719 u77 77) u80 80),(R u113 (R u65 Z1704 65) 113),Z4194,Z5515⟩,⟨Z1042,(R u109 Z2365 109),(R (R (R Z4806 u42 42) u72 72) u106 106),(R (R (R Z5845 u42 42) u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1391,Z3357,(R Z5117 u100 100)⟩,⟨(R Z508 u106 106),(R u29 Z1503 29),Z3765,(R Z5343 u102 102)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u52 Z1834 52),Z4326,(R (R Z5570 u42 42) u106 106)⟩,⟨(R u88 Z1135 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z4871 u72 72) u102 102) u112 112),Z6832⟩⟩,⟨⟨(R u65 Z221 65),Z1418,Z3462,(R Z5159 u102 102)⟩,⟨Z546,(R u93 Z1536 93),Z3878,Z5425⟩,⟨Z932,Z2220,(R (R Z4526 u42 42) u106 106),(R (R Z5636 u42 42) u106 106)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R u113 Z2615 113),(R (R Z4972 u42 42) u106 106),(R (R Z7069 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7441 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1342,(R (R Z2998 u106 106) u124 124),Z5060⟩,⟨(R u103 Z341 103),Z1444,Z3540,(R (R Z5240 u42 42) u106 106)⟩,⟨Z605,(R (R Z1627 u16 16) u24 24),Z4130,(R (R Z5468 u100 100) u112 112)⟩,⟨(R u52 Z998 52),(R u109 Z2314 109),(R (R (R Z4761 u42 42) u72 72) u106 106),(R (R (R Z5733 u42 42) u106 106) u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z7731 u64 64) u128 128),Z87,Z87⟩,Z1369,(R u60 (R u52 Z3067 52) 60),(R (R Z5095 u42 42) u106 106)⟩,⟨(R Z455 u77 77),(R u29 Z1477 29),Z3618,(R Z5283 u102 102)⟩,⟨Z724,(R (R Z1761 u100 100) u102 102),Z4258,(R Z5527 u112 112)⟩,⟨(R u93 Z1076 93),(R u63 (R u45 Z2385 45) 63),(R (R (R Z4831 u42 42) u72 72) u106 106),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨Z141,Z1403,Z3399,(R Z5122 u112 112)⟩,⟨Z518,(R u29 Z1507 29),Z3813,(R (R Z5366 u42 42) u106 106)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u54 Z1943 54),(R Z4350 u112 112),Z5587⟩,⟨(R u55 Z1167 55),(R u113 Z2509 113),(R (R (R Z4887 u42 42) u72 72) u106 106),Z6890⟩⟩,⟨⟨Z247,(R u60 Z1422 60),Z3467,(R (R Z5176 u42 42) u106 106)⟩,⟨Z551,(R u29 Z1556 29),Z3882,Z5432⟩,⟨(R Z960 u51 51),Z2237,(R Z4536 u112 112),(R (R Z5656 u42 42) u106 106)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R u52 (R (R Z2651 u50 50) u51 51) 52) u56 56),(R (R Z4984 u42 42) u106 106),(R (R Z7191 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7398 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1267 29),(R (R u54 (R Z2760 u50 50) 54) u56 56),(R Z5003 u102 102)⟩,⟨Z281,Z1427,Z3495,(R (R Z5201 u42 42) u106 106)⟩,⟨Z562,(R u29 Z1567 29),(R Z3988 u72 72),Z5441⟩,⟨Z979,Z2242,(R (R Z4602 u102 102) u112 112),(R (R Z5675 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1349,(R u63 Z3018 63),Z5071⟩,⟨(R Z347 u72 72),Z1453,Z3574,Z5252⟩,⟨(R Z616 u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),Z4146,(R (R (R Z5489 u42 42) u106 106) u112 112)⟩,⟨(R u52 Z1009 52),Z2329,(R (R (R Z4777 u42 42) u72 72) u106 106),(R (R (R (R Z5769 u42 42) u100 100) u106 106) u112 112)⟩⟩,⟨⟨(R u1 Z104 1),Z1381,(R (R Z3207 u125 125) u128 128),Z5104⟩,⟨Z488,(R u93 Z1489 93),Z3756,(R Z5305 u112 112)⟩,⟨(R (R Z772 u77 77) u80 80),(R u103 Z1809 103),(R Z4278 u102 102),(R (R (R Z5544 u42 42) u100 100) u106 106)⟩,⟨(R u54 Z1113 54),(R u109 (R u103 Z2419 103) 109),(R (R Z4850 u72 72) u102 102),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨Z181,Z1411,Z3434,(R Z5139 u102 102)⟩,⟨Z536,(R u93 Z1529 93),Z3854,(R (R (R Z5398 u42 42) u106 106) u112 112)⟩,⟨(R Z908 u50 50),(R (R u103 Z2029 103) u119 119),(R (R Z4444 u42 42) u106 106),Z5606⟩,⟨Z1186,(R u113 Z2517 113),(R Z4932 u112 112),(R (R Z6935 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1307,Z2946,(R (R (R Z5022 u42 42) u102 102) u106 106)⟩,⟨(R (R Z296 u72 72) u102 102),(R u60 Z1431 60),Z3512,Z5216⟩,⟨Z580,(R u93 Z1581 93),(R (R (R Z4022 u42 42) u72 72) u106 106),Z5448⟩,⟨Z986,(R u60 Z2261 60),(R (R (R Z4656 u42 42) u106 106) u112 112),(R Z5700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1355,(R (R Z3048 u124 124) u127 127),Z5077⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z1462 u124 124),Z3591,Z5262⟩,⟨(R (R Z694 u13 13) u16 16),(R u49 (R u1 Z1675 1) 49),(R Z4171 u112 112),Z5510⟩,⟨(R u88 Z1021 88),(R u45 Z2337 45),(R (R Z4794 u72 72) u112 112),(R (R Z5802 u102 102) u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1385,Z3318,(R Z5110 u112 112)⟩,⟨Z499,Z1500,Z3762,(R Z5322 u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u52 Z1826 52),Z4314,(R (R Z5554 u102 102) u112 112)⟩,⟨(R u88 Z1124 88),(R (R Z2458 u16 16) u64 64),(R (R (R (R Z4861 u42 42) u72 72) u100 100) u106 106),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z1415,Z3455,Z5146⟩,⟨Z543,(R u93 Z1533 93),Z3873,(R Z5410 u112 112)⟩,⟨Z927,Z2189,(R Z4494 u112 112),(R (R Z5620 u102 102) u112 112)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R u113 Z2556 113),Z4960,(R (R Z6991 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7434 u16 16) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1330,(R (R Z2993 u106 106) u124 124),(R (R (R Z5037 u42 42) u106 106) u112 112)⟩,⟨Z305,Z1440,Z3531,Z5229⟩,⟨Z594,(R u93 Z1593 93),Z4124,Z5458⟩,⟨Z992,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R Z4751 u72 72),(R (R Z5720 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7581,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1359,(R u60 Z3055 60),Z5088⟩,⟨(R u65 Z434 65),(R u29 Z1469 29),Z3615,(R (R (R Z5278 u42 42) u102 102) u106 106)⟩,⟨(R (R Z720 u77 77) u80 80),(R u113 (R u65 Z1705 65) 113),(R (R Z4226 u42 42) u106 106),(R Z5516 u112 112)⟩,⟨(R u29 Z1044 29),(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R Z4808 u72 72) u112 112),(R Z5855 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z3392,(R Z5118 u102 102)⟩,⟨(R Z509 u106 106),(R u29 Z1504 29),Z3767,(R Z5347 u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u52 Z1838 52),(R Z4334 u102 102),(R Z5572 u112 112)⟩,⟨(R Z1146 u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53),(R (R Z4874 u72 72) u102 102),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z1419,Z3463,(R (R Z5160 u102 102) u112 112)⟩,⟨Z547,Z1553,Z3879,(R Z5426 u112 112)⟩,⟨Z933,Z2223,(R (R Z4528 u42 42) u106 106),(R Z5638 u112 112)⟩,⟨(R u88 Z1238 88),(R u113 Z2616 113),(R Z4974 u112 112),(R (R Z7071 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7442 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1344,Z2999,Z5062⟩,⟨(R u103 Z342 103),Z1445,Z3563,Z5241⟩,⟨Z607,(R (R Z1628 u24 24) u64 64),Z4132,(R (R (R Z5474 u42 42) u102 102) u106 106)⟩,⟨(R u52 Z999 52),(R u109 Z2315 109),(R (R Z4763 u72 72) u112 112),(R (R Z5736 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z7740 u64 64) u128 128),Z88,Z88⟩,Z1370,(R u60 Z3068 60),Z5096⟩,⟨Z459,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3619,(R (R Z5292 u42 42) u106 106)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z1762 u100 100) u106 106),Z4262,(R (R Z5535 u42 42) u106 106)⟩,⟨(R u93 Z1077 93),(R u45 Z2386 45),(R Z4838 u72 72),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨Z158,Z1407,Z3413,Z5127⟩,⟨Z522,(R u29 Z1508 29),Z3817,(R Z5368 u112 112)⟩,⟨Z883,(R u104 (R u103 Z2004 103) 104),Z4362,(R Z5593 u112 112)⟩,⟨(R Z1169 u24 24),(R u113 Z2510 113),(R (R Z4896 u72 72) u112 112),(R (R Z6902 u16 16) u80 80)⟩⟩,⟨⟨Z261,(R u60 Z1423 60),Z3488,(R Z5178 u112 112)⟩,⟨Z555,(R u63 (R u29 Z1557 29) 63),Z3883,(R Z5434 u102 102)⟩,⟨(R Z962 u51 51),Z2238,(R (R (R Z4564 u42 42) u100 100) u106 106),(R Z5658 u112 112)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R (R Z2731 u118 118) u119 119) u125 125),(R Z4986 u112 112),(R (R Z7195 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15454 ok15454)
